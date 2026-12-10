// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `rustc_driver` entrypoint, span attribution, and crate/unit gates emitting
//! `anneal-crate-scan/v1` JSON reports.

#![feature(rustc_private)]
extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_index;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_target;
extern crate rustc_trait_selection;

mod calls;
mod classify;
mod ctfe;
mod walker;

use std::{
    cell::RefCell,
    collections::HashMap,
    env, fs,
    panic::{AssertUnwindSafe, catch_unwind, resume_unwind},
    path::{Path, PathBuf},
    process::{Command, ExitCode},
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
};

use anneal_corpus_scan::{
    COMPOSITE_PARENTS, MacroOrigin, RawFunctionInput, RawUnsafeOp, ScanMetadata, TaxonomyRegistry,
    UnsafeOpClass, finalize_crate_report,
};
use rustc_abi::ExternAbi;
use rustc_ast::expand::allocator::AllocatorKind;
use rustc_driver::Compilation;
use rustc_hir::{Attribute::Parsed as PA, HirId, LangItem, attrs::*, def::DefKind, def_id::DefId};
use rustc_interface::interface;
use rustc_middle::{
    middle::codegen_fn_attrs::{CodegenFnAttrFlags as CF, SanitizerFnAttrs},
    mir::{self, MirPhase, RuntimePhase},
    ty::{self, FnSig, TyCtxt},
};
use rustc_session::config::{CrateType, ExternEntry, ExternLocation};
use rustc_span::{DUMMY_SP, FileName, Span, def_id::LOCAL_CRATE, hygiene::*, sym};

const PIN_STR: &str = "-Copt-level=0 -Cdebug-assertions=no -Coverflow-checks=no -Zmir-preserve-ub -Zmir-opt-level=0 -Zthreads=1";
const TAINT_BLK: &str = "crate_tainted_errors_and_mir_phase";
const FFI_BLK: &str = "item_extern_ffi_and_non_rust_abi";
static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);
type Lines = std::collections::BTreeSet<(String, u32)>;

pub(crate) struct SpanCtx {
    root: PathBuf,
    odir: Option<PathBuf>,
    canon: RefCell<HashMap<PathBuf, PathBuf>>,
}

fn origin_of(mut sp: Span) -> MacroOrigin {
    use MacroOrigin::*;
    let mut last = None;
    while sp.from_expansion() {
        let ed = sp.ctxt().outer_expn_data();
        if let Some(m) = ed.macro_def_id {
            last = Some(if m.is_local() { LocalMacro } else { ExternalMacro });
        } else if last.is_none()
            && matches!(ed.kind, ExpnKind::Desugaring(_) | ExpnKind::AstPass(_))
        {
            last = Some(Desugaring);
        }
        sp = ed.call_site;
    }
    last.unwrap_or(DirectSource)
}

impl SpanCtx {
    fn canon(&self, p: &Path) -> PathBuf {
        if let Some(c) = self.canon.borrow().get(p) {
            return c.clone();
        }
        let abs =
            if p.is_relative() { env::current_dir().unwrap_or_default().join(p) } else { p.into() };
        let c = abs.canonicalize().unwrap_or(abs);
        self.canon.borrow_mut().insert(p.into(), c.clone());
        c
    }

    fn push(&self, tcx: TyCtxt<'_>, sp: Span, out: &mut Lines, od: &mut Lines) -> bool {
        if sp.is_dummy() {
            return false;
        }
        let sm = tcx.sess.source_map();
        let (lo, hi) = (sm.lookup_char_pos(sp.lo()), sm.lookup_char_pos(sp.hi()));
        let FileName::Real(r) = &lo.file.name else { return false };
        let Some(lp) = r.local_path() else { return false };
        let p = self.canon(lp);
        let hl = if Arc::ptr_eq(&lo.file, &hi.file) { hi.line.max(lo.line) } else { lo.line };
        let (dst, ok, shown) = if self.odir.as_ref().is_some_and(|o| p.starts_with(o)) {
            (od, false, p.display().to_string())
        } else if let Ok(rel) = p.strip_prefix(&self.root) {
            (out, true, rel.display().to_string())
        } else {
            return false;
        };
        dst.extend((lo.line..=hl).map(|l| (shown.clone(), l as u32)));
        ok
    }

    fn attr_span(&self, tcx: TyCtxt<'_>, sp: Span) -> Span {
        let (cs, mut cur, mut sc, mut od) = (sp.source_callsite(), sp, Lines::new(), Lines::new());
        while cur.from_expansion() {
            let inner = !cur.is_dummy()
                && cs.lo() <= cur.lo()
                && cur.hi() <= cs.hi()
                && (cur.lo(), cur.hi()) != (cs.lo(), cs.hi());
            if inner && self.push(tcx, cur, &mut sc, &mut od) {
                return cur;
            }
            cur = cur.ctxt().outer_expn_data().call_site;
        }
        cs
    }

    pub(crate) fn add(&self, tcx: TyCtxt<'_>, rec: &mut RawFunctionInput, sp: Span) {
        if sp.is_dummy() {
            return;
        }
        let (a, cs) = (self.attr_span(tcx, sp), sp.source_callsite());
        let (mut tmp, mut ig) = (Lines::new(), Lines::new());
        let mut cur = sp;
        while self.odir.is_some() && cur.from_expansion() {
            self.push(tcx, cur, &mut ig, &mut rec.out_dir_lines);
            cur = cur.ctxt().outer_expn_data().call_site;
        }
        self.push(tcx, a, &mut tmp, &mut rec.out_dir_lines);
        if !sp.from_expansion() || a != cs {
            rec.local_arg_lines.extend(tmp);
        }
        self.push(tcx, cs, &mut rec.callsite_lines, &mut rec.out_dir_lines);
    }
}

pub(crate) fn blk(rec: &mut RawFunctionInput, id: &str) {
    debug_assert!(!COMPOSITE_PARENTS.contains(&id));
    rec.direct_blockers.insert(id.into());
}

fn add_unit(m: &mut ScanMetadata, id: &str) {
    m.crate_level_blockers.insert(id.into());
    m.unit_level_blockers.insert(id.into());
}

pub(crate) fn uop(rec: &mut RawFunctionInput, class: UnsafeOpClass, id: &str, sp: Span) {
    rec.unsafe_ops.push(RawUnsafeOp {
        op_class_id: class,
        construct_id: id.into(),
        origin: origin_of(sp),
    });
}

// Matches `capture.rs#check_no_ambient_builtin_macros`.
// RUSTC-WORKAROUND(#4502): HygieneData::local_expn_data is private.
fn ambient_macro(tcx: TyCtxt<'_>) -> bool {
    let ed_r = ExpnData::default(ExpnKind::Root, DUMMY_SP, tcx.sess.edition(), None, None);
    let sent = tcx.with_stable_hashing_context(|h| LocalExpnId::fresh(ed_r, h));
    (1..sent.as_u32()).any(|raw| {
        let id = LocalExpnId::from_u32(raw);
        if id.to_expn_id().expn_hash().is_root() { return true; }
        let ed = id.expn_data();
        let nm = match ed.macro_def_id {
            Some(d) => rustc_hir::find_attr!(tcx, d, RustcBuiltinMacro { builtin_name, .. } => builtin_name.unwrap_or_else(|| tcx.item_name(d))),
            None => match ed.kind { ExpnKind::Macro(MacroKind::Bang, n) => Some(n), _ => None },
        };
        nm.is_some_and(|n| matches!(n, sym::file | sym::line | sym::column | sym::module_path))
    })
}

fn is_ffi_fn(tcx: TyCtxt<'_>, did: DefId, s: FnSig<'_>) -> bool {
    let a = tcx.codegen_fn_attrs(did);
    let sym_attr = a.symbol_name.is_some()
        || a.link_section.is_some()
        || a.linkage.or(a.import_linkage).is_some()
        || !a.foreign_item_symbol_aliases.is_empty()
        || a.flags.contains(CF::NO_MANGLE);
    !matches!(s.abi(), ExternAbi::Rust) || s.c_variadic() || sym_attr
}

fn has_unmodeled_codegen_attrs(tcx: TyCtxt<'_>, did: DefId) -> bool {
    let a = tcx.codegen_fn_attrs(did);
    let ok = CF::COLD | CF::TRACK_CALLER | CF::NO_MANGLE;
    !a.target_features.is_empty()
        || a.safe_target_features
        || !a.flags.difference(ok).is_empty()
        || matches!(a.inline, InlineAttr::Force { .. })
        || a.sanitizers != SanitizerFnAttrs::default()
        || a.instruction_set.is_some()
        || a.alignment.is_some()
        || a.patchable_function_entry.is_some()
        || a.link_ordinal.is_some()
        || a.objc_class.is_some()
        || a.objc_selector.is_some()
}

fn has_external_crate(tcx: TyCtxt<'_>, ctx: &SpanCtx) -> bool {
    let ok = |s: &str| matches!(s, "core" | "alloc" | "std" | "compiler_builtins");
    let cts = tcx.crate_types();
    let is_bin = cts == [CrateType::Executable];
    let ok_ct = matches!(cts, [CrateType::Rlib] | [CrateType::Executable]);
    if tcx.proc_macro_decls_static(()).is_some() || !ok_ct {
        return true;
    }
    let sr = ctx.canon(&tcx.sess.opts.sysroot.path().join("lib/rustlib"));
    let out_sr = |p: &PathBuf| !ctx.canon(p).starts_with(&sr);
    let bad_e = |(n, e): (&String, &ExternEntry)| match &e.location {
        _ if !ok(n) => true,
        ExternLocation::ExactPaths(ps) => {
            ps.is_empty() || ps.iter().any(|p| out_sr(p.canonicalized()))
        }
        ExternLocation::FoundInLibrarySearchDirectories => !tcx.sess.opts.search_paths.is_empty(),
    };
    tcx.sess.opts.externs.iter().any(bad_e)
        || tcx.crates(()).iter().any(|&c| {
            let s = tcx.used_crate_source(c);
            let m =
                tcx.crate_dep_kind(c).macros_only() || tcx.crate_name(c).as_str() == "proc_macro";
            let bad_d = s.sdylib_interface.is_some()
                || (s.dylib.is_some() && !(is_bin && s.rlib.is_some()));
            let mut ps = s.paths().chain(tcx.crate_extern_paths(c).iter()).peekable();
            m || bad_d || ps.peek().is_none() || ps.any(out_sr)
        })
}

struct DriverCallbacks {
    exe: String,
    out: PathBuf,
    meta: ScanMetadata,
    stop: bool,
    pinned: bool,
    raw_fns: Vec<RawFunctionInput>,
    analyzed: bool,
}

impl DriverCallbacks {
    fn write_report(&self) {
        if let Some(p) = self.out.parent().filter(|p| !p.as_os_str().is_empty()) {
            let _ = fs::create_dir_all(p);
        }
        let tax = TaxonomyRegistry::checked_in().ok();
        let rep = finalize_crate_report(self.meta.clone(), &self.raw_fns, tax.as_ref());
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = self.out.with_extension(format!("{}.{}.tmp", std::process::id(), seq));
        fs::write(&tmp, serde_json::to_string_pretty(&rep).unwrap()).expect("write report");
        fs::rename(&tmp, &self.out).expect("rename report");
    }
}

fn check_fn_gates(tcx: TyCtxt<'_>, did: DefId, s: FnSig<'_>, mut emit: impl FnMut(&str)) {
    for (b, id) in [
        (is_ffi_fn(tcx, did, s), FFI_BLK),
        (has_unmodeled_codegen_attrs(tcx, did), "crate_gate_codegen_attrs"),
        (tcx.intrinsic(did).is_some(), "crate_gate_intrinsics_definition"),
    ] {
        if b {
            emit(id);
        }
    }
}

fn has_custom_allocator(tcx: TyCtxt<'_>) -> bool {
    use AttributeKind::{
        DefaultLibAllocator as DLA, NeedsAllocator as NA, RustcAllocator as RA,
        RustcAllocatorZeroed as RAZ, RustcAllocatorZeroedVariant as RAZV, RustcDeallocator as RD,
        RustcReallocator as RR, RustcStdInternalSymbol as RSIS,
    };
    let cs = tcx.crates(());
    let is_std = |c| tcx.crate_name(c).as_str() == "std";
    let std_aeh = cs.iter().any(|&c| is_std(c) && tcx.has_alloc_error_handler(c));
    let ext = cs
        .iter()
        .any(|&c| tcx.has_global_allocator(c) || (tcx.has_alloc_error_handler(c) && !is_std(c)));
    let loc = tcx.has_global_allocator(LOCAL_CRATE)
        || tcx.has_alloc_error_handler(LOCAL_CRATE)
        || matches!(tcx.allocator_kind(()), Some(AllocatorKind::Global))
        || (matches!(tcx.alloc_error_handler_kind(()), Some(AllocatorKind::Global)) && !std_aeh);
    let bad = |a: &rustc_hir::Attribute| {
        matches!(a, PA(DLA | NA | RA | RAZ | RAZV { .. } | RD | RR | RSIS))
    };
    ext || loc
        || tcx.hir_krate_attrs().iter().any(bad)
        || tcx
            .hir_crate_items(())
            .owners()
            .any(|o| tcx.hir_attrs(HirId::make_owner(o.def_id)).iter().any(bad))
}

fn scan_crate_gates(tcx: TyCtxt<'_>, ctx: &SpanCtx, m: &mut ScanMetadata) {
    use DefKind::*;
    let fs = tcx.features();
    let lf = fs.enabled_lang_features();
    let bad_f = !fs.enabled_lib_features().is_empty()
        || lf.iter().any(|f| f.stable_since.is_none())
        || fs
            .enabled_features()
            .iter()
            .any(|n| !lf.iter().any(|f| f.stable_since.is_some() && &f.gate_name == n));
    for (hit, id) in [
        (has_external_crate(tcx, ctx), "crate_gate_external_deps_proc_macro"),
        (tcx.sess.config.iter().any(|(k, _)| *k == sym::miri), "crate_gate_cfg_miri"),
        (bad_f, "crate_gate_feature_flags"),
        (!tcx.native_libraries(LOCAL_CRATE).is_empty(), "crate_gate_native_libs"),
        (ambient_macro(tcx), "crate_gate_ambient_builtin_macros_and_exported_macros"),
        (tcx.dcx().has_errors().is_some(), TAINT_BLK),
    ] {
        if hit {
            add_unit(m, id);
        }
    }
    let (bin, cust_a) = (tcx.crate_types() == [CrateType::Executable], has_custom_allocator(tcx));
    let langs: Vec<_> = tcx.lang_items().iter().filter(|(_, d)| d.is_local()).collect();
    if !langs.is_empty() || cust_a {
        m.crate_level_blockers.insert("crate_gate_crate_local_lang_items".into());
        if cust_a || langs.iter().any(|(li, _)| !(bin && matches!(li, LangItem::PanicImpl))) {
            m.unit_level_blockers.insert("crate_gate_crate_local_lang_items".into());
        }
    }
    for def in tcx.hir_crate_items(()).definitions() {
        let mut ins = |id: &str| {
            m.crate_level_blockers.insert(id.into());
        };
        let mut uns = || {
            m.unsafe_trait_or_impl_decls += 1;
            "item_unsafe_trait_or_impl"
        };
        match tcx.def_kind(def) {
            Union => ins("ty_union"),
            Static { .. } => ins("item_statics_and_static_mut"),
            GlobalAsm => ins("item_global_asm"),
            ForeignMod | ForeignTy => ins(FFI_BLK),
            Macro(_)
                if tcx.visibility(def).is_public()
                    || tcx.effective_visibilities(()).is_exported(def) =>
            {
                ins("crate_gate_ambient_builtin_macros_and_exported_macros")
            }
            Trait if tcx.trait_def(def).safety.is_unsafe() => ins(uns()),
            AssocFn if tcx.def_kind(tcx.local_parent(def)) == Trait => {
                let (did, s) =
                    (def.to_def_id(), tcx.fn_sig(def).instantiate_identity().skip_binder());
                if s.safety().is_unsafe() {
                    ins(uns());
                }
                check_fn_gates(tcx, did, s, ins);
            }
            Impl { of_trait: true } if tcx.impl_trait_header(def).safety.is_unsafe() => {
                let td = tcx
                    .impl_trait_header(def)
                    .trait_ref
                    .instantiate_identity()
                    .skip_norm_wip()
                    .def_id;
                let triv = !td.is_local() && tcx.is_lang_item(td, LangItem::TrivialClone);
                if !(triv && tcx.is_builtin_derived(def.to_def_id())) {
                    ins(uns());
                }
            }
            _ => {}
        }
    }
}

impl rustc_driver::Callbacks for DriverCallbacks {
    fn config(&mut self, config: &mut interface::Config) {
        let def = &mut config.opts.sysroot.default;
        if config.opts.sysroot.explicit.is_none() && !def.join("lib/rustlib").is_dir() {
            if let Ok(sr) = env::var("ANNEAL_SYSROOT") {
                *def = sr.into();
            } else if let Ok(o) = Command::new(&self.exe).args(["--print", "sysroot"]).output()
                && o.status.success()
            {
                let s = String::from_utf8_lossy(&o.stdout);
                if !s.trim().is_empty() {
                    *def = s.trim().into();
                }
            }
        }
        if self.pinned {
            config.opts.incremental = None;
        }
        config.override_queries = Some(|_, p| ctfe::install_query_overrides(p));
    }

    fn after_analysis<'tcx>(&mut self, _: &interface::Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        use DefKind::*;
        let env_p = |k| env::var(k).ok().filter(|v| !v.is_empty()).map(PathBuf::from);
        let rt = env_p("CARGO_MANIFEST_DIR").unwrap_or_else(|| env::current_dir().unwrap());
        let od = env_p("OUT_DIR").map(|o| o.canonicalize().unwrap_or(o));
        let ctx =
            SpanCtx { root: rt.canonicalize().unwrap_or(rt), odir: od, canon: Default::default() };
        let m = &mut self.meta;
        m.crate_name = tcx.crate_name(LOCAL_CRATE).to_string();
        m.rustc_version = rustc_interface::util::rustc_version_str().unwrap_or("unknown").into();
        m.edition = tcx.sess.edition().to_string();
        m.target_spec = tcx.sess.opts.target_triple.tuple().into();
        m.crate_type =
            tcx.crate_types().iter().map(|t| t.to_string()).collect::<Vec<_>>().join(",");
        scan_crate_gates(tcx, &ctx, m);
        for def in tcx.hir_body_owners() {
            let k = tcx.def_kind(def);
            if !matches!(k, Fn | AssocFn | Closure | SyntheticCoroutineBody) {
                continue;
            }
            let (did, dsp) = (def.to_def_id(), tcx.def_span(def.to_def_id()));
            let mut rec = RawFunctionInput {
                def_index: def.local_def_index.as_u32(),
                def_path: rustc_middle::ty::print::with_no_trimmed_paths!(tcx.def_path_str(did)),
                macro_origin: origin_of(dsp),
                is_macro_generated: dsp.from_expansion(),
                ..Default::default()
            };
            ctx.add(tcx, &mut rec, dsp);
            if catch_unwind(AssertUnwindSafe(|| {
                let st = tcx.mir_drops_elaborated_and_const_checked(def);
                let chk = |r: &mut RawFunctionInput, b: &mir::Body<'tcx>| {
                    let ok_p = matches!(b.phase, MirPhase::Runtime(RuntimePhase::PostCleanup));
                    if b.tainted_by_errors.is_some()
                        || !ok_p
                        || b.injection_phase.is_some()
                        || b.spread_arg.is_some()
                    {
                        blk(r, TAINT_BLK);
                    }
                    let exempt = classify::classify_body(tcx, def, b, r);
                    walker::walk_body(tcx, def, b, r, &ctx, &exempt);
                };
                if st.is_stolen() {
                    blk(&mut rec, TAINT_BLK);
                    chk(&mut rec, tcx.optimized_mir(did));
                } else {
                    chk(&mut rec, &st.borrow());
                }
            }))
            .is_err()
            {
                blk(&mut rec, TAINT_BLK);
            }
            let fn_like = matches!(k, Fn | AssocFn);
            if fn_like {
                let s = tcx.fn_sig(did).instantiate_identity().skip_binder();
                rec.is_unsafe_fn = s.safety().is_unsafe();
                check_fn_gates(tcx, did, s, |id| blk(&mut rec, id));
            }
            let gr = if fn_like { did } else { tcx.typeck_root_def_id(did) };
            rec.is_generic = tcx.generics_of(gr).requires_monomorphization(tcx);
            let mut cur = Some(gr);
            while let Some(gd) = cur {
                let g = tcx.generics_of(gd);
                if g.own_params.iter().any(|p| !matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                    || !tcx.predicates_of(gd).predicates.is_empty()
                {
                    blk(&mut rec, "ty_param_const_generic");
                }
                cur = g.parent;
            }
            if matches!(k, DefKind::Closure)
                && !tcx.is_coroutine(did)
                && !classify::is_static_closure_def(tcx, did)
            {
                blk(&mut rec, "ty_closure_or_fnptr");
            }
            self.raw_fns.push(rec);
        }
        if tcx.sess.opts.incremental.is_some()
            || tcx.sess.threads().is_some_and(|n| n != 1)
            || catch_unwind(AssertUnwindSafe(|| {
                let _ = tcx.collect_and_partition_mono_items(());
            }))
            .is_err()
        {
            add_unit(&mut self.meta, TAINT_BLK);
        } else if catch_unwind(AssertUnwindSafe(|| ctfe::audit_after_analysis(tcx))).is_err()
            || ctfe::has_violation()
        {
            add_unit(&mut self.meta, "ctfe_ambient_location_and_intrinsics");
        }
        self.analyzed = true;
        if self.stop { Compilation::Stop } else { Compilation::Continue }
    }
}

fn dir_report_name(cn: &str, ct: &str, is_test: bool, tail: &[String]) -> String {
    let mut h = 0xcbf2_9ce4_8422_2325_u64;
    let mut feed = |s: &str| {
        s.bytes().for_each(|b| h = (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
        h = (h ^ 0xff).wrapping_mul(0x100_0000_01b3);
    };
    feed(ct);
    feed(if is_test { "test" } else { "unit" });
    for k in ["--target", "--edition"] {
        if let Some(v) = flag_vals(tail, k).pop() {
            feed(v);
        }
    }
    for a in tail
        .iter()
        .filter(|a| a.ends_with(".rs") || a.contains("metadata=") || a.contains("extra-filename="))
    {
        feed(a);
    }
    let clean =
        |s: &str| s.replace(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '-'), "_");
    format!("{}.{}{}-{h:016x}.json", clean(cn), clean(ct), if is_test { ".test" } else { "" })
}

fn flag_vals<'a>(args: &'a [String], key: &str) -> Vec<&'a str> {
    let (eq, mut out, mut i) = (format!("{key}="), Vec::new(), 0);
    while i < args.len() {
        if let Some(v) = args[i].strip_prefix(&eq) {
            out.push(v);
        } else if args[i] == key && i + 1 < args.len() {
            out.push(&args[i + 1]);
            i += 1;
        }
        i += 1;
    }
    out
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    let direct = args.get(1).is_none_or(|a| a.starts_with(['-', '@']) || a.ends_with(".rs"));
    let rc_bin = env::var("ANNEAL_CORPUS_SCAN_RUSTC").unwrap_or_else(|_| "rustc".into());
    let (exe, mut rargs): (String, Vec<String>) = if direct {
        (rc_bin, std::iter::once("rustc".into()).chain(args.into_iter().skip(1)).collect())
    } else {
        (args[1].clone(), args.into_iter().skip(1).collect())
    };
    let tail = &rargs[1..];
    let last = |k: &str| flag_vals(tail, k).pop().map(str::to_string);
    let (cn, out) = (last("--crate-name"), env::var("ANNEAL_CORPUS_SCAN_OUT").ok());
    let target = match (&out, &cn, &env::var("ANNEAL_CORPUS_SCAN_CRATES").ok()) {
        (Some(_), Some(c), Some(w)) => w.split(',').any(|x| x == c),
        (Some(_), Some(c), None) => c != "build_script_build",
        (Some(_), None, None) if direct => true,
        _ => false,
    };
    let q =
        |a: &String| a.starts_with("--print") || matches!(a.as_str(), "-vV" | "-V" | "--version");
    if !target || tail.iter().any(q) {
        let rc = Command::new(&exe).args(tail).status().expect("exec rustc").code().unwrap_or(1);
        return ExitCode::from(u8::try_from(rc).unwrap_or(1));
    }
    let is_test = tail.iter().any(|a| a == "--test");
    let ct = last("--crate-type").unwrap_or_else(|| "bin".into());
    let (out_s, mut out_path) = (out.clone().unwrap(), PathBuf::from(out.unwrap()));
    let ds = out_s.ends_with('/') || out_s.ends_with(std::path::MAIN_SEPARATOR);
    if out_path.is_dir() || (!out_path.is_file() && (ds || out_path.extension().is_none())) {
        fs::create_dir_all(&out_path).expect("create output dir");
        out_path =
            out_path.join(dir_report_name(cn.as_deref().unwrap_or("crate"), &ct, is_test, tail));
    } else if is_test {
        out_path = out_path.with_extension("test.json");
    }
    let meta = ScanMetadata {
        crate_name: cn.unwrap_or_else(|| "unknown".into()),
        crate_type: ct,
        rustc_exit_code: 1,
        target_spec: last("--target").unwrap_or_else(|| "host".into()),
        edition: last("--edition").unwrap_or_else(|| "2015".into()),
        ..Default::default()
    };
    let pinned = env::var("ANNEAL_CORPUS_SCAN_NO_PINNED_FLAGS").map_or(true, |v| v != "1");
    if pinned {
        while let Some(i) =
            rargs[1..].windows(2).position(|w| w[0] == "-C" && w[1].starts_with("incremental"))
        {
            rargs.drain(i + 1..=i + 2);
        }
        rargs.retain(|a| !a.starts_with("-Cincremental"));
        rargs.extend(PIN_STR.split(' ').map(String::from));
    }
    let stop = env::var("ANNEAL_CORPUS_SCAN_STOP").is_ok_and(|v| v == "1");
    let (raw_fns, analyzed) = (Vec::new(), false);
    let mut cb = DriverCallbacks { exe, out: out_path, meta, stop, pinned, raw_fns, analyzed };
    // Persist failure first so crashes, aborts, or pre-analysis errors never
    // leave a missing or stale passing report on disk.
    cb.write_report();
    rustc_driver::install_ice_hook("anneal-corpus-scan-driver", |_| ());
    let res = catch_unwind(AssertUnwindSafe(|| {
        rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&rargs, &mut cb))
    }));
    let (ec, ret) = match &res {
        Ok(c) if *c == ExitCode::SUCCESS && cb.analyzed => (0, *c),
        Ok(c) => (1, if *c == ExitCode::SUCCESS { ExitCode::FAILURE } else { *c }),
        Err(_) => (1, ExitCode::FAILURE),
    };
    if cb.analyzed && !cb.meta.unit_level_blockers.contains(TAINT_BLK) && ctfe::has_violation() {
        add_unit(&mut cb.meta, "ctfe_ambient_location_and_intrinsics");
    }
    cb.meta.rustc_exit_code = ec;
    cb.write_report();
    if let Err(payload) = res {
        resume_unwind(payload);
    }
    ret
}
