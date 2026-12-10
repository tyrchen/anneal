// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Dedicated IEEE-754 floating-point adversarial safety auditor.
//!
//! Anneal's Lean 4 Profile v1 core models exact integer bitvectors and excludes
//! `f32`/`f64` arithmetic (`ExclusionReason::FloatArithmetic`). This module
//! isolates pure/field-projected `f32`/`f64` functions and probes them with
//! adversarial IEEE-754 edge values (`0.0`, `-0.0`, `MIN_POSITIVE`, `MAX`,
//! `MIN`, `INFINITY`, `NEG_INFINITY`, `NAN`) inside a safe `catch_unwind`
//! native harness to uncover:
//! - panics (e.g., `f32::clamp(min, max)` with `min > max` or `NaN` bounds),
//! - `NaN` outputs produced from all-finite inputs (e.g., `0.0 / 0.0`, `sqrt(-x)`),
//! - `±Infinity` outputs produced from finite zero-division (`x / 0.0`).
//!
//! Results are reported in a strictly separate `float_audit` section so dynamic
//! IEEE-754 auditing is never conflated with Lean 4 formal integer proofs.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::Command,
};

use quote::quote;
use serde::{Deserialize, Serialize};
use syn::{
    Expr, Pat, ReturnType,
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
};

use super::{
    discovery::{DiscoveredFunction, ParsedSourceFile, RepoTypeIndex, ScalarTy},
    isolate::{ExcludedFunction, ExclusionReason, extract_field_chain, projected_field_ident},
};

/// Category of IEEE-754 floating-point anomaly detected by adversarial probing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FloatFindingKind {
    /// Function panicked on adversarial IEEE-754 inputs (e.g. `clamp` with `min > max` or `NaN`).
    Panic,
    /// Function produced `NaN` from strictly finite (non-NaN, non-Inf) inputs.
    NanFromFinite,
    /// Function produced `±Infinity` from strictly finite inputs (e.g. division by `0.0`).
    InfFromFinite,
}

/// One IEEE-754 float safety finding with a concrete triggering input tuple.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FloatFinding {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub kind: FloatFindingKind,
    pub sample_args: String,
    pub detail: String,
}

/// Summary of the IEEE-754 adversarial float safety audit.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct FloatAuditSummary {
    pub float_functions_discovered: usize,
    pub float_functions_audited: usize,
    pub clean_functions: usize,
    pub panic_findings: usize,
    pub nan_findings: usize,
    pub inf_findings: usize,
    pub findings: Vec<FloatFinding>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AuditParamTy {
    F32,
    F64,
    OptF32,
    OptF64,
    SliceF32,
    SliceF64,
    MutSliceF32,
    MutSliceF64,
    VecF32,
    VecF64,
    Scalar(ScalarTy),
}

impl AuditParamTy {
    fn rust_str(self) -> &'static str {
        match self {
            Self::F32 => "f32",
            Self::F64 => "f64",
            Self::OptF32 => "Option<f32>",
            Self::OptF64 => "Option<f64>",
            Self::SliceF32 => "&[f32]",
            Self::SliceF64 => "&[f64]",
            Self::MutSliceF32 => "&mut [f32]",
            Self::MutSliceF64 => "&mut [f64]",
            Self::VecF32 => "Vec<f32>",
            Self::VecF64 => "Vec<f64>",
            Self::Scalar(s) => s.rust_str(),
        }
    }

    fn is_float_scalar(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    fn is_float_related(self) -> bool {
        matches!(
            self,
            Self::F32
                | Self::F64
                | Self::OptF32
                | Self::OptF64
                | Self::SliceF32
                | Self::SliceF64
                | Self::MutSliceF32
                | Self::MutSliceF64
                | Self::VecF32
                | Self::VecF64
        )
    }
}

#[derive(Clone, Debug)]
struct FloatCandidate {
    probe_name: String,
    crate_name: String,
    rel_path: String,
    line: usize,
    qual_name: String,
    params: Vec<(String, String, AuditParamTy)>, // (ident, display_name, ty)
    ret_ty: AuditParamTy,
    fn_source: String,
}

/// Audit pure/field-projected `f32`/`f64` functions that were excluded from
/// Lean 4 integer verification due to `ExclusionReason::FloatArithmetic`.
pub fn run_float_audit(
    files: &[ParsedSourceFile],
    excluded: &[ExcludedFunction],
    repo_idx: &RepoTypeIndex,
    rustc_bin: &Path,
) -> FloatAuditSummary {
    let excluded_keys: BTreeSet<(&str, &str, usize)> = excluded
        .iter()
        .filter(|e| {
            matches!(
                e.reason,
                ExclusionReason::FloatArithmetic
                    | ExclusionReason::NonScalarSignature
                    | ExclusionReason::UnsupportedControlOrMacro
            )
        })
        .map(|e| (e.crate_name.as_str(), e.rel_path.as_str(), e.line))
        .collect();

    let float_discovered = excluded
        .iter()
        .filter(|e| e.reason == ExclusionReason::FloatArithmetic)
        .count();

    let mut summary = FloatAuditSummary {
        float_functions_discovered: float_discovered,
        ..FloatAuditSummary::default()
    };
    if excluded_keys.is_empty() {
        return summary;
    }

    // Build a quick lookup of struct float fields across the workspace.
    let struct_float_fields = collect_struct_float_fields(files);

    let mut candidates: Vec<FloatCandidate> = Vec::new();
    for file in files {
        if file.parse_error.is_some() {
            continue;
        }
        for func in &file.functions {
            if !excluded_keys.contains(&(
                func.crate_name.as_str(),
                func.rel_path.as_str(),
                func.line,
            )) {
                continue;
            }
            if let Some(cand) = try_isolate_float_fn(
                candidates.len(),
                func,
                repo_idx,
                &struct_float_fields,
            ) {
                candidates.push(cand);
            }
        }
    }
    if candidates.len() > summary.float_functions_discovered {
        summary.float_functions_discovered = candidates.len();
    }

    if candidates.is_empty() {
        return summary;
    }

    // Run batched compile + probe; if a batch fails to compile, fall back per-candidate.
    let mut audited_cands: Vec<FloatCandidate> = Vec::new();
    if let Some(batch_findings) = run_float_probe_batch(&candidates, rustc_bin) {
        audited_cands = candidates;
        record_findings(&mut summary, audited_cands.len(), batch_findings);
    } else {
        let mut all_findings = Vec::new();
        for cand in candidates {
            if let Some(f) = run_float_probe_batch(std::slice::from_ref(&cand), rustc_bin) {
                audited_cands.push(cand);
                all_findings.extend(f);
            }
        }
        record_findings(&mut summary, audited_cands.len(), all_findings);
    }

    summary
}

fn record_findings(
    summary: &mut FloatAuditSummary,
    audited_count: usize,
    findings: Vec<FloatFinding>,
) {
    summary.float_functions_audited = audited_count;
    let mut dirty = BTreeSet::new();
    for f in &findings {
        dirty.insert((f.crate_name.clone(), f.rel_path.clone(), f.line, f.qual_name.clone()));
        match f.kind {
            FloatFindingKind::Panic => summary.panic_findings += 1,
            FloatFindingKind::NanFromFinite => summary.nan_findings += 1,
            FloatFindingKind::InfFromFinite => summary.inf_findings += 1,
        }
    }
    summary.clean_functions = audited_count.saturating_sub(dirty.len());
    summary.findings = findings;
}

fn collect_struct_float_fields(
    files: &[ParsedSourceFile],
) -> BTreeMap<String, BTreeMap<String, AuditParamTy>> {
    let mut map: BTreeMap<String, BTreeMap<String, AuditParamTy>> = BTreeMap::new();
    for file in files {
        let Ok(src) = fs::read_to_string(&file.file_path) else {
            continue;
        };
        let Ok(ast) = syn::parse_file(&src) else {
            continue;
        };
        for item in &ast.items {
            if let syn::Item::Struct(s) = item
                && let syn::Fields::Named(named) = &s.fields
            {
                let entry = map.entry(s.ident.to_string()).or_default();
                for f in &named.named {
                    if let Some(ident) = &f.ident
                        && let Some(ty) = parse_audit_ty(&f.ty)
                    {
                        entry.insert(ident.to_string(), ty);
                    }
                }
            }
        }
    }
    map
}

fn parse_audit_ty(ty: &syn::Type) -> Option<AuditParamTy> {
    match ty {
        syn::Type::Tuple(t) if t.elems.is_empty() => Some(AuditParamTy::Scalar(ScalarTy::Unit)),
        syn::Type::Reference(r) => match r.elem.as_ref() {
            syn::Type::Slice(sl) => match sl.elem.as_ref() {
                syn::Type::Path(tp) if tp.qself.is_none() && tp.path.is_ident("f32") => {
                    Some(if r.mutability.is_some() {
                        AuditParamTy::MutSliceF32
                    } else {
                        AuditParamTy::SliceF32
                    })
                }
                syn::Type::Path(tp) if tp.qself.is_none() && tp.path.is_ident("f64") => {
                    Some(if r.mutability.is_some() {
                        AuditParamTy::MutSliceF64
                    } else {
                        AuditParamTy::SliceF64
                    })
                }
                _ => None,
            },
            syn::Type::Path(tp) if tp.qself.is_none() && r.mutability.is_none() => {
                let seg = tp.path.segments.last()?;
                if seg.ident == "Vec"
                    && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
                    && let Some(syn::GenericArgument::Type(syn::Type::Path(itp))) = ab.args.first()
                {
                    if itp.path.is_ident("f32") {
                        return Some(AuditParamTy::SliceF32);
                    }
                    if itp.path.is_ident("f64") {
                        return Some(AuditParamTy::SliceF64);
                    }
                }
                None
            }
            _ => None,
        },
        syn::Type::Path(tp) if tp.qself.is_none() => {
            let seg = tp.path.segments.last()?;
            let name = seg.ident.to_string();
            if name == "Option"
                && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
                && let Some(syn::GenericArgument::Type(syn::Type::Path(itp))) = ab.args.first()
            {
                if itp.path.is_ident("f32") {
                    return Some(AuditParamTy::OptF32);
                }
                if itp.path.is_ident("f64") {
                    return Some(AuditParamTy::OptF64);
                }
                return None;
            }
            if name == "Vec"
                && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
                && let Some(syn::GenericArgument::Type(syn::Type::Path(itp))) = ab.args.first()
            {
                if itp.path.is_ident("f32") {
                    return Some(AuditParamTy::VecF32);
                }
                if itp.path.is_ident("f64") {
                    return Some(AuditParamTy::VecF64);
                }
                return None;
            }
            if !seg.arguments.is_empty() {
                return None;
            }
            match name.as_str() {
                "f32" => Some(AuditParamTy::F32),
                "f64" => Some(AuditParamTy::F64),
                other => ScalarTy::from_ident(other).map(AuditParamTy::Scalar),
            }
        }
        _ => None,
    }
}

fn try_isolate_float_fn(
    idx: usize,
    func: &DiscoveredFunction,
    repo_idx: &RepoTypeIndex,
    struct_float_fields: &BTreeMap<String, BTreeMap<String, AuditParamTy>>,
) -> Option<FloatCandidate> {
    if func.is_async || func.is_unsafe || func.has_generics {
        return None;
    }
    let ret_ty = match &func.sig.output {
        ReturnType::Default => AuditParamTy::Scalar(ScalarTy::Unit),
        ReturnType::Type(_, ty) => parse_audit_ty(ty)?,
    };

    let mut params: Vec<(String, String, AuditParamTy)> = Vec::new();
    let mut has_self = false;
    for arg in &func.sig.inputs {
        match arg {
            syn::FnArg::Receiver(r) => {
                if r.mutability.is_some() {
                    return None;
                }
                has_self = true;
            }
            syn::FnArg::Typed(pt) => {
                let Pat::Ident(pi) = pt.pat.as_ref() else {
                    return None;
                };
                let ty = parse_audit_ty(&pt.ty)?;
                let pname = pi.ident.to_string();
                params.push((pname.clone(), pname, ty));
            }
        }
    }

    // Reject bodies containing unsafe, loops, external calls, macros, or closures.
    if !float_body_is_clean(&func.block) {
        return None;
    }

    let mut block = func.block.clone();
    let mut projected_self: BTreeMap<String, AuditParamTy> = BTreeMap::new();
    if has_self {
        let owner = func.impl_type.as_deref()?;
        let sfields = struct_float_fields.get(owner)?;
        let smap = repo_idx.structs.get(owner);
        let mut rewriter = SelfFloatFieldRewriter {
            sfields,
            smap,
            projected: &mut projected_self,
            failed: false,
        };
        rewriter.visit_block_mut(&mut block);
        if rewriter.failed {
            return None;
        }
        for (fname, fty) in &projected_self {
            let ident = projected_field_ident("self", std::slice::from_ref(fname));
            params.push((ident, format!("self.{fname}"), *fty));
        }
    }

    // Must have 1..=5 parameters and at least one float/float-slice parameter or float return.
    if params.is_empty()
        || params.len() > 5
        || (!ret_ty.is_float_related() && !params.iter().any(|(_, _, t)| t.is_float_related()))
    {
        return None;
    }

    let probe_name = format!("__anneal_float_{idx}");
    let param_sig: Vec<String> = params
        .iter()
        .map(|(id, _, ty)| format!("{id}: {}", ty.rust_str()))
        .collect();
    let fn_source = format!(
        "fn {probe_name}({}) -> {} {}",
        param_sig.join(", "),
        ret_ty.rust_str(),
        quote!(#block)
    );

    Some(FloatCandidate {
        probe_name,
        crate_name: func.crate_name.clone(),
        rel_path: func.rel_path.clone(),
        line: func.line,
        qual_name: func.qual_name.clone(),
        params,
        ret_ty,
        fn_source,
    })
}

fn float_body_is_clean(block: &syn::Block) -> bool {
    struct Checker {
        ok: bool,
    }
    impl<'ast> Visit<'ast> for Checker {
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if !self.ok {
                return;
            }
            match expr {
                Expr::Unsafe(_)
                | Expr::Async(_)
                | Expr::Await(_)
                | Expr::Try(_)
                | Expr::Loop(_)
                | Expr::While(_)
                | Expr::Macro(_) => {
                    self.ok = false;
                    return;
                }
                Expr::Call(call) => {
                    // Allow pure `Some(...)`, `None`, `Vec::new()` / `Vec::with_capacity(...)`.
                    let allowed = if let Expr::Path(ep) = call.func.as_ref() {
                        ep.path.segments.last().is_some_and(|s| {
                            matches!(s.ident.to_string().as_str(), "Some" | "new" | "with_capacity")
                        })
                    } else {
                        false
                    };
                    if !allowed {
                        self.ok = false;
                        return;
                    }
                }
                _ => {}
            }
            visit::visit_expr(self, expr);
        }
        fn visit_stmt(&mut self, stmt: &'ast syn::Stmt) {
            if !self.ok {
                return;
            }
            if matches!(stmt, syn::Stmt::Macro(_) | syn::Stmt::Item(_)) {
                self.ok = false;
                return;
            }
            visit::visit_stmt(self, stmt);
        }
    }
    let mut chk = Checker { ok: true };
    chk.visit_block(block);
    chk.ok
}

struct SelfFloatFieldRewriter<'a> {
    sfields: &'a BTreeMap<String, AuditParamTy>,
    smap: Option<&'a super::discovery::StructFieldMap>,
    projected: &'a mut BTreeMap<String, AuditParamTy>,
    failed: bool,
}

impl VisitMut for SelfFloatFieldRewriter<'_> {
    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        if self.failed {
            return;
        }
        if let Some((root, chain)) = extract_field_chain(expr)
            && root == "self"
            && chain.len() == 1
        {
            let fname = &chain[0];
            if let Some(&ty) = self.sfields.get(fname) {
                self.projected.insert(fname.clone(), ty);
                let ident_str = projected_field_ident("self", std::slice::from_ref(fname));
                let ident = syn::Ident::new(&ident_str, proc_macro2::Span::call_site());
                *expr = syn::parse_quote!(#ident);
                return;
            }
            if let Some(sm) = self.smap
                && let Some(&sty) = sm.scalar_fields.get(fname)
            {
                let ty = AuditParamTy::Scalar(sty);
                self.projected.insert(fname.clone(), ty);
                let ident_str = projected_field_ident("self", std::slice::from_ref(fname));
                let ident = syn::Ident::new(&ident_str, proc_macro2::Span::call_site());
                *expr = syn::parse_quote!(#ident);
                return;
            }
            self.failed = true;
            return;
        }
        visit_mut::visit_expr_mut(self, expr);
    }
}

fn run_float_probe_batch(
    candidates: &[FloatCandidate],
    rustc_bin: &Path,
) -> Option<Vec<FloatFinding>> {
    let tmp = tempfile::tempdir().ok()?;
    let src_path = tmp.path().join("float_probe.rs");
    let bin_path = tmp.path().join("float_probe_bin");

    let mut code = String::from(
        "#![allow(dead_code, unused_variables, unused_parens, clippy::all)]\n\
         use std::panic::{AssertUnwindSafe, catch_unwind};\n\n\
         fn panic_msg(p: Box<dyn std::any::Any + Send>) -> String {\n\
             if let Some(s) = p.downcast_ref::<&str>() { (*s).to_owned() }\n\
             else if let Some(s) = p.downcast_ref::<String>() { s.clone() }\n\
             else { \"panic\".to_owned() }\n\
         }\n\n",
    );

    for cand in candidates {
        code.push_str(&cand.fn_source);
        code.push_str("\n\n");
    }

    code.push_str("fn main() {\n");
    for (idx, cand) in candidates.iter().enumerate() {
        code.push_str(&generate_float_probe_block(idx, cand));
    }
    code.push_str("}\n");

    fs::write(&src_path, &code).ok()?;
    let compile = Command::new(rustc_bin)
        .arg("--edition=2024")
        .arg("-C")
        .arg("panic=unwind")
        .arg("-A")
        .arg("warnings")
        .arg(&src_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .ok()?;
    if !compile.status.success() {
        return None;
    }

    let run = Command::new(&bin_path).output().ok()?;
    let stdout = String::from_utf8_lossy(&run.stdout);
    let mut findings = Vec::new();
    for line in stdout.lines() {
        let parts: Vec<&str> = line.splitn(4, '\t').collect();
        if parts.len() != 4 {
            continue;
        }
        let Ok(cidx) = parts[0].parse::<usize>() else {
            continue;
        };
        let Some(cand) = candidates.get(cidx) else {
            continue;
        };
        let kind = match parts[1] {
            "PANIC" => FloatFindingKind::Panic,
            "NAN" => FloatFindingKind::NanFromFinite,
            "INF" => FloatFindingKind::InfFromFinite,
            _ => continue,
        };
        findings.push(FloatFinding {
            crate_name: cand.crate_name.clone(),
            rel_path: cand.rel_path.clone(),
            line: cand.line,
            qual_name: cand.qual_name.clone(),
            kind,
            sample_args: parts[2].to_owned(),
            detail: parts[3].to_owned(),
        });
    }
    Some(findings)
}

fn generate_float_probe_block(idx: usize, cand: &FloatCandidate) -> String {
    let compact = cand.params.len() >= 4;
    let mut s = String::new();
    s.push_str("  {\n");
    s.push_str("    let mut reported_panic = false;\n");
    s.push_str("    let mut reported_nan = false;\n");
    s.push_str("    let mut reported_inf = false;\n");

    let mut call_args: Vec<String> = Vec::new();
    let mut fmt_arg_exprs: Vec<String> = Vec::new();
    let mut finite_checks: Vec<String> = Vec::new();

    for (pidx, (_, _, ty)) in cand.params.iter().enumerate() {
        match *ty {
            AuditParamTy::SliceF32 => {
                s.push_str(&format!(
                    "    for a{pidx} in [&[][..], &[0.0f32, 0.0f32][..], &[1.0f32, 2.0f32][..], &[f32::MAX, f32::MAX][..], &[f32::NAN, 1.0f32][..], &[1.0f32, f32::NEG_INFINITY][..]] {{\n"
                ));
                call_args.push(format!("a{pidx}"));
                fmt_arg_exprs.push(format!("a{pidx}"));
                finite_checks.push(format!("a{pidx}.iter().all(|x| x.is_finite())"));
            }
            AuditParamTy::SliceF64 => {
                s.push_str(&format!(
                    "    for a{pidx} in [&[][..], &[0.0f64, 0.0f64][..], &[1.0f64, 2.0f64][..], &[f64::MAX, f64::MAX][..], &[f64::NAN, 1.0f64][..], &[1.0f64, f64::NEG_INFINITY][..]] {{\n"
                ));
                call_args.push(format!("a{pidx}"));
                fmt_arg_exprs.push(format!("a{pidx}"));
                finite_checks.push(format!("a{pidx}.iter().all(|x| x.is_finite())"));
            }
            AuditParamTy::MutSliceF32 => {
                s.push_str(&format!(
                    "    for a{pidx}_orig in [&[][..], &[0.0f32, 0.0f32][..], &[2.0f32, 1.0f32][..], &[f32::MAX, f32::MAX][..], &[f32::NAN, 1.0f32][..]] {{\n"
                ));
                s.push_str(&format!("      let mut a{pidx}_vec = a{pidx}_orig.to_vec();\n"));
                call_args.push(format!("&mut a{pidx}_vec[..]"));
                fmt_arg_exprs.push(format!("a{pidx}_orig"));
                finite_checks.push(format!("a{pidx}_orig.iter().all(|x| x.is_finite())"));
            }
            AuditParamTy::MutSliceF64 => {
                s.push_str(&format!(
                    "    for a{pidx}_orig in [&[][..], &[0.0f64, 0.0f64][..], &[2.0f64, 1.0f64][..], &[f64::MAX, f64::MAX][..], &[f64::NAN, 1.0f64][..]] {{\n"
                ));
                s.push_str(&format!("      let mut a{pidx}_vec = a{pidx}_orig.to_vec();\n"));
                call_args.push(format!("&mut a{pidx}_vec[..]"));
                fmt_arg_exprs.push(format!("a{pidx}_orig"));
                finite_checks.push(format!("a{pidx}_orig.iter().all(|x| x.is_finite())"));
            }
            AuditParamTy::VecF32 => {
                s.push_str(&format!(
                    "    for a{pidx}_orig in [&[][..], &[0.0f32, 0.0f32][..], &[1.0f32, 2.0f32][..], &[f32::MAX, f32::MAX][..], &[f32::NAN, 1.0f32][..]] {{\n"
                ));
                call_args.push(format!("a{pidx}_orig.to_vec()"));
                fmt_arg_exprs.push(format!("a{pidx}_orig"));
                finite_checks.push(format!("a{pidx}_orig.iter().all(|x| x.is_finite())"));
            }
            AuditParamTy::VecF64 => {
                s.push_str(&format!(
                    "    for a{pidx}_orig in [&[][..], &[0.0f64, 0.0f64][..], &[1.0f64, 2.0f64][..], &[f64::MAX, f64::MAX][..], &[f64::NAN, 1.0f64][..]] {{\n"
                ));
                call_args.push(format!("a{pidx}_orig.to_vec()"));
                fmt_arg_exprs.push(format!("a{pidx}_orig"));
                finite_checks.push(format!("a{pidx}_orig.iter().all(|x| x.is_finite())"));
            }
            AuditParamTy::OptF32 => {
                s.push_str(&format!(
                    "    for &a{pidx} in &[None, Some(0.0f32), Some(1.0f32), Some(f32::MAX), Some(f32::NAN)] {{\n"
                ));
                call_args.push(format!("a{pidx}"));
                fmt_arg_exprs.push(format!("a{pidx}"));
                finite_checks.push(format!("a{pidx}.is_none_or(|x| x.is_finite())"));
            }
            AuditParamTy::OptF64 => {
                s.push_str(&format!(
                    "    for &a{pidx} in &[None, Some(0.0f64), Some(1.0f64), Some(f64::MAX), Some(f64::NAN)] {{\n"
                ));
                call_args.push(format!("a{pidx}"));
                fmt_arg_exprs.push(format!("a{pidx}"));
                finite_checks.push(format!("a{pidx}.is_none_or(|x| x.is_finite())"));
            }
            other => {
                let vals = sample_values_for_ty(other, compact);
                s.push_str(&format!("    for &a{pidx} in &[{vals}] {{\n"));
                call_args.push(format!("a{pidx}"));
                fmt_arg_exprs.push(format!("a{pidx}"));
                if other.is_float_scalar() {
                    finite_checks.push(format!("a{pidx}.is_finite()"));
                }
            }
        }
    }

    let all_finite = if finite_checks.is_empty() {
        "true".to_owned()
    } else {
        finite_checks.join(" && ")
    };

    let fmt_parts: Vec<String> = cand
        .params
        .iter()
        .map(|(_, disp, _)| format!("{disp}={{:?}}"))
        .collect();
    let fmt_args = fmt_arg_exprs.join(", ");

    s.push_str(&format!(
        "      let res = catch_unwind(AssertUnwindSafe(|| {}({})));\n",
        cand.probe_name,
        call_args.join(", ")
    ));
    s.push_str("      match res {\n");
    s.push_str("        Err(p) => {\n");
    s.push_str("          if !reported_panic {\n");
    s.push_str("            reported_panic = true;\n");
    s.push_str(&format!(
        "            println!(\"{idx}\\tPANIC\\t{}\\t{{}}\", {fmt_args}, panic_msg(p));\n",
        fmt_parts.join(", ")
    ));
    s.push_str("          }\n");
    s.push_str("        }\n");
    s.push_str("        Ok(v) => {\n");
    if cand.ret_ty.is_float_scalar() {
        s.push_str(&format!("          if {all_finite} {{\n"));
        s.push_str("            if v.is_nan() && !reported_nan {\n");
        s.push_str("              reported_nan = true;\n");
        s.push_str(&format!(
            "              println!(\"{idx}\\tNAN\\t{}\\tproduced NaN from finite inputs\", {fmt_args});\n",
            fmt_parts.join(", ")
        ));
        s.push_str("            } else if v.is_infinite() && !reported_inf {\n");
        s.push_str("              reported_inf = true;\n");
        s.push_str(&format!(
            "              println!(\"{idx}\\tINF\\t{}\\tproduced Infinity from finite inputs\", {fmt_args});\n",
            fmt_parts.join(", ")
        ));
        s.push_str("            }\n");
        s.push_str("          }\n");
    } else if matches!(cand.ret_ty, AuditParamTy::OptF32 | AuditParamTy::OptF64) {
        s.push_str(&format!("          if {all_finite} {{\n"));
        s.push_str("            if let Some(fv) = v {\n");
        s.push_str("              if fv.is_nan() && !reported_nan {\n");
        s.push_str("                reported_nan = true;\n");
        s.push_str(&format!(
            "                println!(\"{idx}\\tNAN\\t{}\\tproduced NaN from finite inputs\", {fmt_args});\n",
            fmt_parts.join(", ")
        ));
        s.push_str("              } else if fv.is_infinite() && !reported_inf {\n");
        s.push_str("                reported_inf = true;\n");
        s.push_str(&format!(
            "                println!(\"{idx}\\tINF\\t{}\\tproduced Infinity from finite inputs\", {fmt_args});\n",
            fmt_parts.join(", ")
        ));
        s.push_str("              }\n");
        s.push_str("            }\n");
        s.push_str("          }\n");
    } else if matches!(cand.ret_ty, AuditParamTy::VecF32 | AuditParamTy::VecF64) {
        s.push_str(&format!("          if {all_finite} {{\n"));
        s.push_str("            if v.iter().any(|x| x.is_nan()) && !reported_nan {\n");
        s.push_str("              reported_nan = true;\n");
        s.push_str(&format!(
            "              println!(\"{idx}\\tNAN\\t{}\\tproduced NaN element from finite inputs\", {fmt_args});\n",
            fmt_parts.join(", ")
        ));
        s.push_str("            } else if v.iter().any(|x| x.is_infinite()) && !reported_inf {\n");
        s.push_str("              reported_inf = true;\n");
        s.push_str(&format!(
            "              println!(\"{idx}\\tINF\\t{}\\tproduced Infinity element from finite inputs\", {fmt_args});\n",
            fmt_parts.join(", ")
        ));
        s.push_str("            }\n");
        s.push_str("          }\n");
    } else {
        s.push_str("          let _ = v;\n");
    }
    s.push_str("        }\n");
    s.push_str("      }\n");
    s.push_str("      if reported_panic && reported_nan && reported_inf { break; }\n");

    for _ in 0..cand.params.len() {
        s.push_str("    }\n");
    }
    s.push_str("  }\n");
    s
}

fn sample_values_for_ty(ty: AuditParamTy, compact: bool) -> &'static str {
    match ty {
        AuditParamTy::F32 => {
            if compact {
                "0.0f32, -1.0f32, 1.0f32, f32::MAX, f32::NAN"
            } else {
                "0.0f32, -0.0f32, 1.0f32, -1.0f32, 0.5f32, f32::MIN_POSITIVE, f32::MAX, f32::MIN, f32::INFINITY, f32::NEG_INFINITY, f32::NAN"
            }
        }
        AuditParamTy::F64 => {
            if compact {
                "0.0f64, -1.0f64, 1.0f64, f64::MAX, f64::NAN"
            } else {
                "0.0f64, -0.0f64, 1.0f64, -1.0f64, 0.5f64, f64::MIN_POSITIVE, f64::MAX, f64::MIN, f64::INFINITY, f64::NEG_INFINITY, f64::NAN"
            }
        }
        AuditParamTy::Scalar(ScalarTy::Bool) => "false, true",
        AuditParamTy::Scalar(ScalarTy::U8) => "0u8, 1u8, u8::MAX",
        AuditParamTy::Scalar(ScalarTy::U16) => "0u16, 1u16, u16::MAX",
        AuditParamTy::Scalar(ScalarTy::U32) => "0u32, 1u32, u32::MAX",
        AuditParamTy::Scalar(ScalarTy::U64) => "0u64, 1u64, u64::MAX",
        AuditParamTy::Scalar(ScalarTy::U128) => "0u128, 1u128, u128::MAX",
        AuditParamTy::Scalar(ScalarTy::Usize) => "0usize, 1usize, usize::MAX",
        AuditParamTy::Scalar(ScalarTy::I8) => "0i8, -1i8, 1i8, i8::MAX",
        AuditParamTy::Scalar(ScalarTy::I16) => "0i16, -1i16, 1i16, i16::MAX",
        AuditParamTy::Scalar(ScalarTy::I32) => "0i32, -1i32, 1i32, i32::MAX",
        AuditParamTy::Scalar(ScalarTy::I64) => "0i64, -1i64, 1i64, i64::MAX",
        AuditParamTy::Scalar(ScalarTy::I128) => "0i128, -1i128, 1i128, i128::MAX",
        AuditParamTy::Scalar(ScalarTy::Isize) => "0isize, -1isize, 1isize, isize::MAX",
        AuditParamTy::Scalar(ScalarTy::Unit) => "()",
        AuditParamTy::OptF32
        | AuditParamTy::OptF64
        | AuditParamTy::SliceF32
        | AuditParamTy::SliceF64
        | AuditParamTy::MutSliceF32
        | AuditParamTy::MutSliceF64
        | AuditParamTy::VecF32
        | AuditParamTy::VecF64 => "",
    }
}
