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

/// One formal IEEE-754 interval-arithmetic proof or refutation result.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FloatIntervalProofResult {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub property: String,
    pub proved: bool,
    pub output_interval: String,
    pub detail: String,
}

/// Summary of the IEEE-754 adversarial float safety audit + formal interval proofs.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct FloatAuditSummary {
    pub float_functions_discovered: usize,
    pub float_functions_audited: usize,
    pub clean_functions: usize,
    pub panic_findings: usize,
    pub nan_findings: usize,
    pub inf_findings: usize,
    pub findings: Vec<FloatFinding>,
    pub interval_proofs_checked: usize,
    pub interval_proofs_proved: usize,
    pub interval_proofs_failed: usize,
    pub interval_proofs: Vec<FloatIntervalProofResult>,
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

    // Run sound IEEE-754 outward-rounded interval proofs on all functions
    // annotated with `@anneal:float_domain` / `@anneal:float_ensures` / `@anneal:float_approx`.
    run_float_interval_proofs(files, &mut summary);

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

// =========================================================================
// Sound IEEE-754 Outward-Rounded Interval Arithmetic Formal Prover
// =========================================================================

#[derive(Clone, Copy, Debug)]
struct Interval {
    lo: f64,
    hi: f64,
    may_nan: bool,
}

impl Interval {
    fn point(v: f64) -> Self {
        if v.is_nan() {
            Self { lo: f64::NEG_INFINITY, hi: f64::INFINITY, may_nan: true }
        } else {
            Self { lo: v, hi: v, may_nan: false }
        }
    }

    fn top_nan() -> Self {
        Self { lo: f64::NEG_INFINITY, hi: f64::INFINITY, may_nan: true }
    }

    fn is_strictly_finite(self) -> bool {
        !self.may_nan && self.lo.is_finite() && self.hi.is_finite()
    }

    fn join(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
            may_nan: self.may_nan || other.may_nan,
        }
    }

    fn add(self, rhs: Self) -> Self {
        if self.may_nan || rhs.may_nan {
            return Self::top_nan();
        }
        let lo = (self.lo + rhs.lo).next_down();
        let hi = (self.hi + rhs.hi).next_up();
        let may_nan = lo.is_nan() || hi.is_nan();
        Self { lo, hi, may_nan }
    }

    fn sub(self, rhs: Self) -> Self {
        self.add(rhs.neg())
    }

    fn neg(self) -> Self {
        Self { lo: -self.hi, hi: -self.lo, may_nan: self.may_nan }
    }

    fn mul(self, rhs: Self) -> Self {
        if self.may_nan || rhs.may_nan {
            return Self::top_nan();
        }
        let prods = [
            self.lo * rhs.lo,
            self.lo * rhs.hi,
            self.hi * rhs.lo,
            self.hi * rhs.hi,
        ];
        if prods.iter().any(|p| p.is_nan()) {
            return Self::top_nan();
        }
        let lo = prods.iter().copied().fold(f64::INFINITY, f64::min).next_down();
        let hi = prods.iter().copied().fold(f64::NEG_INFINITY, f64::max).next_up();
        Self { lo, hi, may_nan: false }
    }

    fn div(self, rhs: Self) -> Self {
        if self.may_nan || rhs.may_nan || (rhs.lo <= 0.0 && rhs.hi >= 0.0) {
            return Self::top_nan();
        }
        let quots = [
            self.lo / rhs.lo,
            self.lo / rhs.hi,
            self.hi / rhs.lo,
            self.hi / rhs.hi,
        ];
        if quots.iter().any(|q| q.is_nan()) {
            return Self::top_nan();
        }
        let lo = quots.iter().copied().fold(f64::INFINITY, f64::min).next_down();
        let hi = quots.iter().copied().fold(f64::NEG_INFINITY, f64::max).next_up();
        Self { lo, hi, may_nan: false }
    }

    fn sqrt(self) -> Self {
        if self.may_nan || self.lo < 0.0 {
            return Self::top_nan();
        }
        Self {
            lo: self.lo.sqrt().next_down().max(0.0),
            hi: self.hi.sqrt().next_up(),
            may_nan: false,
        }
    }

    fn exp(self) -> Self {
        if self.may_nan {
            return Self::top_nan();
        }
        Self {
            lo: self.lo.exp().next_down().max(0.0),
            hi: self.hi.exp().next_up(),
            may_nan: false,
        }
    }

    fn ln(self) -> Self {
        if self.may_nan || self.lo <= 0.0 {
            return Self::top_nan();
        }
        Self {
            lo: self.lo.ln().next_down(),
            hi: self.hi.ln().next_up(),
            may_nan: false,
        }
    }

    fn tanh(self) -> Self {
        if self.may_nan {
            return Self::top_nan();
        }
        Self {
            lo: self.lo.tanh().next_down().max(-1.0),
            hi: self.hi.tanh().next_up().min(1.0),
            may_nan: false,
        }
    }

    fn abs(self) -> Self {
        if self.may_nan {
            return Self::top_nan();
        }
        if self.lo >= 0.0 {
            self
        } else if self.hi <= 0.0 {
            self.neg()
        } else {
            Self { lo: 0.0, hi: (-self.lo).max(self.hi), may_nan: false }
        }
    }

    fn min_iv(self, rhs: Self) -> Self {
        if self.may_nan || rhs.may_nan {
            return Self::top_nan();
        }
        Self { lo: self.lo.min(rhs.lo), hi: self.hi.min(rhs.hi), may_nan: false }
    }

    fn max_iv(self, rhs: Self) -> Self {
        if self.may_nan || rhs.may_nan {
            return Self::top_nan();
        }
        Self { lo: self.lo.max(rhs.lo), hi: self.hi.max(rhs.hi), may_nan: false }
    }
}

fn run_float_interval_proofs(files: &[ParsedSourceFile], summary: &mut FloatAuditSummary) {
    let mut by_name: BTreeMap<String, &DiscoveredFunction> = BTreeMap::new();
    for f in files {
        if f.parse_error.is_some() {
            continue;
        }
        for func in &f.functions {
            by_name.insert(func.qual_name.clone(), func);
            by_name.entry(func.bare_name.clone()).or_insert(func);
        }
    }

    for f in files {
        if f.parse_error.is_some() {
            continue;
        }
        for func in &f.functions {
            let ex = &func.doc_extra;
            if ex.float_domains.is_empty() {
                continue;
            }
            let Some(domains) = parse_float_domains(&ex.float_domains) else {
                continue;
            };
            let boxes = subdivide_domains(&domains);

            // 1. Verify `@anneal:float_ensures` (or default `finite` when domains are specified).
            let ensures_list: Vec<String> = if ex.float_ensures.is_empty() && ex.float_approx.is_empty() {
                vec!["finite".to_owned()]
            } else {
                ex.float_ensures.clone()
            };
            for ens in &ensures_list {
                let mut agg: Option<Interval> = None;
                let mut eval_ok = true;
                for sub_env in &boxes {
                    let Some(iv) = eval_float_block(&func.block, sub_env) else {
                        eval_ok = false;
                        break;
                    };
                    agg = Some(match agg {
                        Some(prev) => prev.join(iv),
                        None => iv,
                    });
                }
                if !eval_ok {
                    continue;
                }
                let Some(out_iv) = agg else {
                    continue;
                };
                summary.interval_proofs_checked += 1;
                let iv_str = if out_iv.may_nan {
                    format!("[{}, {}] (may NaN)", out_iv.lo, out_iv.hi)
                } else {
                    format!("[{:.6}, {:.6}]", out_iv.lo, out_iv.hi)
                };
                let (proved, detail) = check_float_ensures_spec(ens, out_iv);
                if proved {
                    summary.interval_proofs_proved += 1;
                } else {
                    summary.interval_proofs_failed += 1;
                }
                summary.interval_proofs.push(FloatIntervalProofResult {
                    crate_name: func.crate_name.clone(),
                    rel_path: func.rel_path.clone(),
                    line: func.line,
                    qual_name: func.qual_name.clone(),
                    property: format!("@anneal:float_ensures {ens}"),
                    proved,
                    output_interval: iv_str,
                    detail,
                });
            }

            // 2. Verify `@anneal:float_approx <ref_fn> eps=<tol>` across all sub-intervals!
            for approx_spec in &ex.float_approx {
                let Some((ref_name, eps)) = parse_float_approx_spec(approx_spec) else {
                    continue;
                };
                let Some(&ref_fn) = by_name.get(&ref_name) else {
                    continue;
                };
                let mut max_err: f64 = 0.0;
                let mut may_nan = false;
                let mut eval_ok = true;
                for sub_env in &boxes {
                    let (Some(v1), Some(v2)) = (
                        eval_float_block(&func.block, sub_env),
                        eval_float_block(&ref_fn.block, sub_env),
                    ) else {
                        eval_ok = false;
                        break;
                    };
                    let diff = v1.sub(v2).abs();
                    if diff.may_nan || !diff.hi.is_finite() {
                        may_nan = true;
                        max_err = f64::INFINITY;
                        break;
                    }
                    max_err = max_err.max(diff.hi);
                }
                if !eval_ok {
                    continue;
                }
                summary.interval_proofs_checked += 1;
                let proved = !may_nan && max_err <= eps;
                if proved {
                    summary.interval_proofs_proved += 1;
                } else {
                    summary.interval_proofs_failed += 1;
                }
                summary.interval_proofs.push(FloatIntervalProofResult {
                    crate_name: func.crate_name.clone(),
                    rel_path: func.rel_path.clone(),
                    line: func.line,
                    qual_name: func.qual_name.clone(),
                    property: format!("|{}(x) - {ref_name}(x)| <= {eps}", func.qual_name),
                    proved,
                    output_interval: format!("[0.0, {:.6}]", max_err),
                    detail: if proved {
                        format!("rigorous interval upper bound {max_err:.6} <= {eps}")
                    } else {
                        format!("interval error bound {max_err:.6} exceeds tolerance {eps}")
                    },
                });
            }
        }
    }
}

fn parse_float_domains(raw: &[String]) -> Option<Vec<(String, f64, f64)>> {
    let mut out = Vec::new();
    for entry in raw {
        // Syntax: `x in [-10.0, 10.0]`
        let (var_part, rest) = entry.split_once(" in ")?;
        let var = var_part.trim().to_owned();
        let inner = rest.trim().strip_prefix('[')?.strip_suffix(']')?;
        let (lo_s, hi_s) = inner.split_once(',')?;
        let lo: f64 = lo_s.trim().parse().ok()?;
        let hi: f64 = hi_s.trim().parse().ok()?;
        if !lo.is_finite() || !hi.is_finite() || lo > hi {
            return None;
        }
        out.push((var, lo, hi));
    }
    if out.is_empty() { None } else { Some(out) }
}

fn parse_float_approx_spec(spec: &str) -> Option<(String, f64)> {
    let mut parts = spec.split_whitespace();
    let ref_name = parts.next()?.to_owned();
    let eps_part = parts.find(|p| p.starts_with("eps="))?;
    let eps: f64 = eps_part.strip_prefix("eps=")?.parse().ok()?;
    if eps.is_finite() && eps >= 0.0 {
        Some((ref_name, eps))
    } else {
        None
    }
}

fn subdivide_domains(domains: &[(String, f64, f64)]) -> Vec<BTreeMap<String, Interval>> {
    let steps_per_dim: usize = match domains.len() {
        1 => 128,
        2 => 16,
        3 => 6,
        _ => 2,
    };
    let mut boxes: Vec<BTreeMap<String, Interval>> = vec![BTreeMap::new()];
    for (var, lo, hi) in domains {
        let mut next = Vec::with_capacity(boxes.len() * steps_per_dim);
        for b in &boxes {
            for i in 0..steps_per_dim {
                let t0 = (i as f64) / (steps_per_dim as f64);
                let t1 = ((i + 1) as f64) / (steps_per_dim as f64);
                let a = if i == 0 { *lo } else { lo + (hi - lo) * t0 };
                let c = if i + 1 == steps_per_dim {
                    *hi
                } else {
                    lo + (hi - lo) * t1
                };
                let mut nb = b.clone();
                nb.insert(var.clone(), Interval { lo: a, hi: c, may_nan: false });
                next.push(nb);
            }
        }
        boxes = next;
    }
    boxes
}

fn check_float_ensures_spec(spec: &str, iv: Interval) -> (bool, String) {
    let trimmed = spec.trim();
    if trimmed.eq_ignore_ascii_case("finite") {
        if iv.is_strictly_finite() {
            return (true, "strictly finite (no NaN, no ±Inf) over entire domain".to_owned());
        }
        return (false, "interval arithmetic could not rule out NaN or ±Infinity".to_owned());
    }
    if let Some(inner) = trimmed.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
        && let Some((lo_s, hi_s)) = inner.split_once(',')
        && let (Ok(lo), Ok(hi)) = (lo_s.trim().parse::<f64>(), hi_s.trim().parse::<f64>())
    {
        if iv.is_strictly_finite() && iv.lo >= lo && iv.hi <= hi {
            return (true, format!("soundly contained in [{lo}, {hi}]"));
        }
        return (false, format!("computed enclosure exceeds target range [{lo}, {hi}]"));
    }
    (false, format!("unrecognized float_ensures spec `{spec}`"))
}

fn eval_float_block(block: &syn::Block, init_env: &BTreeMap<String, Interval>) -> Option<Interval> {
    let mut env = init_env.clone();
    for (idx, stmt) in block.stmts.iter().enumerate() {
        let is_last = idx + 1 == block.stmts.len();
        match stmt {
            syn::Stmt::Local(loc) => {
                let name = match &loc.pat {
                    Pat::Ident(pi) => pi.ident.to_string(),
                    Pat::Type(pt) => match pt.pat.as_ref() {
                        Pat::Ident(pi) => pi.ident.to_string(),
                        _ => return None,
                    },
                    _ => return None,
                };
                let init = loc.init.as_ref()?;
                let val = eval_float_expr(&init.expr, &env)?;
                env.insert(name, val);
            }
            syn::Stmt::Expr(expr, _) if is_last => return eval_float_expr(expr, &env),
            syn::Stmt::Expr(Expr::Return(er), _) => return eval_float_expr(er.expr.as_deref()?, &env),
            _ => return None,
        }
    }
    None
}

fn eval_float_expr(expr: &Expr, env: &BTreeMap<String, Interval>) -> Option<Interval> {
    match expr {
        Expr::Paren(p) => eval_float_expr(&p.expr, env),
        Expr::Group(g) => eval_float_expr(&g.expr, env),
        Expr::Return(r) => eval_float_expr(r.expr.as_deref()?, env),
        Expr::Cast(c) => eval_float_expr(&c.expr, env),
        Expr::Lit(el) => match &el.lit {
            syn::Lit::Float(lf) => Some(Interval::point(lf.base10_parse::<f64>().ok()?)),
            syn::Lit::Int(li) => Some(Interval::point(li.base10_parse::<f64>().ok()?)),
            _ => None,
        },
        Expr::Path(ep) if ep.qself.is_none() && ep.path.segments.len() == 1 => {
            env.get(&ep.path.segments[0].ident.to_string()).copied()
        }
        Expr::Unary(u) => {
            let v = eval_float_expr(&u.expr, env)?;
            match u.op {
                syn::UnOp::Neg(_) => Some(v.neg()),
                _ => None,
            }
        }
        Expr::Binary(eb) => {
            let l = eval_float_expr(&eb.left, env)?;
            let r = eval_float_expr(&eb.right, env)?;
            match eb.op {
                syn::BinOp::Add(_) => Some(l.add(r)),
                syn::BinOp::Sub(_) => Some(l.sub(r)),
                syn::BinOp::Mul(_) => Some(l.mul(r)),
                syn::BinOp::Div(_) => Some(l.div(r)),
                _ => None,
            }
        }
        Expr::MethodCall(mc) => {
            let v = eval_float_expr(&mc.receiver, env)?;
            let m = mc.method.to_string();
            match m.as_str() {
                "sqrt" if mc.args.is_empty() => Some(v.sqrt()),
                "exp" if mc.args.is_empty() => Some(v.exp()),
                "ln" if mc.args.is_empty() => Some(v.ln()),
                "tanh" if mc.args.is_empty() => Some(v.tanh()),
                "abs" if mc.args.is_empty() => Some(v.abs()),
                "recip" if mc.args.is_empty() => Some(Interval::point(1.0).div(v)),
                "min" if mc.args.len() == 1 => Some(v.min_iv(eval_float_expr(&mc.args[0], env)?)),
                "max" if mc.args.len() == 1 => Some(v.max_iv(eval_float_expr(&mc.args[0], env)?)),
                "clamp" if mc.args.len() == 2 => {
                    let lo = eval_float_expr(&mc.args[0], env)?;
                    let hi = eval_float_expr(&mc.args[1], env)?;
                    Some(v.max_iv(lo).min_iv(hi))
                }
                _ => None,
            }
        }
        Expr::Block(eb) => eval_float_block(&eb.block, env),
        Expr::If(eif) => {
            let t = eval_float_block(&eif.then_branch, env)?;
            let (_, else_e) = eif.else_branch.as_ref()?;
            let e = eval_float_expr(else_e, env)?;
            Some(t.join(e))
        }
        _ => None,
    }
}
