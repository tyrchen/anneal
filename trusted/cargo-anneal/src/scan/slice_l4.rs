// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Level-4 (`L4:effect_stripped`) statement-level scalar computation and
//! validation slicer.
//!
//! For arbitrary real-world Rust functions (GPU kernel encoders, async HTTP
//! handlers, config validators, protocol parsers, DB routines) that interleave
//! external side effects with critical integer arithmetic and bounds guards,
//! this pass cleanly strips pure side-effect statements while preserving:
//! - every pure scalar `let` binding and assignment,
//! - every scalar validation `if` guard (including early returns so downstream
//!   arithmetic inherits caller/guard preconditions without false positives),
//! - every pure scalar arithmetic argument passed into stripped external calls
//!   (such as GPU dispatch grid dimensions and byte-size calculations),
//! - `Option<Scalar>` `matches!`, `Atomic*` operations, `T::from` conversions,
//!   and same-file pure helper inlining.
//!
//! Strict soundness & anti-vacuity bars:
//! - Never slices `unsafe fn` or functions containing `unsafe` blocks.
//! - Rejects any slice with zero scalar input parameters or zero meaningful
//!   scalar arithmetic/guard operations (no vacuous `0u64` stubs).

use std::collections::{BTreeMap, BTreeSet};

use quote::quote;
use syn::{BinOp, Expr, Pat, Stmt, visit::Visit};

use super::{
    contracts::ContractBook,
    discovery::{
        DiscoveredFunction, ScalarTy, UnwrappedRetTy, is_duration_type, is_map_type, is_str_type,
        parse_range_scalar_type, parse_slice_struct_type,
    },
    isolate::{
        ExternalQueryProjection, InlinableHelper, IsolatedFunction, IsolatedParam, IsolationTier,
        ResolvedContext, canonical_expr_key, extract_field_chain, humanize_expr_key,
        match_checked_pred, match_checked_try, param_struct_ident, parse_matches_macro,
        projected_field_ident, resolve_helper_key, safe_syn_ident, sanitize_ident_part,
        source_contains_ident, standard_external_query_return,
    },
    summaries::FunctionSummaryBook,
};

struct UnsafeDetector {
    found: bool,
}

impl<'ast> Visit<'ast> for UnsafeDetector {
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.found {
            return;
        }
        if matches!(expr, Expr::Unsafe(_)) {
            self.found = true;
            return;
        }
        syn::visit::visit_expr(self, expr);
    }
}

fn contains_unsafe_block(block: &syn::Block) -> bool {
    let mut det = UnsafeDetector { found: false };
    det.visit_block(block);
    det.found
}

/// Extract the root field chain of a zero-arg receiver method chain such as
/// `self.model_dir.as_os_str()` -> `("self", ["model_dir"])`.
fn extract_deep_receiver_root(expr: &Expr) -> Option<(String, Vec<String>)> {
    if let Some(fc) = extract_field_chain(expr) {
        return Some(fc);
    }
    if let Expr::MethodCall(mc) = expr
        && mc.args.is_empty()
    {
        return extract_deep_receiver_root(&mc.receiver);
    }
    None
}

/// Check if an expression evaluates to `()` (unit) and must NOT be cast `as u64`.
fn is_unit_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Tuple(t) => t.elems.is_empty(),
        Expr::Assign(_)
        | Expr::Return(_)
        | Expr::Break(_)
        | Expr::Continue(_)
        | Expr::Loop(_)
        | Expr::While(_)
        | Expr::ForLoop(_) => true,
        Expr::Binary(b) if is_compound_assign(&b.op) => true,
        Expr::Block(b) => match b.block.stmts.last() {
            None => true,
            Some(Stmt::Expr(e, None)) => is_unit_expr(e),
            Some(_) => true,
        },
        Expr::If(eif) => eif.else_branch.is_none(),
        Expr::Paren(p) => is_unit_expr(&p.expr),
        Expr::Group(g) => is_unit_expr(&g.expr),
        _ => false,
    }
}

/// Emit either a side-effect statement (when `la` has type `()`) or an XOR fold
/// into `__slice_acc` (when `la` has a scalar primitive value).
fn emit_fold_expr(
    la: Expr,
    pa: Expr,
    lean_out: &mut Vec<Stmt>,
    probe_out: &mut Vec<Stmt>,
) {
    if is_unit_expr(&la) {
        lean_out.push(syn::parse_quote!(#la;));
        probe_out.push(syn::parse_quote!(#pa;));
    } else {
        lean_out.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#la) as u64);));
        probe_out.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#pa) as u64);));
    }
}

/// Check if an expression references any local variable, field, or external
/// query (so we don't bother folding bare constants like `0` or `256` into
/// `__slice_acc`).
fn expr_is_nontrivial_scalar(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(_) => false,
        Expr::Unary(u) => expr_is_nontrivial_scalar(&u.expr),
        Expr::Paren(p) => expr_is_nontrivial_scalar(&p.expr),
        Expr::Group(g) => expr_is_nontrivial_scalar(&g.expr),
        Expr::Cast(c) => expr_is_nontrivial_scalar(&c.expr),
        _ => true,
    }
}

struct OuterMutDetector<'a> {
    outer: &'a BTreeMap<String, Option<ScalarTy>>,
    found: bool,
}

impl<'ast> Visit<'ast> for OuterMutDetector<'_> {
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.found {
            return;
        }
        match expr {
            Expr::Assign(a) => {
                if let Some((root, _)) = extract_field_chain(&a.left)
                    && (root == "self" || self.outer.contains_key(&root))
                {
                    self.found = true;
                    return;
                }
            }
            Expr::Binary(b) if is_compound_assign(&b.op) => {
                if let Some((root, _)) = extract_field_chain(&b.left)
                    && (root == "self" || self.outer.contains_key(&root))
                {
                    self.found = true;
                    return;
                }
            }
            _ => {}
        }
        syn::visit::visit_expr(self, expr);
    }
}

fn block_mutates_outer(block: &syn::Block, outer: &BTreeMap<String, Option<ScalarTy>>) -> bool {
    let mut det = OuterMutDetector { outer, found: false };
    det.visit_block(block);
    det.found
}

fn parse_option_scalar_param(ty: &syn::Type, rctx: &ResolvedContext<'_>) -> Option<ScalarTy> {
    let syn::Type::Path(tp) = ty else {
        return None;
    };
    if tp.qself.is_none()
        && let Some(seg) = tp.path.segments.last()
        && seg.ident == "Option"
        && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
        && let Some(syn::GenericArgument::Type(inner)) = ab.args.first()
    {
        return rctx.parse_scalar(inner);
    }
    None
}

/// Projected representation of one data-carrying enum ADT parameter:
/// a `u32` tag constrained to `0..variant_count` plus lazily allocated scalar
/// payload parameters for any accessed variant fields.
struct AdtProjection {
    tag_param: String,
    display_name: String,
    variant_count: usize,
    /// `(variant_idx, field_key) -> (param_ident, display_name, ScalarTy)`.
    payloads: BTreeMap<(usize, String), (String, String, ScalarTy)>,
}

/// Shared state collected during L4 slicing so Lean-mode and Probe-mode
/// rewrites emit identical parameter lists and support declarations.
struct L4State<'a> {
    rctx: &'a ResolvedContext<'a>,
    impl_type: Option<&'a str>,
    inlinable_helpers: &'a BTreeMap<String, InlinableHelper>,
    struct_params: BTreeMap<String, String>,
    /// Data-carrying enum ADT parameters (`param_name -> AdtEnumInfo.name`).
    adt_enum_params: BTreeMap<String, String>,
    /// Projected data-carrying enum ADTs (`param_name -> AdtProjection`).
    adt_proj: BTreeMap<String, AdtProjection>,
    opaque_params: BTreeSet<String>,
    /// `Option<Scalar>` parameters (`param_name -> inner ScalarTy`).
    opt_scalar_params: BTreeMap<String, ScalarTy>,
    /// Slice/Vec/Array parameters with scalar elements (`param_name -> elem ScalarTy`).
    slice_elem_params: BTreeMap<String, ScalarTy>,
    /// Slice/Vec/Array parameters with struct elements (`param_name -> StructName`).
    slice_struct_params: BTreeMap<String, String>,
    /// Parameters/locals typed `&str` / `String` tracked for slice & UTF-8 boundary checks.
    str_params: BTreeSet<String>,
    /// Parameters/locals typed `std::time::Duration`.
    duration_params: BTreeSet<String>,
    /// Projected `Duration` values (`key -> (secs_param, nanos_param, display)`).
    duration_proj: BTreeMap<String, (String, String, String)>,
    /// Parameters/locals typed `Range<Scalar>` / `RangeInclusive<Scalar>`.
    range_params: BTreeMap<String, ScalarTy>,
    /// Projected `Range<Scalar>` values (`key -> (start_param, end_param, display, ty)`).
    range_proj: BTreeMap<String, (String, String, String, ScalarTy)>,
    /// Parameters/locals typed `HashMap` / `BTreeMap` / `IndexMap`.
    map_params: BTreeSet<String>,
    /// Projected map key lookups (`key -> (has_param, val_param, display)`).
    map_key_proj: BTreeMap<String, (String, String, String)>,
    /// Currently in-scope pure scalar variables (name -> known ScalarTy if any).
    scalar_locals: BTreeMap<String, Option<ScalarTy>>,
    /// `Option<Scalar>` parameters or fields projected to `(is_some_ident, val_ident, ty)`.
    opt_scalar_proj: BTreeMap<String, (String, String, String, ScalarTy)>,
    /// Projected field chains `(root, chain) -> ScalarTy`.
    projected_fields: BTreeMap<(String, Vec<String>), ScalarTy>,
    /// Projected external scalar queries `canonical_key -> ExternalQueryProjection`.
    ext_queries: BTreeMap<String, ExternalQueryProjection>,
    /// External scalar `let x: ScalarTy = ext_call()` projections.
    ext_let_bindings: Vec<(String, String, ScalarTy)>,
    used_unit_enums: BTreeSet<String>,
    used_assoc_consts: BTreeSet<String>,
    used_inlined_helpers: BTreeSet<String>,
    used_self_enum: bool,
    has_slice_bounds_checks: bool,
    has_unrolled_loops: bool,
    has_iter_combinators: bool,
    has_adt_match: bool,
    has_let_else: bool,
    has_struct_slice_loop: bool,
    has_str_bounds_checks: bool,
    has_await_projection: bool,
    has_unwrap_checks: bool,
    has_duration_ops: bool,
    has_vec_mut_checks: bool,
    has_map_index_checks: bool,
    meaningful_ops: usize,
    kept_stmt_count: usize,
    is_async: bool,
    has_stripped_effects: bool,
}

impl<'a> L4State<'a> {
    fn root_type_name(&self, root: &str) -> Option<&str> {
        if root == "self" {
            self.impl_type
        } else {
            self.struct_params.get(root).map(String::as_str)
        }
    }

    fn record_ext_query(&mut self, key: String, display: String, ty: ScalarTy) -> String {
        if let Some(existing) = self.ext_queries.get(&key) {
            return existing.param_name.clone();
        }
        let idx = self.ext_queries.len();
        let pname = format!("__ext_{idx}");
        self.ext_queries.insert(
            key,
            ExternalQueryProjection {
                param_name: pname.clone(),
                display_name: display,
                ty,
            },
        );
        pname
    }

    fn record_opt_scalar(
        &mut self,
        key: String,
        display: String,
        ty: ScalarTy,
    ) -> (String, String) {
        if let Some((some_p, val_p, _, _)) = self.opt_scalar_proj.get(&key) {
            return (some_p.clone(), val_p.clone());
        }
        let idx = self.opt_scalar_proj.len();
        let some_p = format!("__opt_{idx}_some");
        let val_p = format!("__opt_{idx}_val");
        self.opt_scalar_proj
            .insert(key, (some_p.clone(), val_p.clone(), display, ty));
        (some_p, val_p)
    }

    fn resolve_opt_scalar_expr(&self, expr: &Expr) -> Option<(String, String, ScalarTy)> {
        if let Expr::Path(ep) = expr
            && ep.qself.is_none()
            && ep.path.segments.len() == 1
        {
            let name = ep.path.segments[0].ident.to_string();
            if let Some(&inner_ty) = self.opt_scalar_params.get(&name) {
                return Some((name.clone(), name, inner_ty));
            }
        }
        if let Some((root, chain)) = extract_field_chain(expr)
            && chain.len() == 1
            && let Some(root_ty) = self.root_type_name(&root)
            && let Some(smap) = self.rctx.struct_map(root_ty)
            && let Some(&inner_ty) = smap.option_scalar_fields.get(&chain[0])
        {
            let key = format!("{root}.{}", chain[0]);
            return Some((key.clone(), key, inner_ty));
        }
        None
    }

    fn resolve_atomic_field(&self, expr: &Expr) -> Option<(String, String, ScalarTy)> {
        if let Some((root, chain)) = extract_field_chain(expr)
            && chain.len() == 1
            && let Some(root_ty) = self.root_type_name(&root)
            && let Some(smap) = self.rctx.struct_map(root_ty)
            && let Some(&atomic_ty) = smap.atomic_fields.get(&chain[0])
        {
            let key = format!("{root}.{}", chain[0]);
            return Some((key.clone(), key, atomic_ty));
        }
        None
    }

    fn resolve_slice_receiver(&self, expr: &Expr) -> Option<(String, String, Option<ScalarTy>)> {
        if let Expr::Path(ep) = expr
            && ep.qself.is_none()
            && ep.path.segments.len() == 1
        {
            let name = ep.path.segments[0].ident.to_string();
            if let Some(&elem_ty) = self.slice_elem_params.get(&name) {
                return Some((name.clone(), name, Some(elem_ty)));
            }
            if self.opaque_params.contains(&name) {
                return Some((name.clone(), name, None));
            }
        }
        if let Some((root, chain)) = extract_field_chain(expr)
            && !chain.is_empty()
            && let Some(root_ty) = self.root_type_name(&root)
            && let Some(smap) = self.rctx.struct_map(root_ty)
        {
            let key = format!("{root}.{}", chain.join("."));
            if chain.len() == 1
                && let Some(&elem_ty) = smap.slice_elem_fields.get(&chain[0])
            {
                return Some((key.clone(), key, Some(elem_ty)));
            }
            if chain.len() == 1 && smap.all_fields.contains(&chain[0]) {
                return Some((key.clone(), key, None));
            }
        }
        None
    }

    /// Try to translate `expr` into a pair `(lean_expr, probe_expr)` of pure
    /// scalar expressions. Returns `None` if `expr` depends on unprojected
    /// non-scalar values or side effects.
    fn resolve_str_receiver(&self, expr: &Expr) -> Option<(String, String)> {
        match expr {
            Expr::Reference(r) => self.resolve_str_receiver(&r.expr),
            Expr::Paren(p) => self.resolve_str_receiver(&p.expr),
            Expr::MethodCall(mc)
                if mc.args.is_empty()
                    && matches!(
                        mc.method.to_string().as_str(),
                        "as_str" | "as_bytes" | "trim" | "trim_start" | "trim_end"
                    ) =>
            {
                self.resolve_str_receiver(&mc.receiver)
            }
            Expr::Path(ep) if ep.qself.is_none() && ep.path.segments.len() == 1 => {
                let name = ep.path.segments[0].ident.to_string();
                if self.str_params.contains(&name) {
                    Some((name.clone(), name))
                } else {
                    None
                }
            }
            Expr::Field(_) => {
                let (root, chain) = extract_field_chain(expr)?;
                if chain.len() == 1
                    && let Some(rty) = self.root_type_name(&root)
                    && let Some(smap) = self.rctx.struct_map(rty)
                    && smap.str_fields.contains(&chain[0])
                {
                    let key = format!("{root}.{}", chain[0]);
                    return Some((key.clone(), key));
                }
                None
            }
            _ => None,
        }
    }

    fn record_duration(&mut self, key: String, display: String) -> (String, String) {
        if let Some((sp, np, _)) = self.duration_proj.get(&key) {
            return (sp.clone(), np.clone());
        }
        let idx = self.duration_proj.len();
        let sp = format!("__dur_{idx}_secs");
        let np = format!("__dur_{idx}_nanos");
        self.duration_proj
            .insert(key, (sp.clone(), np.clone(), display));
        (sp, np)
    }

    fn resolve_duration_expr(&self, expr: &Expr) -> Option<(String, String)> {
        match expr {
            Expr::Reference(r) => self.resolve_duration_expr(&r.expr),
            Expr::Paren(p) => self.resolve_duration_expr(&p.expr),
            Expr::Path(ep) if ep.qself.is_none() && ep.path.segments.len() == 1 => {
                let name = ep.path.segments[0].ident.to_string();
                if self.duration_params.contains(&name) {
                    Some((name.clone(), name))
                } else {
                    None
                }
            }
            Expr::Field(_) => {
                let (root, chain) = extract_field_chain(expr)?;
                if chain.len() == 1
                    && let Some(rty) = self.root_type_name(&root)
                    && let Some(smap) = self.rctx.struct_map(rty)
                    && smap.duration_fields.contains(&chain[0])
                {
                    let key = format!("{root}.{}", chain[0]);
                    return Some((key.clone(), key));
                }
                None
            }
            _ => None,
        }
    }

    fn record_range(&mut self, key: String, display: String, ty: ScalarTy) -> (String, String) {
        if let Some((sp, ep, _, _)) = self.range_proj.get(&key) {
            return (sp.clone(), ep.clone());
        }
        let idx = self.range_proj.len();
        let sp = format!("__rng_{idx}_start");
        let ep = format!("__rng_{idx}_end");
        self.range_proj
            .insert(key, (sp.clone(), ep.clone(), display, ty));
        (sp, ep)
    }

    fn resolve_range_expr(&self, expr: &Expr) -> Option<(String, String, ScalarTy)> {
        match expr {
            Expr::Reference(r) => self.resolve_range_expr(&r.expr),
            Expr::Paren(p) => self.resolve_range_expr(&p.expr),
            Expr::Path(ep) if ep.qself.is_none() && ep.path.segments.len() == 1 => {
                let name = ep.path.segments[0].ident.to_string();
                self.range_params
                    .get(&name)
                    .copied()
                    .map(|ty| (name.clone(), name, ty))
            }
            Expr::Field(_) => {
                let (root, chain) = extract_field_chain(expr)?;
                if chain.len() == 1
                    && let Some(rty) = self.root_type_name(&root)
                    && let Some(smap) = self.rctx.struct_map(rty)
                    && let Some(&ty) = smap.range_fields.get(&chain[0])
                {
                    let key = format!("{root}.{}", chain[0]);
                    return Some((key.clone(), key, ty));
                }
                None
            }
            _ => None,
        }
    }

    fn resolve_map_receiver(&self, expr: &Expr) -> Option<(String, String)> {
        match expr {
            Expr::Reference(r) => self.resolve_map_receiver(&r.expr),
            Expr::Paren(p) => self.resolve_map_receiver(&p.expr),
            Expr::Path(ep) if ep.qself.is_none() && ep.path.segments.len() == 1 => {
                let name = ep.path.segments[0].ident.to_string();
                if self.map_params.contains(&name) {
                    Some((name.clone(), name))
                } else {
                    None
                }
            }
            Expr::Field(_) => {
                let (root, chain) = extract_field_chain(expr)?;
                if chain.len() == 1
                    && let Some(rty) = self.root_type_name(&root)
                    && let Some(smap) = self.rctx.struct_map(rty)
                    && smap.map_fields.contains(&chain[0])
                {
                    let key = format!("{root}.{}", chain[0]);
                    return Some((key.clone(), key));
                }
                None
            }
            _ => None,
        }
    }

    fn record_map_key(&mut self, map_key: &str, map_disp: &str, key_expr: &Expr) -> (String, String) {
        let kcanon = canonical_expr_key(match key_expr {
            Expr::Reference(r) => &r.expr,
            other => other,
        });
        let kdisp = humanize_expr_key(match key_expr {
            Expr::Reference(r) => &r.expr,
            other => other,
        });
        let full_key = format!("{map_key}[{kcanon}]");
        if let Some((hp, vp, _)) = self.map_key_proj.get(&full_key) {
            return (hp.clone(), vp.clone());
        }
        let idx = self.map_key_proj.len();
        let hp = format!("__map_{idx}_has");
        let vp = format!("__map_{idx}_val");
        self.map_key_proj.insert(
            full_key,
            (hp.clone(), vp.clone(), format!("{map_disp}[{kdisp}]")),
        );
        (hp, vp)
    }

    fn resolve_await_expr<'b>(&self, expr: &'b Expr) -> Option<(&'b Expr, Option<UnwrappedRetTy>)> {
        // Peel any chain of `?`, `.context(...)`, `.with_context(...)`, `.map_err(...)`,
        // `.ok()`, `.inspect(...)`, `.inspect_err(...)`, `.unwrap_or*()` around `.await`!
        let mut cur = expr;
        loop {
            match cur {
                Expr::Try(et) => cur = &et.expr,
                Expr::Paren(ep) => cur = &ep.expr,
                Expr::MethodCall(mc)
                    if matches!(
                        mc.method.to_string().as_str(),
                        "context"
                            | "with_context"
                            | "map_err"
                            | "ok"
                            | "inspect"
                            | "inspect_err"
                            | "unwrap_or"
                            | "unwrap_or_else"
                            | "unwrap_or_default"
                    ) =>
                {
                    cur = &mc.receiver;
                }
                _ => break,
            }
        }
        let Expr::Await(ea) = cur else {
            return None;
        };
        let base = ea.base.as_ref();
        let ret = match base {
            Expr::MethodCall(mc) => {
                let mname = mc.method.to_string();
                let recv_ty = extract_field_chain(&mc.receiver).and_then(|(root, chain)| {
                    let rty = self.root_type_name(&root)?;
                    if chain.is_empty() {
                        Some(rty)
                    } else {
                        self.rctx.resolve_chain_type_name(rty, &chain)
                    }
                });
                self.rctx
                    .unwrapped_return(recv_ty, &mname)
                    .cloned()
                    .or_else(|| {
                        recv_ty
                            .and_then(|rt| self.rctx.method_return(rt, &mname))
                            .map(UnwrappedRetTy::Scalar)
                    })
            }
            Expr::Call(call) => {
                if let Expr::Path(ep) = call.func.as_ref()
                    && let Some(last) = ep.path.segments.last()
                {
                    let fname = last.ident.to_string();
                    let ty_hint: Option<String> = if ep.path.segments.len() >= 2 {
                        let prev = ep.path.segments[ep.path.segments.len() - 2]
                            .ident
                            .to_string();
                        if prev == "Self" {
                            self.impl_type.map(str::to_owned)
                        } else if self.rctx.struct_map(&prev).is_some() {
                            Some(prev)
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    self.rctx.unwrapped_return(ty_hint.as_deref(), &fname).cloned()
                } else {
                    None
                }
            }
            _ => None,
        };
        Some((base, ret))
    }

    fn slice_expr(&mut self, expr: &Expr) -> Option<(Expr, Expr)> {
        match expr {
            Expr::Lit(l) => match &l.lit {
                syn::Lit::Int(_) | syn::Lit::Bool(_) => Some((expr.clone(), expr.clone())),
                _ => None,
            },
            Expr::Paren(p) => {
                let (l, pr) = self.slice_expr(&p.expr)?;
                Some((syn::parse_quote!((#l)), syn::parse_quote!((#pr))))
            }
            Expr::Group(g) => self.slice_expr(&g.expr),
            Expr::Unary(u) => {
                // Deref of projected scalar ref or `.first().unwrap()` / `.get(i).unwrap()`
                if matches!(u.op, syn::UnOp::Deref(_)) {
                    return self.slice_expr(&u.expr);
                }
                if !matches!(u.op, syn::UnOp::Not(_) | syn::UnOp::Neg(_)) {
                    return None;
                }
                let (l, pr) = self.slice_expr(&u.expr)?;
                let op = u.op;
                if matches!(op, syn::UnOp::Neg(_)) {
                    self.meaningful_ops += 1;
                }
                Some((syn::parse_quote!(#op #l), syn::parse_quote!(#op #pr)))
            }
            Expr::Await(_) => {
                if let Some((base, Some(UnwrappedRetTy::Scalar(st)))) =
                    self.resolve_await_expr(expr)
                {
                    let pname = self.record_ext_query(
                        canonical_expr_key(base),
                        format!("{}.await", humanize_expr_key(base)),
                        st,
                    );
                    self.has_await_projection = true;
                    let id = safe_syn_ident(&pname);
                    let e: Expr = syn::parse_quote!(#id);
                    return Some((e.clone(), e));
                }
                None
            }
            Expr::Reference(r) => {
                // Support `&s[a..b]` / `&s[..b]` / `&s[a..]` range slicing bounds check!
                if let Expr::Index(ei) = r.expr.as_ref()
                    && matches!(ei.index.as_ref(), Expr::Range(_))
                {
                    return self.slice_expr(&r.expr);
                }
                self.slice_expr(&r.expr)
            }
            Expr::Index(ei) => {
                // Range slicing bounds check: `&s[a..b]`, `&s[..b]`, `&s[a..]`, `&s[a..=b]`
                // on both `&str`/`String` and `&[T]`/`Vec<T>`!
                if let Expr::Range(er) = ei.index.as_ref() {
                    let target = self.resolve_str_receiver(&ei.expr).or_else(|| {
                        self.resolve_slice_receiver(&ei.expr)
                            .map(|(k, d, _)| (k, d))
                    });
                    if let Some((skey, sdisp)) = target {
                        let len_param = self.record_ext_query(
                            format!("{skey}.len()"),
                            format!("{sdisp}.len()"),
                            ScalarTy::Usize,
                        );
                        let len_id = safe_syn_ident(&len_param);
                        let start_pair: (Expr, Expr) = match &er.start {
                            Some(s) => self.slice_expr(s)?,
                            None => (syn::parse_quote!(0usize), syn::parse_quote!(0usize)),
                        };
                        let end_pair: (Expr, Expr) = match &er.end {
                            Some(e) => {
                                let (le, pe) = self.slice_expr(e)?;
                                if matches!(er.limits, syn::RangeLimits::Closed(_)) {
                                    (
                                        syn::parse_quote!(((#le) as usize) + 1usize),
                                        syn::parse_quote!(((#pe) as usize) + 1usize),
                                    )
                                } else {
                                    (
                                        syn::parse_quote!(((#le) as usize)),
                                        syn::parse_quote!(((#pe) as usize)),
                                    )
                                }
                            }
                            None => (
                                syn::parse_quote!(#len_id),
                                syn::parse_quote!(#len_id),
                            ),
                        };
                        let (ls, ps) = start_pair;
                        let (le, pe) = end_pair;
                        self.has_str_bounds_checks = true;
                        self.has_slice_bounds_checks = true;
                        self.meaningful_ops += 1;
                        let lean_e: Expr = syn::parse_quote! {{
                            let __rs: usize = (#ls) as usize;
                            let __re: usize = #le;
                            if __rs <= __re && __re <= #len_id { __re - __rs } else { 0usize }
                        }};
                        let probe_e: Expr = syn::parse_quote! {{
                            let __rs: usize = (#ps) as usize;
                            let __re: usize = #pe;
                            let _ = [0u8; 1][if __rs <= __re && __re <= #len_id { 0usize } else { 1usize }];
                            __re - __rs
                        }};
                        return Some((lean_e, probe_e));
                    }
                }
                // Map indexing `map[&k]` — shares `__map_i_has` with `map.contains_key(&k)`!
                if let Some((mkey, mdisp)) = self.resolve_map_receiver(&ei.expr) {
                    let (hp, vp) = self.record_map_key(&mkey, &mdisp, &ei.index);
                    let has_id = safe_syn_ident(&hp);
                    let val_id = safe_syn_ident(&vp);
                    self.has_map_index_checks = true;
                    self.has_unwrap_checks = true;
                    self.meaningful_ops += 1;
                    return Some((
                        syn::parse_quote!(if #has_id { #val_id } else { 0usize }),
                        syn::parse_quote!({
                            if !#has_id {
                                panic!("no entry found for key");
                            }
                            #val_id
                        }),
                    ));
                }
                // Profile v2-faithful slice/array element indexing `s[idx]`:
                // shares the exact same `__ext_k` length param as `s.len()` and emits
                // a genuine MIR `bounds_check` assert in `probe_expr`!
                let (skey, sdisp, elem_opt) = self.resolve_slice_receiver(&ei.expr)?;
                let elem_ty = elem_opt?;
                let (lidx, pidx) = self.slice_expr(&ei.index)?;
                let len_param = self.record_ext_query(
                    format!("{skey}.len()"),
                    format!("{sdisp}.len()"),
                    ScalarTy::Usize,
                );
                let elem_param = self.record_ext_query(
                    format!("{skey}[*]"),
                    format!("{sdisp}[*]"),
                    elem_ty,
                );
                let len_id = safe_syn_ident(&len_param);
                let elem_id = safe_syn_ident(&elem_param);
                let zero_expr: Expr = syn::parse_str(elem_ty.zero_literal()).ok()?;
                self.has_slice_bounds_checks = true;
                self.meaningful_ops += 1;
                let lean_e: Expr = syn::parse_quote! {{
                    let __idx: usize = #lidx;
                    if __idx < #len_id { #elem_id } else { #zero_expr }
                }};
                let probe_e: Expr = syn::parse_quote! {{
                    let __idx: usize = #pidx;
                    let _ = [0u8; 1][if __idx < #len_id { 0usize } else { 1usize }];
                    #elem_id
                }};
                Some((lean_e, probe_e))
            }
            Expr::Binary(b) => {
                // `std::time::Duration` checked arithmetic (`d1 - d2`, `d * n`, `d / n`):
                if matches!(b.op, BinOp::Sub(_))
                    && let Some((k1, d1)) = self.resolve_duration_expr(&b.left)
                    && let Some((k2, d2)) = self.resolve_duration_expr(&b.right)
                {
                    let (s1, n1) = self.record_duration(k1, d1);
                    let (s2, n2) = self.record_duration(k2, d2);
                    let s1_id = safe_syn_ident(&s1);
                    let n1_id = safe_syn_ident(&n1);
                    let s2_id = safe_syn_ident(&s2);
                    let n2_id = safe_syn_ident(&n2);
                    self.has_duration_ops = true;
                    self.meaningful_ops += 1;
                    return Some((
                        syn::parse_quote!({
                            let __t1: u128 = (#s1_id as u128) * 1_000_000_000u128 + (#n1_id as u128);
                            let __t2: u128 = (#s2_id as u128) * 1_000_000_000u128 + (#n2_id as u128);
                            if __t1 >= __t2 { ((__t1 - __t2) / 1_000_000_000u128) as u64 } else { 0u64 }
                        }),
                        syn::parse_quote!({
                            let __t1: u128 = (#s1_id as u128) * 1_000_000_000u128 + (#n1_id as u128);
                            let __t2: u128 = (#s2_id as u128) * 1_000_000_000u128 + (#n2_id as u128);
                            if __t1 < __t2 {
                                panic!("overflow when subtracting durations");
                            }
                            ((__t1 - __t2) / 1_000_000_000u128) as u64
                        }),
                    ));
                }
                if matches!(b.op, BinOp::Mul(_) | BinOp::Div(_))
                    && let Some((k1, d1)) = self.resolve_duration_expr(&b.left)
                    && let Some((lr, pr)) = self.slice_expr(&b.right)
                {
                    let (s1, _n1) = self.record_duration(k1, d1);
                    let s1_id = safe_syn_ident(&s1);
                    self.has_duration_ops = true;
                    self.meaningful_ops += 1;
                    if matches!(b.op, BinOp::Mul(_)) {
                        return Some((
                            syn::parse_quote!((#s1_id).wrapping_mul((#lr) as u64)),
                            syn::parse_quote!(#s1_id * ((#pr) as u64)),
                        ));
                    }
                    return Some((
                        syn::parse_quote!({ let __d = (#lr) as u64; if __d == 0 { 0u64 } else { #s1_id / __d } }),
                        syn::parse_quote!(#s1_id / ((#pr) as u64)),
                    ));
                }
                let (ll, pl) = self.slice_expr(&b.left)?;
                let (lr, pr) = self.slice_expr(&b.right)?;
                let op = b.op;
                if matches!(
                    op,
                    BinOp::Add(_)
                        | BinOp::Sub(_)
                        | BinOp::Mul(_)
                        | BinOp::Div(_)
                        | BinOp::Rem(_)
                        | BinOp::BitXor(_)
                        | BinOp::BitAnd(_)
                        | BinOp::BitOr(_)
                        | BinOp::Shl(_)
                        | BinOp::Shr(_)
                ) {
                    self.meaningful_ops += 1;
                }
                if matches!(op, BinOp::Div(_) | BinOp::Rem(_))
                    && !matches!(b.right.as_ref(), Expr::Lit(_))
                {
                    return Some((
                        syn::parse_quote!({
                            let __dl = #ll;
                            let __dr = #lr;
                            if __dr == 0 { 0 } else { __dl #op __dr }
                        }),
                        syn::parse_quote!((#pl #op #pr)),
                    ));
                }
                Some((
                    syn::parse_quote!((#ll #op #lr)),
                    syn::parse_quote!((#pl #op #pr)),
                ))
            }
            Expr::Cast(c) => {
                let ty = self.rctx.parse_scalar(&c.ty)?;
                let (l, pr) = self.slice_expr(&c.expr)?;
                let ty_ident = syn::Ident::new(ty.rust_str(), proc_macro2::Span::call_site());
                Some((
                    syn::parse_quote!(((#l) as #ty_ident)),
                    syn::parse_quote!(((#pr) as #ty_ident)),
                ))
            }
            Expr::Path(ep) => {
                if ep.qself.is_some() {
                    return None;
                }
                if ep.path.is_ident("self") {
                    if self.impl_type.is_some_and(|t| self.rctx.is_unit_enum(t)) {
                        self.used_self_enum = true;
                        let e: Expr = syn::parse_quote!(__self_enum);
                        return Some((e.clone(), e));
                    }
                    return None;
                }
                if ep.path.segments.len() == 1 {
                    let name = ep.path.segments[0].ident.to_string();
                    if self.scalar_locals.contains_key(&name)
                        || self.rctx.all_consts().iter().any(|c| c.name == name)
                    {
                        return Some((expr.clone(), expr.clone()));
                    }
                    return None;
                }
                if ep.path.segments.len() == 2 {
                    let first = ep.path.segments[0].ident.to_string();
                    let second = ep.path.segments[1].ident.to_string();
                    // Primitive numeric associated constants like `usize::MAX`, `i32::MIN`.
                    if ScalarTy::from_ident(&first).is_some()
                        && matches!(second.as_str(), "MIN" | "MAX" | "BITS")
                    {
                        return Some((expr.clone(), expr.clone()));
                    }
                    let resolved_enum = if first == "Self" {
                        self.impl_type.filter(|t| self.rctx.is_unit_enum(t))
                    } else if self.rctx.is_unit_enum(&first) {
                        Some(first.as_str())
                    } else {
                        None
                    };
                    if let Some(ename) = resolved_enum {
                        self.used_unit_enums.insert(ename.to_owned());
                        let ident = safe_syn_ident(&format!(
                            "__ANNEAL_ENUM_{}_{}",
                            sanitize_ident_part(ename),
                            sanitize_ident_part(&second)
                        ));
                        let e: Expr = syn::parse_quote!(#ident);
                        return Some((e.clone(), e));
                    }
                    let resolved_owner = if first == "Self" {
                        self.impl_type
                    } else if self.rctx.struct_map(&first).is_some() {
                        Some(first.as_str())
                    } else {
                        None
                    };
                    if let Some(owner) = resolved_owner
                        && self
                            .rctx
                            .struct_map(owner)
                            .is_some_and(|s| s.assoc_consts.iter().any(|c| c.name == second))
                    {
                        self.used_assoc_consts.insert(format!("{owner}::{second}"));
                        let ident = safe_syn_ident(&format!(
                            "__ANNEAL_ASSOC_{}_{}",
                            sanitize_ident_part(owner),
                            sanitize_ident_part(&second)
                        ));
                        let e: Expr = syn::parse_quote!(#ident);
                        return Some((e.clone(), e));
                    }
                }
                None
            }
            Expr::Field(ef) => {
                // Single-field scalar newtype `.0` projection (`user_id.0` -> `user_id`).
                if let syn::Member::Unnamed(idx) = &ef.member
                    && idx.index == 0
                    && let Expr::Path(ep) = ef.base.as_ref()
                    && ep.qself.is_none()
                    && ep.path.segments.len() == 1
                {
                    let name = ep.path.segments[0].ident.to_string();
                    if self.scalar_locals.contains_key(&name) {
                        let id = safe_syn_ident(&name);
                        let e: Expr = syn::parse_quote!(#id);
                        return Some((e.clone(), e));
                    }
                }
                // `Range<Scalar>` `.start` / `.end` field access!
                if let syn::Member::Named(m_ident) = &ef.member
                    && matches!(m_ident.to_string().as_str(), "start" | "end")
                    && let Some((rkey, rdisp, rty)) = self.resolve_range_expr(&ef.base)
                {
                    let (sp, ep) = self.record_range(rkey, rdisp, rty);
                    let id = if m_ident == "start" {
                        safe_syn_ident(&sp)
                    } else {
                        safe_syn_ident(&ep)
                    };
                    let e: Expr = syn::parse_quote!(#id);
                    return Some((e.clone(), e));
                }
                let (root, chain) = extract_field_chain(expr)?;
                if chain.is_empty() {
                    return None;
                }
                let root_ty = self.root_type_name(&root)?;
                let st = self.rctx.resolve_field_chain(root_ty, &chain)?;
                let pname = projected_field_ident(&root, &chain);
                self.projected_fields.insert((root, chain), st);
                let ident = safe_syn_ident(&pname);
                let e: Expr = syn::parse_quote!(#ident);
                Some((e.clone(), e))
            }
            Expr::Macro(m) => {
                let mname = m
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if mname != "matches" {
                    return None;
                }
                let (target, pat) = parse_matches_macro(&m.mac)?;
                // Special case: `matches!(self.opt_field, Some(0))` or `Some(v)`
                if let Some((okey, odisp, inner_ty)) = self.resolve_opt_scalar_expr(&target) {
                    if let Pat::TupleStruct(pts) = &pat
                        && pts.path.is_ident("Some")
                        && pts.elems.len() == 1
                        && let Pat::Lit(pl) = &pts.elems[0]
                    {
                        let (some_p, val_p) = self.record_opt_scalar(okey, odisp, inner_ty);
                        let some_id = syn::Ident::new(&some_p, proc_macro2::Span::call_site());
                        let val_id = syn::Ident::new(&val_p, proc_macro2::Span::call_site());
                        self.meaningful_ops += 1;
                        let e: Expr = syn::parse_quote!((#some_id && #val_id == #pl));
                        return Some((e.clone(), e));
                    }
                    if let Pat::Path(pp) = &pat
                        && pp.path.is_ident("None")
                    {
                        let (some_p, _) = self.record_opt_scalar(okey, odisp, inner_ty);
                        let some_id = syn::Ident::new(&some_p, proc_macro2::Span::call_site());
                        let e: Expr = syn::parse_quote!((!#some_id));
                        return Some((e.clone(), e));
                    }
                }
                let (lt, pt) = self.slice_expr(&target)?;
                let rewritten_pat = self.rewrite_enum_pat(&pat)?;
                self.meaningful_ops += 1;
                Some((
                    syn::parse_quote!(match #lt { #rewritten_pat => true, _ => false }),
                    syn::parse_quote!(match #pt { #rewritten_pat => true, _ => false }),
                ))
            }
            Expr::Call(call) => {
                let Expr::Path(ep) = call.func.as_ref() else {
                    return None;
                };
                if ep.qself.is_some() {
                    return None;
                }
                let segs: Vec<String> = ep
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                // 1. Scalar conversions: `u32::from(x)`, `usize::from(x)`, etc.
                if segs.len() == 2
                    && segs[1] == "from"
                    && call.args.len() == 1
                    && let Some(target_ty) = ScalarTy::from_ident(&segs[0])
                {
                    let (la, pa) = self.slice_expr(&call.args[0])?;
                    let ty_id =
                        syn::Ident::new(target_ty.rust_str(), proc_macro2::Span::call_site());
                    return Some((
                        syn::parse_quote!(((#la) as #ty_id)),
                        syn::parse_quote!(((#pa) as #ty_id)),
                    ));
                }
                // 2. Same-file & cross-file pure helper AST inlining (`align_up(a, b)`, `mod::foo(...)`).
                let helper_key = resolve_helper_key(&segs, self.impl_type, self.inlinable_helpers);
                if let Some(hk) = helper_key
                    && let Some(helper) = self.inlinable_helpers.get(&hk).cloned()
                    && helper.params.len() == call.args.len()
                {
                    let mut lean_stmts: Vec<Stmt> = Vec::new();
                    let mut probe_stmts: Vec<Stmt> = Vec::new();
                    for (pname, arg) in helper.params.iter().zip(call.args.iter()) {
                        let (la, pa) = self.slice_expr(arg)?;
                        let pid = safe_syn_ident(pname);
                        lean_stmts.push(syn::parse_quote!(let #pid = #la;));
                        probe_stmts.push(syn::parse_quote!(let #pid = #pa;));
                    }
                    // Recursively slice the inlined helper body with its params in scope.
                    let saved_locals = self.scalar_locals.clone();
                    for pname in &helper.params {
                        self.scalar_locals.insert(pname.clone(), None);
                    }
                    let tail = match helper.block.stmts.last() {
                        Some(Stmt::Expr(e, None)) if helper.block.stmts.len() == 1 => {
                            self.slice_expr(e)
                        }
                        _ => None,
                    };
                    self.scalar_locals = saved_locals;
                    if let Some((lb, pb)) = tail {
                        self.used_inlined_helpers.insert(hk);
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!({ #(#lean_stmts)* #lb }),
                            syn::parse_quote!({ #(#probe_stmts)* #pb }),
                        ));
                    }
                }
                None
            }
            Expr::Try(t) => {
                // 0. `expr.await?` delegates to `Expr::Await` scalar projection.
                if matches!(t.expr.as_ref(), Expr::Await(_)) {
                    return self.slice_expr(&t.expr);
                }
                // 1. `a.checked_{add,sub}(b)[.ok_or[_else](...)]?`
                if let Some(super::isolate::CheckedPattern::TryChecked { op, lhs, rhs }) =
                    match_checked_try(expr)
                {
                    let (ll, pl) = self.slice_expr(lhs)?;
                    let (lr, pr) = self.slice_expr(rhs)?;
                    self.meaningful_ops += 1;
                    let lean_e: Expr = match op {
                        "checked_add" => syn::parse_quote! {{
                            let __ca = #ll;
                            let __cb = #lr;
                            let __cr = __ca + __cb;
                            if __cr < __ca { return __slice_acc; }
                            __cr
                        }},
                        "checked_sub" => syn::parse_quote! {{
                            let __ca = #ll;
                            let __cb = #lr;
                            if __ca < __cb { return __slice_acc; }
                            __ca - __cb
                        }},
                        "checked_mul" => syn::parse_quote! {{
                            let __ca = #ll;
                            let __cb = #lr;
                            let __cr = __ca * __cb;
                            if __cb != 0 && (__cr / __cb) != __ca { return __slice_acc; }
                            __cr
                        }},
                        _ => syn::parse_quote! {{
                            let __ca = #ll;
                            let __cb = #lr;
                            if __cb == 0 { return __slice_acc; }
                            __ca / __cb
                        }},
                    };
                    let op_id = syn::Ident::new(op, proc_macro2::Span::call_site());
                    let probe_e: Expr = syn::parse_quote! {
                        match (#pl).#op_id(#pr) {
                            ::core::option::Option::Some(__v) => __v,
                            ::core::option::Option::None => return __slice_acc,
                        }
                    };
                    return Some((lean_e, probe_e));
                }
                // 2. `u32::try_from(e)?` / `usize::try_from(e)?`
                if let Expr::Call(call) = t.expr.as_ref()
                    && let Expr::Path(ep) = call.func.as_ref()
                    && ep.qself.is_none()
                    && ep.path.segments.len() == 2
                    && ep.path.segments[1].ident == "try_from"
                    && call.args.len() == 1
                    && let Some(target_ty) =
                        ScalarTy::from_ident(&ep.path.segments[0].ident.to_string())
                {
                    let (la, pa) = self.slice_expr(&call.args[0])?;
                    let ty_id =
                        syn::Ident::new(target_ty.rust_str(), proc_macro2::Span::call_site());
                    return Some((
                        syn::parse_quote!(((#la) as #ty_id)),
                        syn::parse_quote!(((#pa) as #ty_id)),
                    ));
                }
                None
            }
            Expr::MethodCall(mc) => {
                // 1. `a.checked_{add,sub}(b).is_none_or(|v| cond)` / `is_some_and`
                if let Some(super::isolate::CheckedPattern::PredChecked {
                    op,
                    lhs,
                    rhs,
                    pred_kind,
                    binding,
                    body,
                }) = match_checked_pred(expr)
                {
                    let (ll, pl) = self.slice_expr(lhs)?;
                    let (lr, pr) = self.slice_expr(rhs)?;
                    let had = self.scalar_locals.contains_key(&binding);
                    self.scalar_locals.insert(binding.clone(), None);
                    let res = self.slice_expr(body);
                    if !had {
                        self.scalar_locals.remove(&binding);
                    }
                    let (lb, pb) = res?;
                    let bind_id = safe_syn_ident(&binding);
                    self.meaningful_ops += 1;
                    let none_val: Expr = if pred_kind == "is_none_or" {
                        syn::parse_quote!(true)
                    } else {
                        syn::parse_quote!(false)
                    };
                    let lean_e: Expr = if op == "checked_add" {
                        syn::parse_quote! {{
                            let __ca = #ll;
                            let __cb = #lr;
                            let #bind_id = __ca + __cb;
                            if #bind_id < __ca { #none_val } else { #lb }
                        }}
                    } else {
                        syn::parse_quote! {{
                            let __ca = #ll;
                            let __cb = #lr;
                            if __ca < __cb {
                                #none_val
                            } else {
                                let #bind_id = __ca - __cb;
                                #lb
                            }
                        }}
                    };
                    let op_id = syn::Ident::new(op, proc_macro2::Span::call_site());
                    let pred_id = syn::Ident::new(pred_kind, proc_macro2::Span::call_site());
                    let probe_e: Expr =
                        syn::parse_quote!((#pl).#op_id(#pr).#pred_id(|#bind_id| #pb));
                    return Some((lean_e, probe_e));
                }

                let mname = mc.method.to_string();

                // 2. Atomic field methods: `.load(...)`, `.fetch_add(v, ...)`, `.fetch_sub(v, ...)`
                if let Some((akey, adisp, aty)) = self.resolve_atomic_field(&mc.receiver) {
                    match mname.as_str() {
                        "load" => {
                            let pname = self.record_ext_query(
                                format!("{akey}.load()"),
                                format!("{adisp}.load()"),
                                aty,
                            );
                            let id = syn::Ident::new(&pname, proc_macro2::Span::call_site());
                            let e: Expr = syn::parse_quote!(#id);
                            return Some((e.clone(), e));
                        }
                        "fetch_add" | "fetch_sub" if !mc.args.is_empty() => {
                            let (lv, pv) = self.slice_expr(&mc.args[0])?;
                            let pname = self.record_ext_query(
                                format!("{akey}.load()"),
                                format!("{adisp}.load()"),
                                aty,
                            );
                            let id = syn::Ident::new(&pname, proc_macro2::Span::call_site());
                            self.meaningful_ops += 1;
                            if mname == "fetch_add" {
                                return Some((
                                    syn::parse_quote!((#id + #lv)),
                                    syn::parse_quote!((#id).wrapping_add(#pv)),
                                ));
                            }
                            return Some((
                                syn::parse_quote!((#id - #lv)),
                                syn::parse_quote!((#id).wrapping_sub(#pv)),
                            ));
                        }
                        _ => {}
                    }
                }

                // 3. `T::try_from(e).unwrap_or(d)` — preserve exact range check + default `d`
                // so out-of-range inputs return `d` rather than silently truncating to `T::MIN`.
                if mname == "unwrap_or"
                    && mc.args.len() == 1
                    && let Expr::Call(call) = mc.receiver.as_ref()
                    && let Expr::Path(ep) = call.func.as_ref()
                    && ep.qself.is_none()
                    && ep.path.segments.len() == 2
                    && ep.path.segments[1].ident == "try_from"
                    && call.args.len() == 1
                    && let Some(target_ty) =
                        ScalarTy::from_ident(&ep.path.segments[0].ident.to_string())
                    && !matches!(target_ty, ScalarTy::Bool | ScalarTy::Unit | ScalarTy::U128 | ScalarTy::I128)
                {
                    let (la, pa) = self.slice_expr(&call.args[0])?;
                    let (ld, pd) = self.slice_expr(&mc.args[0])?;
                    let ty_id =
                        syn::Ident::new(target_ty.rust_str(), proc_macro2::Span::call_site());
                    return Some((
                        syn::parse_quote!({
                            let __tf = (#la);
                            if (__tf as i128) >= (#ty_id::MIN as i128)
                                && (__tf as i128) <= (#ty_id::MAX as i128)
                            {
                                __tf as #ty_id
                            } else {
                                #ld
                            }
                        }),
                        syn::parse_quote!({
                            let __tf = (#pa);
                            if (__tf as i128) >= (#ty_id::MIN as i128)
                                && (__tf as i128) <= (#ty_id::MAX as i128)
                            {
                                __tf as #ty_id
                            } else {
                                #pd
                            }
                        }),
                    ));
                }

                // 3b. `Option<Scalar>` methods: `.unwrap()`, `.expect()`, `.unwrap_or()`,
                // `.unwrap_or_default()`, `.map_or()`, `.map_or_else()`, `.is_some()`, `.is_none()`
                if let Some((okey, odisp, inner_ty)) = self.resolve_opt_scalar_expr(&mc.receiver) {
                    if (mname == "unwrap" && mc.args.is_empty())
                        || (mname == "expect" && mc.args.len() == 1)
                    {
                        let (some_p, val_p) = self.record_opt_scalar(okey, odisp, inner_ty);
                        let some_id = safe_syn_ident(&some_p);
                        let val_id = safe_syn_ident(&val_p);
                        let zero_expr: Expr = syn::parse_str(inner_ty.zero_literal()).ok()?;
                        self.has_unwrap_checks = true;
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!(if #some_id { #val_id } else { #zero_expr }),
                            syn::parse_quote!({
                                if !#some_id {
                                    panic!("called Option::unwrap() on a None value");
                                }
                                #val_id
                            }),
                        ));
                    }
                    if mname == "unwrap_or" && mc.args.len() == 1 {
                        let (ld, pd) = self.slice_expr(&mc.args[0])?;
                        let (some_p, val_p) = self.record_opt_scalar(okey, odisp, inner_ty);
                        let some_id = safe_syn_ident(&some_p);
                        let val_id = safe_syn_ident(&val_p);
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!(if #some_id { #val_id } else { #ld }),
                            syn::parse_quote!(if #some_id { #val_id } else { #pd }),
                        ));
                    }
                    if mname == "unwrap_or_default" && mc.args.is_empty() {
                        let (some_p, val_p) = self.record_opt_scalar(okey, odisp, inner_ty);
                        let some_id = safe_syn_ident(&some_p);
                        let val_id = safe_syn_ident(&val_p);
                        let zero_expr: Expr = syn::parse_str(inner_ty.zero_literal()).ok()?;
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!(if #some_id { #val_id } else { #zero_expr }),
                            syn::parse_quote!(if #some_id { #val_id } else { #zero_expr }),
                        ));
                    }
                    if mname == "map_or"
                        && mc.args.len() == 2
                        && let Expr::Closure(cl) = &mc.args[1]
                        && cl.inputs.len() == 1
                        && let Pat::Ident(pi) = &cl.inputs[0]
                    {
                        let (ld, pd) = self.slice_expr(&mc.args[0])?;
                        let (some_p, val_p) = self.record_opt_scalar(okey, odisp, inner_ty);
                        let some_id = safe_syn_ident(&some_p);
                        let val_id = safe_syn_ident(&val_p);
                        let bind_id = &pi.ident;
                        let saved = self.scalar_locals.clone();
                        self.scalar_locals
                            .insert(bind_id.to_string(), Some(inner_ty));
                        let body_pair = self.slice_expr(&cl.body);
                        self.scalar_locals = saved;
                        let (lb, pb) = body_pair?;
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!(if #some_id { let #bind_id = #val_id; #lb } else { #ld }),
                            syn::parse_quote!(if #some_id { let #bind_id = #val_id; #pb } else { #pd }),
                        ));
                    }
                    if mname == "is_some" && mc.args.is_empty() {
                        let (some_p, _) = self.record_opt_scalar(okey, odisp, inner_ty);
                        let some_id = safe_syn_ident(&some_p);
                        let e: Expr = syn::parse_quote!(#some_id);
                        return Some((e.clone(), e));
                    }
                    if mname == "is_none" && mc.args.is_empty() {
                        let (some_p, _) = self.record_opt_scalar(okey, odisp, inner_ty);
                        let some_id = safe_syn_ident(&some_p);
                        let e: Expr = syn::parse_quote!((!#some_id));
                        return Some((e.clone(), e));
                    }
                }

                // 3b2. Chained `opt.map(|x| body).unwrap_or(d)` / `.unwrap_or_default()`
                if matches!(mname.as_str(), "unwrap_or" | "unwrap_or_default")
                    && let Expr::MethodCall(map_mc) = mc.receiver.as_ref()
                    && map_mc.method == "map"
                    && map_mc.args.len() == 1
                    && let Expr::Closure(cl) = &map_mc.args[0]
                    && cl.inputs.len() == 1
                    && let Pat::Ident(pi) = &cl.inputs[0]
                    && let Some((okey, odisp, inner_ty)) =
                        self.resolve_opt_scalar_expr(&map_mc.receiver)
                {
                    let (ld, pd) = if mname == "unwrap_or" && mc.args.len() == 1 {
                        self.slice_expr(&mc.args[0])?
                    } else if mname == "unwrap_or_default" && mc.args.is_empty() {
                        let z: Expr = syn::parse_str(inner_ty.zero_literal()).ok()?;
                        (z.clone(), z)
                    } else {
                        return None;
                    };
                    let (some_p, val_p) = self.record_opt_scalar(okey, odisp, inner_ty);
                    let some_id = safe_syn_ident(&some_p);
                    let val_id = safe_syn_ident(&val_p);
                    let bind_id = &pi.ident;
                    let saved = self.scalar_locals.clone();
                    self.scalar_locals
                        .insert(bind_id.to_string(), Some(inner_ty));
                    let body_pair = self.slice_expr(&cl.body);
                    self.scalar_locals = saved;
                    let (lb, pb) = body_pair?;
                    self.meaningful_ops += 1;
                    return Some((
                        syn::parse_quote!(if #some_id { let #bind_id = #val_id; #lb } else { #ld }),
                        syn::parse_quote!(if #some_id { let #bind_id = #val_id; #pb } else { #pd }),
                    ));
                }

                // 3b3. `slice.{first,last,get(idx)}().{unwrap,expect}()` — shares `slice.len()`!
                if ((mname == "unwrap" && mc.args.is_empty())
                    || (mname == "expect" && mc.args.len() == 1))
                    && let Expr::MethodCall(inner) = mc.receiver.as_ref()
                {
                    let im = inner.method.to_string();
                        if matches!(im.as_str(), "first" | "last")
                            && inner.args.is_empty()
                            && let Some((skey, sdisp, Some(elem_ty))) =
                                self.resolve_slice_receiver(&inner.receiver)
                        {
                            let len_param = self.record_ext_query(
                                format!("{skey}.len()"),
                                format!("{sdisp}.len()"),
                                ScalarTy::Usize,
                            );
                            let elem_param = self.record_ext_query(
                                format!("{skey}[*]"),
                                format!("{sdisp}[*]"),
                                elem_ty,
                            );
                            let len_id = safe_syn_ident(&len_param);
                            let elem_id = safe_syn_ident(&elem_param);
                            let zero_expr: Expr = syn::parse_str(elem_ty.zero_literal()).ok()?;
                            self.has_unwrap_checks = true;
                            self.has_slice_bounds_checks = true;
                            self.meaningful_ops += 1;
                            return Some((
                                syn::parse_quote!(if #len_id > 0usize { #elem_id } else { #zero_expr }),
                                syn::parse_quote!({
                                    if #len_id == 0usize {
                                        panic!("called Option::unwrap() on empty slice");
                                    }
                                    #elem_id
                                }),
                            ));
                        }
                        if im == "get"
                            && inner.args.len() == 1
                            && let Some((skey, sdisp, Some(elem_ty))) =
                                self.resolve_slice_receiver(&inner.receiver)
                            && let Some((lidx, pidx)) = self.slice_expr(&inner.args[0])
                        {
                            let len_param = self.record_ext_query(
                                format!("{skey}.len()"),
                                format!("{sdisp}.len()"),
                                ScalarTy::Usize,
                            );
                            let elem_param = self.record_ext_query(
                                format!("{skey}[*]"),
                                format!("{sdisp}[*]"),
                                elem_ty,
                            );
                            let len_id = safe_syn_ident(&len_param);
                            let elem_id = safe_syn_ident(&elem_param);
                            let zero_expr: Expr = syn::parse_str(elem_ty.zero_literal()).ok()?;
                            self.has_unwrap_checks = true;
                            self.has_slice_bounds_checks = true;
                            self.meaningful_ops += 1;
                            return Some((
                                syn::parse_quote!({ let __i: usize = (#lidx) as usize; if __i < #len_id { #elem_id } else { #zero_expr } }),
                                syn::parse_quote!({
                                    let __i: usize = (#pidx) as usize;
                                    if __i >= #len_id {
                                        panic!("called Option::unwrap() on out-of-bounds slice.get()");
                                    }
                                    #elem_id
                                }),
                            ));
                        }
                        // `a.checked_{add,sub,mul,div}(b).unwrap()` / `.expect(...)`
                        if inner.args.len() == 1
                            && matches!(
                                im.as_str(),
                                "checked_add" | "checked_sub" | "checked_mul" | "checked_div"
                            )
                            && let Some((ll, pl)) = self.slice_expr(&inner.receiver)
                            && let Some((lr, pr)) = self.slice_expr(&inner.args[0])
                        {
                            self.has_unwrap_checks = true;
                            self.meaningful_ops += 1;
                            let op_id = safe_syn_ident(&im);
                            let lean_e: Expr = match im.as_str() {
                                "checked_add" => syn::parse_quote!(((#ll) + (#lr))),
                                "checked_sub" => syn::parse_quote!(((#ll) - (#lr))),
                                "checked_mul" => syn::parse_quote!(((#ll) * (#lr))),
                                _ => syn::parse_quote!({ let __a = #ll; let __b = #lr; if __b == 0 { 0 } else { __a / __b } }),
                            };
                            let probe_e: Expr = syn::parse_quote!((#pl).#op_id(#pr).unwrap());
                            return Some((lean_e, probe_e));
                        }
                }

                // 3b4. `a.checked_{add,sub,mul,div}(b).unwrap_or(d)` / `.unwrap_or_default()`
                if matches!(mname.as_str(), "unwrap_or" | "unwrap_or_default")
                    && let Expr::MethodCall(inner) = mc.receiver.as_ref()
                    && inner.args.len() == 1
                    && matches!(
                        inner.method.to_string().as_str(),
                        "checked_add" | "checked_sub" | "checked_mul" | "checked_div"
                    )
                    && let Some((ll, pl)) = self.slice_expr(&inner.receiver)
                    && let Some((lr, pr)) = self.slice_expr(&inner.args[0])
                {
                    let (ld, pd): (Expr, Expr) = if mname == "unwrap_or" && mc.args.len() == 1 {
                        self.slice_expr(&mc.args[0])?
                    } else if mname == "unwrap_or_default" && mc.args.is_empty() {
                        (syn::parse_quote!(0), syn::parse_quote!(0))
                    } else {
                        return None;
                    };
                    let im = inner.method.to_string();
                    let op_id = safe_syn_ident(&im);
                    self.meaningful_ops += 1;
                    let lean_e: Expr = match im.as_str() {
                        "checked_add" => syn::parse_quote!({ let __a = #ll; let __b = #lr; let __s = __a + __b; if __s < __a { #ld } else { __s } }),
                        "checked_sub" => syn::parse_quote!({ let __a = #ll; let __b = #lr; if __a < __b { #ld } else { __a - __b } }),
                        "checked_mul" => syn::parse_quote!({ let __a = #ll; let __b = #lr; let __p = __a * __b; if __b != 0 && (__p / __b) != __a { #ld } else { __p } }),
                        _ => syn::parse_quote!({ let __a = #ll; let __b = #lr; if __b == 0 { #ld } else { __a / __b } }),
                    };
                    let probe_e: Expr = syn::parse_quote!((#pl).#op_id(#pr).unwrap_or(#pd));
                    return Some((lean_e, probe_e));
                }

                // 3b5. `Duration` scalar accessors (`as_secs`, `as_millis`, `as_micros`, `as_nanos`,
                // `subsec_nanos`, `subsec_millis`, `is_zero`).
                if mc.args.is_empty()
                    && let Some((dkey, ddisp)) = self.resolve_duration_expr(&mc.receiver)
                {
                    let (sp, np) = self.record_duration(dkey, ddisp);
                    let s_id = safe_syn_ident(&sp);
                    let n_id = safe_syn_ident(&np);
                    self.has_duration_ops = true;
                    match mname.as_str() {
                        "as_secs" => {
                            let e: Expr = syn::parse_quote!(#s_id);
                            return Some((e.clone(), e));
                        }
                        "subsec_nanos" => {
                            let e: Expr = syn::parse_quote!(#n_id);
                            return Some((e.clone(), e));
                        }
                        "subsec_millis" => {
                            let e: Expr = syn::parse_quote!((#n_id / 1_000_000u32));
                            return Some((e.clone(), e));
                        }
                        "as_millis" => {
                            self.meaningful_ops += 1;
                            let e: Expr = syn::parse_quote!(((#s_id as u128) * 1_000u128 + ((#n_id / 1_000_000u32) as u128)));
                            return Some((e.clone(), e));
                        }
                        "as_micros" => {
                            self.meaningful_ops += 1;
                            let e: Expr = syn::parse_quote!(((#s_id as u128) * 1_000_000u128 + ((#n_id / 1_000u32) as u128)));
                            return Some((e.clone(), e));
                        }
                        "as_nanos" => {
                            self.meaningful_ops += 1;
                            let e: Expr = syn::parse_quote!(((#s_id as u128) * 1_000_000_000u128 + (#n_id as u128)));
                            return Some((e.clone(), e));
                        }
                        "is_zero" => {
                            let e: Expr = syn::parse_quote!((#s_id == 0u64 && #n_id == 0u32));
                            return Some((e.clone(), e));
                        }
                        _ => {}
                    }
                }

                // 3b6. `Range<Scalar>` methods (`is_empty`, `len`).
                if mc.args.is_empty()
                    && let Some((rkey, rdisp, rty)) = self.resolve_range_expr(&mc.receiver)
                {
                    let (sp, ep) = self.record_range(rkey, rdisp, rty);
                    let s_id = safe_syn_ident(&sp);
                    let e_id = safe_syn_ident(&ep);
                    if mname == "is_empty" {
                        let e: Expr = syn::parse_quote!((#s_id >= #e_id));
                        return Some((e.clone(), e));
                    }
                    if mname == "len" {
                        self.meaningful_ops += 1;
                        let e: Expr = syn::parse_quote!(if #e_id > #s_id { (#e_id - #s_id) as usize } else { 0usize });
                        return Some((e.clone(), e));
                    }
                }

                // 3b7. `HashMap`/`BTreeMap` `contains_key(&k)` (unified with `map[&k]`) & `len`/`is_empty`.
                if let Some((mkey, mdisp)) = self.resolve_map_receiver(&mc.receiver) {
                    if mname == "contains_key" && mc.args.len() == 1 {
                        let (hp, _) = self.record_map_key(&mkey, &mdisp, &mc.args[0]);
                        let has_id = safe_syn_ident(&hp);
                        let e: Expr = syn::parse_quote!(#has_id);
                        return Some((e.clone(), e));
                    }
                    if mname == "len" && mc.args.is_empty() {
                        let lp = self.record_ext_query(
                            format!("{mkey}.len()"),
                            format!("{mdisp}.len()"),
                            ScalarTy::Usize,
                        );
                        let id = safe_syn_ident(&lp);
                        let e: Expr = syn::parse_quote!(#id);
                        return Some((e.clone(), e));
                    }
                    if mname == "is_empty" && mc.args.is_empty() {
                        let lp = self.record_ext_query(
                            format!("{mkey}.len()"),
                            format!("{mdisp}.len()"),
                            ScalarTy::Usize,
                        );
                        let id = safe_syn_ident(&lp);
                        let e: Expr = syn::parse_quote!((#id == 0usize));
                        return Some((e.clone(), e));
                    }
                }

                // 3b8. `Vec` / `Bytes` bounds-sensitive mutation APIs: `remove(i)`, `swap_remove(i)`,
                // `insert(i, _)`, `split_off(at)`, `split_to(at)`, `drain(a..b)`, `slice(a..b)`.
                if matches!(
                    mname.as_str(),
                    "remove"
                        | "swap_remove"
                        | "insert"
                        | "split_off"
                        | "split_to"
                        | "drain"
                        | "slice"
                        | "swap"
                        | "split_at"
                        | "split_at_mut"
                        | "chunks"
                        | "chunks_mut"
                        | "chunks_exact"
                        | "chunks_exact_mut"
                        | "rchunks"
                        | "rchunks_mut"
                        | "windows"
                        | "copy_from_slice"
                        | "clone_from_slice"
                        | "truncate"
                        | "resize"
                        | "reserve"
                        | "reserve_exact"
                ) && let Some((skey, sdisp, elem_opt)) =
                    self.resolve_slice_receiver(&mc.receiver)
                {
                    let len_param = self.record_ext_query(
                        format!("{skey}.len()"),
                        format!("{sdisp}.len()"),
                        ScalarTy::Usize,
                    );
                    let len_id = safe_syn_ident(&len_param);
                    // `slice.swap(i, j)` panics if `i >= len || j >= len`!
                    if mname == "swap"
                        && mc.args.len() == 2
                        && let Some((li, pi)) = self.slice_expr(&mc.args[0])
                        && let Some((lj, pj)) = self.slice_expr(&mc.args[1])
                    {
                        self.has_vec_mut_checks = true;
                        self.has_slice_bounds_checks = true;
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!({ let __i: usize = (#li) as usize; let __j: usize = (#lj) as usize; if __i < #len_id && __j < #len_id { __i ^ __j } else { 0usize } }),
                            syn::parse_quote!({
                                let __i: usize = (#pi) as usize;
                                let __j: usize = (#pj) as usize;
                                let _ = [0u8; 1][if __i < #len_id && __j < #len_id { 0usize } else { 1usize }];
                                __i ^ __j
                            }),
                        ));
                    }
                    // `slice.split_at(mid)` / `split_at_mut(mid)` panics if `mid > len`!
                    if matches!(mname.as_str(), "split_at" | "split_at_mut")
                        && mc.args.len() == 1
                        && let Some((lm, pm)) = self.slice_expr(&mc.args[0])
                    {
                        self.has_vec_mut_checks = true;
                        self.has_slice_bounds_checks = true;
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!({ let __m: usize = (#lm) as usize; if __m <= #len_id { __m } else { #len_id } }),
                            syn::parse_quote!({
                                let __m: usize = (#pm) as usize;
                                let _ = [0u8; 1][if __m <= #len_id { 0usize } else { 1usize }];
                                __m
                            }),
                        ));
                    }
                    // `slice.chunks(n)` / `windows(n)` / `chunks_exact(n)` panics if `n == 0`!
                    if matches!(
                        mname.as_str(),
                        "chunks"
                            | "chunks_mut"
                            | "chunks_exact"
                            | "chunks_exact_mut"
                            | "rchunks"
                            | "rchunks_mut"
                            | "windows"
                    ) && mc.args.len() == 1
                        && let Some((ln, pn)) = self.slice_expr(&mc.args[0])
                    {
                        self.has_slice_bounds_checks = true;
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!({ let __n: usize = (#ln) as usize; if __n > 0usize { #len_id / __n } else { 0usize } }),
                            syn::parse_quote!({
                                let __n: usize = (#pn) as usize;
                                let _ = [0u8; 1][if __n > 0usize { 0usize } else { 1usize }];
                                #len_id / __n
                            }),
                        ));
                    }
                    // `dst.copy_from_slice(src)` / `clone_from_slice(src)` panics if `dst.len() != src.len()`!
                    if matches!(mname.as_str(), "copy_from_slice" | "clone_from_slice")
                        && mc.args.len() == 1
                        && let Some((rkey, rdisp, _)) = self.resolve_slice_receiver(&mc.args[0])
                    {
                        let rlen_param = self.record_ext_query(
                            format!("{rkey}.len()"),
                            format!("{rdisp}.len()"),
                            ScalarTy::Usize,
                        );
                        let rlen_id = safe_syn_ident(&rlen_param);
                        self.has_vec_mut_checks = true;
                        self.has_slice_bounds_checks = true;
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!({ if #len_id == #rlen_id { #len_id } else { 0usize } }),
                            syn::parse_quote!({
                                let _ = [0u8; 1][if #len_id == #rlen_id { 0usize } else { 1usize }];
                                #len_id
                            }),
                        ));
                    }
                    // `vec.truncate(n)` / `resize(n, _)` / `reserve(n)` / `reserve_exact(n)`
                    if matches!(mname.as_str(), "truncate" | "resize" | "reserve" | "reserve_exact")
                        && !mc.args.is_empty()
                        && let Some((ln, pn)) = self.slice_expr(&mc.args[0])
                    {
                        self.has_vec_mut_checks = true;
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!({ let __n: usize = (#ln) as usize; __n }),
                            syn::parse_quote!({ let __n: usize = (#pn) as usize; __n }),
                        ));
                    }
                    if matches!(mname.as_str(), "remove" | "swap_remove")
                        && mc.args.len() == 1
                        && let Some((lidx, pidx)) = self.slice_expr(&mc.args[0])
                    {
                        let ret_ty = elem_opt.unwrap_or(ScalarTy::Usize);
                        let elem_param = self.record_ext_query(
                            format!("{skey}[*]"),
                            format!("{sdisp}[*]"),
                            ret_ty,
                        );
                        let elem_id = safe_syn_ident(&elem_param);
                        let zero_expr: Expr = syn::parse_str(ret_ty.zero_literal()).ok()?;
                        self.has_vec_mut_checks = true;
                        self.has_slice_bounds_checks = true;
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!({ let __i: usize = (#lidx) as usize; if __i < #len_id { #elem_id } else { #zero_expr } }),
                            syn::parse_quote!({
                                let __i: usize = (#pidx) as usize;
                                let _ = [0u8; 1][if __i < #len_id { 0usize } else { 1usize }];
                                #elem_id
                            }),
                        ));
                    }
                    if ((mname == "insert" && mc.args.len() == 2)
                        || (matches!(mname.as_str(), "split_off" | "split_to") && mc.args.len() == 1))
                        && let Some((lidx, pidx)) = self.slice_expr(&mc.args[0])
                    {
                        self.has_vec_mut_checks = true;
                        self.has_slice_bounds_checks = true;
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!({ let __i: usize = (#lidx) as usize; if __i <= #len_id { __i } else { #len_id } }),
                            syn::parse_quote!({
                                let __i: usize = (#pidx) as usize;
                                let _ = [0u8; 1][if __i <= #len_id { 0usize } else { 1usize }];
                                __i
                            }),
                        ));
                    }
                    if matches!(mname.as_str(), "drain" | "slice")
                        && mc.args.len() == 1
                        && let Expr::Range(er) = &mc.args[0]
                    {
                        let (ls, ps): (Expr, Expr) = match &er.start {
                            Some(s) => self.slice_expr(s)?,
                            None => (syn::parse_quote!(0usize), syn::parse_quote!(0usize)),
                        };
                        let (le, pe): (Expr, Expr) = match &er.end {
                            Some(e) => self.slice_expr(e)?,
                            None => (syn::parse_quote!(#len_id), syn::parse_quote!(#len_id)),
                        };
                        self.has_vec_mut_checks = true;
                        self.has_slice_bounds_checks = true;
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!({ let __s: usize = (#ls) as usize; let __e: usize = (#le) as usize; if __s <= __e && __e <= #len_id { __e - __s } else { 0usize } }),
                            syn::parse_quote!({
                                let __s: usize = (#ps) as usize;
                                let __e: usize = (#pe) as usize;
                                let _ = [0u8; 1][if __s <= __e && __e <= #len_id { 0usize } else { 1usize }];
                                __e - __s
                            }),
                        ));
                    }
                }

                // 3b8b. Eco-scalar methods (`DateTime::timestamp*`, `Uuid::as_u128`/`is_nil`, `Decimal::mantissa`).
                if mc.args.is_empty()
                    && matches!(
                        mname.as_str(),
                        "timestamp"
                            | "timestamp_millis"
                            | "timestamp_micros"
                            | "as_u128"
                            | "is_nil"
                            | "mantissa"
                    )
                    && let Some((lr, pr)) = self.slice_expr(&mc.receiver)
                {
                    self.meaningful_ops += 1;
                    if mname == "is_nil" {
                        return Some((
                            syn::parse_quote!(((#lr) == 0u128)),
                            syn::parse_quote!(((#pr) == 0u128)),
                        ));
                    }
                    return Some((lr, pr));
                }

                // 3b9. `slice.iter().filter(|x| cond).count()` 2-element symbolic expansion.
                if mname == "count"
                    && mc.args.is_empty()
                    && let Expr::MethodCall(filt_mc) = mc.receiver.as_ref()
                    && filt_mc.method == "filter"
                    && filt_mc.args.len() == 1
                    && let Expr::Closure(cl) = &filt_mc.args[0]
                    && cl.inputs.len() == 1
                    && let Some(elem_ty) = self.resolve_iter_elem_ty(&filt_mc.receiver)
                {
                    let bind_ident = match &cl.inputs[0] {
                        Pat::Ident(pi) => Some(pi.ident.clone()),
                        Pat::Reference(pr) => match pr.pat.as_ref() {
                            Pat::Ident(pi) => Some(pi.ident.clone()),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(bind_id) = bind_ident {
                        let e0 = self.record_ext_query(
                            format!("{}_f0", canonical_expr_key(&filt_mc.receiver)),
                            format!("{}[0]", humanize_expr_key(&filt_mc.receiver)),
                            elem_ty,
                        );
                        let e1 = self.record_ext_query(
                            format!("{}_f1", canonical_expr_key(&filt_mc.receiver)),
                            format!("{}[1]", humanize_expr_key(&filt_mc.receiver)),
                            elem_ty,
                        );
                        let e0_id = safe_syn_ident(&e0);
                        let e1_id = safe_syn_ident(&e1);
                        let saved = self.scalar_locals.clone();
                        self.scalar_locals.insert(bind_id.to_string(), Some(elem_ty));
                        let cond_pair = self.slice_expr(&cl.body);
                        self.scalar_locals = saved;
                        if let Some((lc, pc)) = cond_pair {
                            self.has_iter_combinators = true;
                            self.meaningful_ops += 1;
                            return Some((
                                syn::parse_quote!({
                                    let __c0: usize = { let #bind_id = #e0_id; if #lc { 1usize } else { 0usize } };
                                    let __c1: usize = { let #bind_id = #e1_id; if #lc { 1usize } else { 0usize } };
                                    __c0 + __c1
                                }),
                                syn::parse_quote!({
                                    let __c0: usize = { let #bind_id = #e0_id; if #pc { 1usize } else { 0usize } };
                                    let __c1: usize = { let #bind_id = #e1_id; if #pc { 1usize } else { 0usize } };
                                    __c0 + __c1
                                }),
                            ));
                        }
                    }
                }

                // 3b10. Chained `.await.context(...)?` / `.map_err(...)` / `.unwrap_or(...)` as expression!
                if let Some((await_base, Some(UnwrappedRetTy::Scalar(st)))) =
                    self.resolve_await_expr(expr)
                {
                    let pname = self.record_ext_query(
                        canonical_expr_key(await_base),
                        format!("{}.await", humanize_expr_key(await_base)),
                        st,
                    );
                    self.has_await_projection = true;
                    let id = safe_syn_ident(&pname);
                    let e: Expr = syn::parse_quote!(#id);
                    return Some((e.clone(), e));
                }

                // 3c. `NonZero::get()` on projected scalar (`nz.get()` -> `nz`)
                if mname == "get" && mc.args.is_empty()
                    && let Some((lr, pr)) = self.slice_expr(&mc.receiver)
                {
                    return Some((lr, pr));
                }

                // 3d. String / slice boundary APIs: `split_at(mid)`, `floor_char_boundary(idx)`,
                // `ceil_char_boundary(idx)`, `s[a..b].len()`, `s[a..b].is_empty()`.
                if matches!(mname.as_str(), "len" | "is_empty")
                    && mc.args.is_empty()
                    && matches!(
                        mc.receiver.as_ref(),
                        Expr::Index(ei) if matches!(ei.index.as_ref(), Expr::Range(_))
                    )
                    && let Some((ll, pl)) = self.slice_expr(&mc.receiver)
                {
                    if mname == "len" {
                        return Some((ll, pl));
                    }
                    return Some((
                        syn::parse_quote!(((#ll) == 0usize)),
                        syn::parse_quote!(((#pl) == 0usize)),
                    ));
                }
                if let Some((skey, sdisp)) = self.resolve_str_receiver(&mc.receiver) {
                    if mname == "len" && mc.args.is_empty() {
                        let len_param = self.record_ext_query(
                            format!("{skey}.len()"),
                            format!("{sdisp}.len()"),
                            ScalarTy::Usize,
                        );
                        let id = safe_syn_ident(&len_param);
                        let e: Expr = syn::parse_quote!(#id);
                        return Some((e.clone(), e));
                    }
                    if mname == "is_empty" && mc.args.is_empty() {
                        let len_param = self.record_ext_query(
                            format!("{skey}.len()"),
                            format!("{sdisp}.len()"),
                            ScalarTy::Usize,
                        );
                        let id = safe_syn_ident(&len_param);
                        let e: Expr = syn::parse_quote!((#id == 0usize));
                        return Some((e.clone(), e));
                    }
                    if matches!(mname.as_str(), "floor_char_boundary" | "ceil_char_boundary")
                        && mc.args.len() == 1
                        && let Some((lidx, pidx)) = self.slice_expr(&mc.args[0])
                    {
                        let len_param = self.record_ext_query(
                            format!("{skey}.len()"),
                            format!("{sdisp}.len()"),
                            ScalarTy::Usize,
                        );
                        let len_id = safe_syn_ident(&len_param);
                        self.has_str_bounds_checks = true;
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!({ let __i: usize = (#lidx) as usize; if __i > #len_id { #len_id } else { __i } }),
                            syn::parse_quote!({ let __i: usize = (#pidx) as usize; if __i > #len_id { #len_id } else { __i } }),
                        ));
                    }
                }
                if matches!(mname.as_str(), "split_at" | "split_at_mut")
                    && mc.args.len() == 1
                    && let Some((lidx, pidx)) = self.slice_expr(&mc.args[0])
                {
                    let target = self.resolve_str_receiver(&mc.receiver).or_else(|| {
                        self.resolve_slice_receiver(&mc.receiver)
                            .map(|(k, d, _)| (k, d))
                    });
                    if let Some((skey, sdisp)) = target {
                        let len_param = self.record_ext_query(
                            format!("{skey}.len()"),
                            format!("{sdisp}.len()"),
                            ScalarTy::Usize,
                        );
                        let len_id = safe_syn_ident(&len_param);
                        self.has_str_bounds_checks = true;
                        self.has_slice_bounds_checks = true;
                        self.meaningful_ops += 1;
                        return Some((
                            syn::parse_quote!({ let __m: usize = (#lidx) as usize; if __m <= #len_id { __m } else { #len_id } }),
                            syn::parse_quote!({
                                let __m: usize = (#pidx) as usize;
                                let _ = [0u8; 1][if __m <= #len_id { 0usize } else { 1usize }];
                                __m
                            }),
                        ));
                    }
                }

                // 4. External scalar query on non-scalar field/param (including chained
                //    zero-arg calls like `self.model_dir.as_os_str().is_empty()`).
                if let Some((root, chain)) = extract_deep_receiver_root(&mc.receiver) {
                    let is_known_root = root == "self"
                        || self.struct_params.contains_key(&root)
                        || self.opaque_params.contains(&root);
                    let is_scalar_field = self
                        .root_type_name(&root)
                        .is_some_and(|rt| {
                            !chain.is_empty() && self.rctx.resolve_field_chain(rt, &chain).is_some()
                        });
                    if is_known_root && !is_scalar_field {
                        // Workspace-wide inherent scalar method return type
                        if let Some(root_ty) = self.root_type_name(&root)
                            && let Some(recv_ty) = if chain.is_empty() {
                                Some(root_ty)
                            } else {
                                self.rctx.resolve_chain_type_name(root_ty, &chain)
                            }
                            && let Some(ret_ty) = self.rctx.method_return(recv_ty, &mname)
                        {
                            let pname = self.record_ext_query(
                                canonical_expr_key(expr),
                                humanize_expr_key(expr),
                                ret_ty,
                            );
                            let id = safe_syn_ident(&pname);
                            let e: Expr = syn::parse_quote!(#id);
                            return Some((e.clone(), e));
                        }
                        if mname == "is_empty" && mc.args.is_empty() {
                            // Unify `x.is_empty()` with `x.len() == 0usize` so guards like
                            // `if x.is_empty() { return; } x[0]` share the exact same length!
                            let recv_key = canonical_expr_key(&mc.receiver);
                            let recv_disp = humanize_expr_key(&mc.receiver);
                            let len_param = self.record_ext_query(
                                format!("{recv_key}.len()"),
                                format!("{recv_disp}.len()"),
                                ScalarTy::Usize,
                            );
                            let id = syn::Ident::new(&len_param, proc_macro2::Span::call_site());
                            let e: Expr = syn::parse_quote!((#id == 0usize));
                            return Some((e.clone(), e));
                        }
                        if let Some(ret_ty) = standard_external_query_return(&mname, mc.args.len())
                        {
                            let pname = self.record_ext_query(
                                canonical_expr_key(expr),
                                humanize_expr_key(expr),
                                ret_ty,
                            );
                            let id = syn::Ident::new(&pname, proc_macro2::Span::call_site());
                            let e: Expr = syn::parse_quote!(#id);
                            return Some((e.clone(), e));
                        }
                    }
                }

                // 5. Pure scalar methods on sliceable scalar receivers
                let (lr, pr) = self.slice_expr(&mc.receiver)?;
                match (mname.as_str(), mc.args.len()) {
                    ("wrapping_add", 1) => {
                        let (la, pa) = self.slice_expr(&mc.args[0])?;
                        self.meaningful_ops += 1;
                        Some((
                            syn::parse_quote!(((#lr) + (#la))),
                            syn::parse_quote!((#pr).wrapping_add(#pa)),
                        ))
                    }
                    ("wrapping_sub", 1) => {
                        let (la, pa) = self.slice_expr(&mc.args[0])?;
                        self.meaningful_ops += 1;
                        Some((
                            syn::parse_quote!(((#lr) - (#la))),
                            syn::parse_quote!((#pr).wrapping_sub(#pa)),
                        ))
                    }
                    ("wrapping_mul", 1) => {
                        let (la, pa) = self.slice_expr(&mc.args[0])?;
                        self.meaningful_ops += 1;
                        Some((
                            syn::parse_quote!(((#lr) * (#la))),
                            syn::parse_quote!((#pr).wrapping_mul(#pa)),
                        ))
                    }
                    ("max", 1) => {
                        let (la, pa) = self.slice_expr(&mc.args[0])?;
                        self.meaningful_ops += 1;
                        Some((
                            syn::parse_quote!({ let __a = #lr; let __b = #la; if __a > __b { __a } else { __b } }),
                            syn::parse_quote!((#pr).max(#pa)),
                        ))
                    }
                    ("min", 1) => {
                        let (la, pa) = self.slice_expr(&mc.args[0])?;
                        self.meaningful_ops += 1;
                        Some((
                            syn::parse_quote!({ let __a = #lr; let __b = #la; if __a < __b { __a } else { __b } }),
                            syn::parse_quote!((#pr).min(#pa)),
                        ))
                    }
                    ("clamp", 2) => {
                        let (llo, plo) = self.slice_expr(&mc.args[0])?;
                        let (lhi, phi) = self.slice_expr(&mc.args[1])?;
                        self.meaningful_ops += 1;
                        Some((
                            syn::parse_quote!({ let __x = #lr; let __lo = #llo; let __hi = #lhi; if __x < __lo { __lo } else if __x > __hi { __hi } else { __x } }),
                            syn::parse_quote!((#pr).clamp(#plo, #phi)),
                        ))
                    }
                    ("is_multiple_of", 1) => {
                        let (la, pa) = self.slice_expr(&mc.args[0])?;
                        self.meaningful_ops += 1;
                        Some((
                            syn::parse_quote!({ let __x = #lr; let __k = #la; if __k == 0 { __x == 0 } else { __x % __k == 0 } }),
                            syn::parse_quote!((#pr).is_multiple_of(#pa)),
                        ))
                    }
                    ("div_ceil", 1) => {
                        let (la, pa) = self.slice_expr(&mc.args[0])?;
                        self.meaningful_ops += 1;
                        Some((
                            syn::parse_quote!({ let __a = #lr; let __b = #la; if __b == 0 { 0 } else { (__a / __b) + (if __a % __b != 0 { 1 } else { 0 }) } }),
                            syn::parse_quote!((#pr).div_ceil(#pa)),
                        ))
                    }
                    ("saturating_add", 1) => {
                        let (la, pa) = self.slice_expr(&mc.args[0])?;
                        self.meaningful_ops += 1;
                        Some((
                            syn::parse_quote!({ let __a = #lr; let __b = #la; let __s = __a + __b; if __s < __a { !0 } else { __s } }),
                            syn::parse_quote!((#pr).saturating_add(#pa)),
                        ))
                    }
                    ("saturating_sub", 1) => {
                        let (la, pa) = self.slice_expr(&mc.args[0])?;
                        self.meaningful_ops += 1;
                        Some((
                            syn::parse_quote!({ let __a = #lr; let __b = #la; if __a > __b { __a - __b } else { 0 } }),
                            syn::parse_quote!((#pr).saturating_sub(#pa)),
                        ))
                    }
                    ("saturating_mul", 1) => {
                        let (la, pa) = self.slice_expr(&mc.args[0])?;
                        self.meaningful_ops += 1;
                        Some((
                            syn::parse_quote!({ let __a = #lr; let __b = #la; let __p = __a * __b; if __b != 0 && (__p / __b) != __a { !0 } else { __p } }),
                            syn::parse_quote!((#pr).saturating_mul(#pa)),
                        ))
                    }
                    ("abs_diff", 1) => {
                        let (la, pa) = self.slice_expr(&mc.args[0])?;
                        self.meaningful_ops += 1;
                        Some((
                            syn::parse_quote!({ let __a = #lr; let __b = #la; if __a >= __b { __a - __b } else { __b - __a } }),
                            syn::parse_quote!((#pr).abs_diff(#pa)),
                        ))
                    }
                    ("next_multiple_of", 1) => {
                        let (la, pa) = self.slice_expr(&mc.args[0])?;
                        self.meaningful_ops += 1;
                        Some((
                            syn::parse_quote!({
                                let __a = #lr;
                                let __b = #la;
                                if __b == 0 {
                                    0
                                } else {
                                    let __rem = __a % __b;
                                    if __rem == 0 { __a } else { __a + (__b - __rem) }
                                }
                            }),
                            syn::parse_quote!((#pr).next_multiple_of(#pa)),
                        ))
                    }
                    _ => None,
                }
            }
            Expr::If(eif) => {
                let (lc, pc) = self.slice_expr(&eif.cond)?;
                let (_, else_expr) = eif.else_branch.as_ref()?;
                let (lt, pt) = match eif.then_branch.stmts.last() {
                    Some(Stmt::Expr(e, None)) if eif.then_branch.stmts.len() == 1 => {
                        self.slice_expr(e)?
                    }
                    _ => return None,
                };
                let (le, pe) = match else_expr.as_ref() {
                    Expr::Block(eb) => match eb.block.stmts.last() {
                        Some(Stmt::Expr(e, None)) if eb.block.stmts.len() == 1 => {
                            self.slice_expr(e)?
                        }
                        _ => return None,
                    },
                    other => self.slice_expr(other)?,
                };
                self.meaningful_ops += 1;
                Some((
                    syn::parse_quote!(if #lc { #lt } else { #le }),
                    syn::parse_quote!(if #pc { #pt } else { #pe }),
                ))
            }
            _ => None,
        }
    }

    fn rewrite_enum_pat(&mut self, pat: &Pat) -> Option<Pat> {
        match pat {
            Pat::Lit(_) | Pat::Wild(_) => Some(pat.clone()),
            Pat::Or(po) => {
                let mut cases = syn::punctuated::Punctuated::new();
                for c in &po.cases {
                    cases.push(self.rewrite_enum_pat(c)?);
                }
                Some(Pat::Or(syn::PatOr {
                    attrs: Vec::new(),
                    leading_vert: None,
                    cases,
                }))
            }
            Pat::Path(pp) if pp.qself.is_none() && pp.path.segments.len() == 2 => {
                let first = pp.path.segments[0].ident.to_string();
                let second = pp.path.segments[1].ident.to_string();
                let resolved_enum = if first == "Self" {
                    self.impl_type.filter(|t| self.rctx.is_unit_enum(t))
                } else if self.rctx.is_unit_enum(&first) {
                    Some(first.as_str())
                } else {
                    None
                };
                let ename = resolved_enum?;
                self.used_unit_enums.insert(ename.to_owned());
                let ident = syn::Ident::new(
                    &format!("__ANNEAL_ENUM_{ename}_{second}"),
                    proc_macro2::Span::call_site(),
                );
                Some(syn::parse_quote!(#ident))
            }
            _ => None,
        }
    }

    /// Harvest pure scalar sub-arguments from a stripped external call/struct/
    /// tuple expression and fold them into `__slice_acc` so arithmetic inside
    /// GPU dispatches, buffer slices, and allocations remains live in MIR.
    fn harvest_scalar_args(
        &mut self,
        expr: &Expr,
        lean_out: &mut Vec<Stmt>,
        probe_out: &mut Vec<Stmt>,
    ) {
        match expr {
            Expr::Try(t) => self.harvest_scalar_args(&t.expr, lean_out, probe_out),
            Expr::Await(a) => self.harvest_scalar_args(&a.base, lean_out, probe_out),
            Expr::Reference(r) => self.harvest_scalar_args(&r.expr, lean_out, probe_out),
            Expr::Paren(p) => self.harvest_scalar_args(&p.expr, lean_out, probe_out),
            Expr::Tuple(tup) => {
                for elem in &tup.elems {
                    self.harvest_one_arg(elem, lean_out, probe_out);
                }
            }
            Expr::Struct(es) => {
                for field in &es.fields {
                    self.harvest_one_arg(&field.expr, lean_out, probe_out);
                }
            }
            Expr::Call(call) => {
                // Skip Err(...) payload completely — it is error formatting noise.
                if let Expr::Path(ep) = call.func.as_ref()
                    && ep
                        .path
                        .segments
                        .last()
                        .is_some_and(|s| s.ident == "Err")
                {
                    return;
                }
                for arg in &call.args {
                    self.harvest_one_arg(arg, lean_out, probe_out);
                }
            }
            Expr::MethodCall(mc) => {
                // Handle `self.atomic.store(val, Ordering)` / `.fetch_add(val, Ordering)`
                if let Some((la, pa)) = self.slice_expr(expr) {
                    emit_fold_expr(la, pa, lean_out, probe_out);
                    self.kept_stmt_count += 1;
                    return;
                }
                for arg in &mc.args {
                    self.harvest_one_arg(arg, lean_out, probe_out);
                }
            }
            Expr::Index(ei) => {
                // Map indexing `map[&k]` delegates directly to `slice_expr` so it shares
                // `__map_i_has` with `map.contains_key(&k)` and panics on missing keys!
                if self.resolve_map_receiver(&ei.expr).is_some()
                    && let Some((la, pa)) = self.slice_expr(expr)
                {
                    emit_fold_expr(la, pa, lean_out, probe_out);
                    self.kept_stmt_count += 1;
                    return;
                }
                // Range slicing `s[lo..hi]` / `s[..hi]` / `s[lo..]` or non-scalar `s[idx]`:
                // emit a real MIR `bounds_check` assert against `s.len()`!
                if let Some((skey, sdisp, _)) = self.resolve_slice_receiver(&ei.expr) {
                    if let Expr::Range(r) = ei.index.as_ref() {
                        let lo_opt = r.start.as_ref().and_then(|e| self.slice_expr(e));
                        let hi_opt = r.end.as_ref().and_then(|e| self.slice_expr(e));
                        if lo_opt.is_some() || hi_opt.is_some() {
                            let len_param = self.record_ext_query(
                                format!("{skey}.len()"),
                                format!("{sdisp}.len()"),
                                ScalarTy::Usize,
                            );
                            let len_id =
                                syn::Ident::new(&len_param, proc_macro2::Span::call_site());
                            self.has_slice_bounds_checks = true;
                            self.meaningful_ops += 1;
                            self.kept_stmt_count += 1;
                            match (lo_opt, hi_opt) {
                                (Some((ll, pl)), Some((lh, ph))) => {
                                    lean_out.push(syn::parse_quote!({
                                        let __lo: usize = #ll;
                                        let __hi: usize = #lh;
                                        __slice_acc = __slice_acc ^ (__lo as u64) ^ (__hi as u64);
                                    }));
                                    probe_out.push(syn::parse_quote!({
                                        let __lo: usize = #pl;
                                        let __hi: usize = #ph;
                                        let _ = [0u8; 1][if __lo <= __hi && __hi <= #len_id { 0usize } else { 1usize }];
                                        __slice_acc = __slice_acc ^ (__lo as u64) ^ (__hi as u64);
                                    }));
                                }
                                (Some((ll, pl)), None) => {
                                    lean_out.push(syn::parse_quote!({
                                        let __lo: usize = #ll;
                                        __slice_acc = __slice_acc ^ (__lo as u64);
                                    }));
                                    probe_out.push(syn::parse_quote!({
                                        let __lo: usize = #pl;
                                        let _ = [0u8; 1][if __lo <= #len_id { 0usize } else { 1usize }];
                                        __slice_acc = __slice_acc ^ (__lo as u64);
                                    }));
                                }
                                (None, Some((lh, ph))) => {
                                    lean_out.push(syn::parse_quote!({
                                        let __hi: usize = #lh;
                                        __slice_acc = __slice_acc ^ (__hi as u64);
                                    }));
                                    probe_out.push(syn::parse_quote!({
                                        let __hi: usize = #ph;
                                        let _ = [0u8; 1][if __hi <= #len_id { 0usize } else { 1usize }];
                                        __slice_acc = __slice_acc ^ (__hi as u64);
                                    }));
                                }
                                (None, None) => {}
                            }
                            return;
                        }
                    } else if let Some((li, pi)) = self.slice_expr(&ei.index) {
                        let len_param = self.record_ext_query(
                            format!("{skey}.len()"),
                            format!("{sdisp}.len()"),
                            ScalarTy::Usize,
                        );
                        let len_id = syn::Ident::new(&len_param, proc_macro2::Span::call_site());
                        self.has_slice_bounds_checks = true;
                        self.meaningful_ops += 1;
                        self.kept_stmt_count += 1;
                        lean_out.push(syn::parse_quote!({
                            let __idx: usize = #li;
                            __slice_acc = __slice_acc ^ (__idx as u64);
                        }));
                        probe_out.push(syn::parse_quote!({
                            let __idx: usize = #pi;
                            let _ = [0u8; 1][if __idx < #len_id { 0usize } else { 1usize }];
                            __slice_acc = __slice_acc ^ (__idx as u64);
                        }));
                        return;
                    }
                }
                self.harvest_one_arg(&ei.index, lean_out, probe_out);
            }
            _ => {
                if expr_is_nontrivial_scalar(expr)
                    && let Some((la, pa)) = self.slice_expr(expr)
                {
                    emit_fold_expr(la, pa, lean_out, probe_out);
                    self.kept_stmt_count += 1;
                }
            }
        }
    }

    fn harvest_one_arg(
        &mut self,
        arg: &Expr,
        lean_out: &mut Vec<Stmt>,
        probe_out: &mut Vec<Stmt>,
    ) {
        if expr_is_nontrivial_scalar(arg)
            && let Some((la, pa)) = self.slice_expr(arg)
        {
            emit_fold_expr(la, pa, lean_out, probe_out);
            self.kept_stmt_count += 1;
            return;
        }
        // Recurse into composite arguments like `(params.d as usize, params.s as usize, 1)`
        // or `&ArgmaxParams { s, v: vocab, use_vocab_map }`.
        match arg {
            Expr::Tuple(_)
            | Expr::Struct(_)
            | Expr::Reference(_)
            | Expr::Call(_)
            | Expr::MethodCall(_)
            | Expr::Try(_)
            | Expr::Index(_) => {
                self.harvest_scalar_args(arg, lean_out, probe_out);
            }
            _ => {}
        }
    }

    /// Unroll `for (i, x) in slice.iter().enumerate() { body }` over 2 symbolic
    /// elements `(0, elem0)` and `(1, elem1)` so index & accumulation arithmetic is verified!
    fn try_slice_enumerate_for(
        &mut self,
        fl: &syn::ExprForLoop,
        lean_out: &mut Vec<Stmt>,
        probe_out: &mut Vec<Stmt>,
    ) -> bool {
        let Pat::Tuple(ptup) = fl.pat.as_ref() else {
            return false;
        };
        if ptup.elems.len() != 2 {
            return false;
        }
        let Pat::Ident(idx_pi) = &ptup.elems[0] else {
            return false;
        };
        let elem_ident = match &ptup.elems[1] {
            Pat::Ident(pi) => pi.ident.clone(),
            Pat::Reference(pr) => match pr.pat.as_ref() {
                Pat::Ident(pi) => pi.ident.clone(),
                _ => return false,
            },
            _ => return false,
        };
        let Expr::MethodCall(enum_mc) = fl.expr.as_ref() else {
            return false;
        };
        if enum_mc.method != "enumerate" || !enum_mc.args.is_empty() {
            return false;
        }
        let Some(elem_ty) = self.resolve_iter_elem_ty(&enum_mc.receiver) else {
            return false;
        };
        let idx_id = &idx_pi.ident;
        let saved_locals = self.scalar_locals.clone();
        self.scalar_locals
            .insert(idx_id.to_string(), Some(ScalarTy::Usize));
        self.scalar_locals
            .insert(elem_ident.to_string(), Some(elem_ty));
        let mut lb = Vec::new();
        let mut pb = Vec::new();
        self.slice_block(&fl.body, &mut lb, &mut pb);
        self.scalar_locals = saved_locals;
        if lb.is_empty() {
            return false;
        }

        let base_key = canonical_expr_key(&enum_mc.receiver);
        let base_disp = humanize_expr_key(&enum_mc.receiver);
        self.has_iter_combinators = true;
        self.has_unrolled_loops = true;
        self.meaningful_ops += 1;
        self.kept_stmt_count += 1;
        for step in 0usize..3 {
            let ep = self.record_ext_query(
                format!("{base_key}_en_{step}"),
                format!("{base_disp}[{step}]"),
                elem_ty,
            );
            let ep_id = safe_syn_ident(&ep);
            let k_lit = syn::LitInt::new(&format!("{step}usize"), proc_macro2::Span::call_site());
            lean_out.push(syn::parse_quote!({
                let #idx_id: usize = #k_lit;
                let #elem_ident = #ep_id;
                #(#lb)*
            }));
            probe_out.push(syn::parse_quote!({
                let #idx_id: usize = #k_lit;
                let #elem_ident = #ep_id;
                #(#pb)*
            }));
        }
        true
    }

    /// Unroll `while let Some(x) = stream.next().await { body }` over 2 iterations
    /// so quota/counter/token accumulation inside async stream loops is verified!
    fn try_slice_async_while_let(
        &mut self,
        w: &syn::ExprWhile,
        lean_out: &mut Vec<Stmt>,
        probe_out: &mut Vec<Stmt>,
    ) -> bool {
        let Expr::Let(elet) = w.cond.as_ref() else {
            return false;
        };
        let Pat::TupleStruct(pts) = elet.pat.as_ref() else {
            return false;
        };
        if !pts.path.is_ident("Some") || pts.elems.len() != 1 {
            return false;
        }
        let Pat::Ident(pi) = &pts.elems[0] else {
            return false;
        };
        let Some((await_base, ret_opt)) = self.resolve_await_expr(&elet.expr) else {
            return false;
        };
        let vname = pi.ident.to_string();
        let saved_locals = self.scalar_locals.clone();
        let saved_structs = self.struct_params.clone();
        let saved_opaque = self.opaque_params.clone();

        let item_ty = match ret_opt {
            Some(UnwrappedRetTy::Scalar(st)) => {
                self.scalar_locals.insert(vname.clone(), Some(st));
                Some(st)
            }
            Some(UnwrappedRetTy::Struct(sname)) => {
                self.struct_params.insert(vname.clone(), sname);
                None
            }
            _ => {
                self.opaque_params.insert(vname.clone());
                None
            }
        };

        let mut lb = Vec::new();
        let mut pb = Vec::new();
        self.slice_block(&w.body, &mut lb, &mut pb);

        self.scalar_locals = saved_locals;
        self.struct_params = saved_structs;
        self.opaque_params = saved_opaque;
        if lb.is_empty() {
            return false;
        }

        self.has_await_projection = true;
        self.has_unrolled_loops = true;
        self.meaningful_ops += 1;
        self.kept_stmt_count += 1;
        let bind_id = &pi.ident;
        for step in 0usize..2 {
            if let Some(st) = item_ty {
                let pname = self.record_ext_query(
                    format!("{}_it{step}", canonical_expr_key(await_base)),
                    format!("{}.await#{step}", humanize_expr_key(await_base)),
                    st,
                );
                let pid = safe_syn_ident(&pname);
                lean_out.push(syn::parse_quote!({ let #bind_id = #pid; #(#lb)* }));
                probe_out.push(syn::parse_quote!({ let #bind_id = #pid; #(#pb)* }));
            } else {
                lean_out.push(syn::parse_quote!({ #(#lb)* }));
                probe_out.push(syn::parse_quote!({ #(#pb)* }));
            }
        }
        true
    }

    fn slice_block(
        &mut self,
        block: &syn::Block,
        lean_out: &mut Vec<Stmt>,
        probe_out: &mut Vec<Stmt>,
    ) {
        for stmt in &block.stmts {
            self.slice_stmt(stmt, lean_out, probe_out);
        }
    }

    fn slice_stmt(
        &mut self,
        stmt: &Stmt,
        lean_out: &mut Vec<Stmt>,
        probe_out: &mut Vec<Stmt>,
    ) {
        match stmt {
            Stmt::Local(local) => {
                let Some(init) = &local.init else {
                    return;
                };
                // Tuple destructuring: `let (a, b) = (e1, e2);`
                if let Pat::Tuple(ptup) = &local.pat
                    && let Expr::Tuple(etup) = init.expr.as_ref()
                    && ptup.elems.len() == etup.elems.len()
                    && !ptup.elems.is_empty()
                {
                    let mut sliced_any = false;
                    for (pe, ee) in ptup.elems.iter().zip(etup.elems.iter()) {
                        if let Pat::Ident(pi) = pe
                            && let Some((le, pe_expr)) = self.slice_expr(ee)
                        {
                            let id = &pi.ident;
                            self.scalar_locals.insert(id.to_string(), None);
                            self.kept_stmt_count += 1;
                            if pi.mutability.is_some() {
                                lean_out.push(syn::parse_quote!(let mut #id = #le;));
                                probe_out.push(syn::parse_quote!(let mut #id = #pe_expr;));
                            } else {
                                lean_out.push(syn::parse_quote!(let #id = #le;));
                                probe_out.push(syn::parse_quote!(let #id = #pe_expr;));
                            }
                            lean_out.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#id) as u64);));
                            probe_out.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#id) as u64);));
                            sliced_any = true;
                        }
                    }
                    if sliced_any {
                        return;
                    }
                }
                // Extract simple variable name & optional scalar type annotation.
                let (ident_opt, is_mut, annotated_ty) = match &local.pat {
                    Pat::Ident(pi) => (Some(pi.ident.clone()), pi.mutability.is_some(), None),
                    Pat::Type(pt) => match pt.pat.as_ref() {
                        Pat::Ident(pi) => (
                            Some(pi.ident.clone()),
                            pi.mutability.is_some(),
                            self.rctx.parse_scalar(&pt.ty),
                        ),
                        _ => (None, false, None),
                    },
                    _ => (None, false, None),
                };

                // Rust 2024 `let-else` (`let Some(x) = opt else { return ...; };`,
                // `let Some(x) = a.checked_{add,sub,mul,div}(b) else { return ...; };`,
                // `let Some(x) = slice.get(idx) else { return ...; };`).
                if init.diverge.is_some() {
                    if self.try_slice_let_else(&local.pat, &init.expr, lean_out, probe_out) {
                        return;
                    }
                    self.has_stripped_effects = true;
                    self.harvest_scalar_args(&init.expr, lean_out, probe_out);
                    return;
                }

                if let Some(ident) = ident_opt {
                    let vname = ident.to_string();
                    // Hoist `let x = a.checked_{add,sub}(b)[.ok_or[_else](...)]?;` into a
                    // flat early-return statement so `eliminate_early_returns_l4` converts
                    // it to a single-exit `if-else` DAG that Lean `AutoProve` discharges!
                    if let Some(super::isolate::CheckedPattern::TryChecked { op, lhs, rhs }) =
                        match_checked_try(&init.expr)
                        && let (Some((ll, pl)), Some((lr, pr))) =
                            (self.slice_expr(lhs), self.slice_expr(rhs))
                    {
                        self.meaningful_ops += 1;
                        self.kept_stmt_count += 1;
                        self.scalar_locals.insert(vname, annotated_ty);
                        let ca_id = syn::Ident::new(
                            &format!("__ca_{}", self.kept_stmt_count),
                            proc_macro2::Span::call_site(),
                        );
                        let cb_id = syn::Ident::new(
                            &format!("__cb_{}", self.kept_stmt_count),
                            proc_macro2::Span::call_site(),
                        );
                        lean_out.push(syn::parse_quote!(let #ca_id = #ll;));
                        lean_out.push(syn::parse_quote!(let #cb_id = #lr;));
                        if op == "checked_add" {
                            let cr_id = syn::Ident::new(
                                &format!("__cr_{}", self.kept_stmt_count),
                                proc_macro2::Span::call_site(),
                            );
                            lean_out.push(syn::parse_quote!(let #cr_id = #ca_id + #cb_id;));
                            lean_out.push(syn::parse_quote!(if #cr_id < #ca_id { return __slice_acc; }));
                            if is_mut {
                                lean_out.push(syn::parse_quote!(let mut #ident = #cr_id;));
                            } else {
                                lean_out.push(syn::parse_quote!(let #ident = #cr_id;));
                            }
                        } else if op == "checked_sub" {
                            lean_out.push(syn::parse_quote!(if #ca_id < #cb_id { return __slice_acc; }));
                            if is_mut {
                                lean_out.push(syn::parse_quote!(let mut #ident = #ca_id - #cb_id;));
                            } else {
                                lean_out.push(syn::parse_quote!(let #ident = #ca_id - #cb_id;));
                            }
                        } else if op == "checked_mul" {
                            let cr_id = syn::Ident::new(
                                &format!("__cr_{}", self.kept_stmt_count),
                                proc_macro2::Span::call_site(),
                            );
                            lean_out.push(syn::parse_quote!(let #cr_id = #ca_id * #cb_id;));
                            lean_out.push(syn::parse_quote!(if #cb_id != 0 && (#cr_id / #cb_id) != #ca_id { return __slice_acc; }));
                            if is_mut {
                                lean_out.push(syn::parse_quote!(let mut #ident = #cr_id;));
                            } else {
                                lean_out.push(syn::parse_quote!(let #ident = #cr_id;));
                            }
                        } else {
                            lean_out.push(syn::parse_quote!(if #cb_id == 0 { return __slice_acc; }));
                            if is_mut {
                                lean_out.push(syn::parse_quote!(let mut #ident = #ca_id / #cb_id;));
                            } else {
                                lean_out.push(syn::parse_quote!(let #ident = #ca_id / #cb_id;));
                            }
                        }
                        let op_id = syn::Ident::new(op, proc_macro2::Span::call_site());
                        if is_mut {
                            probe_out.push(syn::parse_quote! {
                                let mut #ident = match (#pl).#op_id(#pr) {
                                    ::core::option::Option::Some(__v) => __v,
                                    ::core::option::Option::None => return __slice_acc,
                                };
                            });
                        } else {
                            probe_out.push(syn::parse_quote! {
                                let #ident = match (#pl).#op_id(#pr) {
                                    ::core::option::Option::Some(__v) => __v,
                                    ::core::option::Option::None => return __slice_acc,
                                };
                            });
                        }
                        lean_out
                            .push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#ident) as u64);));
                        probe_out
                            .push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#ident) as u64);));
                        return;
                    }
                    if let Some((le, pe)) = self.slice_expr(&init.expr) {
                        self.scalar_locals.insert(vname, annotated_ty);
                        self.kept_stmt_count += 1;
                        if let Some(ty) = annotated_ty {
                            let ty_id =
                                syn::Ident::new(ty.rust_str(), proc_macro2::Span::call_site());
                            if is_mut {
                                lean_out.push(syn::parse_quote!(let mut #ident: #ty_id = #le;));
                                probe_out.push(syn::parse_quote!(let mut #ident: #ty_id = #pe;));
                            } else {
                                lean_out.push(syn::parse_quote!(let #ident: #ty_id = #le;));
                                probe_out.push(syn::parse_quote!(let #ident: #ty_id = #pe;));
                            }
                        } else if is_mut {
                            lean_out.push(syn::parse_quote!(let mut #ident = #le;));
                            probe_out.push(syn::parse_quote!(let mut #ident = #pe;));
                        } else {
                            lean_out.push(syn::parse_quote!(let #ident = #le;));
                            probe_out.push(syn::parse_quote!(let #ident = #pe;));
                        }
                        // Fold pure local into accumulator so dead-code/unused warnings never lose MIR!
                        lean_out
                            .push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#ident) as u64);));
                        probe_out
                            .push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#ident) as u64);));
                        return;
                    }
                    // Not directly sliceable: check ADT match, iterator combinator
                    // reductions (`let s = data.iter().map(|x| ...).sum();` / `.fold(...)`),
                    // and zero-size `chunks(k)` / `windows(k)` / `step_by(k)` panics!
                    if let Expr::Match(em) = init.expr.as_ref() {
                        let _ = self.try_slice_adt_match(em, lean_out, probe_out);
                    }
                    self.check_iter_combinator_chain(&init.expr, lean_out, probe_out);
                    let _ = self.try_slice_iter_reduction(&init.expr, lean_out, probe_out);
                    self.has_stripped_effects = true;
                    self.harvest_scalar_args(&init.expr, lean_out, probe_out);
                    // Project `.await` / `.await?` bindings so async functions keep all
                    // downstream scalar/struct/str arithmetic & bounds checks!
                    if let Some((await_base, ret_opt)) = self.resolve_await_expr(&init.expr) {
                        self.has_await_projection = true;
                        match ret_opt {
                            Some(UnwrappedRetTy::Scalar(ty)) => {
                                let pname = self.record_ext_query(
                                    canonical_expr_key(await_base),
                                    format!("{}.await", humanize_expr_key(await_base)),
                                    ty,
                                );
                                self.scalar_locals.insert(vname, Some(ty));
                                self.kept_stmt_count += 1;
                                let pid = safe_syn_ident(&pname);
                                if is_mut {
                                    lean_out.push(syn::parse_quote!(let mut #ident = #pid;));
                                    probe_out.push(syn::parse_quote!(let mut #ident = #pid;));
                                } else {
                                    lean_out.push(syn::parse_quote!(let #ident = #pid;));
                                    probe_out.push(syn::parse_quote!(let #ident = #pid;));
                                }
                                return;
                            }
                            Some(UnwrappedRetTy::Struct(sname)) => {
                                self.struct_params.insert(vname, sname);
                                return;
                            }
                            Some(UnwrappedRetTy::Str) => {
                                self.str_params.insert(vname.clone());
                                self.opaque_params.insert(vname);
                                return;
                            }
                            None => {
                                if annotated_ty.is_none() {
                                    self.opaque_params.insert(vname);
                                    return;
                                }
                            }
                        }
                    }
                    // If the binding had an explicit scalar type annotation (`let n: usize = ext()?;`),
                    // project it to a symbolic scalar parameter so downstream arithmetic is checked!
                    if let Some(ty) = annotated_ty {
                        let idx = self.ext_let_bindings.len();
                        let pname = format!("__ext_let_{idx}");
                        self.ext_let_bindings.push((pname.clone(), vname.clone(), ty));
                        self.scalar_locals.insert(vname, Some(ty));
                        let pid = syn::Ident::new(&pname, proc_macro2::Span::call_site());
                        if is_mut {
                            lean_out.push(syn::parse_quote!(let mut #ident = #pid;));
                            probe_out.push(syn::parse_quote!(let mut #ident = #pid;));
                        } else {
                            lean_out.push(syn::parse_quote!(let #ident = #pid;));
                            probe_out.push(syn::parse_quote!(let #ident = #pid;));
                        }
                    }
                } else {
                    self.has_stripped_effects = true;
                    self.harvest_scalar_args(&init.expr, lean_out, probe_out);
                }
            }
            Stmt::Expr(expr, _) => {
                self.slice_stmt_expr(expr, lean_out, probe_out);
            }
            Stmt::Macro(sm) => {
                // Support `assert!(cond)` / `debug_assert!(cond)` cleanly!
                let mname = sm
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if (mname == "assert" || mname == "debug_assert")
                    && let Some(cond_expr) = parse_first_macro_expr(&sm.mac)
                    && let Some((lc, pc)) = self.slice_expr(&cond_expr)
                {
                    self.meaningful_ops += 1;
                    self.kept_stmt_count += 1;
                    lean_out.push(syn::parse_quote!(if !(#lc) { return __slice_acc; }));
                    probe_out.push(syn::parse_quote!(assert!(#pc);));
                    return;
                }
                if matches!(mname.as_str(), "try_join" | "join") {
                    for arg_expr in parse_comma_macro_exprs(&sm.mac) {
                        self.harvest_scalar_args(&arg_expr, lean_out, probe_out);
                    }
                }
                self.has_stripped_effects = true;
            }
            Stmt::Item(_) => {
                self.has_stripped_effects = true;
            }
        }
    }

    fn slice_stmt_expr(
        &mut self,
        expr: &Expr,
        lean_out: &mut Vec<Stmt>,
        probe_out: &mut Vec<Stmt>,
    ) {
        match expr {
            Expr::Assign(a) => {
                // If LHS is an indexed slice/vec write `buf[idx] = val`, always harvest
                // the LHS index bounds check AND any RHS scalar arithmetic!
                if matches!(a.left.as_ref(), Expr::Index(_)) {
                    self.has_stripped_effects = true;
                    self.harvest_scalar_args(&a.left, lean_out, probe_out);
                    self.harvest_scalar_args(&a.right, lean_out, probe_out);
                    return;
                }
                if let Some((ll, pl)) = self.slice_expr(&a.left)
                    && let Some((lr, pr)) = self.slice_expr(&a.right)
                {
                    lean_out.push(syn::parse_quote!(#ll = #lr;));
                    probe_out.push(syn::parse_quote!(#pl = #pr;));
                    emit_fold_expr(ll, pl, lean_out, probe_out);
                    self.meaningful_ops += 1;
                    self.kept_stmt_count += 1;
                    return;
                }
                self.has_stripped_effects = true;
                self.harvest_scalar_args(&a.left, lean_out, probe_out);
                self.harvest_scalar_args(&a.right, lean_out, probe_out);
            }
            Expr::Binary(b) if is_compound_assign(&b.op) => {
                if matches!(b.left.as_ref(), Expr::Index(_)) {
                    self.has_stripped_effects = true;
                    self.harvest_scalar_args(&b.left, lean_out, probe_out);
                    self.harvest_scalar_args(&b.right, lean_out, probe_out);
                    return;
                }
                if let Some((ll, pl)) = self.slice_expr(&b.left)
                    && let Some((lr, pr)) = self.slice_expr(&b.right)
                {
                    let op = b.op;
                    lean_out.push(syn::parse_quote!(#ll #op #lr;));
                    probe_out.push(syn::parse_quote!(#pl #op #pr;));
                    emit_fold_expr(ll, pl, lean_out, probe_out);
                    self.meaningful_ops += 1;
                    self.kept_stmt_count += 1;
                    return;
                }
                self.has_stripped_effects = true;
                self.harvest_scalar_args(&b.left, lean_out, probe_out);
                self.harvest_scalar_args(&b.right, lean_out, probe_out);
            }
            Expr::Return(eret) => {
                if let Some(val) = &eret.expr {
                    self.harvest_scalar_args(val, lean_out, probe_out);
                }
                lean_out.push(syn::parse_quote!(return __slice_acc;));
                probe_out.push(syn::parse_quote!(return __slice_acc;));
                self.kept_stmt_count += 1;
            }
            Expr::If(eif) => {
                // Support `if let Some(x) = opt_scalar { ... }`!
                if let Expr::Let(elet) = eif.cond.as_ref() {
                    if let Pat::TupleStruct(pts) = elet.pat.as_ref()
                        && pts.path.is_ident("Some")
                        && pts.elems.len() == 1
                        && let Pat::Ident(pi) = &pts.elems[0]
                        && let Some((okey, odisp, inner_ty)) = self.resolve_opt_scalar_expr(&elet.expr)
                    {
                        let (some_p, val_p) = self.record_opt_scalar(okey, odisp, inner_ty);
                        let some_id = syn::Ident::new(&some_p, proc_macro2::Span::call_site());
                        let val_id = syn::Ident::new(&val_p, proc_macro2::Span::call_site());
                        let bind_id = &pi.ident;
                        let saved_locals = self.scalar_locals.clone();
                        self.scalar_locals.insert(bind_id.to_string(), Some(inner_ty));
                        let mut lt: Vec<Stmt> = vec![syn::parse_quote!(let #bind_id = #val_id;)];
                        let mut pt: Vec<Stmt> = vec![syn::parse_quote!(let #bind_id = #val_id;)];
                        self.slice_block(&eif.then_branch, &mut lt, &mut pt);
                        self.scalar_locals = saved_locals.clone();

                        let mut le = Vec::new();
                        let mut pe = Vec::new();
                        if let Some((_, else_expr)) = &eif.else_branch {
                            match else_expr.as_ref() {
                                Expr::Block(eb) => self.slice_block(&eb.block, &mut le, &mut pe),
                                other => self.slice_stmt_expr(other, &mut le, &mut pe),
                            }
                        }
                        self.scalar_locals = saved_locals;
                        if lt.len() > 1 || !le.is_empty() {
                            self.meaningful_ops += 1;
                            self.kept_stmt_count += 1;
                            if le.is_empty() {
                                lean_out.push(syn::parse_quote!(if #some_id { #(#lt)* }));
                                probe_out.push(syn::parse_quote!(if #some_id { #(#pt)* }));
                            } else {
                                lean_out.push(syn::parse_quote!(if #some_id { #(#lt)* } else { #(#le)* }));
                                probe_out.push(syn::parse_quote!(if #some_id { #(#pt)* } else { #(#pe)* }));
                            }
                        }
                        return;
                    }
                    self.has_stripped_effects = true;
                    return;
                }
                if let Some((lc, pc)) = self.slice_expr(&eif.cond) {
                    let saved_locals = self.scalar_locals.clone();
                    let mut lt = Vec::new();
                    let mut pt = Vec::new();
                    self.slice_block(&eif.then_branch, &mut lt, &mut pt);
                    self.scalar_locals = saved_locals.clone();

                    let mut le = Vec::new();
                    let mut pe = Vec::new();
                    if let Some((_, else_expr)) = &eif.else_branch {
                        match else_expr.as_ref() {
                            Expr::Block(eb) => self.slice_block(&eb.block, &mut le, &mut pe),
                            other => self.slice_stmt_expr(other, &mut le, &mut pe),
                        }
                    }
                    self.scalar_locals = saved_locals;

                    if !lt.is_empty() || !le.is_empty() {
                        self.meaningful_ops += 1;
                        self.kept_stmt_count += 1;
                        if le.is_empty() {
                            lean_out.push(syn::parse_quote!(if #lc { #(#lt)* }));
                            probe_out.push(syn::parse_quote!(if #pc { #(#pt)* }));
                        } else {
                            lean_out.push(syn::parse_quote!(if #lc { #(#lt)* } else { #(#le)* }));
                            probe_out.push(syn::parse_quote!(if #pc { #(#pt)* } else { #(#pe)* }));
                        }
                    }
                    return;
                }
                self.has_stripped_effects = true;
                self.harvest_scalar_args(&eif.cond, lean_out, probe_out);
            }
            Expr::ForLoop(fl) => {
                self.has_stripped_effects = true;
                // Pillar #5b: Check iterator combinators in `for ... in x.chunks(k) / windows(k) / step_by(k)`.
                self.check_iter_combinator_chain(&fl.expr, lean_out, probe_out);

                if let Expr::Range(r) = fl.expr.as_ref() {
                    // Pillar #5a: Constant-bound loop unrolling (trip count 1..=16),
                    // supporting BOTH stateless AND stateful accumulator loops!
                    if let Pat::Ident(pi) = fl.pat.as_ref()
                        && let (Some(start), Some(end)) = (&r.start, &r.end)
                        && let (Some(lo), Some(hi_raw)) =
                            (self.eval_const_usize(start), self.eval_const_usize(end))
                    {
                        let hi_excl = match r.limits {
                            syn::RangeLimits::HalfOpen(_) => Some(hi_raw),
                            syn::RangeLimits::Closed(_) => hi_raw.checked_add(1),
                        };
                        if let Some(hi) = hi_excl
                            && hi > lo
                            && (hi - lo) <= 16
                        {
                            let loop_var = &pi.ident;
                            let saved_locals = self.scalar_locals.clone();
                            self.scalar_locals
                                .insert(loop_var.to_string(), Some(ScalarTy::Usize));
                            let mut lb = Vec::new();
                            let mut pb = Vec::new();
                            self.slice_block(&fl.body, &mut lb, &mut pb);
                            self.scalar_locals = saved_locals;
                            if !lb.is_empty() {
                                self.has_unrolled_loops = true;
                                self.meaningful_ops += 1;
                                self.kept_stmt_count += 1;
                                for k in lo..hi {
                                    let k_lit = syn::LitInt::new(
                                        &format!("{k}usize"),
                                        proc_macro2::Span::call_site(),
                                    );
                                    lean_out.push(syn::parse_quote!({
                                        let #loop_var: usize = #k_lit;
                                        #(#lb)*
                                    }));
                                    probe_out.push(syn::parse_quote!({
                                        let #loop_var: usize = #k_lit;
                                        #(#pb)*
                                    }));
                                }
                                return;
                            }
                        }
                    }

                    // For stateless `for i in lo..hi { body }`, slice the body at the
                    // worst-case maximum index `i = hi - 1` (guarded by `lo < hi`) so
                    // per-iteration arithmetic (`i * stride + offset`, etc.) is verified
                    // cleanly without requiring a manual Lean loop invariant!
                    if let Pat::Ident(pi) = fl.pat.as_ref()
                        && matches!(r.limits, syn::RangeLimits::HalfOpen(_))
                        && let (Some(start), Some(end)) = (&r.start, &r.end)
                        && !block_mutates_outer(&fl.body, &self.scalar_locals)
                        && let (Some((ls, ps)), Some((le, pe))) =
                            (self.slice_expr(start), self.slice_expr(end))
                    {
                        let loop_var = &pi.ident;
                        let saved_locals = self.scalar_locals.clone();
                        self.scalar_locals.insert(loop_var.to_string(), None);
                        let mut lb = Vec::new();
                        let mut pb = Vec::new();
                        self.slice_block(&fl.body, &mut lb, &mut pb);
                        self.scalar_locals = saved_locals;
                        if !lb.is_empty() {
                            self.meaningful_ops += 1;
                            self.kept_stmt_count += 1;
                            lean_out.push(syn::parse_quote! {
                                if (#ls) < (#le) {
                                    let #loop_var = (#le) - 1;
                                    #(#lb)*
                                }
                            });
                            probe_out.push(syn::parse_quote! {
                                if (#ps) < (#pe) {
                                    let #loop_var = (#pe) - 1;
                                    #(#pb)*
                                }
                            });
                            return;
                        }
                    }
                    if let Some(start) = &r.start {
                        self.harvest_one_arg(start, lean_out, probe_out);
                    }
                    if let Some(end) = &r.end {
                        self.harvest_one_arg(end, lean_out, probe_out);
                    }
                } else if self.try_slice_enumerate_for(fl, lean_out, probe_out)
                    || self.try_slice_struct_slice_for(fl, lean_out, probe_out)
                {
                    // Handled by enumerate or struct-slice 2-element symbolic expansion.
                } else {
                    self.harvest_scalar_args(&fl.expr, lean_out, probe_out);
                }
            }
            Expr::Match(em) => {
                // Pillar #6a / Section 3: Data-carrying enum ADT `match` & `Option<Scalar>` `match`!
                if self.try_slice_adt_match(em, lean_out, probe_out)
                    || self.try_slice_option_match(em, lean_out, probe_out)
                {
                    return;
                }
                self.has_stripped_effects = true;
                self.harvest_scalar_args(&em.expr, lean_out, probe_out);
            }
            Expr::While(w) => {
                // Async stream loop: `while let Some(x) = stream.next().await { ... }`
                if self.try_slice_async_while_let(w, lean_out, probe_out) {
                    return;
                }
                self.has_stripped_effects = true;
                self.harvest_scalar_args(&w.cond, lean_out, probe_out);
            }
            Expr::Block(eb) => {
                self.slice_block(&eb.block, lean_out, probe_out);
            }
            other => {
                // Pillar #5b: Check standalone iterator combinators (`x.chunks(k)`,
                // `x.iter().map(|v| ...).sum()`, `x.iter().fold(init, |acc, v| ...)`).
                if self.try_slice_iter_reduction(other, lean_out, probe_out) {
                    return;
                }
                self.check_iter_combinator_chain(other, lean_out, probe_out);
                self.has_stripped_effects = true;
                self.harvest_scalar_args(other, lean_out, probe_out);
            }
        }
    }

    /// Evaluate a simple constant `usize` expression (integer literal or known
    /// file/crate/assoc constant) for Pillar #5a bounded loop unrolling.
    fn eval_const_usize(&self, expr: &Expr) -> Option<usize> {
        match expr {
            Expr::Paren(p) => self.eval_const_usize(&p.expr),
            Expr::Group(g) => self.eval_const_usize(&g.expr),
            Expr::Lit(el) => {
                if let syn::Lit::Int(li) = &el.lit {
                    li.base10_parse::<usize>().ok()
                } else {
                    None
                }
            }
            Expr::Path(ep) if ep.qself.is_none() => {
                if ep.path.segments.len() == 1 {
                    let name = ep.path.segments[0].ident.to_string();
                    for c in self.rctx.all_consts() {
                        if c.name == name
                            && let Ok(parsed) = syn::parse_str::<Expr>(&c.expr_src)
                        {
                            return self.eval_const_usize(&parsed);
                        }
                    }
                } else if ep.path.segments.len() == 2 {
                    let first = ep.path.segments[0].ident.to_string();
                    let second = ep.path.segments[1].ident.to_string();
                    let owner = if first == "Self" {
                        self.impl_type?
                    } else {
                        first.as_str()
                    };
                    if let Some(smap) = self.rctx.struct_map(owner)
                        && let Some(c) = smap.assoc_consts.iter().find(|x| x.name == second)
                        && let Ok(parsed) = syn::parse_str::<Expr>(&c.expr_src)
                    {
                        return self.eval_const_usize(&parsed);
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// Pillar #5b: Walk method chains looking for panic-prone iterator
    /// combinators `.chunks(k)`, `.chunks_exact(k)`, `.rchunks(k)`,
    /// `.rchunks_exact(k)`, `.windows(k)`, `.step_by(k)`. Rust panics at
    /// runtime when `k == 0`; emit an explicit `assert!((k) != 0usize)` in
    /// probe mode and guard/preserve `k` in Lean mode.
    fn check_iter_combinator_chain(
        &mut self,
        expr: &Expr,
        lean_out: &mut Vec<Stmt>,
        probe_out: &mut Vec<Stmt>,
    ) {
        if let Expr::MethodCall(mc) = expr {
            self.check_iter_combinator_chain(&mc.receiver, lean_out, probe_out);
            let mname = mc.method.to_string();
            if matches!(
                mname.as_str(),
                "chunks"
                    | "chunks_exact"
                    | "chunks_mut"
                    | "chunks_exact_mut"
                    | "rchunks"
                    | "rchunks_exact"
                    | "windows"
                    | "step_by"
            ) && mc.args.len() == 1
                && let Some((lk, pk)) = self.slice_expr(&mc.args[0])
            {
                self.has_iter_combinators = true;
                self.meaningful_ops += 1;
                self.kept_stmt_count += 1;
                lean_out.push(syn::parse_quote!({
                    let __anneal_iter_k: usize = (#lk) as usize;
                    if __anneal_iter_k == 0usize {
                        return __slice_acc;
                    }
                    __slice_acc = __slice_acc ^ (__anneal_iter_k as u64);
                }));
                probe_out.push(syn::parse_quote!({
                    let __anneal_iter_k: usize = (#pk) as usize;
                    assert!(__anneal_iter_k != 0usize, "zero chunk/window/step_by size");
                    __slice_acc = __slice_acc ^ (__anneal_iter_k as u64);
                }));
            }
        }
    }

    /// Pillar #5b: Recognize `.iter().map(|x| scalar_body).sum()` and
    /// `.iter().fold(init, |acc, x| scalar_body)` over known scalar slices and
    /// unroll 2 symbolic elements through the closure body to verify arithmetic
    /// and overflow safety!
    fn try_slice_iter_reduction(
        &mut self,
        expr: &Expr,
        lean_out: &mut Vec<Stmt>,
        probe_out: &mut Vec<Stmt>,
    ) -> bool {
        let Expr::MethodCall(outer) = expr else {
            return false;
        };
        let outer_name = outer.method.to_string();

        // Pattern A: `slice.iter().fold(init, |acc, x| body)`
        if outer_name == "fold"
            && outer.args.len() == 2
            && let Expr::Closure(clos) = &outer.args[1]
            && clos.inputs.len() == 2
            && let Some(elem_ty) = self.resolve_iter_elem_ty(&outer.receiver)
            && let (Some(acc_name), Some(elem_name)) = (
                closure_param_ident(&clos.inputs[0]),
                closure_param_ident(&clos.inputs[1]),
            )
            && let Some((li, pi)) = self.slice_expr(&outer.args[0])
        {
            let e0_name = self.record_ext_query(
                format!("iter_fold_elem0_{}", self.ext_queries.len()),
                "iter_elem[0]".to_owned(),
                elem_ty,
            );
            let e1_name = self.record_ext_query(
                format!("iter_fold_elem1_{}", self.ext_queries.len()),
                "iter_elem[1]".to_owned(),
                elem_ty,
            );
            let saved_locals = self.scalar_locals.clone();
            self.scalar_locals.insert(acc_name.clone(), None);
            self.scalar_locals.insert(elem_name.clone(), Some(elem_ty));
            let body_res = self.slice_expr(&clos.body);
            self.scalar_locals = saved_locals;

            if let Some((lb, pb)) = body_res {
                let acc_id = syn::Ident::new(&acc_name, proc_macro2::Span::call_site());
                let elem_id = syn::Ident::new(&elem_name, proc_macro2::Span::call_site());
                let e0_id = syn::Ident::new(&e0_name, proc_macro2::Span::call_site());
                let e1_id = syn::Ident::new(&e1_name, proc_macro2::Span::call_site());
                self.has_iter_combinators = true;
                self.meaningful_ops += 1;
                self.kept_stmt_count += 1;
                lean_out.push(syn::parse_quote!({
                    let mut #acc_id = #li;
                    let #elem_id = #e0_id;
                    #acc_id = #lb;
                    let #elem_id = #e1_id;
                    #acc_id = #lb;
                    __slice_acc = __slice_acc ^ ((#acc_id) as u64);
                }));
                probe_out.push(syn::parse_quote!({
                    let mut #acc_id = #pi;
                    let #elem_id = #e0_id;
                    #acc_id = #pb;
                    let #elem_id = #e1_id;
                    #acc_id = #pb;
                    __slice_acc = __slice_acc ^ ((#acc_id) as u64);
                }));
                return true;
            }
        }

        // Pattern B: `slice.iter().map(|x| body).sum()`
        if outer_name == "sum"
            && outer.args.is_empty()
            && let Expr::MethodCall(map_mc) = outer.receiver.as_ref()
            && map_mc.method == "map"
            && map_mc.args.len() == 1
            && let Expr::Closure(clos) = &map_mc.args[0]
            && clos.inputs.len() == 1
            && let Some(elem_ty) = self.resolve_iter_elem_ty(&map_mc.receiver)
            && let Some(elem_name) = closure_param_ident(&clos.inputs[0])
        {
            let e0_name = self.record_ext_query(
                format!("iter_map_elem0_{}", self.ext_queries.len()),
                "iter_elem[0]".to_owned(),
                elem_ty,
            );
            let e1_name = self.record_ext_query(
                format!("iter_map_elem1_{}", self.ext_queries.len()),
                "iter_elem[1]".to_owned(),
                elem_ty,
            );
            let saved_locals = self.scalar_locals.clone();
            self.scalar_locals.insert(elem_name.clone(), Some(elem_ty));
            let body_res = self.slice_expr(&clos.body);
            self.scalar_locals = saved_locals;

            if let Some((lb, pb)) = body_res {
                let elem_id = syn::Ident::new(&elem_name, proc_macro2::Span::call_site());
                let e0_id = syn::Ident::new(&e0_name, proc_macro2::Span::call_site());
                let e1_id = syn::Ident::new(&e1_name, proc_macro2::Span::call_site());
                self.has_iter_combinators = true;
                self.meaningful_ops += 1;
                self.kept_stmt_count += 1;
                lean_out.push(syn::parse_quote!({
                    let __m0 = { let #elem_id = #e0_id; #lb };
                    let __m1 = { let #elem_id = #e1_id; #lb };
                    let __sum = __m0.wrapping_add(__m1);
                    __slice_acc = __slice_acc ^ ((__sum) as u64);
                }));
                probe_out.push(syn::parse_quote!({
                    let __m0 = { let #elem_id = #e0_id; #pb };
                    let __m1 = { let #elem_id = #e1_id; #pb };
                    let __sum = __m0 + __m1;
                    __slice_acc = __slice_acc ^ ((__sum) as u64);
                }));
                return true;
            }
        }

        false
    }

    fn resolve_iter_elem_ty(&self, expr: &Expr) -> Option<ScalarTy> {
        if let Expr::MethodCall(mc) = expr {
            let m = mc.method.to_string();
            if matches!(m.as_str(), "iter" | "into_iter" | "copied" | "cloned") {
                return self.resolve_iter_elem_ty(&mc.receiver);
            }
            if matches!(m.as_str(), "take" | "skip" | "rev" | "step_by") {
                return self.resolve_iter_elem_ty(&mc.receiver);
            }
        }
        if let Expr::Path(ep) = expr
            && ep.qself.is_none()
            && ep.path.segments.len() == 1
        {
            let name = ep.path.segments[0].ident.to_string();
            if let Some(&ty) = self.slice_elem_params.get(&name) {
                return Some(ty);
            }
        }
        if let Some((root, chain)) = extract_field_chain(expr)
            && chain.len() == 1
            && let Some(rty) = self.root_type_name(&root)
            && let Some(smap) = self.rctx.struct_map(rty)
            && let Some(&ty) = smap.slice_elem_fields.get(&chain[0])
        {
            return Some(ty);
        }
        None
    }

    /// Pillar #6a: Project a `match` over a data-carrying enum ADT parameter
    /// into a discriminant `u32` tag (`0..NUM_VARIANTS`) plus scalar payload
    /// parameters and slice each variant arm cleanly.
    fn try_slice_adt_match(
        &mut self,
        em: &syn::ExprMatch,
        lean_out: &mut Vec<Stmt>,
        probe_out: &mut Vec<Stmt>,
    ) -> bool {
        let scrutinee_inner = match em.expr.as_ref() {
            Expr::Reference(r) => r.expr.as_ref(),
            other => other,
        };
        let Expr::Path(ep) = scrutinee_inner else {
            return false;
        };
        if ep.qself.is_none() && ep.path.segments.len() == 1 {
            let pname = ep.path.segments[0].ident.to_string();
            let Some(ename) = self.adt_enum_params.get(&pname).cloned() else {
                return false;
            };
            let Some(adt_info) = self.rctx.adt_enum(&ename) else {
                return false;
            };
            let variant_count = adt_info.variants.len();
            let tag_param = format!("__adt_{pname}_tag");
            self.adt_proj.entry(pname.clone()).or_insert_with(|| AdtProjection {
                tag_param: tag_param.clone(),
                display_name: pname.clone(),
                variant_count,
                payloads: BTreeMap::new(),
            });

            let mut lean_arms: Vec<syn::Arm> = Vec::new();
            let mut probe_arms: Vec<syn::Arm> = Vec::new();
            let mut sliced_any_arm = false;

            for arm in &em.arms {
                if arm.guard.is_some() {
                    continue;
                }
                let saved_locals = self.scalar_locals.clone();
                let mut bind_stmts: Vec<Stmt> = Vec::new();
                let mut matched_tag: Option<u32> = None;
                let mut is_wild = false;

                match &arm.pat {
                    Pat::Wild(_) => {
                        is_wild = true;
                    }
                    Pat::Path(pp) => {
                        if let Some(vname) = pp.path.segments.last().map(|s| s.ident.to_string())
                            && let Some(vidx) =
                                adt_info.variants.iter().position(|v| v.name == vname)
                        {
                            matched_tag = Some(vidx as u32);
                        }
                    }
                    Pat::Ident(pi) if pi.subpat.is_none() => {
                        let vname = pi.ident.to_string();
                        if let Some(vidx) = adt_info.variants.iter().position(|v| v.name == vname) {
                            matched_tag = Some(vidx as u32);
                        }
                    }
                    Pat::TupleStruct(pts) => {
                        if let Some(vname) = pts.path.segments.last().map(|s| s.ident.to_string())
                            && let Some(vidx) =
                                adt_info.variants.iter().position(|v| v.name == vname)
                        {
                            matched_tag = Some(vidx as u32);
                            let vinfo = &adt_info.variants[vidx];
                            for (fidx, elem_pat) in pts.elems.iter().enumerate() {
                                if let Pat::Ident(pi) = elem_pat
                                    && let Some((_, fty)) =
                                        vinfo.tuple_fields.iter().find(|(i, _)| *i == fidx)
                                {
                                    let pid = format!("__adt_{pname}_v{vidx}_{fidx}");
                                    let disp = format!("{pname}::{}({fidx})", vinfo.name);
                                    if let Some(proj) = self.adt_proj.get_mut(&pname) {
                                        proj.payloads.insert(
                                            (vidx, fidx.to_string()),
                                            (pid.clone(), disp, *fty),
                                        );
                                    }
                                    let bind_id = &pi.ident;
                                    let pid_id =
                                        syn::Ident::new(&pid, proc_macro2::Span::call_site());
                                    bind_stmts.push(syn::parse_quote!(let #bind_id = #pid_id;));
                                    self.scalar_locals.insert(bind_id.to_string(), Some(*fty));
                                }
                            }
                        }
                    }
                    Pat::Struct(ps) => {
                        if let Some(vname) = ps.path.segments.last().map(|s| s.ident.to_string())
                            && let Some(vidx) =
                                adt_info.variants.iter().position(|v| v.name == vname)
                        {
                            matched_tag = Some(vidx as u32);
                            let vinfo = &adt_info.variants[vidx];
                            for fp in &ps.fields {
                                let syn::Member::Named(fname_id) = &fp.member else {
                                    continue;
                                };
                                let fname = fname_id.to_string();
                                if let Some(&fty) = vinfo.named_fields.get(&fname)
                                    && let Pat::Ident(pi) = fp.pat.as_ref()
                                {
                                    let pid = format!("__adt_{pname}_v{vidx}_{fname}");
                                    let disp = format!("{pname}::{}.{fname}", vinfo.name);
                                    if let Some(proj) = self.adt_proj.get_mut(&pname) {
                                        proj.payloads.insert(
                                            (vidx, fname.clone()),
                                            (pid.clone(), disp, fty),
                                        );
                                    }
                                    let bind_id = &pi.ident;
                                    let pid_id =
                                        syn::Ident::new(&pid, proc_macro2::Span::call_site());
                                    bind_stmts.push(syn::parse_quote!(let #bind_id = #pid_id;));
                                    self.scalar_locals.insert(bind_id.to_string(), Some(fty));
                                }
                            }
                        }
                    }
                    _ => {}
                }

                if matched_tag.is_none() && !is_wild {
                    self.scalar_locals = saved_locals;
                    continue;
                }

                let mut lb = bind_stmts.clone();
                let mut pb = bind_stmts;
                if let Some((le, pe)) = self.slice_expr(&arm.body) {
                    lb.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#le) as u64);));
                    pb.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#pe) as u64);));
                    sliced_any_arm = true;
                } else {
                    let before = lb.len();
                    self.slice_stmt_expr(&arm.body, &mut lb, &mut pb);
                    if lb.len() > before {
                        sliced_any_arm = true;
                    }
                }
                self.scalar_locals = saved_locals;

                if let Some(tag) = matched_tag {
                    let tag_lit =
                        syn::LitInt::new(&format!("{tag}u32"), proc_macro2::Span::call_site());
                    lean_arms.push(syn::parse_quote!(#tag_lit => { #(#lb)* }));
                    probe_arms.push(syn::parse_quote!(#tag_lit => { #(#pb)* }));
                } else if is_wild {
                    lean_arms.push(syn::parse_quote!(_ => { #(#lb)* }));
                    probe_arms.push(syn::parse_quote!(_ => { #(#pb)* }));
                }
            }

            if sliced_any_arm {
                let has_wild = lean_arms.iter().any(|a| matches!(a.pat, Pat::Wild(_)));
                if !has_wild {
                    lean_arms.push(syn::parse_quote!(_ => {}));
                    probe_arms.push(syn::parse_quote!(_ => {}));
                }
                let tag_id = syn::Ident::new(&tag_param, proc_macro2::Span::call_site());
                self.has_adt_match = true;
                self.meaningful_ops += 1;
                self.kept_stmt_count += 1;
                lean_out.push(syn::parse_quote!(match #tag_id { #(#lean_arms)* }));
                probe_out.push(syn::parse_quote!(match #tag_id { #(#probe_arms)* }));
                return true;
            }
        }
        false
    }

    /// Section 3: Rust 2024 `let-else` slicing:
    /// - `let Some(x) = opt_scalar else { return ...; };`
    /// - `let Some(x) = slice.get(idx) else { return ...; };`
    /// - `let Some(x) = a.checked_{add,sub,mul,div}(b) else { return ...; };`
    /// - `let Ok(x) = a.checked_{add,sub,mul,div}(b).ok_or(...) else { return ...; };`
    fn try_slice_let_else(
        &mut self,
        pat: &Pat,
        init_expr: &Expr,
        lean_out: &mut Vec<Stmt>,
        probe_out: &mut Vec<Stmt>,
    ) -> bool {
        let Pat::TupleStruct(pts) = pat else {
            return false;
        };
        if pts.elems.len() != 1 {
            return false;
        }
        let variant = pts
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        if variant != "Some" && variant != "Ok" {
            return false;
        }
        let bind_ident = match &pts.elems[0] {
            Pat::Ident(pi) => pi.ident.clone(),
            Pat::Reference(pr) => match pr.pat.as_ref() {
                Pat::Ident(pi) => pi.ident.clone(),
                _ => return false,
            },
            _ => return false,
        };

        // Case 1: `let Some(x) = opt_scalar else { return ...; };`
        if variant == "Some"
            && let Some((okey, odisp, inner_ty)) = self.resolve_opt_scalar_expr(init_expr)
        {
            let (some_p, val_p) = self.record_opt_scalar(okey, odisp, inner_ty);
            let some_id = syn::Ident::new(&some_p, proc_macro2::Span::call_site());
            let val_id = syn::Ident::new(&val_p, proc_macro2::Span::call_site());
            self.scalar_locals
                .insert(bind_ident.to_string(), Some(inner_ty));
            self.has_let_else = true;
            self.meaningful_ops += 1;
            self.kept_stmt_count += 1;
            lean_out.push(syn::parse_quote!(if !#some_id { return __slice_acc; }));
            lean_out.push(syn::parse_quote!(let #bind_ident = #val_id;));
            probe_out.push(syn::parse_quote!(if !#some_id { return __slice_acc; }));
            probe_out.push(syn::parse_quote!(let #bind_ident = #val_id;));
            return true;
        }

        // Case 2: `let Some(x) = slice.get(idx) else { return ...; };`
        if variant == "Some"
            && let Expr::MethodCall(mc) = init_expr
            && mc.method == "get"
            && mc.args.len() == 1
            && let Some((skey, sdisp, Some(elem_ty))) = self.resolve_slice_receiver(&mc.receiver)
            && let Some((lidx, pidx)) = self.slice_expr(&mc.args[0])
        {
            let len_param = self.record_ext_query(
                format!("{skey}.len()"),
                format!("{sdisp}.len()"),
                ScalarTy::Usize,
            );
            let elem_param = self.record_ext_query(
                format!("{skey}[*]"),
                format!("{sdisp}[*]"),
                elem_ty,
            );
            let len_id = syn::Ident::new(&len_param, proc_macro2::Span::call_site());
            let elem_id = syn::Ident::new(&elem_param, proc_macro2::Span::call_site());
            self.scalar_locals
                .insert(bind_ident.to_string(), Some(elem_ty));
            self.has_let_else = true;
            self.meaningful_ops += 1;
            self.kept_stmt_count += 1;
            lean_out.push(syn::parse_quote!(if ((#lidx) as usize) >= #len_id { return __slice_acc; }));
            lean_out.push(syn::parse_quote!(let #bind_ident = #elem_id;));
            probe_out.push(syn::parse_quote!(if ((#pidx) as usize) >= #len_id { return __slice_acc; }));
            probe_out.push(syn::parse_quote!(let #bind_ident = #elem_id;));
            return true;
        }

        // Case 3: `let Some(x) = a.checked_{add,sub,mul,div}(b) else { ... };`
        //      or `let Ok(x) = a.checked_{add,sub,mul,div}(b).ok_or(...) else { ... };`
        let checked_mc = match init_expr {
            Expr::MethodCall(mc) => {
                let m = mc.method.to_string();
                if matches!(m.as_str(), "checked_add" | "checked_sub" | "checked_mul" | "checked_div")
                    && mc.args.len() == 1
                {
                    Some((m, mc.receiver.as_ref(), &mc.args[0]))
                } else if matches!(m.as_str(), "ok_or" | "ok_or_else")
                    && let Expr::MethodCall(inner) = mc.receiver.as_ref()
                {
                    let im = inner.method.to_string();
                    if matches!(im.as_str(), "checked_add" | "checked_sub" | "checked_mul" | "checked_div")
                        && inner.args.len() == 1
                    {
                        Some((im, inner.receiver.as_ref(), &inner.args[0]))
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some((op, lhs, rhs)) = checked_mc
            && let (Some((ll, pl)), Some((lr, pr))) = (self.slice_expr(lhs), self.slice_expr(rhs))
        {
            self.scalar_locals.insert(bind_ident.to_string(), None);
            self.has_let_else = true;
            self.meaningful_ops += 1;
            self.kept_stmt_count += 1;
            let k = self.kept_stmt_count;
            let ca_id = syn::Ident::new(&format!("__le_a_{k}"), proc_macro2::Span::call_site());
            let cb_id = syn::Ident::new(&format!("__le_b_{k}"), proc_macro2::Span::call_site());
            lean_out.push(syn::parse_quote!(let #ca_id = #ll;));
            lean_out.push(syn::parse_quote!(let #cb_id = #lr;));
            match op.as_str() {
                "checked_add" => {
                    let cr_id = syn::Ident::new(&format!("__le_r_{k}"), proc_macro2::Span::call_site());
                    lean_out.push(syn::parse_quote!(let #cr_id = #ca_id + #cb_id;));
                    lean_out.push(syn::parse_quote!(if #cr_id < #ca_id { return __slice_acc; }));
                    lean_out.push(syn::parse_quote!(let #bind_ident = #cr_id;));
                }
                "checked_sub" => {
                    lean_out.push(syn::parse_quote!(if #ca_id < #cb_id { return __slice_acc; }));
                    lean_out.push(syn::parse_quote!(let #bind_ident = #ca_id - #cb_id;));
                }
                "checked_mul" => {
                    let cr_id = syn::Ident::new(&format!("__le_r_{k}"), proc_macro2::Span::call_site());
                    lean_out.push(syn::parse_quote!(let #cr_id = #ca_id * #cb_id;));
                    lean_out.push(syn::parse_quote!(if #cb_id != 0 && (#cr_id / #cb_id) != #ca_id { return __slice_acc; }));
                    lean_out.push(syn::parse_quote!(let #bind_ident = #cr_id;));
                }
                _ => {
                    lean_out.push(syn::parse_quote!(if #cb_id == 0 { return __slice_acc; }));
                    lean_out.push(syn::parse_quote!(let #bind_ident = #ca_id / #cb_id;));
                }
            }
            let op_id = syn::Ident::new(&op, proc_macro2::Span::call_site());
            probe_out.push(syn::parse_quote! {
                let #bind_ident = match (#pl).#op_id(#pr) {
                    ::core::option::Option::Some(__v) => __v,
                    ::core::option::Option::None => return __slice_acc,
                };
            });
            lean_out.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#bind_ident) as u64);));
            probe_out.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#bind_ident) as u64);));
            return true;
        }

        false
    }

    /// Section 3: `match opt_scalar { Some(x) => ..., None => ... }` destructuring!
    fn try_slice_option_match(
        &mut self,
        em: &syn::ExprMatch,
        lean_out: &mut Vec<Stmt>,
        probe_out: &mut Vec<Stmt>,
    ) -> bool {
        let Some((okey, odisp, inner_ty)) = self.resolve_opt_scalar_expr(&em.expr) else {
            return false;
        };
        let (some_p, val_p) = self.record_opt_scalar(okey, odisp, inner_ty);
        let some_id = syn::Ident::new(&some_p, proc_macro2::Span::call_site());
        let val_id = syn::Ident::new(&val_p, proc_macro2::Span::call_site());

        let mut some_lean: Vec<Stmt> = Vec::new();
        let mut some_probe: Vec<Stmt> = Vec::new();
        let mut none_lean: Vec<Stmt> = Vec::new();
        let mut none_probe: Vec<Stmt> = Vec::new();

        for arm in &em.arms {
            if arm.guard.is_some() {
                continue;
            }
            let saved = self.scalar_locals.clone();
            match &arm.pat {
                Pat::TupleStruct(pts)
                    if pts.path.is_ident("Some")
                        && pts.elems.len() == 1
                        && let Pat::Ident(pi) = &pts.elems[0] =>
                {
                    let bind_id = &pi.ident;
                    some_lean.push(syn::parse_quote!(let #bind_id = #val_id;));
                    some_probe.push(syn::parse_quote!(let #bind_id = #val_id;));
                    self.scalar_locals
                        .insert(bind_id.to_string(), Some(inner_ty));
                    if let Some((le, pe)) = self.slice_expr(&arm.body) {
                        some_lean.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#le) as u64);));
                        some_probe.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#pe) as u64);));
                    } else {
                        self.slice_stmt_expr(&arm.body, &mut some_lean, &mut some_probe);
                    }
                }
                Pat::Path(pp) if pp.path.is_ident("None") => {
                    if let Some((le, pe)) = self.slice_expr(&arm.body) {
                        none_lean.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#le) as u64);));
                        none_probe.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#pe) as u64);));
                    } else {
                        self.slice_stmt_expr(&arm.body, &mut none_lean, &mut none_probe);
                    }
                }
                Pat::Ident(pi) if pi.ident == "None" => {
                    if let Some((le, pe)) = self.slice_expr(&arm.body) {
                        none_lean.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#le) as u64);));
                        none_probe.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#pe) as u64);));
                    } else {
                        self.slice_stmt_expr(&arm.body, &mut none_lean, &mut none_probe);
                    }
                }
                _ => {}
            }
            self.scalar_locals = saved;
        }

        if some_lean.len() > 1 || !none_lean.is_empty() {
            self.meaningful_ops += 1;
            self.kept_stmt_count += 1;
            if none_lean.is_empty() {
                lean_out.push(syn::parse_quote!(if #some_id { #(#some_lean)* }));
                probe_out.push(syn::parse_quote!(if #some_id { #(#some_probe)* }));
            } else {
                lean_out.push(syn::parse_quote!(if #some_id { #(#some_lean)* } else { #(#none_lean)* }));
                probe_out.push(syn::parse_quote!(if #some_id { #(#some_probe)* } else { #(#none_probe)* }));
            }
            return true;
        }
        false
    }

    /// Section 3: Unroll `for item in items { ... }` / `for item in &self.items { ... }`
    /// over 2 symbolic struct elements when `items` is a `&[Struct]` / `Vec<Struct>`
    /// with known scalar fields, verifying field aggregation & overflow!
    fn try_slice_struct_slice_for(
        &mut self,
        fl: &syn::ExprForLoop,
        lean_out: &mut Vec<Stmt>,
        probe_out: &mut Vec<Stmt>,
    ) -> bool {
        let item_var = match fl.pat.as_ref() {
            Pat::Ident(pi) => pi.ident.to_string(),
            Pat::Reference(pr) => match pr.pat.as_ref() {
                Pat::Ident(pi) => pi.ident.to_string(),
                _ => return false,
            },
            _ => return false,
        };
        let Some(elem_struct) = self.resolve_struct_slice_iter(&fl.expr) else {
            return false;
        };

        let mut all_lean: Vec<Stmt> = Vec::new();
        let mut all_probe: Vec<Stmt> = Vec::new();
        let saved_structs = self.struct_params.clone();
        let saved_locals = self.scalar_locals.clone();

        for iter_idx in 0..2 {
            let synth_root = format!("__elem{iter_idx}_{item_var}");
            self.struct_params.insert(synth_root.clone(), elem_struct.clone());
            // Rewrite `item_var` -> `synth_root` inside a cloned loop body so each
            // of the 2 symbolic elements projects distinct field parameters!
            let mut body_clone = fl.body.clone();
            let mut renamer = IdentRenamer {
                from: &item_var,
                to: &synth_root,
            };
            syn::visit_mut::visit_block_mut(&mut renamer, &mut body_clone);

            let mut lb = Vec::new();
            let mut pb = Vec::new();
            self.slice_block(&body_clone, &mut lb, &mut pb);
            if !lb.is_empty() {
                all_lean.push(syn::parse_quote!({ #(#lb)* }));
                all_probe.push(syn::parse_quote!({ #(#pb)* }));
            }
        }

        // Preserve newly added synthetic struct roots in `struct_params` so
        // parameter assembly & `root_type_name` resolve them cleanly!
        for iter_idx in 0..2 {
            let synth_root = format!("__elem{iter_idx}_{item_var}");
            self.struct_params.insert(synth_root, elem_struct.clone());
        }
        // Restore local scalar bindings (keep outer muts).
        for (k, v) in saved_locals {
            self.scalar_locals.entry(k).or_insert(v);
        }
        for (k, v) in saved_structs {
            self.struct_params.entry(k).or_insert(v);
        }

        if !all_lean.is_empty() {
            self.has_struct_slice_loop = true;
            self.meaningful_ops += 1;
            self.kept_stmt_count += 1;
            lean_out.extend(all_lean);
            probe_out.extend(all_probe);
            return true;
        }
        false
    }

    fn resolve_struct_slice_iter(&self, expr: &Expr) -> Option<String> {
        match expr {
            Expr::Reference(r) => self.resolve_struct_slice_iter(&r.expr),
            Expr::MethodCall(mc) => {
                let m = mc.method.to_string();
                if matches!(m.as_str(), "iter" | "into_iter" | "iter_mut" | "rev") {
                    return self.resolve_struct_slice_iter(&mc.receiver);
                }
                None
            }
            Expr::Path(ep) if ep.qself.is_none() && ep.path.segments.len() == 1 => {
                let name = ep.path.segments[0].ident.to_string();
                self.slice_struct_params.get(&name).cloned()
            }
            _ => {
                let (root, chain) = extract_field_chain(expr)?;
                if chain.len() == 1
                    && let Some(rty) = self.root_type_name(&root)
                    && let Some(smap) = self.rctx.struct_map(rty)
                    && let Some(elem_struct) = smap.slice_struct_fields.get(&chain[0])
                    && self
                        .rctx
                        .struct_map(elem_struct)
                        .is_some_and(|m| !m.scalar_fields.is_empty())
                {
                    return Some(elem_struct.clone());
                }
                None
            }
        }
    }
}

struct IdentRenamer<'a> {
    from: &'a str,
    to: &'a str,
}

impl syn::visit_mut::VisitMut for IdentRenamer<'_> {
    fn visit_expr_path_mut(&mut self, node: &mut syn::ExprPath) {
        if node.qself.is_none()
            && node.path.segments.len() == 1
            && node.path.segments[0].ident == self.from
        {
            node.path.segments[0].ident =
                safe_syn_ident(self.to);
        }
        syn::visit_mut::visit_expr_path_mut(self, node);
    }
}

fn closure_param_ident(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Ident(pi) => Some(pi.ident.to_string()),
        Pat::Reference(pr) => closure_param_ident(&pr.pat),
        Pat::Type(pt) => closure_param_ident(&pt.pat),
        _ => None,
    }
}

fn is_compound_assign(op: &BinOp) -> bool {
    matches!(
        op,
        BinOp::AddAssign(_)
            | BinOp::SubAssign(_)
            | BinOp::MulAssign(_)
            | BinOp::DivAssign(_)
            | BinOp::RemAssign(_)
            | BinOp::BitXorAssign(_)
            | BinOp::BitAndAssign(_)
            | BinOp::BitOrAssign(_)
            | BinOp::ShlAssign(_)
            | BinOp::ShrAssign(_)
    )
}

/// Parse the first comma-delimited expression argument of `assert!(cond, ...)`.
fn parse_first_macro_expr(mac: &syn::Macro) -> Option<Expr> {
    struct FirstExpr(Expr);
    impl syn::parse::Parse for FirstExpr {
        fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
            let expr: Expr = input.parse()?;
            while !input.is_empty() {
                let _: proc_macro2::TokenTree = input.parse()?;
            }
            Ok(Self(expr))
        }
    }
    syn::parse2::<FirstExpr>(mac.tokens.clone()).ok().map(|f| f.0)
}

fn parse_comma_macro_exprs(mac: &syn::Macro) -> Vec<Expr> {
    struct ExprList(syn::punctuated::Punctuated<Expr, syn::Token![,]>);
    impl syn::parse::Parse for ExprList {
        fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
            Ok(Self(syn::punctuated::Punctuated::parse_terminated(input)?))
        }
    }
    syn::parse2::<ExprList>(mac.tokens.clone())
        .map(|l| l.0.into_iter().collect())
        .unwrap_or_default()
}

/// Attempt `L4:effect_stripped` scalar slicing for a function that could not
/// be isolated at L0–L3. Returns `None` if the function is `unsafe`, generic,
/// or has no meaningful non-vacuous scalar logic to verify.
pub(super) fn try_isolate_l4(
    func: &DiscoveredFunction,
    rctx: &ResolvedContext<'_>,
    inlinable_helpers: &BTreeMap<String, InlinableHelper>,
    contract_book: &ContractBook,
    summaries: &FunctionSummaryBook,
    id: usize,
) -> Option<IsolatedFunction> {
    if func.is_unsafe || func.has_generics || contains_unsafe_block(&func.block) {
        return None;
    }

    let mut has_receiver = false;
    let mut receiver_mut = false;
    let mut scalar_params: Vec<(String, ScalarTy, bool, bool, Option<usize>)> = Vec::new();
    let mut struct_params: BTreeMap<String, String> = BTreeMap::new();
    let mut adt_enum_params: BTreeMap<String, String> = BTreeMap::new();
    let mut opaque_params: BTreeSet<String> = BTreeSet::new();
    let mut opt_scalar_params: BTreeMap<String, ScalarTy> = BTreeMap::new();
    let mut slice_elem_params: BTreeMap<String, ScalarTy> = BTreeMap::new();
    let mut slice_struct_params: BTreeMap<String, String> = BTreeMap::new();
    let mut str_params: BTreeSet<String> = BTreeSet::new();
    let mut duration_params: BTreeSet<String> = BTreeSet::new();
    let mut range_params: BTreeMap<String, ScalarTy> = BTreeMap::new();
    let mut map_params: BTreeSet<String> = BTreeSet::new();
    let mut scalar_locals: BTreeMap<String, Option<ScalarTy>> = BTreeMap::new();

    for input in &func.sig.inputs {
        match input {
            syn::FnArg::Receiver(r) => {
                has_receiver = true;
                receiver_mut = r.mutability.is_some();
            }
            syn::FnArg::Typed(pt) => {
                // Support destructured scalar tuple parameters: `fn f((a, b): (usize, usize))`!
                if let Pat::Tuple(ptup) = pt.pat.as_ref()
                    && let syn::Type::Tuple(ttup) = pt.ty.as_ref()
                    && ptup.elems.len() == ttup.elems.len()
                {
                    for (pe, te) in ptup.elems.iter().zip(ttup.elems.iter()) {
                        if let Pat::Ident(pi) = pe
                            && let Some((ty, ref_mut, is_nonzero)) = rctx.parse_scalar_or_ref(te)
                        {
                            let pname = pi.ident.to_string();
                            scalar_locals.insert(pname.clone(), Some(ty));
                            scalar_params.push((
                                pname,
                                ty,
                                pi.mutability.is_some() || ref_mut,
                                is_nonzero,
                                rctx.unit_enum_variant_count(te),
                            ));
                        }
                    }
                    continue;
                }
                // Support single-element tuple-struct extractor patterns such as
                // `State(cfg): State<AppConfig>`, `Json(req): Json<OrderReq>`,
                // `Path(id): Path<u64>`, `Query(q): Query<PageQuery>`, `UserId(raw): UserId`.
                let (pname, is_mut) = match pt.pat.as_ref() {
                    Pat::Ident(pi) => (pi.ident.to_string(), pi.mutability.is_some()),
                    Pat::TupleStruct(pts) if pts.elems.len() == 1 => {
                        let Pat::Ident(pi) = &pts.elems[0] else {
                            continue;
                        };
                        (pi.ident.to_string(), pi.mutability.is_some())
                    }
                    _ => continue,
                };
                if let Some((ty, ref_mut, is_nonzero)) = rctx.parse_scalar_or_ref(&pt.ty) {
                    scalar_locals.insert(pname.clone(), Some(ty));
                    scalar_params.push((
                        pname,
                        ty,
                        is_mut || ref_mut,
                        is_nonzero,
                        rctx.unit_enum_variant_count(&pt.ty),
                    ));
                } else if let Some(inner_ty) = parse_option_scalar_param(&pt.ty, rctx) {
                    opt_scalar_params.insert(pname, inner_ty);
                } else if is_duration_type(&pt.ty) {
                    duration_params.insert(pname.clone());
                    opaque_params.insert(pname);
                } else if let Some(rty) = parse_range_scalar_type(&pt.ty, &rctx.repo_idx.unit_enums)
                {
                    range_params.insert(pname.clone(), rty);
                    opaque_params.insert(pname);
                } else if is_map_type(&pt.ty) {
                    map_params.insert(pname.clone());
                    opaque_params.insert(pname);
                } else if is_str_type(&pt.ty) {
                    str_params.insert(pname.clone());
                    opaque_params.insert(pname);
                } else if let Some(elem_ty) = rctx.parse_slice_elem(&pt.ty) {
                    slice_elem_params.insert(pname.clone(), elem_ty);
                    opaque_params.insert(pname);
                } else if let Some(elem_struct) = parse_slice_struct_type(&pt.ty)
                    && rctx
                        .struct_map(&elem_struct)
                        .is_some_and(|m| !m.scalar_fields.is_empty())
                {
                    slice_struct_params.insert(pname.clone(), elem_struct);
                    opaque_params.insert(pname);
                } else if let Some(ename) = param_struct_ident(&pt.ty)
                    && rctx.adt_enum(&ename).is_some()
                {
                    adt_enum_params.insert(pname, ename);
                } else if let Some(sname) = param_struct_ident(&pt.ty)
                    && rctx.struct_map(&sname).is_some()
                {
                    struct_params.insert(pname, sname);
                } else {
                    opaque_params.insert(pname);
                }
            }
        }
    }

    let mut state = L4State {
        rctx,
        impl_type: func.impl_type.as_deref(),
        inlinable_helpers,
        struct_params,
        adt_enum_params,
        adt_proj: BTreeMap::new(),
        opaque_params,
        opt_scalar_params,
        slice_elem_params,
        slice_struct_params,
        str_params,
        duration_params,
        duration_proj: BTreeMap::new(),
        range_params,
        range_proj: BTreeMap::new(),
        map_params,
        map_key_proj: BTreeMap::new(),
        scalar_locals,
        opt_scalar_proj: BTreeMap::new(),
        projected_fields: BTreeMap::new(),
        ext_queries: BTreeMap::new(),
        ext_let_bindings: Vec::new(),
        used_unit_enums: BTreeSet::new(),
        used_assoc_consts: BTreeSet::new(),
        used_inlined_helpers: BTreeSet::new(),
        used_self_enum: false,
        has_slice_bounds_checks: false,
        has_unrolled_loops: false,
        has_iter_combinators: false,
        has_adt_match: false,
        has_let_else: false,
        has_struct_slice_loop: false,
        has_str_bounds_checks: false,
        has_await_projection: false,
        has_unwrap_checks: false,
        has_duration_ops: false,
        has_vec_mut_checks: false,
        has_map_index_checks: false,
        meaningful_ops: 0,
        kept_stmt_count: 0,
        is_async: func.is_async,
        has_stripped_effects: false,
    };

    let mut lean_stmts: Vec<Stmt> = Vec::new();
    let mut probe_stmts: Vec<Stmt> = Vec::new();
    state.slice_block(&func.block, &mut lean_stmts, &mut probe_stmts);

    // Eliminate early `return __slice_acc;` into structured single-exit `if-else`
    // DAGs so Lean 4 `AutoProve.autoVerifyAcyclic` proves every acyclic slice!
    let lean_stmts = eliminate_early_returns_l4(&lean_stmts);

    // Strict Anti-Vacuity Bar: require genuine scalar math/guard operations!
    if state.meaningful_ops == 0 || state.kept_stmt_count == 0 {
        return None;
    }

    // Assemble parameter list, collecting unit-enum & NonZero bounds.
    let mut params = Vec::new();
    let mut param_tokens = Vec::new();
    let mut nonzero_params = BTreeSet::new();
    let mut enum_param_bounds = BTreeMap::new();

    if has_receiver && state.used_self_enum {
        let mut_kw = if receiver_mut { "mut " } else { "" };
        let cnt = func
            .impl_type
            .as_deref()
            .and_then(|t| rctx.unit_enum(t))
            .map(|e| e.variants.len());
        if let Some(c) = cnt {
            enum_param_bounds.insert("__self_enum".to_owned(), c);
        }
        param_tokens.push(format!("{mut_kw}__self_enum: u32"));
        params.push(IsolatedParam {
            name: "__self_enum".to_owned(),
            display_name: "self".to_owned(),
            ty: "u32".to_owned(),
            enum_variant_count: cnt,
        });
    }

    for ((root, chain), ty) in &state.projected_fields {
        let pname = projected_field_ident(root, chain);
        let root_ty = state.root_type_name(root);
        let enum_cnt = root_ty.and_then(|rt| rctx.field_chain_enum_count(rt, chain));
        if let Some(c) = enum_cnt {
            enum_param_bounds.insert(pname.clone(), c);
        }
        if root_ty.is_some_and(|rt| rctx.field_chain_is_nonzero(rt, chain)) {
            nonzero_params.insert(pname.clone());
        }
        param_tokens.push(format!("mut {pname}: {}", ty.rust_str()));
        params.push(IsolatedParam {
            name: pname,
            display_name: format!("{root}.{}", chain.join(".")),
            ty: ty.rust_str().to_owned(),
            enum_variant_count: enum_cnt,
        });
    }

    for (some_p, val_p, disp, ty) in state.opt_scalar_proj.values() {
        param_tokens.push(format!("{some_p}: bool"));
        params.push(IsolatedParam {
            name: some_p.clone(),
            display_name: format!("{disp}.is_some()"),
            ty: "bool".to_owned(),
            enum_variant_count: None,
        });
        param_tokens.push(format!("{val_p}: {}", ty.rust_str()));
        params.push(IsolatedParam {
            name: val_p.clone(),
            display_name: format!("{disp}.unwrap()"),
            ty: ty.rust_str().to_owned(),
            enum_variant_count: None,
        });
    }

    for (pname, ty, is_mut, is_nonzero, enum_cnt) in &scalar_params {
        let mut_kw = if *is_mut { "mut " } else { "" };
        if *is_nonzero {
            nonzero_params.insert(pname.clone());
        }
        if let Some(c) = enum_cnt {
            enum_param_bounds.insert(pname.clone(), *c);
        }
        param_tokens.push(format!("{mut_kw}{pname}: {}", ty.rust_str()));
        params.push(IsolatedParam {
            name: pname.clone(),
            display_name: pname.clone(),
            ty: ty.rust_str().to_owned(),
            enum_variant_count: *enum_cnt,
        });
    }

    for proj in state.ext_queries.values() {
        param_tokens.push(format!("{}: {}", proj.param_name, proj.ty.rust_str()));
        params.push(IsolatedParam {
            name: proj.param_name.clone(),
            display_name: proj.display_name.clone(),
            ty: proj.ty.rust_str().to_owned(),
            enum_variant_count: None,
        });
    }

    for (pname, orig_var, ty) in &state.ext_let_bindings {
        param_tokens.push(format!("{pname}: {}", ty.rust_str()));
        params.push(IsolatedParam {
            name: pname.clone(),
            display_name: orig_var.clone(),
            ty: ty.rust_str().to_owned(),
            enum_variant_count: None,
        });
    }

    let mut extra_preconditions: Vec<String> = Vec::new();
    for (sp, np, disp) in state.duration_proj.values() {
        param_tokens.push(format!("{sp}: u64"));
        params.push(IsolatedParam {
            name: sp.clone(),
            display_name: format!("{disp}.secs"),
            ty: "u64".to_owned(),
            enum_variant_count: None,
        });
        param_tokens.push(format!("{np}: u32"));
        params.push(IsolatedParam {
            name: np.clone(),
            display_name: format!("{disp}.nanos"),
            ty: "u32".to_owned(),
            enum_variant_count: None,
        });
        extra_preconditions.push(format!("{np} < 1_000_000_000u32"));
    }

    for (sp, ep, disp, ty) in state.range_proj.values() {
        param_tokens.push(format!("{sp}: {}", ty.rust_str()));
        params.push(IsolatedParam {
            name: sp.clone(),
            display_name: format!("{disp}.start"),
            ty: ty.rust_str().to_owned(),
            enum_variant_count: None,
        });
        param_tokens.push(format!("{ep}: {}", ty.rust_str()));
        params.push(IsolatedParam {
            name: ep.clone(),
            display_name: format!("{disp}.end"),
            ty: ty.rust_str().to_owned(),
            enum_variant_count: None,
        });
    }

    for (hp, vp, disp) in state.map_key_proj.values() {
        param_tokens.push(format!("{hp}: bool"));
        params.push(IsolatedParam {
            name: hp.clone(),
            display_name: format!("{disp}.exists"),
            ty: "bool".to_owned(),
            enum_variant_count: None,
        });
        param_tokens.push(format!("{vp}: usize"));
        params.push(IsolatedParam {
            name: vp.clone(),
            display_name: disp.clone(),
            ty: "usize".to_owned(),
            enum_variant_count: None,
        });
    }

    for adt in state.adt_proj.values() {
        enum_param_bounds.insert(adt.tag_param.clone(), adt.variant_count);
        param_tokens.push(format!("{}: u32", adt.tag_param));
        params.push(IsolatedParam {
            name: adt.tag_param.clone(),
            display_name: format!("{}.tag", adt.display_name),
            ty: "u32".to_owned(),
            enum_variant_count: Some(adt.variant_count),
        });
        for (pid, disp, ty) in adt.payloads.values() {
            param_tokens.push(format!("{pid}: {}", ty.rust_str()));
            params.push(IsolatedParam {
                name: pid.clone(),
                display_name: disp.clone(),
                ty: ty.rust_str().to_owned(),
                enum_variant_count: None,
            });
        }
    }

    // Require at least one input parameter so the slice is parameterized, not constant.
    if params.is_empty() {
        return None;
    }

    let mut resolved_contracts = contract_book.resolve_for_function(
        func,
        &params,
        rctx.repo_idx,
        &state.struct_params,
        &nonzero_params,
        &enum_param_bounds,
    );
    for p in extra_preconditions {
        if !resolved_contracts.preconditions.contains(&p) {
            resolved_contracts.preconditions.push(p);
        }
    }
    let (ag_pre, ag_notes) =
        summaries.propagate_to_params(&params, &state.struct_params, func.impl_type.as_deref());
    for p in ag_pre {
        if !resolved_contracts.preconditions.contains(&p) {
            resolved_contracts.preconditions.push(p);
        }
    }
    resolved_contracts.notes.extend(ag_notes);

    let sanitized_base: String = func
        .qual_name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let isolated_name = format!("__anneal_{id}_{sanitized_base}");
    let param_list = param_tokens.join(", ");

    let inner_lean = quote!({
        let mut __slice_acc: u64 = 0u64;
        #(#lean_stmts)*
        __slice_acc
    })
    .to_string();
    let lean_body = if resolved_contracts.preconditions.is_empty() {
        inner_lean
    } else {
        let guard = resolved_contracts.preconditions.join(" && ");
        format!("{{ if {guard} {inner_lean} else {{ 0u64 }} }}")
    };
    let probe_body = quote!({
        let mut __slice_acc: u64 = 0u64;
        #(#probe_stmts)*
        __slice_acc
    })
    .to_string();

    let fn_source = format!(
        "#[allow(unused_variables, unused_assignments, dead_code, unused_mut, non_snake_case, unreachable_code, clippy::all)]\n\
         pub fn {isolated_name}({param_list}) -> u64 {lean_body}"
    );
    let probe_fn_source = format!(
        "#[allow(unused_variables, unused_assignments, dead_code, unused_mut, non_snake_case, unreachable_code, clippy::all)]\n\
         pub fn {isolated_name}({param_list}) -> u64 {probe_body}"
    );

    // Gather supporting consts, unit-enum discriminants, and assoc consts.
    let mut support_decls = Vec::new();
    let mut needed_consts = BTreeSet::new();
    for hkey in &state.used_inlined_helpers {
        if let Some(h) = inlinable_helpers.get(hkey) {
            needed_consts.extend(h.used_consts.iter().cloned());
        }
    }
    let mut emitted_consts = BTreeSet::new();
    for c in rctx.all_consts() {
        if (source_contains_ident(&fn_source, &c.name)
            || source_contains_ident(&probe_fn_source, &c.name)
            || needed_consts.contains(&c.name))
            && emitted_consts.insert(c.name.clone())
        {
            support_decls.push(format!(
                "#[allow(dead_code, non_upper_case_globals)] const {}: {} = {};",
                c.name,
                c.ty.rust_str(),
                c.expr_src
            ));
        }
    }
    for ename in &state.used_unit_enums {
        if let Some(e) = rctx.unit_enum(ename) {
            for (idx, variant) in e.variants.iter().enumerate() {
                support_decls.push(format!(
                    "#[allow(dead_code, non_upper_case_globals)] const __ANNEAL_ENUM_{}_{}: u32 = {idx}u32;",
                    sanitize_ident_part(ename),
                    sanitize_ident_part(variant),
                ));
            }
        }
    }
    for ac in &state.used_assoc_consts {
        if let Some((owner, cname)) = ac.split_once("::")
            && let Some(s) = rctx.struct_map(owner)
            && let Some(c) = s.assoc_consts.iter().find(|x| x.name == cname)
        {
            support_decls.push(format!(
                "#[allow(dead_code, non_upper_case_globals)] const __ANNEAL_ASSOC_{}_{}: {} = {};",
                sanitize_ident_part(owner),
                sanitize_ident_part(cname),
                c.ty.rust_str(),
                c.expr_src
            ));
        }
    }

    let mut notes = Vec::new();
    if state.has_str_bounds_checks {
        notes.push("string/slice range or split_at bounds checked".to_owned());
    }
    if state.has_await_projection {
        notes.push("async .await result projected symbolically".to_owned());
    }
    if state.has_unwrap_checks {
        notes.push("unwrap/expect panic preconditions modeled".to_owned());
    }
    if state.has_duration_ops {
        notes.push("std::time::Duration projected to (secs, nanos < 1e9)".to_owned());
    }
    if state.has_vec_mut_checks {
        notes.push("Vec remove/insert/split_off/drain bounds checked".to_owned());
    }
    if state.has_map_index_checks {
        notes.push("HashMap/BTreeMap indexing checked against contains_key guard".to_owned());
    }
    if state.has_slice_bounds_checks {
        notes.push("slice/array indexing bounds-checked against projected length".to_owned());
    }
    if state.has_unrolled_loops {
        notes.push("constant-bound loop fully unrolled into acyclic DAG".to_owned());
    }
    if state.has_iter_combinators {
        notes.push("iterator combinator size/reduction checked".to_owned());
    }
    if state.has_adt_match {
        notes.push("data-carrying enum ADT projected to tag + scalar payloads".to_owned());
    }
    if state.has_let_else {
        notes.push("Rust 2024 let-else guard sliced".to_owned());
    }
    if state.has_struct_slice_loop {
        notes.push("struct-slice iteration unrolled over 2 symbolic elements".to_owned());
    }
    if state.is_async {
        notes.push("async fn synchronous scalar logic sliced (await side effects stripped)".to_owned());
    } else if state.has_stripped_effects {
        notes.push("external side-effect statements stripped; scalar math & guards preserved".to_owned());
    } else {
        notes.push("statement-level scalar slice extracted".to_owned());
    }

    Some(IsolatedFunction {
        id,
        crate_name: func.crate_name.clone(),
        rel_path: func.rel_path.clone(),
        line: func.line,
        orig_qual_name: func.qual_name.clone(),
        isolated_name,
        tier: IsolationTier::L4EffectStripped,
        notes,
        params,
        ret_ty: ScalarTy::U64,
        support_decls,
        fn_source,
        probe_fn_source,
        contracts: resolved_contracts,
    })
}

fn block_ends_in_return(stmts: &[Stmt]) -> bool {
    matches!(stmts.last(), Some(Stmt::Expr(Expr::Return(_), _)))
}

fn strip_trailing_return(stmts: &[Stmt]) -> Vec<Stmt> {
    if block_ends_in_return(stmts) {
        eliminate_early_returns_l4(&stmts[..stmts.len() - 1])
    } else {
        eliminate_early_returns_l4(stmts)
    }
}

/// Transform early `return __slice_acc;` statements into structured single-exit
/// `if-else` nesting so Lean 4's `AutoProve.autoVerifyAcyclic` verifies the
/// resulting acyclic MIR without hitting multi-exit CFG rejection.
fn eliminate_early_returns_l4(stmts: &[Stmt]) -> Vec<Stmt> {
    let mut out = Vec::new();
    for (idx, stmt) in stmts.iter().enumerate() {
        match stmt {
            Stmt::Expr(Expr::Return(_), _) => {
                // Early exit: remaining statements in this block are unreachable.
                break;
            }
            Stmt::Expr(Expr::If(eif), _) => {
                let cond = &eif.cond;
                let then_ret = block_ends_in_return(&eif.then_branch.stmts);
                let else_stmts: Option<Vec<Stmt>> =
                    eif.else_branch.as_ref().map(|(_, e)| match e.as_ref() {
                        Expr::Block(eb) => eb.block.stmts.clone(),
                        other => vec![Stmt::Expr(other.clone(), None)],
                    });
                let else_ret = else_stmts
                    .as_deref()
                    .is_some_and(block_ends_in_return);
                let rest = &stmts[idx + 1..];

                if then_ret && else_stmts.is_none() {
                    let then_clean = strip_trailing_return(&eif.then_branch.stmts);
                    let rest_clean = eliminate_early_returns_l4(rest);
                    if then_clean.is_empty() && rest_clean.is_empty() {
                        out.push(syn::parse_quote!(__slice_acc = __slice_acc ^ ((#cond) as u64);));
                    } else if then_clean.is_empty() {
                        out.push(syn::parse_quote!(if !(#cond) { #(#rest_clean)* }));
                    } else if rest_clean.is_empty() {
                        out.push(syn::parse_quote!(if #cond { #(#then_clean)* }));
                    } else {
                        out.push(syn::parse_quote!(if #cond { #(#then_clean)* } else { #(#rest_clean)* }));
                    }
                    break;
                }
                if then_ret && !else_ret {
                    let then_clean = strip_trailing_return(&eif.then_branch.stmts);
                    let mut else_combined = else_stmts.unwrap_or_default();
                    else_combined.extend(rest.iter().cloned());
                    let else_clean = eliminate_early_returns_l4(&else_combined);
                    out.push(syn::parse_quote!(if #cond { #(#then_clean)* } else { #(#else_clean)* }));
                    break;
                }
                if !then_ret && else_ret {
                    let mut then_combined = eif.then_branch.stmts.clone();
                    then_combined.extend(rest.iter().cloned());
                    let then_clean = eliminate_early_returns_l4(&then_combined);
                    let else_clean = strip_trailing_return(else_stmts.as_deref().unwrap_or(&[]));
                    out.push(syn::parse_quote!(if #cond { #(#then_clean)* } else { #(#else_clean)* }));
                    break;
                }
                if then_ret && else_ret {
                    let then_clean = strip_trailing_return(&eif.then_branch.stmts);
                    let else_clean = strip_trailing_return(else_stmts.as_deref().unwrap_or(&[]));
                    out.push(syn::parse_quote!(if #cond { #(#then_clean)* } else { #(#else_clean)* }));
                    break;
                }
                // Neither branch ends in return: still recursively clean inside both branches.
                let then_clean = eliminate_early_returns_l4(&eif.then_branch.stmts);
                if let Some(es) = else_stmts {
                    let else_clean = eliminate_early_returns_l4(&es);
                    out.push(syn::parse_quote!(if #cond { #(#then_clean)* } else { #(#else_clean)* }));
                } else {
                    out.push(syn::parse_quote!(if #cond { #(#then_clean)* }));
                }
            }
            other => out.push(other.clone()),
        }
    }
    out
}
