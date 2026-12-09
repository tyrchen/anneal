// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Zero-dependency contract parsing (`/// @anneal:requires`,
//! `/// @anneal:ensures`, `/// @anneal:invariant`), external JSON contract
//! overlays (`.anneal-scan.json` / `--contracts`), and automatic
//! `Struct::validate(&self)` invariant inference.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

use quote::quote;
use serde::{Deserialize, Serialize};
use syn::{
    BinOp, Expr, Stmt,
    visit_mut::{self, VisitMut},
};

use super::{
    discovery::{DiscoveredFunction, ParsedSourceFile, RepoTypeIndex},
    isolate::{IsolatedParam, extract_field_chain, projected_field_ident},
};

/// External JSON contract overlay schema (`.anneal-scan.json` or `--contracts`).
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(default)]
pub struct ContractOverlayFile {
    /// Per-struct invariant expressions written in `self.<field>` syntax.
    pub struct_invariants: BTreeMap<String, Vec<String>>,
    /// Per-function contracts keyed by qualified name (e.g. `align_up`, `MetalBuffer::slice`).
    pub function_contracts: BTreeMap<String, FunctionContractOverlay>,
}

/// External contract entry for one function.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(default)]
pub struct FunctionContractOverlay {
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
}

/// A single inferred field invariant extracted from `Struct::validate(&self)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct InferredFieldInvariant {
    pub field: String,
    pub op: String,
    pub rhs: String,
    pub source_fn: String,
}

impl InferredFieldInvariant {
    /// Render as a Rust boolean expression targeting `param_ident`.
    pub fn render_for_ident(&self, param_ident: &str) -> String {
        format!("({param_ident} {} {})", self.op, self.rhs)
    }

    /// Human-readable summary (e.g. `self.hidden_size > 0`).
    pub fn display_for(&self, root: &str) -> String {
        format!("{root}.{} {} {}", self.field, self.op, self.rhs)
    }
}

/// Complete repository-wide contract & invariant book.
#[derive(Clone, Debug, Default)]
pub struct ContractBook {
    pub overlay: ContractOverlayFile,
    /// Struct invariants inferred automatically from `fn validate(&self) -> Result<...>`.
    pub inferred_struct_invariants: BTreeMap<String, Vec<InferredFieldInvariant>>,
    pub infer_invariants_enabled: bool,
    pub explicit_contract_count: usize,
}

/// Contracts resolved and bound to a single isolated function's projected parameters.
#[derive(Clone, Debug, Default, Serialize)]
pub struct ResolvedFunctionContracts {
    /// Rust boolean expressions over projected parameter names that guard valid inputs.
    pub preconditions: Vec<String>,
    /// Rust boolean expressions over projected parameter names + `result` verified by prober.
    pub postconditions: Vec<String>,
    /// Human-readable disclosure of every assumed/checked contract or inferred invariant.
    pub notes: Vec<String>,
}

impl ContractBook {
    /// Build a [`ContractBook`] from parsed repository files and an optional
    /// external overlay file (explicit `--contracts` or `<repo>/.anneal-scan.json`).
    pub fn build(
        repo_root: &Path,
        files: &[ParsedSourceFile],
        explicit_overlay_path: Option<&Path>,
        infer_invariants: bool,
    ) -> Result<Self, String> {
        let overlay = load_overlay(repo_root, explicit_overlay_path)?;
        let mut inferred: BTreeMap<String, Vec<InferredFieldInvariant>> = BTreeMap::new();
        if infer_invariants {
            for file in files {
                for func in &file.functions {
                    if func.bare_name == "validate"
                        && let Some(owner) = &func.impl_type
                        && !func.is_trait_impl
                        && func
                            .sig
                            .inputs
                            .iter()
                            .any(|a| matches!(a, syn::FnArg::Receiver(_)))
                    {
                        let found = extract_validate_invariants(owner, func);
                        if !found.is_empty() {
                            let entry = inferred.entry(owner.clone()).or_default();
                            for inv in found {
                                if !entry.contains(&inv) {
                                    entry.push(inv);
                                }
                            }
                        }
                    }
                }
            }
        }

        let mut explicit_count = overlay.function_contracts.len();
        explicit_count += overlay.struct_invariants.values().map(Vec::len).sum::<usize>();
        for file in files {
            for s in file.context.structs.values() {
                explicit_count += s.doc_invariants.len();
            }
            for f in &file.functions {
                explicit_count += f.doc_requires.len() + f.doc_ensures.len();
            }
        }

        Ok(Self {
            overlay,
            inferred_struct_invariants: inferred,
            infer_invariants_enabled: infer_invariants,
            explicit_contract_count: explicit_count,
        })
    }

    /// Total number of automatically inferred struct field invariants.
    pub fn inferred_invariant_count(&self) -> usize {
        self.inferred_struct_invariants
            .values()
            .map(Vec::len)
            .sum()
    }

    /// Resolve all preconditions, postconditions, and transparent disclosure
    /// notes bound to an isolated function's exact projected parameters.
    pub fn resolve_for_function(
        &self,
        func: &DiscoveredFunction,
        params: &[IsolatedParam],
        repo_idx: &RepoTypeIndex,
        struct_params: &BTreeMap<String, String>,
        nonzero_params: &BTreeSet<String>,
        enum_param_bounds: &BTreeMap<String, usize>,
    ) -> ResolvedFunctionContracts {
        let mut out = ResolvedFunctionContracts::default();
        let param_names: BTreeSet<&str> = params.iter().map(|p| p.name.as_str()).collect();
        let mut seen_pre = BTreeSet::new();

        fn push_pre(
            out: &mut ResolvedFunctionContracts,
            seen_pre: &mut BTreeSet<String>,
            expr: String,
            note: Option<String>,
        ) {
            if seen_pre.insert(expr.clone()) {
                out.preconditions.push(expr);
                if let Some(n) = note {
                    out.notes.push(n);
                }
            }
        }

        // 1. Unit-enum domain bounds (`0..NUM_VARIANTS`) — always sound, eliminates impossible discriminants.
        for (pname, &count) in enum_param_bounds {
            if param_names.contains(pname.as_str()) && count > 0 {
                push_pre(&mut out, &mut seen_pre, format!("({pname} < {count}u32)"), None);
            }
        }

        // 2. `NonZero*` parameters & fields (`!= 0`) — guaranteed by Rust's type system.
        for pname in nonzero_params {
            if param_names.contains(pname.as_str()) {
                push_pre(
                    &mut out,
                    &mut seen_pre,
                    format!("({pname} != 0)"),
                    Some(format!("NonZero invariant: {pname} != 0")),
                );
            }
        }

        // 3. Explicit doc-comment `@anneal:requires` and `@anneal:ensures`.
        for raw in &func.doc_requires {
            if let Some(bound) = rewrite_contract_expr(raw, params, false) {
                push_pre(
                    &mut out,
                    &mut seen_pre,
                    bound,
                    Some(format!("@anneal:requires {raw}")),
                );
            }
        }
        for raw in &func.doc_ensures {
            if let Some(bound) = rewrite_contract_expr(raw, params, true) {
                out.postconditions.push(bound);
                out.notes.push(format!("@anneal:ensures {raw}"));
            }
        }

        // 4. External overlay per-function contracts.
        if let Some(fc) = self
            .overlay
            .function_contracts
            .get(&func.qual_name)
            .or_else(|| self.overlay.function_contracts.get(&func.bare_name))
        {
            for raw in &fc.requires {
                if let Some(bound) = rewrite_contract_expr(raw, params, false) {
                    push_pre(
                        &mut out,
                        &mut seen_pre,
                        bound,
                        Some(format!("contract requires: {raw}")),
                    );
                }
            }
            for raw in &fc.ensures {
                if let Some(bound) = rewrite_contract_expr(raw, params, true) {
                    out.postconditions.push(bound);
                    out.notes.push(format!("contract ensures: {raw}"));
                }
            }
        }

        // 5. Struct invariants (explicit `@anneal:invariant`, external overlay,
        //    and auto-inferred `validate(&self)`) — skip on `validate` itself so
        //    we still verify `validate` against arbitrary untrusted inputs!
        if func.bare_name != "validate" {
            let mut target_roots: Vec<(&str, &str)> = Vec::new();
            if let Some(owner) = &func.impl_type {
                target_roots.push(("self", owner.as_str()));
            }
            for (pname, sname) in struct_params {
                target_roots.push((pname.as_str(), sname.as_str()));
            }

            for (root, sname) in target_roots {
                // 5a. Explicit `@anneal:invariant` & overlay struct invariants
                let mut raw_invs: Vec<String> = Vec::new();
                if let Some(smap) = repo_idx.structs.get(sname) {
                    raw_invs.extend(smap.doc_invariants.iter().cloned());
                }
                if let Some(ov_invs) = self.overlay.struct_invariants.get(sname) {
                    raw_invs.extend(ov_invs.iter().cloned());
                }
                for raw in raw_invs {
                    let rerooted = if root == "self" {
                        raw.clone()
                    } else {
                        raw.replace("self.", &format!("{root}."))
                    };
                    if let Some(bound) = rewrite_contract_expr(&rerooted, params, false) {
                        push_pre(
                            &mut out,
                            &mut seen_pre,
                            bound,
                            Some(format!("invariant({sname}): {raw}")),
                        );
                    }
                }

                // 5b. Auto-inferred invariants from `Struct::validate(&self)`
                if self.infer_invariants_enabled
                    && let Some(invs) = self.inferred_struct_invariants.get(sname)
                {
                    for inv in invs {
                        let proj_ident = projected_field_ident(root, std::slice::from_ref(&inv.field));
                        if param_names.contains(proj_ident.as_str()) {
                            push_pre(
                                &mut out,
                                &mut seen_pre,
                                inv.render_for_ident(&proj_ident),
                                Some(format!(
                                    "inferred({}): {}",
                                    inv.source_fn,
                                    inv.display_for(root)
                                )),
                            );
                        }
                    }
                }
            }
        }

        out
    }
}

fn load_overlay(
    repo_root: &Path,
    explicit_path: Option<&Path>,
) -> Result<ContractOverlayFile, String> {
    let path = match explicit_path {
        Some(p) => Some(p.to_path_buf()),
        None => {
            let default_json = repo_root.join(".anneal-scan.json");
            if default_json.is_file() {
                Some(default_json)
            } else {
                None
            }
        }
    };
    let Some(p) = path else {
        return Ok(ContractOverlayFile::default());
    };
    let text = fs::read_to_string(&p)
        .map_err(|e| format!("cannot read contracts file {}: {e}", p.display()))?;
    serde_json::from_str::<ContractOverlayFile>(&text)
        .map_err(|e| format!("invalid JSON in contracts file {}: {e}", p.display()))
}

/// Parse `fn validate(&self) -> Result<...>` guards of the form
/// `if self.field <= 0 || self.other > 128 { return Err(...); }`
/// into sound negated field invariants (`self.field > 0`, `self.other <= 128`).
fn extract_validate_invariants(
    owner: &str,
    func: &DiscoveredFunction,
) -> Vec<InferredFieldInvariant> {
    let mut out = Vec::new();
    let source_fn = format!("{owner}::validate");
    for stmt in &func.block.stmts {
        if let Stmt::Expr(Expr::If(eif), _) = stmt
            && eif.else_branch.is_none()
            && is_err_return_block(&eif.then_branch)
        {
            collect_negated_disjuncts(&eif.cond, &source_fn, &mut out);
        }
    }
    out
}

fn is_err_return_block(block: &syn::Block) -> bool {
    let Some(Stmt::Expr(Expr::Return(eret), _)) = block.stmts.last() else {
        return false;
    };
    let Some(val) = &eret.expr else {
        return false;
    };
    if let Expr::Call(call) = val.as_ref()
        && let Expr::Path(ep) = call.func.as_ref()
        && ep
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "Err")
    {
        return true;
    }
    false
}

/// Because `if (A || B) { return Err(...); }` guarantees `!(A || B) == (!A && !B)`,
/// each simple comparison disjunct yields an independent valid-state invariant!
fn collect_negated_disjuncts(
    expr: &Expr,
    source_fn: &str,
    out: &mut Vec<InferredFieldInvariant>,
) {
    match expr {
        Expr::Paren(p) => collect_negated_disjuncts(&p.expr, source_fn, out),
        Expr::Binary(b) if matches!(b.op, BinOp::Or(_)) => {
            collect_negated_disjuncts(&b.left, source_fn, out);
            collect_negated_disjuncts(&b.right, source_fn, out);
        }
        Expr::Binary(b) => {
            let negated_op = match b.op {
                BinOp::Le(_) => ">",
                BinOp::Lt(_) => ">=",
                BinOp::Ge(_) => "<",
                BinOp::Gt(_) => "<=",
                BinOp::Eq(_) => "!=",
                BinOp::Ne(_) => "==",
                _ => return,
            };
            if let Some((root, chain)) = extract_field_chain(&b.left)
                && root == "self"
                && chain.len() == 1
                && is_pure_const_int_expr(&b.right)
            {
                let rhs = &b.right;
                out.push(InferredFieldInvariant {
                    field: chain[0].clone(),
                    op: negated_op.to_owned(),
                    rhs: quote!(#rhs).to_string(),
                    source_fn: source_fn.to_owned(),
                });
            }
        }
        _ => {}
    }
}

fn is_pure_const_int_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(l) => matches!(l.lit, syn::Lit::Int(_)),
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => is_pure_const_int_expr(&u.expr),
        Expr::Paren(p) => is_pure_const_int_expr(&p.expr),
        Expr::Binary(b)
            if matches!(
                b.op,
                BinOp::Add(_) | BinOp::Sub(_) | BinOp::Mul(_) | BinOp::Shl(_)
            ) =>
        {
            is_pure_const_int_expr(&b.left) && is_pure_const_int_expr(&b.right)
        }
        _ => false,
    }
}

/// Rewrite a user-supplied contract expression (e.g. `self.len_bytes > 0 && idx < data.len()`)
/// so `self.<field>`, `<param>.<field>`, and `<slice>.len()` map to the exact
/// projected parameter identifiers of the isolated function.
/// Returns `None` if the expression fails to parse or references an unknown identifier.
fn rewrite_contract_expr(
    raw: &str,
    params: &[IsolatedParam],
    allow_result: bool,
) -> Option<String> {
    let mut expr: Expr = syn::parse_str(raw).ok()?;
    let mut display_to_name: BTreeMap<String, String> = BTreeMap::new();
    let mut known_names: BTreeSet<String> = BTreeSet::new();
    for p in params {
        known_names.insert(p.name.clone());
        let compact = p
            .display_name
            .chars()
            .filter(|c| !c.is_whitespace())
            .collect::<String>();
        display_to_name.insert(compact, p.name.clone());
        display_to_name.insert(p.name.clone(), p.name.clone());
    }
    if allow_result {
        known_names.insert("result".to_owned());
    }

    struct ContractRewriter<'a> {
        display_to_name: &'a BTreeMap<String, String>,
        known_names: &'a BTreeSet<String>,
        unknown_ident: bool,
    }

    impl VisitMut for ContractRewriter<'_> {
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            let compact: String = quote!(#expr)
                .to_string()
                .chars()
                .filter(|c| !c.is_whitespace())
                .collect();
            if let Some(mapped) = self.display_to_name.get(&compact) {
                let id = syn::Ident::new(mapped, proc_macro2::Span::call_site());
                *expr = syn::parse_quote!(#id);
                return;
            }
            if let Expr::Field(_) = expr
                && let Some((root, chain)) = extract_field_chain(expr)
                && !chain.is_empty()
            {
                let proj = projected_field_ident(&root, &chain);
                if self.known_names.contains(&proj) {
                    let id = syn::Ident::new(&proj, proc_macro2::Span::call_site());
                    *expr = syn::parse_quote!(#id);
                    return;
                }
                self.unknown_ident = true;
                return;
            }
            if let Expr::Path(ep) = expr
                && ep.qself.is_none()
                && ep.path.segments.len() == 1
            {
                let name = ep.path.segments[0].ident.to_string();
                if !self.known_names.contains(&name)
                    && !matches!(name.as_str(), "true" | "false")
                {
                    self.unknown_ident = true;
                    return;
                }
            }
            visit_mut::visit_expr_mut(self, expr);
        }
    }

    let mut rw = ContractRewriter {
        display_to_name: &display_to_name,
        known_names: &known_names,
        unknown_ident: false,
    };
    rw.visit_expr_mut(&mut expr);
    if rw.unknown_ident {
        return None;
    }
    Some(format!("({})", quote!(#expr)))
}
