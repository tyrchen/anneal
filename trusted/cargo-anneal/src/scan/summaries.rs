// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Assume-Guarantee inter-procedural contract summary book.
//!
//! When caller `A` calls callee `B` across module boundaries and `B` is
//! projected as a symbolic external scalar query (`__ext_k`), this module
//! propagates `B`'s declared `@anneal:ensures` postconditions (and sound
//! structural range summaries such as `.max(K)` / `.clamp(lo, hi)` /
//! `NonZero*::get`) into `A`'s preconditions as transparently disclosed
//! `assume-guarantee:` assumptions.

use std::collections::BTreeMap;

use syn::{Expr, Lit, Stmt};

use super::{
    contracts::ContractBook,
    discovery::{DiscoveredFunction, ParsedSourceFile},
    isolate::IsolatedParam,
};

/// One summary postcondition predicate written in terms of `result` (e.g. `result > 0`).
#[derive(Clone, Debug)]
pub struct CalleeSummary {
    pub callee_name: String,
    pub result_predicates: Vec<String>,
}

/// Workspace-wide inter-procedural Assume-Guarantee summary catalog.
#[derive(Clone, Debug, Default)]
pub struct FunctionSummaryBook {
    /// Keyed by qualified name (`Type::method` or `fn_name`) AND bare method name when unambiguous.
    by_qual: BTreeMap<String, CalleeSummary>,
    by_bare: BTreeMap<String, CalleeSummary>,
}

impl FunctionSummaryBook {
    /// Build workspace summaries from explicit `@anneal:ensures` contracts,
    /// `.anneal-scan.json` overlays, and sound structural return-range patterns.
    pub fn build(files: &[ParsedSourceFile], contracts: &ContractBook) -> Self {
        let mut book = Self::default();
        let mut bare_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut bare_entries: Vec<(String, CalleeSummary)> = Vec::new();

        for file in files {
            if file.parse_error.is_some() {
                continue;
            }
            for func in &file.functions {
                let mut preds: Vec<String> = Vec::new();

                // 1. Explicit `@anneal:ensures` that constrain `result` directly (no free caller args).
                for ens in &func.doc_ensures {
                    if is_self_contained_result_pred(ens) && !preds.contains(ens) {
                        preds.push(ens.clone());
                    }
                }
                if let Some(ov) = contracts.overlay.function_contracts.get(&func.qual_name) {
                    for ens in &ov.ensures {
                        if is_self_contained_result_pred(ens) && !preds.contains(ens) {
                            preds.push(ens.clone());
                        }
                    }
                }

                // 2. Sound structural return-range inference (e.g. `expr.max(1)` -> `result >= 1`,
                // `expr.clamp(lo, hi)` -> `result >= lo && result <= hi`).
                for derived in infer_structural_return_preds(func) {
                    if !preds.contains(&derived) {
                        preds.push(derived);
                    }
                }

                if preds.is_empty() {
                    continue;
                }
                let summary = CalleeSummary {
                    callee_name: func.qual_name.clone(),
                    result_predicates: preds,
                };
                book.by_qual.insert(func.qual_name.clone(), summary.clone());
                if let Some(owner) = &func.impl_type {
                    book.by_qual
                        .insert(format!("{owner}::{}", func.bare_name), summary.clone());
                }
                *bare_counts.entry(func.bare_name.clone()).or_insert(0) += 1;
                bare_entries.push((func.bare_name.clone(), summary));
            }
        }

        for (bare, summary) in bare_entries {
            if bare_counts.get(&bare).copied() == Some(1) {
                book.by_bare.insert(bare, summary);
            }
        }

        book
    }

    /// Return the total number of functions with at least one propagated summary.
    pub fn summary_count(&self) -> usize {
        self.by_qual.len()
    }

    /// Look up Assume-Guarantee preconditions for a projected parameter list
    /// (matching `__ext_*` parameters whose `display_name` is a method/function call).
    /// Returns `(preconditions, disclosure_notes)`.
    pub fn propagate_to_params(
        &self,
        params: &[IsolatedParam],
        struct_params: &BTreeMap<String, String>,
        impl_type: Option<&str>,
    ) -> (Vec<String>, Vec<String>) {
        let mut preconds = Vec::new();
        let mut notes = Vec::new();

        for p in params {
            if !p.name.starts_with("__ext_") {
                continue;
            }
            let Some(summary) = self.match_display_call(&p.display_name, struct_params, impl_type)
            else {
                continue;
            };
            for pred in &summary.result_predicates {
                let bound = substitute_result_ident(pred, &p.name);
                if !preconds.contains(&bound) {
                    preconds.push(bound);
                    notes.push(format!(
                        "assume-guarantee: {} => {} (for {})",
                        summary.callee_name, pred, p.display_name
                    ));
                }
            }
        }

        (preconds, notes)
    }

    fn match_display_call(
        &self,
        display: &str,
        struct_params: &BTreeMap<String, String>,
        impl_type: Option<&str>,
    ) -> Option<&CalleeSummary> {
        let trimmed = display.trim();
        let paren_pos = trimmed.find('(')?;
        let before = trimmed[..paren_pos].trim();

        // Case 1: Method call `<recv>.<method>()`
        if let Some((recv, method)) = before.rsplit_once('.') {
            let recv = recv.trim();
            let method = method.trim();
            let owner = if recv == "self" {
                impl_type
            } else {
                struct_params.get(recv).map(String::as_str)
            };
            if let Some(ty) = owner
                && let Some(s) = self.by_qual.get(&format!("{ty}::{method}"))
            {
                return Some(s);
            }
            return self.by_bare.get(method);
        }

        // Case 2: Free or associated function call `Type::func()` or `func()`
        if let Some(s) = self.by_qual.get(before) {
            return Some(s);
        }
        let bare = before.rsplit("::").next().unwrap_or(before);
        self.by_bare.get(bare)
    }
}

/// Check whether an `@anneal:ensures` expression mentions `result` and ONLY
/// integer/bool literals (no callee parameter names that would be unbound at call sites).
fn is_self_contained_result_pred(src: &str) -> bool {
    let Ok(expr) = syn::parse_str::<Expr>(src) else {
        return false;
    };
    struct Checker {
        saw_result: bool,
        ok: bool,
    }
    impl<'ast> syn::visit::Visit<'ast> for Checker {
        fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
            if node.qself.is_none() && node.path.segments.len() == 1 {
                let id = node.path.segments[0].ident.to_string();
                if id == "result" {
                    self.saw_result = true;
                } else {
                    self.ok = false;
                }
            } else if node.qself.is_none() && node.path.segments.len() == 2 {
                // Allow `usize::MAX`, `u32::MIN`, etc.
                let last = node.path.segments[1].ident.to_string();
                if !matches!(last.as_str(), "MIN" | "MAX" | "BITS") {
                    self.ok = false;
                }
            } else {
                self.ok = false;
            }
        }
    }
    let mut chk = Checker {
        saw_result: false,
        ok: true,
    };
    syn::visit::visit_expr(&mut chk, &expr);
    chk.ok && chk.saw_result
}

/// Derive sound constant return-range postconditions from tail `.max(K)` or
/// `.clamp(LO, HI)` expressions in pure functions.
fn infer_structural_return_preds(func: &DiscoveredFunction) -> Vec<String> {
    if func.is_async || func.is_unsafe {
        return Vec::new();
    }
    let Some(Stmt::Expr(tail, None)) = func.block.stmts.last() else {
        return Vec::new();
    };
    let mut out = Vec::new();
    if let Expr::MethodCall(mc) = tail {
        let m = mc.method.to_string();
        if m == "max"
            && mc.args.len() == 1
            && let Some(lit_str) = positive_int_lit_str(&mc.args[0])
        {
            out.push(format!("result >= {lit_str}"));
        } else if m == "clamp"
            && mc.args.len() == 2
            && let (Some(lo_str), Some(hi_str)) =
                (int_lit_str(&mc.args[0]), int_lit_str(&mc.args[1]))
        {
            out.push(format!("result >= {lo_str} && result <= {hi_str}"));
        }
    }
    out
}

fn positive_int_lit_str(expr: &Expr) -> Option<String> {
    if let Expr::Lit(el) = expr
        && let Lit::Int(li) = &el.lit
        && li.base10_parse::<u128>().ok().is_some_and(|v| v > 0)
    {
        return Some(li.to_string());
    }
    None
}

fn int_lit_str(expr: &Expr) -> Option<String> {
    if let Expr::Lit(el) = expr
        && let Lit::Int(li) = &el.lit
    {
        return Some(li.to_string());
    }
    None
}

fn substitute_result_ident(pred: &str, param_name: &str) -> String {
    let mut out = String::with_capacity(pred.len() + 16);
    let mut tok = String::new();
    for ch in pred.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            tok.push(ch);
        } else {
            if tok == "result" {
                out.push_str(param_name);
            } else {
                out.push_str(&tok);
            }
            tok.clear();
            out.push(ch);
        }
    }
    if tok == "result" {
        out.push_str(param_name);
    } else {
        out.push_str(&tok);
    }
    format!("({out})")
}
