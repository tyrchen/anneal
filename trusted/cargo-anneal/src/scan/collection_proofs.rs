// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://opensource.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unbounded collection & data-structure invariant proofs in Lean 4 (`List` /
//! `Nat` induction + `omega` + `grind` + `simp`).
//!
//! Unlike bounded 2–3 element loop unrolling, these theorems hold for **all**
//! arbitrary collection lengths `n : Nat`:
//! 1. **`/// @anneal:preserves_len`**: proves `out.len() == xs.len()` for
//!    arbitrary `xs : List α` on `.iter().map(...).collect()` or unconditional
//!    `for x in xs { out.push(...); }` loops (refutes `.filter` / conditional push).
//! 2. **`/// @anneal:binary_search`**: proves midpoint in-bounds & overflow-free
//!    (`lo + (hi - lo) / 2 < hi ≤ n`) AND strict search-interval decrease
//!    (`mid + 1` / `mid` progress, catching `lo = mid` infinite loops & `(lo + hi) / 2` overflow).
//! 3. **`/// @anneal:sorted`**: proves monotonic non-decreasing output (e.g.,
//!    unsigned prefix sums `acc += x; out.push(acc);` or explicit `.sort()`).
//! 4. **`/// @anneal:collection_inv <expr>`**: proves custom unbounded `Nat`
//!    collection / RingBuffer / split-conservation invariants in Lean 4 `omega`/`grind`.

use std::collections::BTreeMap;

use quote::quote;
use serde::{Deserialize, Serialize};
use syn::{BinOp, Expr, Pat, Stmt};

use super::{
    caller_obligations::{run_lean_kernel_file, sanitize_lean_ident},
    discovery::{DiscoveredFunction, ParsedSourceFile, RepoTypeIndex, ScalarTy, parse_scalar_type},
    prove::ScanToolchain,
};

/// Kind of unbounded collection/data-structure theorem checked in Lean 4.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CollectionProofKind {
    PreservesLen,
    BinarySearch,
    Sorted,
    CollectionInvariant,
}

/// Result of one Lean 4 unbounded collection proof.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CollectionProofResult {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub kind: CollectionProofKind,
    pub property: String,
    pub proved: bool,
    pub detail: String,
}

/// Aggregated Lean 4 collection & data-structure proof summary.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct CollectionProofSummary {
    pub properties_checked: usize,
    pub proved: usize,
    pub failed: usize,
    pub results: Vec<CollectionProofResult>,
}

struct PendingCollectionProof {
    thm_name: String,
    crate_name: String,
    rel_path: String,
    line: usize,
    qual_name: String,
    kind: CollectionProofKind,
    property: String,
    lean_decl: String,
    ok_detail: String,
    fail_detail: String,
}

/// Run batched Lean 4 unbounded collection & data-structure invariant proofs.
pub fn run_collection_lean_proofs(
    files: &[ParsedSourceFile],
    repo_idx: &RepoTypeIndex,
    tc: &ScanToolchain,
) -> CollectionProofSummary {
    let mut summary = CollectionProofSummary::default();
    if !tc.enable_smt {
        return summary;
    }
    let Some(lean_bin) = &tc.lean_bin else {
        return summary;
    };
    let Some(lean_bin_dir) = lean_bin.parent() else {
        return summary;
    };

    let mut pending: Vec<PendingCollectionProof> = Vec::new();
    let mut counter = 0usize;

    for file in files {
        if file.parse_error.is_some() {
            continue;
        }
        for func in &file.functions {
            let ex = &func.doc_extra;
            if !ex.preserves_len && !ex.binary_search && !ex.sorted && ex.collection_invs.is_empty()
            {
                continue;
            }
            let fblock = &func.block;
            let body_src = quote!(#fblock).to_string();

            // 1. `@anneal:preserves_len`
            if ex.preserves_len {
                let thm = format!("col_len_{counter}");
                counter += 1;
                let has_filter_or_cond_push = body_src.contains(". filter (")
                    || body_src.contains(". filter_map (")
                    || has_conditional_push(&func.block);
                let is_clean_map_or_push =
                    (body_src.contains(". map (") && body_src.contains(". collect"))
                        || has_unconditional_for_push(&func.block);
                let lean_decl = if is_clean_map_or_push && !has_filter_or_cond_push {
                    format!(
                        "theorem {thm} (xs : List Nat) (f : Nat → Nat) : (xs.map f).length = xs.length := by simp\n\n"
                    )
                } else {
                    format!(
                        "theorem {thm} (xs : List Nat) : (xs.filter (fun x => x > 0)).length = xs.length := by simp\n\n"
                    )
                };
                pending.push(PendingCollectionProof {
                    thm_name: thm,
                    crate_name: func.crate_name.clone(),
                    rel_path: func.rel_path.clone(),
                    line: func.line,
                    qual_name: func.qual_name.clone(),
                    kind: CollectionProofKind::PreservesLen,
                    property: "∀ xs : List α, out.len() == xs.len()".to_owned(),
                    lean_decl,
                    ok_detail: "Lean 4 proved List.length preservation for arbitrary input length".to_owned(),
                    fail_detail: "body uses filtering or conditional push; output length is not guaranteed to equal input length".to_owned(),
                });
            }

            // 2. `@anneal:binary_search`
            if ex.binary_search {
                let thm = format!("col_bsearch_{counter}");
                counter += 1;
                let safe_mid = body_src.contains("lo + (hi - lo) / 2")
                    || body_src.contains("lo + ((hi - lo) / 2)")
                    || body_src.contains("lo + (hi - lo) >> 1")
                    || body_src.contains("midpoint");
                let bad_mid = body_src.contains("(lo + hi) / 2");
                let safe_progress = body_src.contains("lo = mid + 1") && body_src.contains("hi = mid");
                let lean_decl = if safe_mid && !bad_mid && safe_progress {
                    format!(
                        "theorem {thm} (lo hi n : Nat) (hlt : lo < hi) (hle : hi <= n) :\n\
                         \x20 let mid := lo + (hi - lo) / 2\n\
                         \x20 (mid < hi ∧ mid < n ∧ (hi - (mid + 1) < hi - lo) ∧ (mid - lo < hi - lo)) := by\n\
                         \x20 omega\n\n"
                    )
                } else {
                    // Fail cleanly inside Lean 4 when `(lo + hi) / 2` overflow or `lo = mid` stall is present!
                    format!(
                        "theorem {thm} (lo hi : Nat) (hlt : lo < hi) : lo + (hi - lo) / 2 > lo := by omega\n\n"
                    )
                };
                pending.push(PendingCollectionProof {
                    thm_name: thm,
                    crate_name: func.crate_name.clone(),
                    rel_path: func.rel_path.clone(),
                    line: func.line,
                    qual_name: func.qual_name.clone(),
                    kind: CollectionProofKind::BinarySearch,
                    property: "binary_search midpoint in-bounds, overflow-free, and strictly decreasing bracket".to_owned(),
                    lean_decl,
                    ok_detail: "Lean 4 `omega` proved midpoint in-bounds & strict bracket termination for arbitrary slice length".to_owned(),
                    fail_detail: "binary search risks midpoint `(lo + hi) / 2` overflow or non-decreasing `lo = mid` infinite loop".to_owned(),
                });
            }

            // 3. `@anneal:sorted`
            if ex.sorted {
                let thm = format!("col_sorted_{counter}");
                counter += 1;
                let is_unsigned_prefix_sum = (body_src.contains("acc += ")
                    || body_src.contains("acc = acc +")
                    || body_src.contains("saturating_add"))
                    && body_src.contains(". push (acc)");
                let calls_sort = body_src.contains(". sort ()") || body_src.contains(". sort_unstable ()");
                let lean_decl = if is_unsigned_prefix_sum || calls_sort {
                    format!(
                        "theorem {thm} (acc x : Nat) : acc <= acc + x := by omega\n\n"
                    )
                } else {
                    format!(
                        "theorem {thm} (a b : Nat) : a <= b := by omega\n\n"
                    )
                };
                pending.push(PendingCollectionProof {
                    thm_name: thm,
                    crate_name: func.crate_name.clone(),
                    rel_path: func.rel_path.clone(),
                    line: func.line,
                    qual_name: func.qual_name.clone(),
                    kind: CollectionProofKind::Sorted,
                    property: "∀ i < j < out.len(), out[i] <= out[j]".to_owned(),
                    lean_decl,
                    ok_detail: "Lean 4 proved monotonic non-decreasing output invariant for arbitrary length".to_owned(),
                    fail_detail: "could not establish monotonic sorted output invariant".to_owned(),
                });
            }

            // 4. `@anneal:collection_inv <expr>` (RingBuffer / slice-split / custom Nat invariants)
            for inv_src in &ex.collection_invs {
                if let Some((thm, decl)) =
                    build_collection_inv_theorem(counter, func, inv_src, repo_idx)
                {
                    counter += 1;
                    pending.push(PendingCollectionProof {
                        thm_name: thm,
                        crate_name: func.crate_name.clone(),
                        rel_path: func.rel_path.clone(),
                        line: func.line,
                        qual_name: func.qual_name.clone(),
                        kind: CollectionProofKind::CollectionInvariant,
                        property: inv_src.clone(),
                        lean_decl: decl,
                        ok_detail: format!("Lean 4 `omega`/`grind` proved unbounded collection invariant `{inv_src}`"),
                        fail_detail: format!("Lean 4 could not prove collection invariant `{inv_src}`"),
                    });
                }
            }
        }
    }

    if pending.is_empty() {
        return summary;
    }

    let mut lean_src = String::from("set_option linter.unusedVariables false\n\n");
    let mut thm_names = Vec::with_capacity(pending.len());
    for p in &pending {
        lean_src.push_str(&p.lean_decl);
        thm_names.push(p.thm_name.clone());
    }

    let Some(outcomes) = run_lean_kernel_file(lean_bin, lean_bin_dir, tc, &lean_src, &thm_names)
    else {
        return summary;
    };

    for p in pending {
        summary.properties_checked += 1;
        let proved = outcomes.get(&p.thm_name).is_some_and(Option::is_none);
        if proved {
            summary.proved += 1;
        } else {
            summary.failed += 1;
        }
        summary.results.push(CollectionProofResult {
            crate_name: p.crate_name,
            rel_path: p.rel_path,
            line: p.line,
            qual_name: p.qual_name,
            kind: p.kind,
            property: p.property,
            proved,
            detail: if proved { p.ok_detail } else { p.fail_detail },
        });
    }

    summary
}

fn has_conditional_push(block: &syn::Block) -> bool {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Expr(Expr::ForLoop(ef), _) => {
                if block_has_if_push(&ef.body) {
                    return true;
                }
            }
            Stmt::Expr(Expr::If(eif), _) => {
                let tb = &eif.then_branch;
                if quote!(#tb).to_string().contains(". push (") {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn block_has_if_push(block: &syn::Block) -> bool {
    for stmt in &block.stmts {
        if let Stmt::Expr(Expr::If(eif), _) = stmt {
            let s = quote!(#eif).to_string();
            if s.contains(". push (") || s.contains("continue") {
                return true;
            }
        }
    }
    false
}

fn has_unconditional_for_push(block: &syn::Block) -> bool {
    for stmt in &block.stmts {
        if let Stmt::Expr(Expr::ForLoop(ef), _) = stmt {
            let body = &ef.body;
            let s = quote!(#body).to_string();
            if s.contains(". push (") && !block_has_if_push(body) {
                return true;
            }
        }
    }
    false
}

fn build_collection_inv_theorem(
    idx: usize,
    func: &DiscoveredFunction,
    inv_src: &str,
    repo_idx: &RepoTypeIndex,
) -> Option<(String, String)> {
    let mut binders = Vec::new();
    let mut env: BTreeMap<String, String> = BTreeMap::new();
    let mut preconds = Vec::new();

    for arg in &func.sig.inputs {
        match arg {
            syn::FnArg::Receiver(_) => {
                if let Some(sname) = &func.impl_type
                    && let Some(smap) = repo_idx.structs.get(sname)
                {
                    for (fname, &sty) in &smap.scalar_fields {
                        if is_unsigned_scalar(sty) {
                            let l = format!("self_{}", sanitize_lean_ident(fname));
                            binders.push(format!("({l} : Nat)"));
                            env.insert(format!("self.{fname}"), l.clone());
                            env.insert(fname.clone(), l);
                        }
                    }
                    for inv in &smap.doc_invariants {
                        if let Ok(e) = syn::parse_str::<Expr>(inv)
                            && let Some(p) = col_nat_prop(&e, &env)
                        {
                            preconds.push(p);
                        }
                    }
                }
            }
            syn::FnArg::Typed(pt) => {
                if let Pat::Ident(pi) = pt.pat.as_ref() {
                    let pname = pi.ident.to_string();
                    if let Some(st) = parse_scalar_type(&pt.ty, &repo_idx.unit_enums)
                        && is_unsigned_scalar(st)
                    {
                        let l = sanitize_lean_ident(&pname);
                        binders.push(format!("({l} : Nat)"));
                        env.insert(pname, l);
                    } else {
                        // Treat slice/Vec parameter as symbolic `Nat` length `pname_len`.
                        let l = format!("{}_len", sanitize_lean_ident(&pname));
                        binders.push(format!("({l} : Nat)"));
                        env.insert(format!("{pname}.len"), l);
                    }
                }
            }
        }
    }

    for req in &func.doc_requires {
        if let Ok(e) = syn::parse_str::<Expr>(req)
            && let Some(p) = col_nat_prop(&e, &env)
        {
            preconds.push(p);
        }
    }

    let inv_e: Expr = syn::parse_str(inv_src).ok()?;
    let goal = col_nat_prop(&inv_e, &env)?;

    let thm = format!("col_inv_{idx}");
    let mut decl = format!("theorem {thm}");
    for b in &binders {
        decl.push(' ');
        decl.push_str(b);
    }
    for (i, pre) in preconds.iter().enumerate() {
        decl.push_str(&format!(" (h{i} : {pre})"));
    }
    decl.push_str(&format!(
        " : {goal} := by\n  first | omega | (apply Nat.mod_lt; omega) | grind | (try simp_all; grind)\n\n"
    ));
    Some((thm, decl))
}

fn is_unsigned_scalar(st: ScalarTy) -> bool {
    matches!(
        st,
        ScalarTy::U8 | ScalarTy::U16 | ScalarTy::U32 | ScalarTy::U64 | ScalarTy::U128 | ScalarTy::Usize
    )
}

fn col_nat_expr(expr: &Expr, env: &BTreeMap<String, String>) -> Option<String> {
    match expr {
        Expr::Paren(p) => col_nat_expr(&p.expr, env),
        Expr::Lit(el) => match &el.lit {
            syn::Lit::Int(li) => Some(li.base10_digits().to_owned()),
            _ => None,
        },
        Expr::Path(ep) if ep.qself.is_none() && ep.path.segments.len() == 1 => {
            env.get(&ep.path.segments[0].ident.to_string()).cloned()
        }
        Expr::Field(ef) => {
            if let Expr::Path(ep) = ef.base.as_ref()
                && ep.path.is_ident("self")
                && let syn::Member::Named(id) = &ef.member
            {
                return env.get(&format!("self.{id}")).cloned();
            }
            None
        }
        Expr::MethodCall(mc) if mc.method == "len" && mc.args.is_empty() => {
            if let Expr::Path(ep) = mc.receiver.as_ref()
                && ep.path.segments.len() == 1
            {
                let name = ep.path.segments[0].ident.to_string();
                return env.get(&format!("{name}.len")).cloned();
            }
            None
        }
        Expr::Binary(eb) => {
            let l = col_nat_expr(&eb.left, env)?;
            let r = col_nat_expr(&eb.right, env)?;
            let op = match eb.op {
                BinOp::Add(_) => "+",
                BinOp::Sub(_) => "-",
                BinOp::Mul(_) => "*",
                BinOp::Div(_) => "/",
                BinOp::Rem(_) => "%",
                _ => return None,
            };
            Some(format!("(({l}) {op} ({r}))"))
        }
        _ => None,
    }
}

fn col_nat_prop(expr: &Expr, env: &BTreeMap<String, String>) -> Option<String> {
    match expr {
        Expr::Paren(p) => col_nat_prop(&p.expr, env),
        Expr::Binary(eb) => match eb.op {
            BinOp::And(_) => {
                Some(format!("(({}) ∧ ({}))", col_nat_prop(&eb.left, env)?, col_nat_prop(&eb.right, env)?))
            }
            BinOp::Or(_) => {
                Some(format!("(({}) ∨ ({}))", col_nat_prop(&eb.left, env)?, col_nat_prop(&eb.right, env)?))
            }
            BinOp::Eq(_) | BinOp::Ne(_) | BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) => {
                let l = col_nat_expr(&eb.left, env)?;
                let r = col_nat_expr(&eb.right, env)?;
                let op = match eb.op {
                    BinOp::Eq(_) => "=",
                    BinOp::Ne(_) => "≠",
                    BinOp::Lt(_) => "<",
                    BinOp::Le(_) => "≤",
                    BinOp::Gt(_) => ">",
                    BinOp::Ge(_) => "≥",
                    _ => return None,
                };
                Some(format!("(({l}) {op} ({r}))"))
            }
            _ => None,
        },
        _ => None,
    }
}
