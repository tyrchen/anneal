// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://opensource.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Relational & algebraic hyperproperty verification via Lean 4 `bv_decide`.
//!
//! Proves multi-invocation and cross-function mathematical properties across
//! the entire $2^W$ bitvector domain with zero runtime overhead:
//! 1. **Bit-for-bit Equivalence (`/// @anneal:equiv <other_fn>`)**:
//!    `∀ x, requires(x) ⇒ f(x) == other_fn(x)`
//! 2. **Idempotency (`/// @anneal:idempotent`)**:
//!    `∀ x, requires(x) ⇒ f(f(x)) == f(x)` (or 2-arg `f(f(s, req), req) == f(s, req)`)
//! 3. **Codec Round-Trip (`/// @anneal:roundtrip <inverse_fn>`)**:
//!    `∀ x, requires(x) ⇒ inverse_fn(f(x)) == x`
//! 4. **Monotonicity (`/// @anneal:monotonic`)**:
//!    `∀ x y, requires(x) ∧ requires(y) ∧ x <= y ⇒ f(x) <= f(y)`

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};
use syn::{Expr, Pat, ReturnType, Stmt};

use super::{
    caller_obligations::{
        BvTheoremOutcome, BvTheoremSpec, BvTy, BvVal, eval_bv_expr, run_batched_bv_theorems,
        sanitize_lean_ident,
    },
    discovery::{
        DiscoveredFunction, ParsedSourceFile, RepoTypeIndex, parse_nonzero_scalar_type,
        parse_scalar_type, unwrap_transparent_wrapper,
    },
    probe::Counterexample,
    prove::ScanToolchain,
};

/// Kind of relational / algebraic property checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RelationalPropertyKind {
    Equivalence,
    Idempotency,
    RoundTrip,
    Monotonicity,
}

/// Outcome of one relational Lean 4 `bv_decide` proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RelationalVerdict {
    Proved,
    Refuted,
    Inconclusive,
}

/// One verified or refuted relational property result.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RelationalProofResult {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub kind: RelationalPropertyKind,
    pub property_desc: String,
    pub verdict: RelationalVerdict,
    pub counterexample: Option<Counterexample>,
}

/// Aggregated relational & algebraic verification summary.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct RelationalSummary {
    pub properties_checked: usize,
    pub proved: usize,
    pub refuted: usize,
    pub inconclusive: usize,
    pub results: Vec<RelationalProofResult>,
}

struct PendingRelational {
    theorem_name: String,
    crate_name: String,
    rel_path: String,
    line: usize,
    qual_name: String,
    kind: RelationalPropertyKind,
    property_desc: String,
    spec: BvTheoremSpec,
}

/// Run batched relational/hyperproperty proofs across `files`.
pub fn run_relational_audit(
    files: &[ParsedSourceFile],
    repo_idx: &RepoTypeIndex,
    tc: &ScanToolchain,
) -> RelationalSummary {
    let mut summary = RelationalSummary::default();
    if !tc.enable_smt {
        return summary;
    }
    let Some(lean_bin) = &tc.lean_bin else {
        return summary;
    };
    let Some(lean_bin_dir) = lean_bin.parent() else {
        return summary;
    };
    if !lean_bin_dir.join("cadical").is_file() {
        return summary;
    }

    // Index all pure scalar functions by both `qual_name` and unique `bare_name`.
    let mut by_qual: BTreeMap<String, &DiscoveredFunction> = BTreeMap::new();
    let mut by_bare: BTreeMap<String, Vec<&DiscoveredFunction>> = BTreeMap::new();
    for f in files {
        if f.parse_error.is_some() {
            continue;
        }
        for func in &f.functions {
            by_qual.insert(func.qual_name.clone(), func);
            by_bare.entry(func.bare_name.clone()).or_default().push(func);
        }
    }

    let resolve_target = |name: &str| -> Option<&DiscoveredFunction> {
        if let Some(&f) = by_qual.get(name) {
            return Some(f);
        }
        let v = by_bare.get(name)?;
        if v.len() == 1 { Some(v[0]) } else { None }
    };

    let mut pending: Vec<PendingRelational> = Vec::new();
    let mut thm_id = 0usize;

    for f in files {
        if f.parse_error.is_some() {
            continue;
        }
        for func in &f.functions {
            let ex = &func.doc_extra;
            if ex.equiv.is_empty() && ex.roundtrip.is_empty() && !ex.idempotent && !ex.monotonic {
                continue;
            }
            let Some(sig_info) = extract_scalar_fn_sig(func, repo_idx) else {
                continue;
            };

            // 1. `@anneal:equiv <other_fn>`
            for other_name in &ex.equiv {
                let Some(other) = resolve_target(other_name) else {
                    continue;
                };
                let Some(other_sig) = extract_scalar_fn_sig(other, repo_idx) else {
                    continue;
                };
                if sig_info.params.len() != other_sig.params.len()
                    || sig_info.ret_ty != other_sig.ret_ty
                {
                    continue;
                }
                let mut binders = Vec::new();
                let mut env_a = BTreeMap::new();
                let mut env_b = BTreeMap::new();
                let mut preconds = Vec::new();
                let mut compat = true;
                for ((pa, ta, nza), (pb, tb, nzb)) in
                    sig_info.params.iter().zip(other_sig.params.iter())
                {
                    if ta != tb {
                        compat = false;
                        break;
                    }
                    let lname = sanitize_lean_ident(pa);
                    binders.push((lname.clone(), pa.clone(), *ta));
                    let v = BvVal { expr: lname.clone(), ty: *ta };
                    env_a.insert(pa.clone(), v.clone());
                    env_b.insert(pb.clone(), v);
                    if (*nza || *nzb) && let BvTy::Bv { width, .. } = ta {
                        preconds.push(format!("({lname} != 0#{width}) = true"));
                    }
                }
                if !compat {
                    continue;
                }
                collect_fn_requires(func, &env_a, &mut preconds);
                collect_fn_requires(other, &env_b, &mut preconds);
                if let (Some(va), Some(vb)) = (
                    eval_fn_body(&func.block, &env_a),
                    eval_fn_body(&other.block, &env_b),
                ) {
                    let tname = format!("rel_equiv_{thm_id}");
                    thm_id += 1;
                    pending.push(PendingRelational {
                        theorem_name: tname.clone(),
                        crate_name: func.crate_name.clone(),
                        rel_path: func.rel_path.clone(),
                        line: func.line,
                        qual_name: func.qual_name.clone(),
                        kind: RelationalPropertyKind::Equivalence,
                        property_desc: format!("{} == {}", func.qual_name, other.qual_name),
                        spec: BvTheoremSpec {
                            name: tname,
                            binders,
                            preconditions: preconds,
                            goal: format!("(({}) == ({})) = true", va.expr, vb.expr),
                        },
                    });
                }
            }

            // 2. `@anneal:idempotent`
            if ex.idempotent {
                if sig_info.params.len() == 1 && sig_info.params[0].1 == sig_info.ret_ty {
                    let (ref p0, t0, nz0) = sig_info.params[0];
                    let lname = sanitize_lean_ident(p0);
                    let binders = vec![(lname.clone(), p0.clone(), t0)];
                    let mut env1 = BTreeMap::new();
                    env1.insert(p0.clone(), BvVal { expr: lname.clone(), ty: t0 });
                    let mut preconds = Vec::new();
                    if nz0 && let BvTy::Bv { width, .. } = t0 {
                        preconds.push(format!("({lname} != 0#{width}) = true"));
                    }
                    collect_fn_requires(func, &env1, &mut preconds);
                    if let Some(fx) = eval_fn_body(&func.block, &env1) {
                        let mut env2 = BTreeMap::new();
                        env2.insert(p0.clone(), fx.clone());
                        if let Some(ffx) = eval_fn_body(&func.block, &env2) {
                            let tname = format!("rel_idem_{thm_id}");
                            thm_id += 1;
                            pending.push(PendingRelational {
                                theorem_name: tname.clone(),
                                crate_name: func.crate_name.clone(),
                                rel_path: func.rel_path.clone(),
                                line: func.line,
                                qual_name: func.qual_name.clone(),
                                kind: RelationalPropertyKind::Idempotency,
                                property_desc: format!("f(f({p0})) == f({p0})"),
                                spec: BvTheoremSpec {
                                    name: tname,
                                    binders,
                                    preconditions: preconds,
                                    goal: format!("(({}) == ({})) = true", ffx.expr, fx.expr),
                                },
                            });
                        }
                    }
                } else if sig_info.params.len() == 2 && sig_info.params[0].1 == sig_info.ret_ty {
                    // 2-argument state update idempotency: `f(f(s, req), req) == f(s, req)`.
                    let (ref p0, t0, nz0) = sig_info.params[0];
                    let (ref p1, t1, nz1) = sig_info.params[1];
                    let l0 = sanitize_lean_ident(p0);
                    let l1 = sanitize_lean_ident(p1);
                    let binders = vec![
                        (l0.clone(), p0.clone(), t0),
                        (l1.clone(), p1.clone(), t1),
                    ];
                    let mut env1 = BTreeMap::new();
                    env1.insert(p0.clone(), BvVal { expr: l0.clone(), ty: t0 });
                    env1.insert(p1.clone(), BvVal { expr: l1.clone(), ty: t1 });
                    let mut preconds = Vec::new();
                    if nz0 && let BvTy::Bv { width, .. } = t0 {
                        preconds.push(format!("({l0} != 0#{width}) = true"));
                    }
                    if nz1 && let BvTy::Bv { width, .. } = t1 {
                        preconds.push(format!("({l1} != 0#{width}) = true"));
                    }
                    collect_fn_requires(func, &env1, &mut preconds);
                    if let Some(fs) = eval_fn_body(&func.block, &env1) {
                        let mut env2 = BTreeMap::new();
                        env2.insert(p0.clone(), fs.clone());
                        env2.insert(p1.clone(), BvVal { expr: l1, ty: t1 });
                        if let Some(ffs) = eval_fn_body(&func.block, &env2) {
                            let tname = format!("rel_idem2_{thm_id}");
                            thm_id += 1;
                            pending.push(PendingRelational {
                                theorem_name: tname.clone(),
                                crate_name: func.crate_name.clone(),
                                rel_path: func.rel_path.clone(),
                                line: func.line,
                                qual_name: func.qual_name.clone(),
                                kind: RelationalPropertyKind::Idempotency,
                                property_desc: format!("f(f({p0}, {p1}), {p1}) == f({p0}, {p1})"),
                                spec: BvTheoremSpec {
                                    name: tname,
                                    binders,
                                    preconditions: preconds,
                                    goal: format!("(({}) == ({})) = true", ffs.expr, fs.expr),
                                },
                            });
                        }
                    }
                }
            }

            // 3. `@anneal:roundtrip <inverse_fn>`
            for inv_name in &ex.roundtrip {
                let Some(inv) = resolve_target(inv_name) else {
                    continue;
                };
                let Some(inv_sig) = extract_scalar_fn_sig(inv, repo_idx) else {
                    continue;
                };
                if sig_info.params.len() == 1
                    && inv_sig.params.len() == 1
                    && sig_info.ret_ty == inv_sig.params[0].1
                    && inv_sig.ret_ty == sig_info.params[0].1
                {
                    let (ref p0, t0, nz0) = sig_info.params[0];
                    let (ref inv_p0, _, _) = inv_sig.params[0];
                    let lname = sanitize_lean_ident(p0);
                    let binders = vec![(lname.clone(), p0.clone(), t0)];
                    let mut env1 = BTreeMap::new();
                    env1.insert(p0.clone(), BvVal { expr: lname.clone(), ty: t0 });
                    let mut preconds = Vec::new();
                    if nz0 && let BvTy::Bv { width, .. } = t0 {
                        preconds.push(format!("({lname} != 0#{width}) = true"));
                    }
                    collect_fn_requires(func, &env1, &mut preconds);
                    if let Some(encoded) = eval_fn_body(&func.block, &env1) {
                        let mut env2 = BTreeMap::new();
                        env2.insert(inv_p0.clone(), encoded);
                        if let Some(decoded) = eval_fn_body(&inv.block, &env2) {
                            let tname = format!("rel_rt_{thm_id}");
                            thm_id += 1;
                            pending.push(PendingRelational {
                                theorem_name: tname.clone(),
                                crate_name: func.crate_name.clone(),
                                rel_path: func.rel_path.clone(),
                                line: func.line,
                                qual_name: func.qual_name.clone(),
                                kind: RelationalPropertyKind::RoundTrip,
                                property_desc: format!("{}({}({p0})) == {p0}", inv.qual_name, func.qual_name),
                                spec: BvTheoremSpec {
                                    name: tname,
                                    binders,
                                    preconditions: preconds,
                                    goal: format!("(({}) == ({lname})) = true", decoded.expr),
                                },
                            });
                        }
                    }
                }
            }

            // 4. `@anneal:monotonic`
            if ex.monotonic && sig_info.params.len() == 1 {
                let (ref p0, t0, nz0) = sig_info.params[0];
                if let (BvTy::Bv { signed: in_signed, width: in_w }, BvTy::Bv { signed: out_signed, .. }) =
                    (t0, sig_info.ret_ty)
                {
                    let lx = format!("{}_a", sanitize_lean_ident(p0));
                    let ly = format!("{}_b", sanitize_lean_ident(p0));
                    let binders = vec![
                        (lx.clone(), format!("{p0}_1"), t0),
                        (ly.clone(), format!("{p0}_2"), t0),
                    ];
                    let mut env_x = BTreeMap::new();
                    let mut env_y = BTreeMap::new();
                    env_x.insert(p0.clone(), BvVal { expr: lx.clone(), ty: t0 });
                    env_y.insert(p0.clone(), BvVal { expr: ly.clone(), ty: t0 });
                    let mut preconds = Vec::new();
                    if nz0 {
                        preconds.push(format!("({lx} != 0#{in_w}) = true"));
                        preconds.push(format!("({ly} != 0#{in_w}) = true"));
                    }
                    collect_fn_requires(func, &env_x, &mut preconds);
                    collect_fn_requires(func, &env_y, &mut preconds);
                    let in_le = if in_signed { "BitVec.sle" } else { "BitVec.ule" };
                    let out_le = if out_signed { "BitVec.sle" } else { "BitVec.ule" };
                    preconds.push(format!("({in_le} {lx} {ly}) = true"));
                    if let (Some(fx), Some(fy)) = (
                        eval_fn_body(&func.block, &env_x),
                        eval_fn_body(&func.block, &env_y),
                    ) {
                        let tname = format!("rel_mono_{thm_id}");
                        thm_id += 1;
                        pending.push(PendingRelational {
                            theorem_name: tname.clone(),
                            crate_name: func.crate_name.clone(),
                            rel_path: func.rel_path.clone(),
                            line: func.line,
                            qual_name: func.qual_name.clone(),
                            kind: RelationalPropertyKind::Monotonicity,
                            property_desc: format!("{p0}_1 <= {p0}_2 => f({p0}_1) <= f({p0}_2)"),
                            spec: BvTheoremSpec {
                                name: tname,
                                binders,
                                preconditions: preconds,
                                goal: format!("({out_le} ({}) ({})) = true", fx.expr, fy.expr),
                            },
                        });
                    }
                }
            }
        }
    }

    summary.properties_checked = pending.len();
    if pending.is_empty() {
        return summary;
    }

    let specs: Vec<BvTheoremSpec> = pending.iter().map(|p| p.spec.clone()).collect();
    let outcomes = run_batched_bv_theorems(lean_bin, lean_bin_dir, tc, &specs);

    for p in pending {
        let (verdict, ce) = match outcomes.get(&p.theorem_name) {
            Some(BvTheoremOutcome::Proved) => {
                summary.proved += 1;
                (RelationalVerdict::Proved, None)
            }
            Some(BvTheoremOutcome::Refuted(ce)) => {
                summary.refuted += 1;
                (
                    RelationalVerdict::Refuted,
                    Some(Counterexample {
                        args: ce.args.clone(),
                        panic_message: format!(
                            "relational property {:?} failed for `{}` ({})",
                            p.kind, p.qual_name, p.property_desc
                        ),
                    }),
                )
            }
            _ => {
                summary.inconclusive += 1;
                (RelationalVerdict::Inconclusive, None)
            }
        };
        summary.results.push(RelationalProofResult {
            crate_name: p.crate_name,
            rel_path: p.rel_path,
            line: p.line,
            qual_name: p.qual_name,
            kind: p.kind,
            property_desc: p.property_desc,
            verdict,
            counterexample: ce,
        });
    }

    summary
}

struct ScalarFnSig {
    params: Vec<(String, BvTy, bool)>,
    ret_ty: BvTy,
}

fn extract_scalar_fn_sig(func: &DiscoveredFunction, repo_idx: &RepoTypeIndex) -> Option<ScalarFnSig> {
    if func.is_async || func.is_unsafe || func.has_generics {
        return None;
    }
    let ReturnType::Type(_, rty) = &func.sig.output else {
        return None;
    };
    let ret_st = parse_scalar_type(unwrap_transparent_wrapper(rty), &repo_idx.unit_enums)?;
    let ret_ty = BvTy::from_scalar(ret_st)?;

    let mut params = Vec::new();
    for arg in &func.sig.inputs {
        let syn::FnArg::Typed(pt) = arg else {
            return None;
        };
        let Pat::Ident(pi) = pt.pat.as_ref() else {
            return None;
        };
        let base = unwrap_transparent_wrapper(&pt.ty);
        let (st, is_nz) = if let Some(nz) = parse_nonzero_scalar_type(base) {
            (nz, true)
        } else {
            (parse_scalar_type(base, &repo_idx.unit_enums)?, false)
        };
        let bty = BvTy::from_scalar(st)?;
        params.push((pi.ident.to_string(), bty, is_nz));
    }
    Some(ScalarFnSig { params, ret_ty })
}

fn collect_fn_requires(
    func: &DiscoveredFunction,
    env: &BTreeMap<String, BvVal>,
    out: &mut Vec<String>,
) {
    let empty_self = BTreeMap::new();
    for req_src in &func.doc_requires {
        if let Ok(e) = syn::parse_str::<Expr>(req_src)
            && let Some(bv) = eval_bv_expr(&e, env, &empty_self)
            && bv.ty == BvTy::Bool
        {
            out.push(format!("({}) = true", bv.expr));
        }
    }
}

/// Symbolically evaluate a pure straight-line / branching scalar Rust block into a `BvVal`.
pub(super) fn eval_fn_body(block: &syn::Block, init_env: &BTreeMap<String, BvVal>) -> Option<BvVal> {
    let mut env = init_env.clone();
    let empty_self = BTreeMap::new();
    eval_block_val(block, &mut env, &empty_self)
}

fn eval_block_val(
    block: &syn::Block,
    env: &mut BTreeMap<String, BvVal>,
    self_fields: &BTreeMap<String, BvVal>,
) -> Option<BvVal> {
    let stmts = &block.stmts;
    for (idx, stmt) in stmts.iter().enumerate() {
        let is_last = idx + 1 == stmts.len();
        match stmt {
            Stmt::Local(loc) => {
                let pi = match &loc.pat {
                    Pat::Ident(pi) => pi,
                    Pat::Type(pt) => match pt.pat.as_ref() {
                        Pat::Ident(pi) => pi,
                        _ => return None,
                    },
                    _ => return None,
                };
                let init = loc.init.as_ref()?;
                let val = eval_expr_val(&init.expr, env, self_fields)?;
                env.insert(pi.ident.to_string(), val);
            }
            Stmt::Expr(Expr::If(eif), _) if !is_last && eif.else_branch.is_none() => {
                // Early return guard: `if cond { return v; } rest...` -> `if cond then v else rest`!
                let cond_bv = eval_bv_expr(&eif.cond, env, self_fields)?;
                if cond_bv.ty != BvTy::Bool {
                    return None;
                }
                let mut then_env = env.clone();
                let then_v = eval_block_val(&eif.then_branch, &mut then_env, self_fields)?;
                let rest_block = syn::Block {
                    brace_token: block.brace_token,
                    stmts: stmts[idx + 1..].to_vec(),
                };
                let mut else_env = env.clone();
                let else_v = eval_block_val(&rest_block, &mut else_env, self_fields)?;
                if then_v.ty != else_v.ty {
                    return None;
                }
                return Some(BvVal {
                    expr: format!("(if ({}) then ({}) else ({}))", cond_bv.expr, then_v.expr, else_v.expr),
                    ty: then_v.ty,
                });
            }
            Stmt::Expr(expr, _) if is_last => {
                return eval_expr_val(expr, env, self_fields);
            }
            Stmt::Expr(Expr::Return(er), _) => {
                return eval_expr_val(er.expr.as_deref()?, env, self_fields);
            }
            _ => return None,
        }
    }
    None
}

fn eval_expr_val(
    expr: &Expr,
    env: &mut BTreeMap<String, BvVal>,
    self_fields: &BTreeMap<String, BvVal>,
) -> Option<BvVal> {
    match expr {
        Expr::Return(er) => eval_expr_val(er.expr.as_deref()?, env, self_fields),
        Expr::Block(eb) => {
            let mut sub = env.clone();
            eval_block_val(&eb.block, &mut sub, self_fields)
        }
        Expr::If(eif) => {
            let cond_bv = eval_bv_expr(&eif.cond, env, self_fields)?;
            if cond_bv.ty != BvTy::Bool {
                return None;
            }
            let mut then_env = env.clone();
            let then_v = eval_block_val(&eif.then_branch, &mut then_env, self_fields)?;
            let (_, else_e) = eif.else_branch.as_ref()?;
            let mut else_env = env.clone();
            let else_v = eval_expr_val(else_e, &mut else_env, self_fields)?;
            if then_v.ty != else_v.ty {
                return None;
            }
            Some(BvVal {
                expr: format!("(if ({}) then ({}) else ({}))", cond_bv.expr, then_v.expr, else_v.expr),
                ty: then_v.ty,
            })
        }
        other => eval_bv_expr(other, env, self_fields),
    }
}
