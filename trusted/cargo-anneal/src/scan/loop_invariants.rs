// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://opensource.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unbounded inductive loop-invariant verification via Lean 4 `bv_decide`.
//!
//! Unlike bounded loop unrolling (which checks 2–3 iterations to catch bugs),
//! this pass proves properties for **arbitrary iteration counts** $n \in \mathbb{N}$
//! by discharging three standard Hoare-logic induction obligations in Lean 4:
//! 1. **Base case**: `requires ∧ init_state ⇒ Inv(s₀)`
//! 2. **Inductive step + loop-body overflow freedom**:
//!    `requires ∧ Inv(s) ∧ cond(s) ⇒ Inv(body(s)) ∧ no_overflow(body, s)`
//! 3. **Exit postcondition** (when `/// @anneal:ensures` is present):
//!    `requires ∧ Inv(s) ∧ ¬cond(s) ⇒ ensures(result)`
//!
//! Loop invariants can be supplied via `/// @anneal:loop_invariant <expr>` on
//! the function or `// @anneal:loop_invariant <expr>` directly above a `while`
//! or `for` loop. When `auto_synthesize` (`--ai-prove`) is enabled, candidate
//! inductive invariants are synthesized offline and accepted **only** if Lean 4
//! `bv_decide` proves both Base and Step.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use syn::{BinOp, Expr, Pat, Stmt};

use super::{
    caller_obligations::{
        BvTheoremOutcome, BvTheoremSpec, BvTy, BvVal, coerce_bv_pair, eval_bv_expr,
        run_batched_bv_theorems, sanitize_lean_ident,
    },
    contracts::ContractBook,
    discovery::{
        DiscoveredFunction, ParsedSourceFile, RepoTypeIndex, ScalarTy, parse_nonzero_scalar_type,
        parse_scalar_type, unwrap_transparent_wrapper,
    },
    probe::Counterexample,
    prove::ScanToolchain,
};

/// Outcome of one unbounded loop-invariant induction proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LoopInvariantVerdict {
    /// Base, Step, loop-body overflow checks, and exit postcondition all proved!
    ProvenInductive,
    /// One of Base / Step / Loop-Body Overflow / Exit was refuted with a concrete counterexample.
    Refuted,
    /// Loop body or invariant could not be decided within the SMT budget.
    Inconclusive,
}

/// One verified or refuted unbounded loop proof result.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LoopInvariantResult {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub invariant: String,
    pub synthesized: bool,
    pub overflow_free: bool,
    pub postcond_proved: bool,
    pub verdict: LoopInvariantVerdict,
    pub failure_stage: Option<String>,
    pub counterexample: Option<Counterexample>,
}

/// Aggregated unbounded loop-invariant verification summary.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct LoopInvariantSummary {
    pub loops_checked: usize,
    pub proven_inductive: usize,
    pub synthesized_proven: usize,
    pub refuted: usize,
    pub inconclusive: usize,
    pub results: Vec<LoopInvariantResult>,
}

struct LoopPlan {
    crate_name: String,
    rel_path: String,
    line: usize,
    qual_name: String,
    invariant: String,
    synthesized: bool,
    base_thm: String,
    step_thm: String,
    ovf_thms: Vec<(String, String)>,
    exit_thms: Vec<(String, String)>,
    specs: Vec<BvTheoremSpec>,
}

/// Run batched unbounded inductive loop verification across `files`.
pub fn run_loop_invariant_audit(
    files: &[ParsedSourceFile],
    repo_idx: &RepoTypeIndex,
    contracts: &ContractBook,
    tc: &ScanToolchain,
    auto_synthesize: bool,
) -> LoopInvariantSummary {
    let mut summary = LoopInvariantSummary::default();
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

    let mut plans: Vec<LoopPlan> = Vec::new();
    let mut thm_counter = 0usize;

    for file in files {
        if file.parse_error.is_some() {
            continue;
        }
        for func in &file.functions {
            if func.is_unsafe || func.has_generics {
                continue;
            }
            let explicit_invs = &func.doc_loop_invariants;
            if explicit_invs.is_empty() && !auto_synthesize {
                continue;
            }
            if !explicit_invs.is_empty() {
                if let Some(plan) = build_loop_plan(
                    func,
                    explicit_invs,
                    false,
                    repo_idx,
                    contracts,
                    &mut thm_counter,
                ) {
                    plans.push(plan);
                }
            } else if auto_synthesize {
                // Propose zero-trust candidate invariants for unannotated scalar loops.
                let candidates = synthesize_candidate_loop_invariants(func);
                for cand in candidates {
                    if let Some(plan) = build_loop_plan(
                        func,
                        &[cand],
                        true,
                        repo_idx,
                        contracts,
                        &mut thm_counter,
                    ) {
                        plans.push(plan);
                    }
                }
            }
        }
    }

    if plans.is_empty() {
        return summary;
    }

    let all_specs: Vec<BvTheoremSpec> = plans
        .iter()
        .flat_map(|p| p.specs.iter().cloned())
        .collect();
    let outcomes = run_batched_bv_theorems(lean_bin, lean_bin_dir, tc, &all_specs);

    // Track functions that already succeeded with a synthesized invariant so we
    // don't emit duplicate/failed synthesis attempts.
    let mut synth_proved_fns: BTreeSet<(String, String)> = BTreeSet::new();

    for plan in plans {
        let base_res = outcomes.get(&plan.base_thm);
        let step_res = outcomes.get(&plan.step_thm);

        let all_ovf_proved = plan
            .ovf_thms
            .iter()
            .all(|(t, _)| matches!(outcomes.get(t), Some(BvTheoremOutcome::Proved)));
        let all_exit_proved = plan
            .exit_thms
            .iter()
            .all(|(t, _)| matches!(outcomes.get(t), Some(BvTheoremOutcome::Proved)));

        let base_ok = matches!(base_res, Some(BvTheoremOutcome::Proved));
        let step_ok = matches!(step_res, Some(BvTheoremOutcome::Proved));

        if plan.synthesized {
            // Zero-trust: synthesized candidates are ONLY emitted if Base + Step
            // (and overflow + exit checks) are all formally proved!
            let fn_key = (plan.rel_path.clone(), plan.qual_name.clone());
            if base_ok && step_ok && all_ovf_proved && all_exit_proved && synth_proved_fns.insert(fn_key) {
                summary.loops_checked += 1;
                summary.proven_inductive += 1;
                summary.synthesized_proven += 1;
                summary.results.push(LoopInvariantResult {
                    crate_name: plan.crate_name,
                    rel_path: plan.rel_path,
                    line: plan.line,
                    qual_name: plan.qual_name,
                    invariant: plan.invariant,
                    synthesized: true,
                    overflow_free: true,
                    postcond_proved: !plan.exit_thms.is_empty(),
                    verdict: LoopInvariantVerdict::ProvenInductive,
                    failure_stage: None,
                    counterexample: None,
                });
            }
            continue;
        }

        summary.loops_checked += 1;
        if base_ok && step_ok && all_ovf_proved && all_exit_proved {
            summary.proven_inductive += 1;
            summary.results.push(LoopInvariantResult {
                crate_name: plan.crate_name,
                rel_path: plan.rel_path,
                line: plan.line,
                qual_name: plan.qual_name,
                invariant: plan.invariant,
                synthesized: false,
                overflow_free: true,
                postcond_proved: !plan.exit_thms.is_empty(),
                verdict: LoopInvariantVerdict::ProvenInductive,
                failure_stage: None,
                counterexample: None,
            });
            continue;
        }

        // Check for a concrete refutation in Base -> Step -> Overflow -> Exit order.
        let mut refuted: Option<(String, Counterexample)> = None;
        if let Some(BvTheoremOutcome::Refuted(ce)) = base_res {
            refuted = Some((
                "base_case".to_owned(),
                Counterexample {
                    args: ce.args.clone(),
                    panic_message: format!(
                        "loop invariant `{}` does not hold on loop entry (base case)",
                        plan.invariant
                    ),
                },
            ));
        } else if let Some(BvTheoremOutcome::Refuted(ce)) = step_res {
            refuted = Some((
                "inductive_step".to_owned(),
                Counterexample {
                    args: ce.args.clone(),
                    panic_message: format!(
                        "loop invariant `{}` is not preserved by loop body (inductive step)",
                        plan.invariant
                    ),
                },
            ));
        } else {
            for (t, desc) in &plan.ovf_thms {
                if let Some(BvTheoremOutcome::Refuted(ce)) = outcomes.get(t) {
                    refuted = Some((
                        "loop_body_overflow".to_owned(),
                        Counterexample {
                            args: ce.args.clone(),
                            panic_message: format!(
                                "loop body arithmetic can overflow/div-by-zero ({desc}) under invariant `{}`",
                                plan.invariant
                            ),
                        },
                    ));
                    break;
                }
            }
            if refuted.is_none() {
                for (t, desc) in &plan.exit_thms {
                    if let Some(BvTheoremOutcome::Refuted(ce)) = outcomes.get(t) {
                        refuted = Some((
                            "exit_postcondition".to_owned(),
                            Counterexample {
                                args: ce.args.clone(),
                                panic_message: format!(
                                    "loop exit state does not imply `@anneal:ensures {desc}` under invariant `{}`",
                                    plan.invariant
                                ),
                            },
                        ));
                        break;
                    }
                }
            }
        }

        if let Some((stage, ce)) = refuted {
            summary.refuted += 1;
            summary.results.push(LoopInvariantResult {
                crate_name: plan.crate_name,
                rel_path: plan.rel_path,
                line: plan.line,
                qual_name: plan.qual_name,
                invariant: plan.invariant,
                synthesized: false,
                overflow_free: all_ovf_proved,
                postcond_proved: all_exit_proved && !plan.exit_thms.is_empty(),
                verdict: LoopInvariantVerdict::Refuted,
                failure_stage: Some(stage),
                counterexample: Some(ce),
            });
        } else {
            summary.inconclusive += 1;
            summary.results.push(LoopInvariantResult {
                crate_name: plan.crate_name,
                rel_path: plan.rel_path,
                line: plan.line,
                qual_name: plan.qual_name,
                invariant: plan.invariant,
                synthesized: false,
                overflow_free: all_ovf_proved,
                postcond_proved: all_exit_proved && !plan.exit_thms.is_empty(),
                verdict: LoopInvariantVerdict::Inconclusive,
                failure_stage: None,
                counterexample: None,
            });
        }
    }

    summary
}

/// Extract a simple scalar loop structure from a function body:
/// `(pre_stmts, loop_cond, loop_body_stmts, loop_var_step_opt, post_return_expr)`.
enum ExtractedLoop<'a> {
    While {
        cond: &'a Expr,
        body: &'a syn::Block,
        line: usize,
    },
    ForRange {
        var: String,
        start: &'a Expr,
        end: &'a Expr,
        inclusive: bool,
        body: &'a syn::Block,
        line: usize,
    },
}

fn find_single_scalar_loop(
    block: &syn::Block,
) -> Option<(Vec<&Stmt>, ExtractedLoop<'_>, Option<&Expr>)> {
    let mut pre_stmts = Vec::new();
    let mut found: Option<(usize, ExtractedLoop<'_>)> = None;

    for (idx, stmt) in block.stmts.iter().enumerate() {
        match stmt {
            Stmt::Expr(Expr::While(ew), _) if found.is_none() => {
                found = Some((
                    idx,
                    ExtractedLoop::While {
                        cond: &ew.cond,
                        body: &ew.body,
                        line: ew.while_token.span.start().line,
                    },
                ));
            }
            Stmt::Expr(Expr::ForLoop(ef), _) if found.is_none() => {
                if let Pat::Ident(pi) = ef.pat.as_ref()
                    && let Expr::Range(er) = ef.expr.as_ref()
                    && let (Some(start), Some(end)) = (&er.start, &er.end)
                {
                    let inclusive = matches!(er.limits, syn::RangeLimits::Closed(_));
                    found = Some((
                        idx,
                        ExtractedLoop::ForRange {
                            var: pi.ident.to_string(),
                            start,
                            end,
                            inclusive,
                            body: &ef.body,
                            line: ef.for_token.span.start().line,
                        },
                    ));
                } else {
                    return None;
                }
            }
            _ if found.is_none() => pre_stmts.push(stmt),
            _ => {}
        }
    }

    let (loop_idx, extracted) = found?;
    let tail_stmts = &block.stmts[loop_idx + 1..];
    let ret_expr = match tail_stmts {
        [] => None,
        [Stmt::Expr(e, None)] => Some(e),
        [Stmt::Expr(Expr::Return(er), _)] => er.expr.as_deref(),
        _ => None,
    };

    Some((pre_stmts, extracted, ret_expr))
}

fn synthesize_candidate_loop_invariants(func: &DiscoveredFunction) -> Vec<String> {
    let Some((_, extracted, _)) = find_single_scalar_loop(&func.block) else {
        return Vec::new();
    };
    let mut cands = Vec::new();
    match extracted {
        ExtractedLoop::While { cond, .. } => {
            // For `while i < n`, `i <= n` is the canonical inductive bound!
            if let Expr::Binary(eb) = cond
                && matches!(eb.op, BinOp::Lt(_))
            {
                let left = &eb.left;
                let right = &eb.right;
                let ls = quote::quote!(#left).to_string();
                let rs = quote::quote!(#right).to_string();
                cands.push(format!("{ls} <= {rs}"));
            } else if let Expr::Binary(eb) = cond
                && matches!(eb.op, BinOp::Gt(_))
            {
                let left = &eb.left;
                let right = &eb.right;
                let ls = quote::quote!(#left).to_string();
                let rs = quote::quote!(#right).to_string();
                cands.push(format!("{ls} >= {rs}"));
            }
        }
        ExtractedLoop::ForRange { var, start, end, inclusive, .. } => {
            let s = quote::quote!(#start).to_string();
            let e = quote::quote!(#end).to_string();
            if !inclusive {
                cands.push(format!("{var} >= {s} && {var} <= {e}"));
                cands.push(format!("{var} <= {e}"));
            }
        }
    }
    cands
}

fn build_loop_plan(
    func: &DiscoveredFunction,
    invariants: &[String],
    synthesized: bool,
    repo_idx: &RepoTypeIndex,
    contracts: &ContractBook,
    thm_counter: &mut usize,
) -> Option<LoopPlan> {
    let (pre_stmts, extracted, ret_expr) = find_single_scalar_loop(&func.block)?;

    let mut param_binders: Vec<(String, String, BvTy)> = Vec::new();
    let mut init_env: BTreeMap<String, BvVal> = BTreeMap::new();
    let empty_self = BTreeMap::new();
    let mut fn_preconds: Vec<String> = Vec::new();

    for arg in &func.sig.inputs {
        let syn::FnArg::Typed(pt) = arg else {
            return None;
        };
        let Pat::Ident(pi) = pt.pat.as_ref() else {
            return None;
        };
        let base = unwrap_transparent_wrapper(&pt.ty);
        let (sty, is_nz) = if let Some(nz) = parse_nonzero_scalar_type(base) {
            (nz, true)
        } else {
            let st = parse_scalar_type(base, &repo_idx.unit_enums)?;
            (st, false)
        };
        let bty = BvTy::from_scalar(sty)?;
        let pname = pi.ident.to_string();
        let lname = sanitize_lean_ident(&pname);
        param_binders.push((lname.clone(), pname.clone(), bty));
        init_env.insert(pname, BvVal { expr: lname.clone(), ty: bty });
        if is_nz && let BvTy::Bv { width, .. } = bty {
            fn_preconds.push(format!("({lname} != 0#{width}) = true"));
        }
    }

    // Parse function `@anneal:requires` preconditions.
    let mut req_sources = func.doc_requires.clone();
    if let Some(ov) = contracts
        .overlay
        .function_contracts
        .get(&func.qual_name)
        .or_else(|| contracts.overlay.function_contracts.get(&func.bare_name))
    {
        for r in &ov.requires {
            if !req_sources.contains(r) {
                req_sources.push(r.clone());
            }
        }
    }
    for req_src in &req_sources {
        let e: Expr = syn::parse_str(req_src).ok()?;
        let bv = eval_bv_expr(&e, &init_env, &empty_self)?;
        if bv.ty != BvTy::Bool {
            return None;
        }
        fn_preconds.push(format!("({}) = true", bv.expr));
    }

    // Execute pre-loop initialization statements symbolically.
    let mut mut_var_tys: BTreeMap<String, BvTy> = BTreeMap::new();
    for stmt in pre_stmts {
        match stmt {
            Stmt::Local(loc) => {
                let pi = match &loc.pat {
                    Pat::Ident(pi) => pi,
                    Pat::Type(pt) => {
                        let Pat::Ident(pi) = pt.pat.as_ref() else {
                            return None;
                        };
                        pi
                    }
                    _ => return None,
                };
                let init = loc.init.as_ref()?;
                let val = eval_bv_expr(&init.expr, &init_env, &empty_self)?;
                // Respect explicit type annotation `let mut acc: u64 = 0;`
                let val = coerce_local_type_hint(loc, val);
                let name = pi.ident.to_string();
                if pi.mutability.is_some() {
                    mut_var_tys.insert(name.clone(), val.ty);
                }
                init_env.insert(name, val);
            }
            Stmt::Expr(Expr::If(eif), _) if eif.else_branch.is_none() => {
                // Early return guard before loop: `if n == 0 { return 0; }`
                let is_early_ret = eif
                    .then_branch
                    .stmts
                    .last()
                    .is_some_and(|s| matches!(s, Stmt::Expr(Expr::Return(_), _)));
                if !is_early_ret {
                    return None;
                }
                let cond_bv = eval_bv_expr(&eif.cond, &init_env, &empty_self)?;
                if cond_bv.ty != BvTy::Bool {
                    return None;
                }
                fn_preconds.push(format!("(!({})) = true", cond_bv.expr));
            }
            _ => return None,
        }
    }

    // Handle `for i in start..end` loop variable initialization and synthetic condition.
    let (loop_cond_expr, loop_body, loop_line, synthetic_for_step): (
        Expr,
        &syn::Block,
        usize,
        Option<(String, BvTy)>,
    ) = match extracted {
        ExtractedLoop::While { cond, body, line } => (cond.clone(), body, line, None),
        ExtractedLoop::ForRange {
            var,
            start,
            end,
            inclusive,
            body,
            line,
        } => {
            if inclusive {
                return None;
            }
            let start_v = eval_bv_expr(start, &init_env, &empty_self)?;
            let end_v = eval_bv_expr(end, &init_env, &empty_self)?;
            let (s_expr, _, bty) = coerce_bv_pair(start_v, end_v, start, end)?;
            init_env.insert(var.clone(), BvVal { expr: s_expr, ty: bty });
            mut_var_tys.insert(var.clone(), bty);
            let var_id = syn::Ident::new(&var, proc_macro2::Span::call_site());
            let cond_e: Expr = syn::parse_quote!(#var_id < #end);
            (cond_e, body, line, Some((var, bty)))
        }
    };

    // Also include any mutable parameter modified inside the loop body.
    collect_assigned_vars(loop_body, &init_env, &mut mut_var_tys);
    if mut_var_tys.is_empty() {
        return None;
    }

    // Parse all invariants into a single combined conjunction.
    let inv_display = invariants.join(" && ");
    let inv_exprs: Vec<Expr> = invariants
        .iter()
        .map(|s| syn::parse_str::<Expr>(s).ok())
        .collect::<Option<Vec<_>>>()?;

    // 1. Base case: `fn_preconds ⇒ Inv(init_env)`.
    let base_inv = eval_conjunction(&inv_exprs, &init_env, &empty_self)?;
    let base_thm = format!("loop_base_{}", *thm_counter);
    *thm_counter += 1;
    let base_spec = BvTheoremSpec {
        name: base_thm.clone(),
        binders: param_binders.clone(),
        preconditions: fn_preconds.clone(),
        goal: format!("({base_inv}) = true"),
    };

    // 2. Inductive step environment: replace every loop-modified variable with a
    //    fresh universally quantified symbolic state binder `(v_state : BitVec W)`.
    let mut step_binders = param_binders.clone();
    let mut step_env = init_env.clone();
    for (vname, &bty) in &mut_var_tys {
        let sym_name = format!("st_{}", sanitize_lean_ident(vname));
        // Avoid duplicating a binder if `vname` was already a parameter (replace its value in env).
        step_binders.push((sym_name.clone(), format!("{vname}@loop"), bty));
        step_env.insert(vname.clone(), BvVal { expr: sym_name, ty: bty });
    }

    let step_inv_pre = eval_conjunction(&inv_exprs, &step_env, &empty_self)?;
    let cond_bv = eval_bv_expr(&loop_cond_expr, &step_env, &empty_self)?;
    if cond_bv.ty != BvTy::Bool {
        return None;
    }

    let mut step_preconds = fn_preconds.clone();
    step_preconds.push(format!("({step_inv_pre}) = true"));
    step_preconds.push(format!("({}) = true", cond_bv.expr));

    // Symbolically execute one iteration of `loop_body`, collecting all unchecked
    // overflow/div-by-zero checks along the way!
    let mut next_env = step_env.clone();
    let mut body_ovf_checks: Vec<(String, String)> = Vec::new();
    if !exec_loop_body(loop_body, &mut next_env, &empty_self, &mut body_ovf_checks) {
        return None;
    }
    if let Some((fvar, BvTy::Bv { width, signed })) = synthetic_for_step {
        let cur = next_env.get(&fvar)?.clone();
        let ovf_pred = if signed {
            format!("(!(BitVec.saddOverflow ({}) 1#{width}))", cur.expr)
        } else {
            format!("(!(BitVec.uaddOverflow ({}) 1#{width}))", cur.expr)
        };
        body_ovf_checks.push((format!("{fvar} + 1"), ovf_pred));
        next_env.insert(
            fvar,
            BvVal {
                expr: format!("(({}) + 1#{width})", cur.expr),
                ty: cur.ty,
            },
        );
    }

    let step_inv_post = eval_conjunction(&inv_exprs, &next_env, &empty_self)?;
    let step_thm = format!("loop_step_{}", *thm_counter);
    *thm_counter += 1;
    let step_spec = BvTheoremSpec {
        name: step_thm.clone(),
        binders: step_binders.clone(),
        preconditions: step_preconds.clone(),
        goal: format!("({step_inv_post}) = true"),
    };

    let mut specs = vec![base_spec, step_spec];
    let mut ovf_thms = Vec::new();
    for (desc, pred) in body_ovf_checks {
        let tname = format!("loop_ovf_{}", *thm_counter);
        *thm_counter += 1;
        specs.push(BvTheoremSpec {
            name: tname.clone(),
            binders: step_binders.clone(),
            preconditions: step_preconds.clone(),
            goal: format!("({pred}) = true"),
        });
        ovf_thms.push((tname, desc));
    }

    // 3. Exit postcondition: `fn_preconds ∧ Inv(s) ∧ ¬cond(s) ⇒ ensures(result)`.
    let mut exit_thms = Vec::new();
    let mut ens_sources = func.doc_ensures.clone();
    if let Some(ov) = contracts
        .overlay
        .function_contracts
        .get(&func.qual_name)
        .or_else(|| contracts.overlay.function_contracts.get(&func.bare_name))
    {
        for e in &ov.ensures {
            if !ens_sources.contains(e) {
                ens_sources.push(e.clone());
            }
        }
    }
    if !ens_sources.is_empty()
        && let Some(re) = ret_expr
        && let Some(ret_bv) = eval_bv_expr(re, &step_env, &empty_self)
    {
        let mut exit_env = step_env.clone();
        exit_env.insert("result".to_owned(), ret_bv);
        let mut exit_preconds = fn_preconds.clone();
        exit_preconds.push(format!("({step_inv_pre}) = true"));
        exit_preconds.push(format!("(!({})) = true", cond_bv.expr));

        for ens_src in &ens_sources {
            if let Ok(ens_e) = syn::parse_str::<Expr>(ens_src)
                && let Some(ens_bv) = eval_bv_expr(&ens_e, &exit_env, &empty_self)
                && ens_bv.ty == BvTy::Bool
            {
                let tname = format!("loop_exit_{}", *thm_counter);
                *thm_counter += 1;
                specs.push(BvTheoremSpec {
                    name: tname.clone(),
                    binders: step_binders.clone(),
                    preconditions: exit_preconds.clone(),
                    goal: format!("({}) = true", ens_bv.expr),
                });
                exit_thms.push((tname, ens_src.clone()));
            }
        }
    }

    Some(LoopPlan {
        crate_name: func.crate_name.clone(),
        rel_path: func.rel_path.clone(),
        line: loop_line,
        qual_name: func.qual_name.clone(),
        invariant: inv_display,
        synthesized,
        base_thm,
        step_thm,
        ovf_thms,
        exit_thms,
        specs,
    })
}

fn coerce_local_type_hint(loc: &syn::Local, val: BvVal) -> BvVal {
    if let Pat::Type(pt) = &loc.pat
        && let syn::Type::Path(tp) = pt.ty.as_ref()
        && let Some(seg) = tp.path.segments.last()
        && let Some(st) = ScalarTy::from_ident(&seg.ident.to_string())
        && let Some(target_ty) = BvTy::from_scalar(st)
        && let (BvTy::Bv { width: dw, .. }, BvTy::Bv { width: sw, .. }) = (target_ty, val.ty)
    {
        if sw == dw {
            return BvVal { expr: val.expr, ty: target_ty };
        }
        return BvVal {
            expr: format!("(BitVec.setWidth {dw} ({}))", val.expr),
            ty: target_ty,
        };
    }
    val
}

fn collect_assigned_vars(
    block: &syn::Block,
    env: &BTreeMap<String, BvVal>,
    out: &mut BTreeMap<String, BvTy>,
) {
    for stmt in &block.stmts {
        if let Stmt::Expr(e, _) = stmt {
            collect_assigned_vars_expr(e, env, out);
        }
    }
}

fn collect_assigned_vars_expr(
    expr: &Expr,
    env: &BTreeMap<String, BvVal>,
    out: &mut BTreeMap<String, BvTy>,
) {
    match expr {
        Expr::Assign(ea) => {
            if let Expr::Path(ep) = ea.left.as_ref()
                && ep.path.segments.len() == 1
            {
                let name = ep.path.segments[0].ident.to_string();
                if let Some(v) = env.get(&name) {
                    out.insert(name, v.ty);
                }
            }
        }
        Expr::Binary(eb)
            if matches!(
                eb.op,
                BinOp::AddAssign(_) | BinOp::SubAssign(_) | BinOp::MulAssign(_)
            ) =>
        {
            if let Expr::Path(ep) = eb.left.as_ref()
                && ep.path.segments.len() == 1
            {
                let name = ep.path.segments[0].ident.to_string();
                if let Some(v) = env.get(&name) {
                    out.insert(name, v.ty);
                }
            }
        }
        Expr::If(eif) => {
            collect_assigned_vars(&eif.then_branch, env, out);
            if let Some((_, else_e)) = &eif.else_branch {
                collect_assigned_vars_expr(else_e, env, out);
            }
        }
        Expr::Block(eb) => collect_assigned_vars(&eb.block, env, out),
        _ => {}
    }
}

fn eval_conjunction(
    exprs: &[Expr],
    env: &BTreeMap<String, BvVal>,
    self_fields: &BTreeMap<String, BvVal>,
) -> Option<String> {
    let mut parts = Vec::new();
    for e in exprs {
        let bv = eval_bv_expr(e, env, self_fields)?;
        if bv.ty != BvTy::Bool {
            return None;
        }
        parts.push(format!("({})", bv.expr));
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join(" && "))
    }
}

fn exec_loop_body(
    block: &syn::Block,
    env: &mut BTreeMap<String, BvVal>,
    self_fields: &BTreeMap<String, BvVal>,
    ovf_checks: &mut Vec<(String, String)>,
) -> bool {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Local(loc) => {
                let pi = match &loc.pat {
                    Pat::Ident(pi) => pi,
                    Pat::Type(pt) => {
                        let Pat::Ident(pi) = pt.pat.as_ref() else {
                            return false;
                        };
                        pi
                    }
                    _ => return false,
                };
                let Some(init) = &loc.init else {
                    return false;
                };
                collect_expr_overflows(&init.expr, env, self_fields, ovf_checks);
                let Some(val) = eval_bv_expr(&init.expr, env, self_fields) else {
                    return false;
                };
                env.insert(pi.ident.to_string(), coerce_local_type_hint(loc, val));
            }
            Stmt::Expr(expr, _) => {
                if !exec_loop_expr(expr, env, self_fields, ovf_checks) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

fn exec_loop_expr(
    expr: &Expr,
    env: &mut BTreeMap<String, BvVal>,
    self_fields: &BTreeMap<String, BvVal>,
    ovf_checks: &mut Vec<(String, String)>,
) -> bool {
    match expr {
        Expr::Assign(ea) => {
            let Expr::Path(ep) = ea.left.as_ref() else {
                return false;
            };
            if ep.path.segments.len() != 1 {
                return false;
            }
            let target = ep.path.segments[0].ident.to_string();
            collect_expr_overflows(&ea.right, env, self_fields, ovf_checks);
            let Some(val) = eval_bv_expr(&ea.right, env, self_fields) else {
                return false;
            };
            let coerced = if let Some(existing) = env.get(&target) {
                if existing.ty != val.ty
                    && let (BvTy::Bv { width: dw, .. }, BvTy::Bv { .. }) = (existing.ty, val.ty)
                {
                    BvVal {
                        expr: format!("(BitVec.setWidth {dw} ({}))", val.expr),
                        ty: existing.ty,
                    }
                } else {
                    val
                }
            } else {
                val
            };
            env.insert(target, coerced);
            true
        }
        Expr::Binary(eb)
            if matches!(
                eb.op,
                BinOp::AddAssign(_) | BinOp::SubAssign(_) | BinOp::MulAssign(_)
            ) =>
        {
            let Expr::Path(ep) = eb.left.as_ref() else {
                return false;
            };
            if ep.path.segments.len() != 1 {
                return false;
            }
            let target = ep.path.segments[0].ident.to_string();
            let Some(lhs) = env.get(&target).cloned() else {
                return false;
            };
            collect_expr_overflows(&eb.right, env, self_fields, ovf_checks);
            let Some(rhs) = eval_bv_expr(&eb.right, env, self_fields) else {
                return false;
            };
            let Some((l, r, ty)) = coerce_bv_pair(lhs, rhs, &eb.left, &eb.right) else {
                return false;
            };
            let BvTy::Bv { signed, .. } = ty else {
                return false;
            };
            let (sym, ovf_fn) = match (eb.op, signed) {
                (BinOp::AddAssign(_), false) => ("+", "BitVec.uaddOverflow"),
                (BinOp::AddAssign(_), true) => ("+", "BitVec.saddOverflow"),
                (BinOp::SubAssign(_), false) => ("-", "BitVec.usubOverflow"),
                (BinOp::SubAssign(_), true) => ("-", "BitVec.ssubOverflow"),
                (BinOp::MulAssign(_), false) => ("*", "BitVec.umulOverflow"),
                (BinOp::MulAssign(_), true) => ("*", "BitVec.smulOverflow"),
                _ => return false,
            };
            let right_expr = &eb.right;
            ovf_checks.push((
                format!("{target} {sym}= {}", quote::quote!(#right_expr)),
                format!("(!({ovf_fn} ({l}) ({r})))"),
            ));
            env.insert(
                target,
                BvVal {
                    expr: format!("(({l}) {sym} ({r}))"),
                    ty,
                },
            );
            true
        }
        Expr::If(eif) => {
            let Some(cond_bv) = eval_bv_expr(&eif.cond, env, self_fields) else {
                return false;
            };
            if cond_bv.ty != BvTy::Bool {
                return false;
            }
            let mut then_env = env.clone();
            let mut then_ovfs = Vec::new();
            if !exec_loop_body(&eif.then_branch, &mut then_env, self_fields, &mut then_ovfs) {
                return false;
            }
            for (d, p) in then_ovfs {
                ovf_checks.push((d, format!("((!({})) || ({p}))", cond_bv.expr)));
            }
            let mut else_env = env.clone();
            let mut else_ovfs = Vec::new();
            if let Some((_, else_e)) = &eif.else_branch {
                if !exec_loop_expr(else_e, &mut else_env, self_fields, &mut else_ovfs) {
                    return false;
                }
                for (d, p) in else_ovfs {
                    ovf_checks.push((d, format!("(({}) || ({p}))", cond_bv.expr)));
                }
            }
            // Merge modified variables with `if cond then v_then else v_else`.
            let keys: Vec<String> = env.keys().cloned().collect();
            for k in keys {
                if let (Some(tv), Some(ev)) = (then_env.get(&k), else_env.get(&k))
                    && tv.expr != ev.expr
                {
                    env.insert(
                        k,
                        BvVal {
                            expr: format!("(if ({}) then ({}) else ({}))", cond_bv.expr, tv.expr, ev.expr),
                            ty: tv.ty,
                        },
                    );
                }
            }
            true
        }
        Expr::Block(eb) => exec_loop_body(&eb.block, env, self_fields, ovf_checks),
        _ => false,
    }
}

fn collect_expr_overflows(
    expr: &Expr,
    env: &BTreeMap<String, BvVal>,
    self_fields: &BTreeMap<String, BvVal>,
    ovf_checks: &mut Vec<(String, String)>,
) {
    match expr {
        Expr::Binary(eb) => {
            collect_expr_overflows(&eb.left, env, self_fields, ovf_checks);
            collect_expr_overflows(&eb.right, env, self_fields, ovf_checks);
            if let (Some(lhs), Some(rhs)) = (
                eval_bv_expr(&eb.left, env, self_fields),
                eval_bv_expr(&eb.right, env, self_fields),
            ) && let Some((l, r, ty)) = coerce_bv_pair(lhs, rhs, &eb.left, &eb.right)
                && let BvTy::Bv { width, signed } = ty
            {
                let pred = match (eb.op, signed) {
                    (BinOp::Add(_), false) => Some(format!("(!(BitVec.uaddOverflow ({l}) ({r})))")),
                    (BinOp::Add(_), true) => Some(format!("(!(BitVec.saddOverflow ({l}) ({r})))")),
                    (BinOp::Sub(_), false) => Some(format!("(!(BitVec.usubOverflow ({l}) ({r})))")),
                    (BinOp::Sub(_), true) => Some(format!("(!(BitVec.ssubOverflow ({l}) ({r})))")),
                    (BinOp::Mul(_), false) => Some(format!("(!(BitVec.umulOverflow ({l}) ({r})))")),
                    (BinOp::Mul(_), true) => Some(format!("(!(BitVec.smulOverflow ({l}) ({r})))")),
                    (BinOp::Div(_) | BinOp::Rem(_), _) => Some(format!("(({r}) != 0#{width})")),
                    _ => None,
                };
                if let Some(p) = pred {
                    ovf_checks.push((quote::quote!(#eb).to_string(), p));
                }
            }
        }
        Expr::Paren(p) => collect_expr_overflows(&p.expr, env, self_fields, ovf_checks),
        Expr::Unary(u) => collect_expr_overflows(&u.expr, env, self_fields, ovf_checks),
        _ => {}
    }
}
