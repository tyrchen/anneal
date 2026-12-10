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
    pub termination_proved: bool,
    pub verdict: LoopInvariantVerdict,
    pub failure_stage: Option<String>,
    pub counterexample: Option<Counterexample>,
}

/// One checked allocation-bound / DoS capacity site (`Vec::with_capacity(n)` etc.).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct AllocationBoundResult {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub alloc_expr: String,
    pub bounded_proved: bool,
    pub counterexample: Option<Counterexample>,
}

/// Aggregated unbounded loop-invariant, termination (`@anneal:decreases`), and
/// allocation-bound verification summary.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct LoopInvariantSummary {
    pub loops_checked: usize,
    pub proven_inductive: usize,
    pub synthesized_proven: usize,
    pub termination_proved: usize,
    pub termination_refuted: usize,
    pub refuted: usize,
    pub inconclusive: usize,
    pub results: Vec<LoopInvariantResult>,
    pub alloc_bounds_checked: usize,
    pub alloc_bounds_proved: usize,
    pub alloc_bounds_refuted: usize,
    pub alloc_checks: Vec<AllocationBoundResult>,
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
    dec_thms: Vec<(String, String)>,
    specs: Vec<BvTheoremSpec>,
}

struct PendingRecTermination {
    theorem_name: String,
    crate_name: String,
    rel_path: String,
    line: usize,
    qual_name: String,
    measure: String,
    spec: BvTheoremSpec,
}

struct PendingAllocCheck {
    theorem_name: String,
    crate_name: String,
    rel_path: String,
    line: usize,
    qual_name: String,
    alloc_expr: String,
    spec: BvTheoremSpec,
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
    let mut rec_terms: Vec<PendingRecTermination> = Vec::new();
    let mut alloc_checks: Vec<PendingAllocCheck> = Vec::new();
    let mut thm_counter = 0usize;

    for file in files {
        if file.parse_error.is_some() {
            continue;
        }
        for func in &file.functions {
            if func.is_unsafe || func.has_generics {
                continue;
            }
            // Collect allocation-bound DoS checks on `with_capacity(n)` / `vec![x; n]`.
            collect_alloc_bound_checks(func, repo_idx, contracts, &mut thm_counter, &mut alloc_checks);

            let explicit_invs = &func.doc_loop_invariants;
            let explicit_decs = &func.doc_decreases;
            if !explicit_invs.is_empty() || !explicit_decs.is_empty() {
                let effective_invs: Vec<String> = if explicit_invs.is_empty() {
                    vec!["true".to_owned()]
                } else {
                    explicit_invs.clone()
                };
                if let Some(plan) = build_loop_plan(
                    func,
                    &effective_invs,
                    explicit_decs,
                    false,
                    repo_idx,
                    contracts,
                    &mut thm_counter,
                ) {
                    plans.push(plan);
                } else if !explicit_decs.is_empty() {
                    // Check direct recursive termination (`/// @anneal:decreases <measure>`).
                    collect_recursive_termination(
                        func,
                        explicit_decs,
                        repo_idx,
                        contracts,
                        &mut thm_counter,
                        &mut rec_terms,
                    );
                }
            } else if auto_synthesize {
                // Propose zero-trust candidate invariants for unannotated scalar loops.
                let candidates = synthesize_candidate_loop_invariants(func);
                for cand in candidates {
                    if let Some(plan) = build_loop_plan(
                        func,
                        &[cand],
                        &[],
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

    if plans.is_empty() && rec_terms.is_empty() && alloc_checks.is_empty() {
        return summary;
    }

    let mut all_specs: Vec<BvTheoremSpec> = plans
        .iter()
        .flat_map(|p| p.specs.iter().cloned())
        .collect();
    for r in &rec_terms {
        all_specs.push(r.spec.clone());
    }
    for a in &alloc_checks {
        all_specs.push(a.spec.clone());
    }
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
        let all_dec_proved = plan
            .dec_thms
            .iter()
            .all(|(t, _)| matches!(outcomes.get(t), Some(BvTheoremOutcome::Proved)));
        let has_dec = !plan.dec_thms.is_empty();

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
                    termination_proved: false,
                    verdict: LoopInvariantVerdict::ProvenInductive,
                    failure_stage: None,
                    counterexample: None,
                });
            }
            continue;
        }

        summary.loops_checked += 1;
        if base_ok && step_ok && all_ovf_proved && all_exit_proved && all_dec_proved {
            summary.proven_inductive += 1;
            if has_dec {
                summary.termination_proved += 1;
            }
            summary.results.push(LoopInvariantResult {
                crate_name: plan.crate_name,
                rel_path: plan.rel_path,
                line: plan.line,
                qual_name: plan.qual_name,
                invariant: plan.invariant,
                synthesized: false,
                overflow_free: true,
                postcond_proved: !plan.exit_thms.is_empty(),
                termination_proved: has_dec,
                verdict: LoopInvariantVerdict::ProvenInductive,
                failure_stage: None,
                counterexample: None,
            });
            continue;
        }

        // Check for a concrete refutation in Base -> Step -> Termination -> Overflow -> Exit order.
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
            for (t, measure) in &plan.dec_thms {
                if let Some(BvTheoremOutcome::Refuted(ce)) = outcomes.get(t) {
                    summary.termination_refuted += 1;
                    refuted = Some((
                        "termination_decreases".to_owned(),
                        Counterexample {
                            args: ce.args.clone(),
                            panic_message: format!(
                                "loop termination measure `@anneal:decreases {measure}` does not strictly decrease (potential infinite loop)"
                            ),
                        },
                    ));
                    break;
                }
            }
            if refuted.is_none() {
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
                termination_proved: has_dec && all_dec_proved,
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
                termination_proved: has_dec && all_dec_proved,
                verdict: LoopInvariantVerdict::Inconclusive,
                failure_stage: None,
                counterexample: None,
            });
        }
    }

    // Collect recursive `@anneal:decreases` termination outcomes.
    for r in rec_terms {
        summary.loops_checked += 1;
        match outcomes.get(&r.theorem_name) {
            Some(BvTheoremOutcome::Proved) => {
                summary.proven_inductive += 1;
                summary.termination_proved += 1;
                summary.results.push(LoopInvariantResult {
                    crate_name: r.crate_name,
                    rel_path: r.rel_path,
                    line: r.line,
                    qual_name: r.qual_name,
                    invariant: format!("decreases({})", r.measure),
                    synthesized: false,
                    overflow_free: true,
                    postcond_proved: false,
                    termination_proved: true,
                    verdict: LoopInvariantVerdict::ProvenInductive,
                    failure_stage: None,
                    counterexample: None,
                });
            }
            Some(BvTheoremOutcome::Refuted(ce)) => {
                summary.refuted += 1;
                summary.termination_refuted += 1;
                summary.results.push(LoopInvariantResult {
                    crate_name: r.crate_name,
                    rel_path: r.rel_path,
                    line: r.line,
                    qual_name: r.qual_name.clone(),
                    invariant: format!("decreases({})", r.measure),
                    synthesized: false,
                    overflow_free: true,
                    postcond_proved: false,
                    termination_proved: false,
                    verdict: LoopInvariantVerdict::Refuted,
                    failure_stage: Some("termination_decreases".to_owned()),
                    counterexample: Some(Counterexample {
                        args: ce.args.clone(),
                        panic_message: format!(
                            "recursive call in `{}` does not strictly decrease `{}`",
                            r.qual_name, r.measure
                        ),
                    }),
                });
            }
            _ => {
                summary.inconclusive += 1;
            }
        }
    }

    // Collect allocation-bound DoS outcomes.
    for a in alloc_checks {
        summary.alloc_bounds_checked += 1;
        match outcomes.get(&a.theorem_name) {
            Some(BvTheoremOutcome::Proved) => {
                summary.alloc_bounds_proved += 1;
                summary.alloc_checks.push(AllocationBoundResult {
                    crate_name: a.crate_name,
                    rel_path: a.rel_path,
                    line: a.line,
                    qual_name: a.qual_name,
                    alloc_expr: a.alloc_expr,
                    bounded_proved: true,
                    counterexample: None,
                });
            }
            Some(BvTheoremOutcome::Refuted(ce)) => {
                summary.alloc_bounds_refuted += 1;
                summary.alloc_checks.push(AllocationBoundResult {
                    crate_name: a.crate_name,
                    rel_path: a.rel_path,
                    line: a.line,
                    qual_name: a.qual_name,
                    alloc_expr: a.alloc_expr.clone(),
                    bounded_proved: false,
                    counterexample: Some(Counterexample {
                        args: ce.args.clone(),
                        panic_message: format!(
                            "unbounded allocation `{}` can exceed 1_000_000_000 elements (OOM DoS risk)",
                            a.alloc_expr
                        ),
                    }),
                });
            }
            _ => {}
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

#[allow(clippy::too_many_arguments)]
fn build_loop_plan(
    func: &DiscoveredFunction,
    invariants: &[String],
    decreases: &[String],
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

    // 2b. Termination ranking function (`@anneal:decreases M`):
    //     prove `requires ∧ Inv(s) ∧ cond(s) ⇒ M(next) < M(s)` (and `M(next) >= 0` if signed).
    let mut dec_thms = Vec::new();
    for dec_src in decreases {
        if let Ok(dec_e) = syn::parse_str::<Expr>(dec_src)
            && let (Some(pre_m), Some(post_m)) = (
                eval_bv_expr(&dec_e, &step_env, &empty_self),
                eval_bv_expr(&dec_e, &next_env, &empty_self),
            )
            && let (BvTy::Bv { width: w1, signed }, BvTy::Bv { width: w2, .. }) =
                (pre_m.ty, post_m.ty)
            && w1 == w2
        {
            let goal = if signed {
                format!(
                    "((BitVec.sle 0#{w1} ({})) && (BitVec.slt ({}) ({}))) = true",
                    post_m.expr, post_m.expr, pre_m.expr
                )
            } else {
                format!("(BitVec.ult ({}) ({})) = true", post_m.expr, pre_m.expr)
            };
            let tname = format!("loop_dec_{}", *thm_counter);
            *thm_counter += 1;
            specs.push(BvTheoremSpec {
                name: tname.clone(),
                binders: step_binders.clone(),
                preconditions: step_preconds.clone(),
                goal,
            });
            dec_thms.push((tname, dec_src.clone()));
        }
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
        dec_thms,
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

// =========================================================================
// Direct Recursive Termination Proofs (`@anneal:decreases`)
// =========================================================================

fn collect_recursive_termination(
    func: &DiscoveredFunction,
    decreases: &[String],
    repo_idx: &RepoTypeIndex,
    contracts: &ContractBook,
    thm_counter: &mut usize,
    out: &mut Vec<PendingRecTermination>,
) {
    let mut binders: Vec<(String, String, BvTy)> = Vec::new();
    let mut param_names: Vec<String> = Vec::new();
    let mut env: BTreeMap<String, BvVal> = BTreeMap::new();
    let mut preconds: Vec<String> = Vec::new();
    let empty_self = BTreeMap::new();

    for arg in &func.sig.inputs {
        let syn::FnArg::Typed(pt) = arg else {
            return;
        };
        let Pat::Ident(pi) = pt.pat.as_ref() else {
            return;
        };
        let base = unwrap_transparent_wrapper(&pt.ty);
        let (sty, is_nz) = if let Some(nz) = parse_nonzero_scalar_type(base) {
            (nz, true)
        } else if let Some(st) = parse_scalar_type(base, &repo_idx.unit_enums) {
            (st, false)
        } else {
            return;
        };
        let Some(bty) = BvTy::from_scalar(sty) else {
            return;
        };
        let pname = pi.ident.to_string();
        let lname = sanitize_lean_ident(&pname);
        binders.push((lname.clone(), pname.clone(), bty));
        param_names.push(pname.clone());
        env.insert(pname, BvVal { expr: lname.clone(), ty: bty });
        if is_nz && let BvTy::Bv { width, .. } = bty {
            preconds.push(format!("({lname} != 0#{width}) = true"));
        }
    }

    let mut reqs = func.doc_requires.clone();
    if let Some(ov) = contracts
        .overlay
        .function_contracts
        .get(&func.qual_name)
        .or_else(|| contracts.overlay.function_contracts.get(&func.bare_name))
    {
        for r in &ov.requires {
            if !reqs.contains(r) {
                reqs.push(r.clone());
            }
        }
    }
    for req_src in &reqs {
        if let Ok(e) = syn::parse_str::<Expr>(req_src)
            && let Some(bv) = eval_bv_expr(&e, &env, &empty_self)
            && bv.ty == BvTy::Bool
        {
            preconds.push(format!("({}) = true", bv.expr));
        }
    }

    let mut rec_calls: Vec<(usize, Vec<Expr>, Vec<String>)> = Vec::new();
    walk_recursive_calls(
        &func.block,
        &func.bare_name,
        param_names.len(),
        &env,
        &empty_self,
        &mut preconds,
        &mut rec_calls,
    );

    for dec_src in decreases {
        let Ok(dec_e) = syn::parse_str::<Expr>(dec_src) else {
            continue;
        };
        let Some(pre_m) = eval_bv_expr(&dec_e, &env, &empty_self) else {
            continue;
        };
        let BvTy::Bv { width, signed } = pre_m.ty else {
            continue;
        };
        for (line, call_args, guards) in &rec_calls {
            let mut next_env = env.clone();
            let mut all_ok = true;
            for (pname, arg_e) in param_names.iter().zip(call_args.iter()) {
                if let Some(av) = eval_bv_expr(arg_e, &env, &empty_self) {
                    next_env.insert(pname.clone(), av);
                } else {
                    all_ok = false;
                    break;
                }
            }
            if !all_ok {
                continue;
            }
            let Some(post_m) = eval_bv_expr(&dec_e, &next_env, &empty_self) else {
                continue;
            };
            let goal = if signed {
                format!(
                    "((BitVec.sle 0#{width} ({})) && (BitVec.slt ({}) ({}))) = true",
                    post_m.expr, post_m.expr, pre_m.expr
                )
            } else {
                format!("(BitVec.ult ({}) ({})) = true", post_m.expr, pre_m.expr)
            };
            let tname = format!("rec_dec_{}", *thm_counter);
            *thm_counter += 1;
            out.push(PendingRecTermination {
                theorem_name: tname.clone(),
                crate_name: func.crate_name.clone(),
                rel_path: func.rel_path.clone(),
                line: *line,
                qual_name: func.qual_name.clone(),
                measure: dec_src.clone(),
                spec: BvTheoremSpec {
                    name: tname,
                    binders: binders.clone(),
                    preconditions: guards.clone(),
                    goal,
                },
            });
        }
    }
}

fn walk_recursive_calls(
    block: &syn::Block,
    target_name: &str,
    arity: usize,
    env: &BTreeMap<String, BvVal>,
    self_fields: &BTreeMap<String, BvVal>,
    guards: &mut Vec<String>,
    out: &mut Vec<(usize, Vec<Expr>, Vec<String>)>,
) {
    let saved = guards.len();
    for stmt in &block.stmts {
        match stmt {
            Stmt::Expr(Expr::If(eif), _) if eif.else_branch.is_none() => {
                let is_early_ret = eif
                    .then_branch
                    .stmts
                    .last()
                    .is_some_and(|s| matches!(s, Stmt::Expr(Expr::Return(_), _)));
                let cond_opt = eval_bv_expr(&eif.cond, env, self_fields)
                    .filter(|v| v.ty == BvTy::Bool);
                let mut then_g = guards.clone();
                if let Some(c) = &cond_opt {
                    then_g.push(format!("({}) = true", c.expr));
                }
                walk_recursive_calls(
                    &eif.then_branch,
                    target_name,
                    arity,
                    env,
                    self_fields,
                    &mut then_g,
                    out,
                );
                if is_early_ret && let Some(c) = cond_opt {
                    guards.push(format!("(!({})) = true", c.expr));
                }
            }
            Stmt::Expr(expr, _) => {
                walk_recursive_expr(expr, target_name, arity, env, self_fields, guards, out);
            }
            Stmt::Local(loc) => {
                if let Some(init) = &loc.init {
                    walk_recursive_expr(&init.expr, target_name, arity, env, self_fields, guards, out);
                }
            }
            _ => {}
        }
    }
    guards.truncate(saved);
}

fn walk_recursive_expr(
    expr: &Expr,
    target_name: &str,
    arity: usize,
    env: &BTreeMap<String, BvVal>,
    self_fields: &BTreeMap<String, BvVal>,
    guards: &mut Vec<String>,
    out: &mut Vec<(usize, Vec<Expr>, Vec<String>)>,
) {
    match expr {
        Expr::Call(ec) => {
            for a in &ec.args {
                walk_recursive_expr(a, target_name, arity, env, self_fields, guards, out);
            }
            if let Expr::Path(ep) = ec.func.as_ref()
                && ep.path.segments.last().is_some_and(|s| s.ident == target_name)
                && ec.args.len() == arity
            {
                let line = ec.paren_token.span.open().start().line;
                out.push((line, ec.args.iter().cloned().collect(), guards.clone()));
            }
        }
        Expr::If(eif) => {
            let cond_opt = eval_bv_expr(&eif.cond, env, self_fields)
                .filter(|v| v.ty == BvTy::Bool);
            let mut then_g = guards.clone();
            if let Some(c) = &cond_opt {
                then_g.push(format!("({}) = true", c.expr));
            }
            walk_recursive_calls(&eif.then_branch, target_name, arity, env, self_fields, &mut then_g, out);
            if let Some((_, else_e)) = &eif.else_branch {
                let mut else_g = guards.clone();
                if let Some(c) = &cond_opt {
                    else_g.push(format!("(!({})) = true", c.expr));
                }
                walk_recursive_expr(else_e, target_name, arity, env, self_fields, &mut else_g, out);
            }
        }
        Expr::Block(eb) => walk_recursive_calls(&eb.block, target_name, arity, env, self_fields, guards, out),
        Expr::Binary(eb) => {
            walk_recursive_expr(&eb.left, target_name, arity, env, self_fields, guards, out);
            walk_recursive_expr(&eb.right, target_name, arity, env, self_fields, guards, out);
        }
        Expr::Unary(eu) => walk_recursive_expr(&eu.expr, target_name, arity, env, self_fields, guards, out),
        Expr::Paren(ep) => walk_recursive_expr(&ep.expr, target_name, arity, env, self_fields, guards, out),
        Expr::Return(er) => {
            if let Some(e) = &er.expr {
                walk_recursive_expr(e, target_name, arity, env, self_fields, guards, out);
            }
        }
        _ => {}
    }
}

// =========================================================================
// Unbounded Allocation / Capacity DoS Audit (`with_capacity(n)` / `vec![x; n]`)
// =========================================================================

const ALLOC_DOS_LIMIT: u64 = 1_000_000_000;

fn collect_alloc_bound_checks(
    func: &DiscoveredFunction,
    repo_idx: &RepoTypeIndex,
    contracts: &ContractBook,
    thm_counter: &mut usize,
    out: &mut Vec<PendingAllocCheck>,
) {
    let fblock = &func.block;
    let body_src = quote::quote!(#fblock).to_string();
    if !body_src.contains("with_capacity") && !body_src.contains("vec !") {
        return;
    }

    let mut binders: Vec<(String, String, BvTy)> = Vec::new();
    let mut env: BTreeMap<String, BvVal> = BTreeMap::new();
    let mut preconds: Vec<String> = Vec::new();
    let mut param_set: BTreeSet<String> = BTreeSet::new();
    let empty_self = BTreeMap::new();

    for arg in &func.sig.inputs {
        let syn::FnArg::Typed(pt) = arg else {
            continue;
        };
        let Pat::Ident(pi) = pt.pat.as_ref() else {
            continue;
        };
        let base = unwrap_transparent_wrapper(&pt.ty);
        if let Some(st) = parse_scalar_type(base, &repo_idx.unit_enums)
            .or_else(|| parse_nonzero_scalar_type(base))
            && let Some(bty) = BvTy::from_scalar(st)
        {
            let pname = pi.ident.to_string();
            let lname = sanitize_lean_ident(&pname);
            binders.push((lname.clone(), pname.clone(), bty));
            param_set.insert(pname.clone());
            env.insert(pname, BvVal { expr: lname, ty: bty });
        }
    }
    if param_set.is_empty() {
        return;
    }

    for req_src in &func.doc_requires {
        if let Ok(e) = syn::parse_str::<Expr>(req_src)
            && let Some(bv) = eval_bv_expr(&e, &env, &empty_self)
            && bv.ty == BvTy::Bool
        {
            preconds.push(format!("({}) = true", bv.expr));
        }
    }
    if let Some(ov) = contracts
        .overlay
        .function_contracts
        .get(&func.qual_name)
        .or_else(|| contracts.overlay.function_contracts.get(&func.bare_name))
    {
        for req_src in &ov.requires {
            if let Ok(e) = syn::parse_str::<Expr>(req_src)
                && let Some(bv) = eval_bv_expr(&e, &env, &empty_self)
                && bv.ty == BvTy::Bool
            {
                preconds.push(format!("({}) = true", bv.expr));
            }
        }
    }

    let mut sites: Vec<(usize, String, Expr, Vec<String>)> = Vec::new();
    walk_alloc_sites(&func.block, &mut env, &empty_self, &mut preconds, &mut sites);

    for (line, label, cap_expr, guards) in sites {
        // Only audit allocations driven by an explicit function parameter (skip constants & slice.len()).
        let expr_str = quote::quote!(#cap_expr).to_string();
        let uses_param = expr_str
            .split(|c: char| !c.is_alphanumeric() && c != '_')
            .any(|tok| param_set.contains(tok));
        if !uses_param {
            continue;
        }
        let Some(cap_bv) = eval_bv_expr(&cap_expr, &env, &empty_self) else {
            continue;
        };
        let BvTy::Bv { width: 64, signed: false } = cap_bv.ty else {
            continue;
        };
        let tname = format!("alloc_bound_{}", *thm_counter);
        *thm_counter += 1;
        out.push(PendingAllocCheck {
            theorem_name: tname.clone(),
            crate_name: func.crate_name.clone(),
            rel_path: func.rel_path.clone(),
            line,
            qual_name: func.qual_name.clone(),
            alloc_expr: format!("{label}({expr_str})"),
            spec: BvTheoremSpec {
                name: tname,
                binders: binders.clone(),
                preconditions: guards,
                goal: format!("(BitVec.ule ({}) {ALLOC_DOS_LIMIT}#64) = true", cap_bv.expr),
            },
        });
    }
}

fn walk_alloc_sites(
    block: &syn::Block,
    env: &mut BTreeMap<String, BvVal>,
    self_fields: &BTreeMap<String, BvVal>,
    guards: &mut Vec<String>,
    out: &mut Vec<(usize, String, Expr, Vec<String>)>,
) {
    let saved_g = guards.len();
    let saved_e = env.clone();
    for stmt in &block.stmts {
        match stmt {
            Stmt::Local(loc) => {
                if let Some(init) = &loc.init {
                    walk_alloc_expr(&init.expr, env, self_fields, guards, out);
                    let pname = match &loc.pat {
                        Pat::Ident(pi) => Some(pi.ident.to_string()),
                        Pat::Type(pt) => match pt.pat.as_ref() {
                            Pat::Ident(pi) => Some(pi.ident.to_string()),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(name) = pname
                        && let Some(val) = eval_bv_expr(&init.expr, env, self_fields)
                    {
                        env.insert(name, coerce_local_type_hint(loc, val));
                    }
                }
            }
            Stmt::Expr(Expr::If(eif), _) if eif.else_branch.is_none() => {
                let is_early_ret = eif
                    .then_branch
                    .stmts
                    .last()
                    .is_some_and(|s| matches!(s, Stmt::Expr(Expr::Return(_), _)));
                let cond_opt = eval_bv_expr(&eif.cond, env, self_fields)
                    .filter(|v| v.ty == BvTy::Bool);
                let mut then_g = guards.clone();
                if let Some(c) = &cond_opt {
                    then_g.push(format!("({}) = true", c.expr));
                }
                let mut then_e = env.clone();
                walk_alloc_sites(&eif.then_branch, &mut then_e, self_fields, &mut then_g, out);
                if is_early_ret && let Some(c) = cond_opt {
                    guards.push(format!("(!({})) = true", c.expr));
                }
            }
            Stmt::Expr(expr, _) => walk_alloc_expr(expr, env, self_fields, guards, out),
            _ => {}
        }
    }
    guards.truncate(saved_g);
    *env = saved_e;
}

fn walk_alloc_expr(
    expr: &Expr,
    env: &mut BTreeMap<String, BvVal>,
    self_fields: &BTreeMap<String, BvVal>,
    guards: &mut Vec<String>,
    out: &mut Vec<(usize, String, Expr, Vec<String>)>,
) {
    match expr {
        Expr::Call(ec) => {
            if let Expr::Path(ep) = ec.func.as_ref()
                && ep.path.segments.len() >= 2
                && ep.path.segments.last().is_some_and(|s| s.ident == "with_capacity")
                && ec.args.len() == 1
            {
                let ty = &ep.path.segments[ep.path.segments.len() - 2].ident;
                if matches!(
                    ty.to_string().as_str(),
                    "Vec" | "String" | "HashMap" | "HashSet" | "VecDeque" | "BytesMut"
                ) {
                    let line = ec.paren_token.span.open().start().line;
                    out.push((line, format!("{ty}::with_capacity"), ec.args[0].clone(), guards.clone()));
                }
            }
            for a in &ec.args {
                walk_alloc_expr(a, env, self_fields, guards, out);
            }
        }
        Expr::Macro(em)
            if em
                .mac
                .path
                .segments
                .last()
                .is_some_and(|s| s.ident == "vec") =>
        {
            let toks = em.mac.tokens.to_string();
            if let Some((_, count_str)) = toks.split_once(';')
                && let Ok(count_e) = syn::parse_str::<Expr>(count_str.trim())
            {
                let line = em.mac.bang_token.span.start().line;
                out.push((line, "vec![_; n]".to_owned(), count_e, guards.clone()));
            }
        }
        Expr::If(eif) => {
            let cond_opt = eval_bv_expr(&eif.cond, env, self_fields)
                .filter(|v| v.ty == BvTy::Bool);
            let mut then_g = guards.clone();
            if let Some(c) = &cond_opt {
                then_g.push(format!("({}) = true", c.expr));
            }
            let mut then_e = env.clone();
            walk_alloc_sites(&eif.then_branch, &mut then_e, self_fields, &mut then_g, out);
            if let Some((_, else_e)) = &eif.else_branch {
                let mut else_g = guards.clone();
                if let Some(c) = &cond_opt {
                    else_g.push(format!("(!({})) = true", c.expr));
                }
                let mut else_env = env.clone();
                walk_alloc_expr(else_e, &mut else_env, self_fields, &mut else_g, out);
            }
        }
        Expr::Block(eb) => walk_alloc_sites(&eb.block, env, self_fields, guards, out),
        Expr::Return(er) => {
            if let Some(e) = &er.expr {
                walk_alloc_expr(e, env, self_fields, guards, out);
            }
        }
        _ => {}
    }
}
