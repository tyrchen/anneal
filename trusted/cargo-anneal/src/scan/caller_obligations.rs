// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Caller-side `@anneal:requires` obligation verification via Lean 4
//! `bv_decide` (`Std.Tactic.BVDecide` + bundled `cadical`).
//!
//! When a callee function `B(p1, ..., pk)` declares `/// @anneal:requires P`,
//! proving `B` alone is only half of the Assume-Guarantee contract — every
//! caller `A` invoking `B(a1, ..., ak)` must actually establish `P[p_i := a_i]`
//! under `A`'s own preconditions, struct invariants, and path guards (`if`,
//! early `return`, `assert!`).
//!
//! This pass checks every call site across the workspace in one batched Lean 4
//! `bv_decide` invocation and refutes unguarded call sites with exact SAT
//! counterexamples (`CallerObligationVerdict::Violated`).

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

use quote::quote;
use serde::{Deserialize, Serialize};
use syn::{
    BinOp, Expr, Lit, Pat, Stmt, UnOp,
    visit_mut::{self, VisitMut},
};

use super::{
    contracts::ContractBook,
    discovery::{
        DiscoveredFunction, ParsedSourceFile, RepoTypeIndex, ScalarTy, parse_nonzero_scalar_type,
        parse_scalar_type, unwrap_transparent_wrapper,
    },
    isolate::extract_field_chain,
    probe::Counterexample,
    prove::ScanToolchain,
};

/// Outcome of one caller-side precondition obligation check.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CallerObligationVerdict {
    /// Formally proved by Lean 4 `bv_decide` across all $2^W$ caller inputs.
    Proven,
    /// Refuted by Lean 4 `bv_decide` with a concrete caller input counterexample.
    Violated,
    /// Could not be decided within the SMT budget or uses unmodeled expressions.
    Inconclusive,
}

/// One checked call site `(caller -> callee, requires_clause)`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CallerObligationResult {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub caller_qual_name: String,
    pub callee_qual_name: String,
    pub callee_requires: String,
    pub substituted_expr: String,
    pub verdict: CallerObligationVerdict,
    pub counterexample: Option<Counterexample>,
}

/// Aggregated caller-side `@anneal:requires` verification summary.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct CallerObligationSummary {
    pub callees_with_requires: usize,
    pub call_sites_checked: usize,
    pub proven: usize,
    pub violated: usize,
    pub inconclusive: usize,
    pub results: Vec<CallerObligationResult>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BvTy {
    Bv { width: u32, signed: bool },
    Bool,
}

impl BvTy {
    pub(super) fn from_scalar(ty: ScalarTy) -> Option<Self> {
        match ty {
            ScalarTy::U8 => Some(Self::Bv { width: 8, signed: false }),
            ScalarTy::U16 => Some(Self::Bv { width: 16, signed: false }),
            ScalarTy::U32 => Some(Self::Bv { width: 32, signed: false }),
            ScalarTy::U64 | ScalarTy::Usize => Some(Self::Bv { width: 64, signed: false }),
            ScalarTy::U128 => Some(Self::Bv { width: 128, signed: false }),
            ScalarTy::I8 => Some(Self::Bv { width: 8, signed: true }),
            ScalarTy::I16 => Some(Self::Bv { width: 16, signed: true }),
            ScalarTy::I32 => Some(Self::Bv { width: 32, signed: true }),
            ScalarTy::I64 | ScalarTy::Isize => Some(Self::Bv { width: 64, signed: true }),
            ScalarTy::I128 => Some(Self::Bv { width: 128, signed: true }),
            ScalarTy::Bool => Some(Self::Bool),
            ScalarTy::Unit => None,
        }
    }

    pub(super) fn lean_type(self) -> String {
        match self {
            Self::Bv { width, .. } => format!("BitVec {width}"),
            Self::Bool => "Bool".to_owned(),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct BvVal {
    pub(super) expr: String,
    pub(super) ty: BvTy,
}

#[derive(Clone, Debug)]
struct CalleeContract {
    qual_name: String,
    bare_name: String,
    impl_type: Option<String>,
    has_receiver: bool,
    param_names: Vec<String>,
    requires: Vec<String>,
}

struct PendingCallObligation {
    theorem_name: String,
    crate_name: String,
    rel_path: String,
    line: usize,
    caller_qual_name: String,
    callee_qual_name: String,
    callee_requires: String,
    substituted_expr: String,
    binders: Vec<(String, String, BvTy)>,
    preconditions: Vec<String>,
    goal: String,
}

/// Verify caller-side `@anneal:requires` obligations across the workspace.
pub fn run_caller_obligations_audit(
    files: &[ParsedSourceFile],
    repo_idx: &RepoTypeIndex,
    contracts: &ContractBook,
    tc: &ScanToolchain,
) -> CallerObligationSummary {
    let mut summary = CallerObligationSummary::default();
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

    // 1. Collect all callees with explicit `@anneal:requires` (doc or overlay).
    let mut callees: Vec<CalleeContract> = Vec::new();
    for file in files {
        if file.parse_error.is_some() {
            continue;
        }
        for func in &file.functions {
            let mut reqs: Vec<String> = func.doc_requires.clone();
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
            if reqs.is_empty() {
                continue;
            }
            let has_receiver = func
                .sig
                .inputs
                .iter()
                .any(|a| matches!(a, syn::FnArg::Receiver(_)));
            let mut param_names = Vec::new();
            let mut ok = true;
            for arg in &func.sig.inputs {
                match arg {
                    syn::FnArg::Receiver(_) => {}
                    syn::FnArg::Typed(pt) => match pt.pat.as_ref() {
                        Pat::Ident(pi) => param_names.push(pi.ident.to_string()),
                        _ => {
                            ok = false;
                            break;
                        }
                    },
                }
            }
            if !ok {
                continue;
            }
            callees.push(CalleeContract {
                qual_name: func.qual_name.clone(),
                bare_name: func.bare_name.clone(),
                impl_type: func.impl_type.clone(),
                has_receiver,
                param_names,
                requires: reqs,
            });
        }
    }

    summary.callees_with_requires = callees.len();
    if callees.is_empty() {
        return summary;
    }

    // Index callees by bare name (for free calls) and (impl_type, bare_name) (for assoc/method calls).
    let mut free_by_name: BTreeMap<String, Vec<&CalleeContract>> = BTreeMap::new();
    let mut assoc_by_key: BTreeMap<(String, String), &CalleeContract> = BTreeMap::new();
    for c in &callees {
        if let Some(ty) = &c.impl_type {
            assoc_by_key.insert((ty.clone(), c.bare_name.clone()), c);
        } else {
            free_by_name.entry(c.bare_name.clone()).or_default().push(c);
        }
    }

    // 2. Scan all callers and harvest path-sensitive call-site obligations.
    let mut pending: Vec<PendingCallObligation> = Vec::new();
    for file in files {
        if file.parse_error.is_some() {
            continue;
        }
        for caller in &file.functions {
            collect_caller_obligations(
                caller,
                repo_idx,
                contracts,
                &free_by_name,
                &assoc_by_key,
                &mut pending,
            );
        }
    }

    summary.call_sites_checked = pending.len();
    if pending.is_empty() {
        return summary;
    }

    // 3. Discharge all call-site obligations in one batched Lean 4 `bv_decide` run.
    let outcomes = run_batched_bv_theorems(
        lean_bin,
        lean_bin_dir,
        tc,
        &pending
            .iter()
            .map(|p| BvTheoremSpec {
                name: p.theorem_name.clone(),
                binders: p.binders.clone(),
                preconditions: p.preconditions.clone(),
                goal: p.goal.clone(),
            })
            .collect::<Vec<_>>(),
    );

    for p in pending {
        let (verdict, ce) = match outcomes.get(&p.theorem_name) {
            Some(BvTheoremOutcome::Proved) => {
                summary.proven += 1;
                (CallerObligationVerdict::Proven, None)
            }
            Some(BvTheoremOutcome::Refuted(ce)) => {
                summary.violated += 1;
                (
                    CallerObligationVerdict::Violated,
                    Some(Counterexample {
                        args: ce.args.clone(),
                        panic_message: format!(
                            "caller `{}` can violate callee `{}` precondition `{}` (substituted: `{}`)",
                            p.caller_qual_name,
                            p.callee_qual_name,
                            p.callee_requires,
                            p.substituted_expr
                        ),
                    }),
                )
            }
            _ => {
                summary.inconclusive += 1;
                (CallerObligationVerdict::Inconclusive, None)
            }
        };
        summary.results.push(CallerObligationResult {
            crate_name: p.crate_name,
            rel_path: p.rel_path,
            line: p.line,
            caller_qual_name: p.caller_qual_name,
            callee_qual_name: p.callee_qual_name,
            callee_requires: p.callee_requires,
            substituted_expr: p.substituted_expr,
            verdict,
            counterexample: ce,
        });
    }

    summary
}

fn resolve_caller_scalar_ty(ty: &syn::Type, repo_idx: &RepoTypeIndex) -> Option<(ScalarTy, bool)> {
    let base = unwrap_transparent_wrapper(ty);
    if let Some(nz) = parse_nonzero_scalar_type(base) {
        return Some((nz, true));
    }
    if let Some(st) = parse_scalar_type(base, &repo_idx.unit_enums) {
        return Some((st, false));
    }
    if let syn::Type::Path(tp) = base
        && tp.qself.is_none()
        && let Some(seg) = tp.path.segments.last()
        && matches!(seg.arguments, syn::PathArguments::None)
    {
        let ident = seg.ident.to_string();
        if let Some(&st) = repo_idx
            .type_aliases
            .get(&ident)
            .or_else(|| repo_idx.newtype_scalars.get(&ident))
        {
            return Some((st, repo_idx.newtype_nonzeros.contains(&ident)));
        }
    }
    None
}

fn collect_caller_obligations(
    caller: &DiscoveredFunction,
    repo_idx: &RepoTypeIndex,
    contracts: &ContractBook,
    free_by_name: &BTreeMap<String, Vec<&CalleeContract>>,
    assoc_by_key: &BTreeMap<(String, String), &CalleeContract>,
    out: &mut Vec<PendingCallObligation>,
) {
    let mut env: BTreeMap<String, BvVal> = BTreeMap::new();
    let mut binders: Vec<(String, String, BvTy)> = Vec::new();
    let mut base_preconds: Vec<String> = Vec::new();
    let mut self_fields: BTreeMap<String, BvVal> = BTreeMap::new();

    // Register caller scalar parameters.
    for arg in &caller.sig.inputs {
        match arg {
            syn::FnArg::Receiver(_) => {
                if let Some(sname) = &caller.impl_type
                    && let Some(smap) = repo_idx.structs.get(sname)
                {
                    for (fname, &sty) in &smap.scalar_fields {
                        if let Some(bty) = BvTy::from_scalar(sty) {
                            let lname = format!("self_{fname}");
                            binders.push((lname.clone(), format!("self.{fname}"), bty));
                            let val = BvVal { expr: lname.clone(), ty: bty };
                            self_fields.insert(fname.clone(), val.clone());
                            env.insert(format!("self.{fname}"), val);
                            if smap.nonzero_fields.contains_key(fname)
                                && let BvTy::Bv { width, .. } = bty
                            {
                                base_preconds.push(format!("({lname} != 0#{width}) = true"));
                            }
                        }
                    }
                    // Include explicit + inferred struct invariants on `self`.
                    for inv_src in &smap.doc_invariants {
                        if let Ok(e) = syn::parse_str::<Expr>(inv_src)
                            && let Some(bv) = eval_bv_expr(&e, &env, &self_fields)
                            && bv.ty == BvTy::Bool
                        {
                            base_preconds.push(format!("({}) = true", bv.expr));
                        }
                    }
                    if let Some(inferred) = contracts.inferred_struct_invariants.get(sname) {
                        for inv in inferred {
                            let s = inv.display_for("self");
                            if let Ok(e) = syn::parse_str::<Expr>(&s)
                                && let Some(bv) = eval_bv_expr(&e, &env, &self_fields)
                                && bv.ty == BvTy::Bool
                            {
                                base_preconds.push(format!("({}) = true", bv.expr));
                            }
                        }
                    }
                }
            }
            syn::FnArg::Typed(pt) => {
                let pname = match pt.pat.as_ref() {
                    Pat::Ident(pi) => pi.ident.to_string(),
                    Pat::TupleStruct(pts) if pts.elems.len() == 1 => {
                        if let Pat::Ident(pi) = &pts.elems[0] {
                            pi.ident.to_string()
                        } else {
                            continue;
                        }
                    }
                    _ => continue,
                };
                if let Some((sty, is_nz)) = resolve_caller_scalar_ty(&pt.ty, repo_idx)
                    && let Some(bty) = BvTy::from_scalar(sty)
                {
                    let lname = sanitize_lean_ident(&pname);
                    binders.push((lname.clone(), pname.clone(), bty));
                    env.insert(pname, BvVal { expr: lname.clone(), ty: bty });
                    if is_nz && let BvTy::Bv { width, .. } = bty {
                        base_preconds.push(format!("({lname} != 0#{width}) = true"));
                    }
                }
            }
        }
    }

    // Include caller's own `@anneal:requires` preconditions.
    for req_src in &caller.doc_requires {
        if let Ok(e) = syn::parse_str::<Expr>(req_src)
            && let Some(bv) = eval_bv_expr(&e, &env, &self_fields)
            && bv.ty == BvTy::Bool
        {
            base_preconds.push(format!("({}) = true", bv.expr));
        }
    }
    if let Some(ov) = contracts
        .overlay
        .function_contracts
        .get(&caller.qual_name)
        .or_else(|| contracts.overlay.function_contracts.get(&caller.bare_name))
    {
        for req_src in &ov.requires {
            if let Ok(e) = syn::parse_str::<Expr>(req_src)
                && let Some(bv) = eval_bv_expr(&e, &env, &self_fields)
                && bv.ty == BvTy::Bool
            {
                base_preconds.push(format!("({}) = true", bv.expr));
            }
        }
    }

    let mut ctx = CallerWalkCtx {
        caller,
        free_by_name,
        assoc_by_key,
        binders: &binders,
        self_fields: &self_fields,
        out,
    };
    ctx.walk_block(&caller.block, &mut env, &mut base_preconds);
}

struct CallerWalkCtx<'a> {
    caller: &'a DiscoveredFunction,
    free_by_name: &'a BTreeMap<String, Vec<&'a CalleeContract>>,
    assoc_by_key: &'a BTreeMap<(String, String), &'a CalleeContract>,
    binders: &'a [(String, String, BvTy)],
    self_fields: &'a BTreeMap<String, BvVal>,
    out: &'a mut Vec<PendingCallObligation>,
}

impl<'a> CallerWalkCtx<'a> {
    fn walk_block(
        &mut self,
        block: &syn::Block,
        env: &mut BTreeMap<String, BvVal>,
        guards: &mut Vec<String>,
    ) {
        let saved_guards = guards.len();
        let saved_env = env.clone();
        for stmt in &block.stmts {
            match stmt {
                Stmt::Local(loc) => {
                    if let Some(init) = &loc.init {
                        self.walk_expr(&init.expr, env, guards);
                        if let Some((_, diverge)) = &init.diverge {
                            self.walk_expr(diverge, env, guards);
                        }
                        if let Pat::Ident(pi) = &loc.pat
                            && let Some(val) = eval_bv_expr(&init.expr, env, self.self_fields)
                        {
                            env.insert(pi.ident.to_string(), val);
                        }
                    }
                }
                Stmt::Expr(expr, _) => {
                    // Handle early-return guard: `if cond { return ...; }` => `!cond` holds afterwards!
                    if let Expr::If(eif) = expr
                        && eif.else_branch.is_none()
                        && block_always_returns(&eif.then_branch)
                    {
                        self.walk_expr(&eif.cond, env, guards);
                        if let Some(cond_bv) = eval_bv_expr(&eif.cond, env, self.self_fields)
                            && cond_bv.ty == BvTy::Bool
                        {
                            let mut then_guards = guards.clone();
                            then_guards.push(format!("({}) = true", cond_bv.expr));
                            let mut then_env = env.clone();
                            self.walk_block(&eif.then_branch, &mut then_env, &mut then_guards);
                            guards.push(format!("(!({})) = true", cond_bv.expr));
                            continue;
                        }
                    }
                    // Handle `assert!(cond)` / `debug_assert!(cond)` => `cond` holds afterwards!
                    if let Expr::Macro(em) = expr
                        && let Some(seg) = em.mac.path.segments.last()
                        && matches!(seg.ident.to_string().as_str(), "assert" | "debug_assert")
                        && let Ok(cond_expr) = em.mac.parse_body::<Expr>()
                        && let Some(cond_bv) = eval_bv_expr(&cond_expr, env, self.self_fields)
                        && cond_bv.ty == BvTy::Bool
                    {
                        guards.push(format!("({}) = true", cond_bv.expr));
                        continue;
                    }
                    self.walk_expr(expr, env, guards);
                }
                Stmt::Macro(sm) => {
                    if let Some(seg) = sm.mac.path.segments.last()
                        && matches!(seg.ident.to_string().as_str(), "assert" | "debug_assert")
                        && let Ok(cond_expr) = sm.mac.parse_body::<Expr>()
                        && let Some(cond_bv) = eval_bv_expr(&cond_expr, env, self.self_fields)
                        && cond_bv.ty == BvTy::Bool
                    {
                        guards.push(format!("({}) = true", cond_bv.expr));
                    }
                }
                Stmt::Item(_) => {}
            }
        }
        guards.truncate(saved_guards);
        *env = saved_env;
    }

    fn walk_expr(
        &mut self,
        expr: &Expr,
        env: &mut BTreeMap<String, BvVal>,
        guards: &mut Vec<String>,
    ) {
        match expr {
            Expr::Call(ec) => {
                for a in &ec.args {
                    self.walk_expr(a, env, guards);
                }
                if let Some(callee) = self.resolve_callee_call(ec)
                    && !callee.has_receiver
                    && ec.args.len() == callee.param_names.len()
                {
                    let args: Vec<&Expr> = ec.args.iter().collect();
                    self.emit_call_obligations(callee, &args, ec.paren_token.span.open().start().line, env, guards);
                }
            }
            Expr::MethodCall(mc) => {
                self.walk_expr(&mc.receiver, env, guards);
                for a in &mc.args {
                    self.walk_expr(a, env, guards);
                }
                // Check `self.method(args...)` calls on the same struct type.
                if let Expr::Path(ep) = mc.receiver.as_ref()
                    && ep.path.is_ident("self")
                    && let Some(owner) = &self.caller.impl_type
                    && let Some(callee) =
                        self.assoc_by_key.get(&(owner.clone(), mc.method.to_string()))
                    && callee.has_receiver
                    && mc.args.len() == callee.param_names.len()
                {
                    let args: Vec<&Expr> = mc.args.iter().collect();
                    self.emit_call_obligations(callee, &args, mc.method.span().start().line, env, guards);
                }
            }
            Expr::If(eif) => {
                self.walk_expr(&eif.cond, env, guards);
                let cond_opt = eval_bv_expr(&eif.cond, env, self.self_fields)
                    .filter(|v| v.ty == BvTy::Bool);
                let mut then_guards = guards.clone();
                if let Some(c) = &cond_opt {
                    then_guards.push(format!("({}) = true", c.expr));
                }
                let mut then_env = env.clone();
                self.walk_block(&eif.then_branch, &mut then_env, &mut then_guards);
                if let Some((_, else_e)) = &eif.else_branch {
                    let mut else_guards = guards.clone();
                    if let Some(c) = &cond_opt {
                        else_guards.push(format!("(!({})) = true", c.expr));
                    }
                    let mut else_env = env.clone();
                    self.walk_expr(else_e, &mut else_env, &mut else_guards);
                }
            }
            Expr::Block(eb) => self.walk_block(&eb.block, env, guards),
            Expr::Binary(eb) => {
                self.walk_expr(&eb.left, env, guards);
                self.walk_expr(&eb.right, env, guards);
            }
            Expr::Unary(eu) => self.walk_expr(&eu.expr, env, guards),
            Expr::Paren(ep) => self.walk_expr(&ep.expr, env, guards),
            Expr::Group(eg) => self.walk_expr(&eg.expr, env, guards),
            Expr::Cast(ec) => self.walk_expr(&ec.expr, env, guards),
            Expr::Return(er) => {
                if let Some(e) = &er.expr {
                    self.walk_expr(e, env, guards);
                }
            }
            Expr::Try(et) => self.walk_expr(&et.expr, env, guards),
            Expr::Await(ea) => self.walk_expr(&ea.base, env, guards),
            Expr::Assign(ea) => {
                self.walk_expr(&ea.right, env, guards);
                if let Expr::Path(ep) = ea.left.as_ref()
                    && ep.qself.is_none()
                    && ep.path.segments.len() == 1
                {
                    let name = ep.path.segments[0].ident.to_string();
                    if let Some(val) = eval_bv_expr(&ea.right, env, self.self_fields) {
                        env.insert(name, val);
                    } else {
                        env.remove(&name);
                    }
                }
            }
            Expr::Tuple(et) => {
                for e in &et.elems {
                    self.walk_expr(e, env, guards);
                }
            }
            Expr::Match(em) => {
                self.walk_expr(&em.expr, env, guards);
                for arm in &em.arms {
                    let mut arm_env = env.clone();
                    let mut arm_guards = guards.clone();
                    if let Some((_, g)) = &arm.guard {
                        self.walk_expr(g, &mut arm_env, &mut arm_guards);
                        if let Some(bv) = eval_bv_expr(g, &arm_env, self.self_fields)
                            && bv.ty == BvTy::Bool
                        {
                            arm_guards.push(format!("({}) = true", bv.expr));
                        }
                    }
                    self.walk_expr(&arm.body, &mut arm_env, &mut arm_guards);
                }
            }
            _ => {}
        }
    }

    fn resolve_callee_call(&self, ec: &syn::ExprCall) -> Option<&'a CalleeContract> {
        let Expr::Path(ep) = ec.func.as_ref() else {
            return None;
        };
        if ep.qself.is_some() {
            return None;
        }
        let segs: Vec<String> = ep.path.segments.iter().map(|s| s.ident.to_string()).collect();
        match segs.as_slice() {
            [bare] => {
                let cands = self.free_by_name.get(bare)?;
                if cands.len() == 1 {
                    Some(cands[0])
                } else {
                    None
                }
            }
            [.., ty, bare] => {
                let resolved_ty = if ty == "Self" {
                    self.caller.impl_type.as_deref()?
                } else {
                    ty.as_str()
                };
                if let Some(c) = self.assoc_by_key.get(&(resolved_ty.to_owned(), bare.clone())) {
                    return Some(*c);
                }
                let cands = self.free_by_name.get(bare)?;
                if cands.len() == 1 {
                    Some(cands[0])
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn emit_call_obligations(
        &mut self,
        callee: &CalleeContract,
        args: &[&Expr],
        line: usize,
        env: &BTreeMap<String, BvVal>,
        guards: &[String],
    ) {
        let mut subst: BTreeMap<String, Expr> = BTreeMap::new();
        for (p, a) in callee.param_names.iter().zip(args.iter()) {
            subst.insert(p.clone(), (*a).clone());
        }

        for req_src in &callee.requires {
            let Ok(mut req_expr) = syn::parse_str::<Expr>(req_src) else {
                continue;
            };
            let mut rewriter = ParamSubst { subst: &subst };
            rewriter.visit_expr_mut(&mut req_expr);
            let substituted_str = quote!(#req_expr).to_string();
            let Some(goal_bv) = eval_bv_expr(&req_expr, env, self.self_fields) else {
                continue;
            };
            if goal_bv.ty != BvTy::Bool {
                continue;
            }
            let idx = self.out.len();
            self.out.push(PendingCallObligation {
                theorem_name: format!("caller_ob_{idx}"),
                crate_name: self.caller.crate_name.clone(),
                rel_path: self.caller.rel_path.clone(),
                line,
                caller_qual_name: self.caller.qual_name.clone(),
                callee_qual_name: callee.qual_name.clone(),
                callee_requires: req_src.clone(),
                substituted_expr: substituted_str,
                binders: self.binders.to_vec(),
                preconditions: guards.to_vec(),
                goal: format!("({}) = true", goal_bv.expr),
            });
        }
    }
}

struct ParamSubst<'a> {
    subst: &'a BTreeMap<String, Expr>,
}

impl VisitMut for ParamSubst<'_> {
    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        if let Expr::Path(ep) = expr
            && ep.qself.is_none()
            && ep.path.segments.len() == 1
        {
            let name = ep.path.segments[0].ident.to_string();
            if let Some(rep) = self.subst.get(&name) {
                *expr = syn::parse_quote!((#rep));
                return;
            }
        }
        visit_mut::visit_expr_mut(self, expr);
    }
}

fn block_always_returns(block: &syn::Block) -> bool {
    block.stmts.last().is_some_and(|s| match s {
        Stmt::Expr(Expr::Return(_), _) => true,
        Stmt::Expr(Expr::Macro(m), _) => m
            .mac
            .path
            .segments
            .last()
            .is_some_and(|id| matches!(id.ident.to_string().as_str(), "panic" | "unreachable")),
        _ => false,
    })
}

pub(super) fn sanitize_lean_ident(raw: &str) -> String {
    let mut s: String = raw
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    if s.is_empty() || s.starts_with(|c: char| c.is_ascii_digit()) {
        s.insert_str(0, "v_");
    }
    if matches!(
        s.as_str(),
        "if" | "then" | "else" | "let" | "in" | "do" | "match" | "with" | "fun" | "def"
            | "theorem" | "by" | "end" | "import" | "where" | "true" | "false" | "Type"
    ) {
        s.push_str("_v");
    }
    s
}

/// Evaluate a pure Rust scalar/boolean expression into a Lean 4 `BitVec` / `Bool` term.
pub(super) fn eval_bv_expr(
    expr: &Expr,
    env: &BTreeMap<String, BvVal>,
    self_fields: &BTreeMap<String, BvVal>,
) -> Option<BvVal> {
    match expr {
        Expr::Paren(p) => eval_bv_expr(&p.expr, env, self_fields),
        Expr::Group(g) => eval_bv_expr(&g.expr, env, self_fields),
        Expr::Reference(r) => eval_bv_expr(&r.expr, env, self_fields),
        Expr::Lit(el) => match &el.lit {
            Lit::Bool(lb) => Some(BvVal {
                expr: if lb.value { "true".to_owned() } else { "false".to_owned() },
                ty: BvTy::Bool,
            }),
            Lit::Int(li) => {
                let suffix = li.suffix();
                let (width, signed) = match suffix {
                    "u8" => (8, false),
                    "u16" => (16, false),
                    "u32" => (32, false),
                    "u64" | "usize" => (64, false),
                    "u128" => (128, false),
                    "i8" => (8, true),
                    "i16" => (16, true),
                    "i32" => (32, true),
                    "i64" | "isize" => (64, true),
                    "i128" => (128, true),
                    "" => (64, false),
                    _ => return None,
                };
                let val: u128 = li.base10_parse().ok()?;
                Some(BvVal {
                    expr: format!("{val}#{width}"),
                    ty: BvTy::Bv { width, signed },
                })
            }
            _ => None,
        },
        Expr::Path(ep) if ep.qself.is_none() => {
            if ep.path.segments.len() == 1 {
                let name = ep.path.segments[0].ident.to_string();
                return env.get(&name).cloned();
            }
            if ep.path.segments.len() == 2 {
                let ty_str = ep.path.segments[0].ident.to_string();
                let c_str = ep.path.segments[1].ident.to_string();
                return eval_primitive_assoc_const(&ty_str, &c_str);
            }
            None
        }
        Expr::Field(_) => {
            let (root, chain) = extract_field_chain(expr)?;
            if root == "self" && chain.len() == 1 {
                return self_fields.get(&chain[0]).cloned();
            }
            let key = format!("{root}.{}", chain.join("."));
            env.get(&key).cloned()
        }
        Expr::Unary(eu) => {
            let inner = eval_bv_expr(&eu.expr, env, self_fields)?;
            match eu.op {
                UnOp::Not(_) => match inner.ty {
                    BvTy::Bool => Some(BvVal {
                        expr: format!("(!({}))", inner.expr),
                        ty: BvTy::Bool,
                    }),
                    BvTy::Bv { .. } => Some(BvVal {
                        expr: format!("(~~~({}))", inner.expr),
                        ty: inner.ty,
                    }),
                },
                UnOp::Neg(_) => {
                    if let BvTy::Bv { .. } = inner.ty {
                        Some(BvVal {
                            expr: format!("(-({}))", inner.expr),
                            ty: inner.ty,
                        })
                    } else {
                        None
                    }
                }
                UnOp::Deref(_) => Some(inner),
                _ => None,
            }
        }
        Expr::Cast(ec) => {
            let inner = eval_bv_expr(&ec.expr, env, self_fields)?;
            let syn::Type::Path(tp) = ec.ty.as_ref() else {
                return None;
            };
            let ident = tp.path.segments.last()?.ident.to_string();
            let dst_ty = BvTy::from_scalar(ScalarTy::from_ident(&ident)?)?;
            match (inner.ty, dst_ty) {
                (BvTy::Bv { width: sw, signed: ss }, BvTy::Bv { width: dw, .. }) => {
                    let expr_s = if sw == dw {
                        inner.expr
                    } else if ss && dw > sw {
                        format!("(BitVec.signExtend {dw} ({}))", inner.expr)
                    } else {
                        format!("(BitVec.setWidth {dw} ({}))", inner.expr)
                    };
                    Some(BvVal { expr: expr_s, ty: dst_ty })
                }
                _ => None,
            }
        }
        Expr::Binary(eb) => {
            let lhs = eval_bv_expr(&eb.left, env, self_fields)?;
            let rhs = eval_bv_expr(&eb.right, env, self_fields)?;
            eval_bv_binary(eb.op, lhs, rhs, &eb.left, &eb.right)
        }
        Expr::MethodCall(mc) => {
            let m = mc.method.to_string();
            if mc.args.is_empty() && m == "is_power_of_two" {
                let recv = eval_bv_expr(&mc.receiver, env, self_fields)?;
                if let BvTy::Bv { width, signed: false } = recv.ty {
                    return Some(BvVal {
                        expr: format!(
                            "(({r} != 0#{width}) && ((({r}) &&& (({r}) - 1#{width})) == 0#{width}))",
                            r = recv.expr
                        ),
                        ty: BvTy::Bool,
                    });
                }
            }
            if mc.args.len() == 1
                && matches!(
                    m.as_str(),
                    "saturating_add" | "saturating_sub" | "wrapping_add" | "wrapping_sub" | "min" | "max"
                )
            {
                let lhs = eval_bv_expr(&mc.receiver, env, self_fields)?;
                let rhs = eval_bv_expr(&mc.args[0], env, self_fields)?;
                let (l, r, ty) = coerce_bv_pair(lhs, rhs, &mc.receiver, &mc.args[0])?;
                let BvTy::Bv { width, signed } = ty else {
                    return None;
                };
                let expr = match m.as_str() {
                    "wrapping_add" => format!("(({l}) + ({r}))"),
                    "wrapping_sub" => format!("(({l}) - ({r}))"),
                    "saturating_add" if !signed => {
                        let max_v = u128::MAX >> (128 - width);
                        format!("(if BitVec.uaddOverflow ({l}) ({r}) then {max_v}#{width} else ({l}) + ({r}))")
                    }
                    "saturating_sub" if !signed => {
                        format!("(if BitVec.ult ({l}) ({r}) then 0#{width} else ({l}) - ({r}))")
                    }
                    "min" => {
                        let lt = if signed { "BitVec.slt" } else { "BitVec.ult" };
                        format!("(if {lt} ({l}) ({r}) then ({l}) else ({r}))")
                    }
                    "max" => {
                        let lt = if signed { "BitVec.slt" } else { "BitVec.ult" };
                        format!("(if {lt} ({l}) ({r}) then ({r}) else ({l}))")
                    }
                    _ => return None,
                };
                return Some(BvVal { expr, ty });
            }
            None
        }
        _ => None,
    }
}

fn eval_primitive_assoc_const(ty_str: &str, c_str: &str) -> Option<BvVal> {
    let sty = ScalarTy::from_ident(ty_str)?;
    let bty = BvTy::from_scalar(sty)?;
    let BvTy::Bv { width, signed } = bty else {
        return None;
    };
    let val: u128 = match (c_str, signed) {
        ("MIN", false) => 0,
        ("MAX", false) => u128::MAX >> (128 - width),
        ("MAX", true) => (1u128 << (width - 1)) - 1,
        ("MIN", true) => 1u128 << (width - 1),
        ("BITS", _) => u128::from(width),
        _ => return None,
    };
    Some(BvVal {
        expr: format!("{val}#{width}"),
        ty: bty,
    })
}

fn is_unsuffixed_int_lit(e: &Expr) -> Option<u128> {
    match e {
        Expr::Lit(el) => match &el.lit {
            Lit::Int(li) if li.suffix().is_empty() => li.base10_parse().ok(),
            _ => None,
        },
        Expr::Paren(p) => is_unsuffixed_int_lit(&p.expr),
        _ => None,
    }
}

pub(super) fn coerce_bv_pair(
    lhs: BvVal,
    rhs: BvVal,
    le: &Expr,
    re: &Expr,
) -> Option<(String, String, BvTy)> {
    if lhs.ty == rhs.ty {
        return Some((lhs.expr, rhs.expr, lhs.ty));
    }
    if let (BvTy::Bv { width, .. }, Some(rv)) = (lhs.ty, is_unsuffixed_int_lit(re)) {
        return Some((lhs.expr, format!("{rv}#{width}"), lhs.ty));
    }
    if let (Some(lv), BvTy::Bv { width, .. }) = (is_unsuffixed_int_lit(le), rhs.ty) {
        return Some((format!("{lv}#{width}"), rhs.expr, rhs.ty));
    }
    None
}

fn eval_bv_binary(op: BinOp, lhs: BvVal, rhs: BvVal, le: &Expr, re: &Expr) -> Option<BvVal> {
    match op {
        BinOp::And(_) => {
            if lhs.ty == BvTy::Bool && rhs.ty == BvTy::Bool {
                Some(BvVal {
                    expr: format!("(({}) && ({}))", lhs.expr, rhs.expr),
                    ty: BvTy::Bool,
                })
            } else {
                None
            }
        }
        BinOp::Or(_) => {
            if lhs.ty == BvTy::Bool && rhs.ty == BvTy::Bool {
                Some(BvVal {
                    expr: format!("(({}) || ({}))", lhs.expr, rhs.expr),
                    ty: BvTy::Bool,
                })
            } else {
                None
            }
        }
        BinOp::Eq(_) | BinOp::Ne(_) => {
            let (l, r, _) = coerce_bv_pair(lhs, rhs, le, re)?;
            let sym = if matches!(op, BinOp::Eq(_)) { "==" } else { "!=" };
            Some(BvVal {
                expr: format!("(({l}) {sym} ({r}))"),
                ty: BvTy::Bool,
            })
        }
        BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) => {
            let (l, r, ty) = coerce_bv_pair(lhs, rhs, le, re)?;
            let BvTy::Bv { signed, .. } = ty else {
                return None;
            };
            let expr = match (op, signed) {
                (BinOp::Lt(_), false) => format!("(BitVec.ult ({l}) ({r}))"),
                (BinOp::Le(_), false) => format!("(BitVec.ule ({l}) ({r}))"),
                (BinOp::Gt(_), false) => format!("(BitVec.ult ({r}) ({l}))"),
                (BinOp::Ge(_), false) => format!("(BitVec.ule ({r}) ({l}))"),
                (BinOp::Lt(_), true) => format!("(BitVec.slt ({l}) ({r}))"),
                (BinOp::Le(_), true) => format!("(BitVec.sle ({l}) ({r}))"),
                (BinOp::Gt(_), true) => format!("(BitVec.slt ({r}) ({l}))"),
                (BinOp::Ge(_), true) => format!("(BitVec.sle ({r}) ({l}))"),
                _ => return None,
            };
            Some(BvVal { expr, ty: BvTy::Bool })
        }
        BinOp::Add(_) | BinOp::Sub(_) | BinOp::Mul(_) | BinOp::BitAnd(_) | BinOp::BitOr(_) | BinOp::BitXor(_) => {
            let (l, r, ty) = coerce_bv_pair(lhs, rhs, le, re)?;
            let BvTy::Bv { .. } = ty else {
                return None;
            };
            let sym = match op {
                BinOp::Add(_) => "+",
                BinOp::Sub(_) => "-",
                BinOp::Mul(_) => "*",
                BinOp::BitAnd(_) => "&&&",
                BinOp::BitOr(_) => "|||",
                BinOp::BitXor(_) => "^^^",
                _ => return None,
            };
            Some(BvVal {
                expr: format!("(({l}) {sym} ({r}))"),
                ty,
            })
        }
        BinOp::Div(_) | BinOp::Rem(_) => {
            let (l, r, ty) = coerce_bv_pair(lhs, rhs, le, re)?;
            let BvTy::Bv { signed, .. } = ty else {
                return None;
            };
            let expr = match (op, signed) {
                (BinOp::Div(_), false) => format!("(({l}) / ({r}))"),
                (BinOp::Rem(_), false) => format!("(({l}) % ({r}))"),
                (BinOp::Div(_), true) => format!("(BitVec.sdiv ({l}) ({r}))"),
                (BinOp::Rem(_), true) => format!("(BitVec.srem ({l}) ({r}))"),
                _ => return None,
            };
            Some(BvVal { expr, ty })
        }
        BinOp::Shl(_) | BinOp::Shr(_) => {
            let BvTy::Bv { signed, .. } = lhs.ty else {
                return None;
            };
            let BvTy::Bv { .. } = rhs.ty else {
                return None;
            };
            let expr = match (op, signed) {
                (BinOp::Shl(_), _) => format!("(({}) <<< ({}))", lhs.expr, rhs.expr),
                (BinOp::Shr(_), false) => format!("(({}) >>> ({}))", lhs.expr, rhs.expr),
                (BinOp::Shr(_), true) => {
                    format!("(BitVec.sshiftRight ({}) ({}).toNat)", lhs.expr, rhs.expr)
                }
                _ => return None,
            };
            Some(BvVal { expr, ty: lhs.ty })
        }
        _ => None,
    }
}

/// Shared Lean 4 `bv_decide` batched theorem specification.
#[derive(Clone, Debug)]
pub(super) struct BvTheoremSpec {
    pub(super) name: String,
    pub(super) binders: Vec<(String, String, BvTy)>,
    pub(super) preconditions: Vec<String>,
    pub(super) goal: String,
}

#[derive(Clone, Debug)]
pub(super) enum BvTheoremOutcome {
    Proved,
    Refuted(Counterexample),
    Inconclusive,
}

/// Execute a batch of standalone Lean 4 `bv_decide` theorems and parse exact
/// proof verdicts & SAT counterexamples per theorem.
pub(super) fn run_batched_bv_theorems(
    lean_bin: &Path,
    lean_bin_dir: &Path,
    tc: &ScanToolchain,
    specs: &[BvTheoremSpec],
) -> BTreeMap<String, BvTheoremOutcome> {
    let mut out = BTreeMap::new();
    if specs.is_empty() {
        return out;
    }

    let tmp_dir = match tempfile::tempdir() {
        Ok(d) => d,
        Err(_) => return out,
    };
    let lean_file = tmp_dir.path().join("batch_bv.lean");

    let mut src = String::from("import Std.Tactic.BVDecide\nset_option linter.unusedVariables false\n\n");
    let mut line_to_spec: Vec<(usize, &BvTheoremSpec)> = Vec::new();
    let mut cur_line = 4usize;

    for sp in specs {
        let mut header = format!("theorem {}", sp.name);
        for (lname, _, bty) in &sp.binders {
            header.push_str(&format!(" ({lname} : {})", bty.lean_type()));
        }
        for (idx, pre) in sp.preconditions.iter().enumerate() {
            header.push_str(&format!(" (h{idx} : {pre})"));
        }
        header.push_str(&format!(" : {} := by\n  bv_decide\n\n", sp.goal));
        // The `bv_decide` tactic sits on `cur_line + 1`.
        line_to_spec.push((cur_line + 1, sp));
        cur_line += 3;
        src.push_str(&header);
    }

    if fs::write(&lean_file, &src).is_err() {
        return out;
    }

    let out_path = tmp_dir.path().join("bv.stdout");
    let err_path = tmp_dir.path().join("bv.stderr");
    let (Ok(out_file), Ok(err_file)) = (fs::File::create(&out_path), fs::File::create(&err_path))
    else {
        return out;
    };

    let mut cmd = Command::new(lean_bin);
    cmd.arg(&lean_file)
        .stdout(Stdio::from(out_file))
        .stderr(Stdio::from(err_file));
    if let Some(existing_path) = std::env::var_os("PATH") {
        let mut paths = vec![lean_bin_dir.to_path_buf()];
        paths.extend(std::env::split_paths(&existing_path));
        if let Ok(joined) = std::env::join_paths(paths) {
            cmd.env("PATH", joined);
        }
    } else {
        cmd.env("PATH", lean_bin_dir);
    }

    let Ok(mut child) = cmd.spawn() else {
        return out;
    };
    let deadline = Instant::now() + Duration::from_secs(tc.timeout_secs.min(60));
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) if Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(25));
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return out;
            }
        }
    }

    let combined = format!(
        "{}\n{}",
        fs::read_to_string(&out_path).unwrap_or_default(),
        fs::read_to_string(&err_path).unwrap_or_default(),
    );

    // Map reported error lines (ignoring non-error warnings/info) back to their theorem specs.
    let mut failed_lines: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    let mut current_err_line: Option<usize> = None;
    for line in combined.lines() {
        if let Some(pos) = line.find("batch_bv.lean:") {
            let rest = &line[pos + "batch_bv.lean:".len()..];
            if let Some((lstr, after_line)) = rest.split_once(':')
                && let Ok(ln) = lstr.parse::<usize>()
            {
                if after_line.contains("error:") {
                    current_err_line = Some(ln);
                    failed_lines.entry(ln).or_default().push(line.to_owned());
                } else {
                    current_err_line = None;
                }
                continue;
            }
        }
        if let Some(ln) = current_err_line {
            failed_lines.entry(ln).or_default().push(line.to_owned());
        }
    }

    let mut failed_names: BTreeSet<String> = BTreeSet::new();
    for (tactic_line, sp) in &line_to_spec {
        let diag_lines: Vec<String> = failed_lines
            .iter()
            .filter(|(ln, _)| **ln >= tactic_line.saturating_sub(1) && **ln <= tactic_line + 1)
            .flat_map(|(_, v)| v.iter().cloned())
            .collect();
        if diag_lines.is_empty() {
            continue;
        }
        failed_names.insert(sp.name.clone());
        let joined = diag_lines.join("\n");
        if joined.contains("The prover found a counterexample")
            && !joined.contains("spurious")
            && !joined.contains("timeout")
        {
            let args = parse_bv_counterexample_args(&joined, &sp.binders);
            out.insert(
                sp.name.clone(),
                BvTheoremOutcome::Refuted(Counterexample {
                    args,
                    panic_message: "Lean 4 bv_decide SAT counterexample".to_owned(),
                }),
            );
        } else {
            out.insert(sp.name.clone(), BvTheoremOutcome::Inconclusive);
        }
    }

    for sp in specs {
        if !failed_names.contains(&sp.name) {
            out.insert(sp.name.clone(), BvTheoremOutcome::Proved);
        }
    }

    out
}

fn parse_bv_counterexample_args(
    diag: &str,
    binders: &[(String, String, BvTy)],
) -> String {
    let mut by_lean: BTreeMap<&str, &str> = BTreeMap::new();
    for (lname, disp, _) in binders {
        by_lean.insert(lname.as_str(), disp.as_str());
    }
    let mut parts = Vec::new();
    for line in diag.lines() {
        let trimmed = line.trim();
        if let Some((lhs, rhs)) = trimmed.split_once('=') {
            let var = lhs.trim();
            if let Some(&disp) = by_lean.get(var) {
                let val = rhs.trim().trim_end_matches(',').to_owned();
                parts.push(format!("{disp}={val}"));
            }
        }
    }
    if parts.is_empty() {
        "<bv_decide SAT model>".to_owned()
    } else {
        parts.join(", ")
    }
}

/// Run an arbitrary Lean 4 source file containing named theorems (`theorem <name> ...`)
/// through the bundled Lean 4 kernel and return a map `theorem_name -> Option<error_diag>`
/// where `None` means the Lean 4 kernel verified the theorem with zero errors.
pub(super) fn run_lean_kernel_file(
    lean_bin: &Path,
    lean_bin_dir: &Path,
    tc: &ScanToolchain,
    lean_source: &str,
    theorem_names: &[String],
) -> Option<BTreeMap<String, Option<String>>> {
    let tmp_dir = tempfile::tempdir().ok()?;
    let lean_file = tmp_dir.path().join("anneal_lean_proofs.lean");
    fs::write(&lean_file, lean_source).ok()?;

    let out_path = tmp_dir.path().join("lean.stdout");
    let err_path = tmp_dir.path().join("lean.stderr");
    let out_file = fs::File::create(&out_path).ok()?;
    let err_file = fs::File::create(&err_path).ok()?;

    let mut cmd = Command::new(lean_bin);
    cmd.arg(&lean_file)
        .stdout(Stdio::from(out_file))
        .stderr(Stdio::from(err_file));
    if let Some(existing_path) = std::env::var_os("PATH") {
        let mut paths = vec![lean_bin_dir.to_path_buf()];
        paths.extend(std::env::split_paths(&existing_path));
        if let Ok(joined) = std::env::join_paths(paths) {
            cmd.env("PATH", joined);
        }
    } else {
        cmd.env("PATH", lean_bin_dir);
    }

    let mut child = cmd.spawn().ok()?;
    let deadline = Instant::now() + Duration::from_secs(tc.timeout_secs.min(60));
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) if Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(25));
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return None;
            }
        }
    }

    let combined = format!(
        "{}\n{}",
        fs::read_to_string(&out_path).unwrap_or_default(),
        fs::read_to_string(&err_path).unwrap_or_default(),
    );

    // Map each source line (1-based) to its owning theorem name.
    let mut line_owner: Vec<Option<String>> = Vec::new();
    let mut current: Option<String> = None;
    for line in lean_source.lines() {
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix("theorem ")
            && let Some(name) = rest.split_whitespace().next()
        {
            current = Some(name.to_owned());
        } else if t.starts_with("def ") || t.starts_with("inductive ") || t.starts_with("structure ")
        {
            current = None;
        }
        line_owner.push(current.clone());
    }

    let mut diags: BTreeMap<String, String> = BTreeMap::new();
    let mut active_thm: Option<String> = None;
    for line in combined.lines() {
        if let Some(pos) = line.find("anneal_lean_proofs.lean:") {
            let rest = &line[pos + "anneal_lean_proofs.lean:".len()..];
            if let Some((lstr, after)) = rest.split_once(':')
                && let Ok(ln) = lstr.parse::<usize>()
            {
                if after.contains("error:") {
                    let owner = ln
                        .checked_sub(1)
                        .and_then(|i| line_owner.get(i))
                        .and_then(|o| o.clone());
                    active_thm = owner.clone();
                    if let Some(thm) = owner {
                        let entry = diags.entry(thm).or_default();
                        if !entry.is_empty() {
                            entry.push('\n');
                        }
                        entry.push_str(line);
                    }
                } else {
                    active_thm = None;
                }
                continue;
            }
        }
        if let Some(thm) = &active_thm {
            let entry = diags.entry(thm.clone()).or_default();
            entry.push('\n');
            entry.push_str(line);
        }
    }

    let mut out = BTreeMap::new();
    for name in theorem_names {
        out.insert(name.clone(), diags.remove(name));
    }
    Some(out)
}
