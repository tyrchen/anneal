// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Inductive state-machine invariant verification for structs via Lean 4
//! `bv_decide` (`Std.Tactic.BVDecide` + bundled `cadical`).
//!
//! Given a struct `S` with scalar invariants (`/// @anneal:invariant`,
//! `.anneal-scan.json` `struct_invariants`, or inferred `Struct::validate`):
//! - **Base step**: checks pure constructors returning `Self` / `Result<Self, _>`
//!   (`Constructor(args) => Inv(Self)`).
//! - **Inductive step**: checks scalar-mutating `&mut self` methods
//!   (`Inv(self) ∧ requires(args) => Inv(self')`).
//!
//! Any genuine SAT counterexample reveals a cross-method state-machine bug
//! where a valid struct instance can be transitioned into an invalid state.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

use serde::{Deserialize, Serialize};
use syn::{BinOp, Expr, Lit, Pat, Stmt, UnOp};

use super::{
    caller_obligations::run_lean_kernel_file,
    contracts::ContractBook,
    discovery::{DiscoveredFunction, ParsedSourceFile, RepoTypeIndex, ScalarTy, StructFieldMap},
    isolate::extract_field_chain,
    probe::Counterexample,
    prove::ScanToolchain,
};

/// Outcome of one inductive state-machine invariant proof obligation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StateInvariantVerdict {
    /// Formally proved by Lean 4 `bv_decide` across all $2^W$ states and arguments.
    ProvenInductive,
    /// Refuted by Lean 4 `bv_decide` with a concrete pre-state & argument SAT witness.
    Violated,
    /// Could not be decided within the SMT budget or uses unsupported mutations.
    Inconclusive,
}

/// One checked `(struct, method, invariant)` transition obligation.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct StateInvariantResult {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub struct_name: String,
    pub method_qual_name: String,
    pub is_constructor: bool,
    pub invariant: String,
    pub verdict: StateInvariantVerdict,
    pub counterexample: Option<Counterexample>,
}

/// Result of Lean 4 kernel deadlock-freedom & terminal reachability model checking
/// for one `@anneal:transitions` + `@anneal:terminal` state-machine enum.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct StateMachineLivenessResult {
    pub enum_name: String,
    pub terminals: Vec<String>,
    pub reachable_states_proved: usize,
    pub deadlocked_states: Vec<String>,
    pub deadlock_free: bool,
}

/// Aggregated state-machine invariant & Lean 4 liveness verification summary.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct StateMachineSummary {
    pub structs_checked: usize,
    pub obligations_checked: usize,
    pub proven_inductive: usize,
    pub violated: usize,
    pub inconclusive: usize,
    pub results: Vec<StateInvariantResult>,
    pub liveness_enums_checked: usize,
    pub liveness_deadlock_free: usize,
    pub liveness_deadlocked: usize,
    pub liveness_results: Vec<StateMachineLivenessResult>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BvTy {
    Bv { width: u32, signed: bool },
    Bool,
}

impl BvTy {
    fn from_scalar(ty: ScalarTy) -> Option<Self> {
        match ty {
            ScalarTy::U8 => Some(Self::Bv { width: 8, signed: false }),
            ScalarTy::U16 => Some(Self::Bv { width: 16, signed: false }),
            ScalarTy::U32 => Some(Self::Bv { width: 32, signed: false }),
            ScalarTy::U64 | ScalarTy::Usize => Some(Self::Bv { width: 64, signed: false }),
            ScalarTy::I8 => Some(Self::Bv { width: 8, signed: true }),
            ScalarTy::I16 => Some(Self::Bv { width: 16, signed: true }),
            ScalarTy::I32 => Some(Self::Bv { width: 32, signed: true }),
            ScalarTy::I64 | ScalarTy::Isize => Some(Self::Bv { width: 64, signed: true }),
            ScalarTy::Bool => Some(Self::Bool),
            ScalarTy::U128 | ScalarTy::I128 | ScalarTy::Unit => None,
        }
    }

    fn lean_type(self) -> String {
        match self {
            Self::Bv { width, .. } => format!("BitVec {width}"),
            Self::Bool => "Bool".to_owned(),
        }
    }
}

#[derive(Clone, Debug)]
struct BvVal {
    expr: String,
    ty: BvTy,
}

struct PendingObligation {
    theorem_name: String,
    crate_name: String,
    rel_path: String,
    line: usize,
    struct_name: String,
    method_qual_name: String,
    is_constructor: bool,
    invariant_src: String,
    binders: Vec<(String, String, BvTy)>,
    preconditions: Vec<String>,
    goal: String,
}

/// Run batched inductive state-machine invariant verification across all
/// structs in `files` that have explicit `@anneal:invariant`s, overlay
/// `struct_invariants`, or inferred `Struct::validate(&self)` invariants.
pub fn run_state_machine_audit(
    files: &[ParsedSourceFile],
    repo_idx: &RepoTypeIndex,
    contracts: &ContractBook,
    tc: &ScanToolchain,
) -> StateMachineSummary {
    let mut summary = StateMachineSummary::default();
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

    // 0. Run Lean 4 kernel deadlock-freedom & terminal reachability proofs
    //    for all `@anneal:transitions` + `@anneal:terminal` state machines.
    run_lean_deadlock_freedom_proofs(repo_idx, lean_bin, lean_bin_dir, tc, &mut summary);

    // 1. Collect all invariants per struct (explicit doc + overlay + inferred validate()).
    let mut struct_invs: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (sname, smap) in &repo_idx.structs {
        let mut invs = Vec::new();
        for doc_inv in &smap.doc_invariants {
            if !invs.contains(doc_inv) {
                invs.push(doc_inv.clone());
            }
        }
        if let Some(ov) = contracts.overlay.struct_invariants.get(sname) {
            for inv in ov {
                if !invs.contains(inv) {
                    invs.push(inv.clone());
                }
            }
        }
        if let Some(inf) = contracts.inferred_struct_invariants.get(sname) {
            for iv in inf {
                let expr_str = format!("self.{} {} {}", iv.field, iv.op, iv.rhs);
                if !invs.contains(&expr_str) {
                    invs.push(expr_str);
                }
            }
        }
        if !invs.is_empty() {
            struct_invs.insert(sname.clone(), invs);
        }
    }

    if struct_invs.is_empty() {
        return summary;
    }

    // 2. Build inductive & constructor proof obligations.
    let mut obligations: Vec<PendingObligation> = Vec::new();
    let mut checked_structs: BTreeSet<String> = BTreeSet::new();

    for file in files {
        if file.parse_error.is_some() {
            continue;
        }
        for func in &file.functions {
            if func.is_unsafe || func.has_generics || func.is_trait_impl {
                continue;
            }
            let Some(owner) = &func.impl_type else {
                continue;
            };
            let Some(invs) = struct_invs.get(owner) else {
                continue;
            };
            let Some(smap) = repo_idx.structs.get(owner) else {
                continue;
            };

            let has_mut_self = func
                .sig
                .inputs
                .iter()
                .any(|a| matches!(a, syn::FnArg::Receiver(r) if r.mutability.is_some()));
            let has_any_self = func
                .sig
                .inputs
                .iter()
                .any(|a| matches!(a, syn::FnArg::Receiver(_)));

            if has_mut_self {
                let built = build_mut_method_obligations(
                    obligations.len(),
                    owner,
                    smap,
                    invs,
                    func,
                    contracts,
                );
                if !built.is_empty() {
                    checked_structs.insert(owner.clone());
                    obligations.extend(built);
                }
            } else if !has_any_self && is_self_constructor(&func.sig.output, owner) {
                let built = build_constructor_obligations(
                    obligations.len(),
                    owner,
                    smap,
                    invs,
                    func,
                    contracts,
                );
                if !built.is_empty() {
                    checked_structs.insert(owner.clone());
                    obligations.extend(built);
                }
            }
        }
    }

    summary.structs_checked = checked_structs.len();
    if obligations.is_empty() {
        return summary;
    }
    if obligations.len() > 64 {
        obligations.truncate(64);
    }

    // 3. Emit single Lean 4 `bv_decide` batch file and run with 15s hard timeout.
    let Ok(tmp) = tempfile::tempdir() else {
        return summary;
    };
    let lean_file = tmp.path().join("anneal_state_machine.lean");
    let source = render_state_lean(&obligations);
    if fs::write(&lean_file, &source).is_err() {
        return summary;
    }

    let Some((stdout, stderr)) = invoke_lean_timed(lean_bin, lean_bin_dir, &lean_file) else {
        for ob in obligations {
            summary.obligations_checked += 1;
            summary.inconclusive += 1;
            summary.results.push(StateInvariantResult {
                crate_name: ob.crate_name,
                rel_path: ob.rel_path,
                line: ob.line,
                struct_name: ob.struct_name,
                method_qual_name: ob.method_qual_name,
                is_constructor: ob.is_constructor,
                invariant: ob.invariant_src,
                verdict: StateInvariantVerdict::Inconclusive,
                counterexample: None,
            });
        }
        return summary;
    };

    let combined = format!("{stdout}\n{stderr}");
    let line_map = map_lines_to_theorems(&source);
    let diags = parse_lean_diagnostics(&combined, &line_map);

    for ob in obligations {
        summary.obligations_checked += 1;
        let (verdict, cex) = match diags.get(&ob.theorem_name) {
            None => {
                summary.proven_inductive += 1;
                (StateInvariantVerdict::ProvenInductive, None)
            }
            Some(msg) => {
                if let Some(witness) = parse_counterexample(msg, &ob.invariant_src, &ob.binders) {
                    summary.violated += 1;
                    (StateInvariantVerdict::Violated, Some(witness))
                } else {
                    summary.inconclusive += 1;
                    (StateInvariantVerdict::Inconclusive, None)
                }
            }
        };
        summary.results.push(StateInvariantResult {
            crate_name: ob.crate_name,
            rel_path: ob.rel_path,
            line: ob.line,
            struct_name: ob.struct_name,
            method_qual_name: ob.method_qual_name,
            is_constructor: ob.is_constructor,
            invariant: ob.invariant_src,
            verdict,
            counterexample: cex,
        });
    }

    summary
}

fn is_self_constructor(ret: &syn::ReturnType, owner: &str) -> bool {
    let syn::ReturnType::Type(_, ty) = ret else {
        return false;
    };
    let syn::Type::Path(tp) = ty.as_ref() else {
        return false;
    };
    let Some(seg) = tp.path.segments.last() else {
        return false;
    };
    let name = seg.ident.to_string();
    if name == "Self" || name == owner {
        return true;
    }
    if (name == "Result" || name == "Option")
        && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
        && let Some(syn::GenericArgument::Type(syn::Type::Path(inner))) = ab.args.first()
        && let Some(iseg) = inner.path.segments.last()
    {
        let iname = iseg.ident.to_string();
        return iname == "Self" || iname == owner;
    }
    false
}

fn build_mut_method_obligations(
    base_idx: usize,
    owner: &str,
    smap: &StructFieldMap,
    invs: &[String],
    func: &DiscoveredFunction,
    contracts: &ContractBook,
) -> Vec<PendingObligation> {
    let mut binders: Vec<(String, String, BvTy)> = Vec::new();
    let mut self_fields: BTreeMap<String, BvVal> = BTreeMap::new();
    let mut locals: BTreeMap<String, BvVal> = BTreeMap::new();

    for (fname, &sty) in &smap.scalar_fields {
        let Some(bv_ty) = BvTy::from_scalar(sty) else {
            continue;
        };
        let lean_id = format!("sf_{}", sanitize_ident(fname));
        binders.push((lean_id.clone(), format!("self.{fname}"), bv_ty));
        self_fields.insert(fname.clone(), BvVal { expr: lean_id, ty: bv_ty });
    }
    if self_fields.is_empty() {
        return Vec::new();
    }

    for arg in &func.sig.inputs {
        if let syn::FnArg::Typed(pt) = arg {
            let Pat::Ident(pi) = pt.pat.as_ref() else {
                continue;
            };
            let Some(sty) = parse_plain_scalar(&pt.ty) else {
                continue;
            };
            let Some(bv_ty) = BvTy::from_scalar(sty) else {
                continue;
            };
            let pname = pi.ident.to_string();
            let lean_id = format!("arg_{}", sanitize_ident(&pname));
            binders.push((lean_id.clone(), pname.clone(), bv_ty));
            locals.insert(pname, BvVal { expr: lean_id, ty: bv_ty });
        }
    }

    if binders.len() > 20 {
        return Vec::new();
    }

    // Evaluate pre-state invariants.
    let pre_eval = StateEval {
        self_fields: self_fields.clone(),
        locals: locals.clone(),
        path_conds: Vec::new(),
        mutated_self: false,
        ok: true,
    };
    let mut pre_invs = Vec::new();
    for inv_src in invs {
        if let Ok(inv_expr) = syn::parse_str::<Expr>(inv_src)
            && let Some(b) = pre_eval.eval_bool(&inv_expr)
        {
            pre_invs.push(format!("({b}) = true"));
        }
    }
    if pre_invs.is_empty() {
        return Vec::new();
    }

    // Add explicit `@anneal:requires` from doc comments or contract overlay.
    let mut all_reqs: Vec<String> = func.doc_requires.clone();
    if let Some(ov) = contracts.overlay.function_contracts.get(&func.qual_name) {
        all_reqs.extend(ov.requires.iter().cloned());
    }
    for req_src in &all_reqs {
        if let Ok(req_expr) = syn::parse_str::<Expr>(req_src)
            && let Some(b) = pre_eval.eval_bool(&req_expr)
        {
            pre_invs.push(format!("({b}) = true"));
        }
    }

    // Execute method body symbolically to derive post-state `self_fields`.
    let mut exec = StateEval {
        self_fields,
        locals,
        path_conds: Vec::new(),
        mutated_self: false,
        ok: true,
    };
    exec.exec_block(&func.block);
    if !exec.ok || !exec.mutated_self {
        return Vec::new();
    }

    let mut out = Vec::new();
    for (i, inv_src) in invs.iter().enumerate() {
        let Ok(inv_expr) = syn::parse_str::<Expr>(inv_src) else {
            continue;
        };
        let Some(post_bool) = exec.eval_bool(&inv_expr) else {
            continue;
        };
        let mut goal = format!("({post_bool}) = true");
        for pc in exec.path_conds.iter().rev() {
            goal = format!("({pc}) → {goal}");
        }
        if goal.len() > 1536 {
            continue;
        }
        out.push(PendingObligation {
            theorem_name: format!("anneal_inv_{}_{i}", base_idx + out.len()),
            crate_name: func.crate_name.clone(),
            rel_path: func.rel_path.clone(),
            line: func.line,
            struct_name: owner.to_owned(),
            method_qual_name: func.qual_name.clone(),
            is_constructor: false,
            invariant_src: inv_src.clone(),
            binders: binders.clone(),
            preconditions: pre_invs.clone(),
            goal,
        });
    }
    out
}

fn build_constructor_obligations(
    base_idx: usize,
    owner: &str,
    smap: &StructFieldMap,
    invs: &[String],
    func: &DiscoveredFunction,
    contracts: &ContractBook,
) -> Vec<PendingObligation> {
    let mut binders: Vec<(String, String, BvTy)> = Vec::new();
    let mut locals: BTreeMap<String, BvVal> = BTreeMap::new();

    for arg in &func.sig.inputs {
        if let syn::FnArg::Typed(pt) = arg {
            let Pat::Ident(pi) = pt.pat.as_ref() else {
                continue;
            };
            let Some(sty) = parse_plain_scalar(&pt.ty) else {
                continue;
            };
            let Some(bv_ty) = BvTy::from_scalar(sty) else {
                continue;
            };
            let pname = pi.ident.to_string();
            let lean_id = format!("arg_{}", sanitize_ident(&pname));
            binders.push((lean_id.clone(), pname.clone(), bv_ty));
            locals.insert(pname, BvVal { expr: lean_id, ty: bv_ty });
        }
    }

    let mut exec = StateEval {
        self_fields: BTreeMap::new(),
        locals,
        path_conds: Vec::new(),
        mutated_self: false,
        ok: true,
    };

    let mut preconditions = Vec::new();
    let mut all_reqs: Vec<String> = func.doc_requires.clone();
    if let Some(ov) = contracts.overlay.function_contracts.get(&func.qual_name) {
        all_reqs.extend(ov.requires.iter().cloned());
    }
    for req_src in &all_reqs {
        if let Ok(req_expr) = syn::parse_str::<Expr>(req_src)
            && let Some(b) = exec.eval_bool(&req_expr)
        {
            preconditions.push(format!("({b}) = true"));
        }
    }

    // Walk prefix statements (e.g. `if cap == 0 { return Err(...); }`) and extract final `Self { ... }`.
    let Some(constructed) = exec.extract_constructed_self(&func.block, owner, smap) else {
        return Vec::new();
    };
    if !exec.ok || constructed.is_empty() {
        return Vec::new();
    }
    exec.self_fields = constructed;

    let mut out = Vec::new();
    for (i, inv_src) in invs.iter().enumerate() {
        let Ok(inv_expr) = syn::parse_str::<Expr>(inv_src) else {
            continue;
        };
        let Some(post_bool) = exec.eval_bool(&inv_expr) else {
            continue;
        };
        let mut goal = format!("({post_bool}) = true");
        for pc in exec.path_conds.iter().rev() {
            goal = format!("({pc}) → {goal}");
        }
        if goal.len() > 1536 {
            continue;
        }
        out.push(PendingObligation {
            theorem_name: format!("anneal_ctor_{}_{i}", base_idx + out.len()),
            crate_name: func.crate_name.clone(),
            rel_path: func.rel_path.clone(),
            line: func.line,
            struct_name: owner.to_owned(),
            method_qual_name: func.qual_name.clone(),
            is_constructor: true,
            invariant_src: inv_src.clone(),
            binders: binders.clone(),
            preconditions: preconditions.clone(),
            goal,
        });
    }
    out
}

struct StateEval {
    self_fields: BTreeMap<String, BvVal>,
    locals: BTreeMap<String, BvVal>,
    path_conds: Vec<String>,
    mutated_self: bool,
    ok: bool,
}

impl StateEval {
    fn extract_constructed_self(
        &mut self,
        block: &syn::Block,
        owner: &str,
        smap: &StructFieldMap,
    ) -> Option<BTreeMap<String, BvVal>> {
        let len = block.stmts.len();
        for (idx, stmt) in block.stmts.iter().enumerate() {
            let is_last = idx + 1 == len;
            if is_last {
                let tail_expr = match stmt {
                    Stmt::Expr(Expr::Return(r), _) => r.expr.as_deref(),
                    Stmt::Expr(e, _) => Some(e),
                    _ => None,
                };
                if let Some(te) = tail_expr {
                    return self.eval_struct_lit(te, owner, smap);
                }
            } else {
                self.exec_stmt(stmt);
                if !self.ok {
                    return None;
                }
            }
        }
        None
    }

    fn eval_struct_lit(
        &mut self,
        expr: &Expr,
        owner: &str,
        smap: &StructFieldMap,
    ) -> Option<BTreeMap<String, BvVal>> {
        match expr {
            Expr::Paren(p) => self.eval_struct_lit(&p.expr, owner, smap),
            Expr::Call(c)
                if c.args.len() == 1
                    && matches!(
                        c.func.as_ref(),
                        Expr::Path(ep) if ep.path.segments.last().is_some_and(|s| s.ident == "Ok" || s.ident == "Some")
                    ) =>
            {
                self.eval_struct_lit(&c.args[0], owner, smap)
            }
            Expr::Struct(es) => {
                let sname = es.path.segments.last()?.ident.to_string();
                if sname != "Self" && sname != owner {
                    return None;
                }
                let mut fields = BTreeMap::new();
                for fv in &es.fields {
                    let syn::Member::Named(fid) = &fv.member else {
                        continue;
                    };
                    let fname = fid.to_string();
                    if let Some(&sty) = smap.scalar_fields.get(&fname)
                        && let Some(bv_ty) = BvTy::from_scalar(sty)
                    {
                        let val = self.eval_expr(&fv.expr, Some(bv_ty))?;
                        fields.insert(fname, val);
                    }
                }
                Some(fields)
            }
            _ => None,
        }
    }

    fn exec_block(&mut self, block: &syn::Block) {
        for stmt in &block.stmts {
            if !self.ok {
                return;
            }
            self.exec_stmt(stmt);
        }
    }

    fn exec_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Local(local) => {
                let Some(init) = &local.init else {
                    return;
                };
                let (vname, hint) = match &local.pat {
                    Pat::Ident(pi) => (Some(pi.ident.to_string()), None),
                    Pat::Type(pt) => (
                        if let Pat::Ident(pi) = pt.pat.as_ref() {
                            Some(pi.ident.to_string())
                        } else {
                            None
                        },
                        parse_plain_scalar(&pt.ty).and_then(BvTy::from_scalar),
                    ),
                    _ => (None, None),
                };
                if let Some(name) = vname {
                    if let Some(val) = self.eval_expr(&init.expr, hint) {
                        self.locals.insert(name, val);
                    } else {
                        self.locals.remove(&name);
                    }
                }
            }
            Stmt::Expr(expr, _) => self.exec_expr(expr),
            _ => {}
        }
    }

    fn exec_expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Assign(a) => {
                if let Some((root, chain)) = extract_field_chain(&a.left)
                    && root == "self"
                    && chain.len() == 1
                {
                    let fname = &chain[0];
                    if let Some(cur) = self.self_fields.get(fname) {
                        let hint = cur.ty;
                        if let Some(val) = self.eval_expr(&a.right, Some(hint)) {
                            self.self_fields.insert(fname.clone(), val);
                            self.mutated_self = true;
                        } else {
                            self.ok = false;
                        }
                    }
                    return;
                }
                if let Expr::Path(ep) = a.left.as_ref()
                    && ep.qself.is_none()
                    && ep.path.segments.len() == 1
                {
                    let vname = ep.path.segments[0].ident.to_string();
                    let hint = self.locals.get(&vname).map(|v| v.ty);
                    if let Some(val) = self.eval_expr(&a.right, hint) {
                        self.locals.insert(vname, val);
                    } else {
                        self.locals.remove(&vname);
                    }
                }
            }
            Expr::Binary(b) if compound_to_plain(&b.op).is_some() => {
                let op = compound_to_plain(&b.op).unwrap();
                let synth = Expr::Binary(syn::ExprBinary {
                    attrs: Vec::new(),
                    left: b.left.clone(),
                    op,
                    right: b.right.clone(),
                });
                let assign = Expr::Assign(syn::ExprAssign {
                    attrs: Vec::new(),
                    left: b.left.clone(),
                    eq_token: Default::default(),
                    right: Box::new(synth),
                });
                self.exec_expr(&assign);
            }
            Expr::If(eif) => {
                // Early-return guard: `if cond { return ...; }` -> `!cond` holds afterwards!
                if eif.else_branch.is_none() && block_always_returns(&eif.then_branch) {
                    if let Some(c) = self.eval_bool(&eif.cond) {
                        self.path_conds.push(format!("({c}) = false"));
                    } else {
                        self.ok = false;
                    }
                    return;
                }
                let Some(cond_bv) = self.eval_bool(&eif.cond) else {
                    self.ok = false;
                    return;
                };
                let pre_fields = self.self_fields.clone();
                let pre_locals = self.locals.clone();

                let mut then_eval = StateEval {
                    self_fields: pre_fields.clone(),
                    locals: pre_locals.clone(),
                    path_conds: self.path_conds.clone(),
                    mutated_self: false,
                    ok: true,
                };
                then_eval.exec_block(&eif.then_branch);

                let mut else_eval = StateEval {
                    self_fields: pre_fields.clone(),
                    locals: pre_locals,
                    path_conds: self.path_conds.clone(),
                    mutated_self: false,
                    ok: true,
                };
                if let Some((_, eb)) = &eif.else_branch {
                    else_eval.exec_expr(eb);
                }

                if !then_eval.ok || !else_eval.ok {
                    self.ok = false;
                    return;
                }
                if then_eval.mutated_self || else_eval.mutated_self {
                    self.mutated_self = true;
                    for (fname, pre_v) in &pre_fields {
                        let tv = then_eval.self_fields.get(fname).unwrap_or(pre_v);
                        let ev = else_eval.self_fields.get(fname).unwrap_or(pre_v);
                        if tv.expr != ev.expr {
                            self.self_fields.insert(
                                fname.clone(),
                                BvVal {
                                    expr: format!("(if ({cond_bv}) then ({}) else ({}))", tv.expr, ev.expr),
                                    ty: pre_v.ty,
                                },
                            );
                        }
                    }
                }
            }
            Expr::Block(eb) => self.exec_block(&eb.block),
            Expr::Loop(_) | Expr::While(_) | Expr::ForLoop(_) => {
                // Reject loops that mutate self fields so we never emit unsound proofs.
                self.ok = false;
            }
            _ => {}
        }
    }

    fn eval_bool(&self, expr: &Expr) -> Option<String> {
        let v = self.eval_expr(expr, Some(BvTy::Bool))?;
        (v.ty == BvTy::Bool).then_some(v.expr)
    }

    fn eval_expr(&self, expr: &Expr, hint: Option<BvTy>) -> Option<BvVal> {
        match expr {
            Expr::Paren(p) => self.eval_expr(&p.expr, hint),
            Expr::Group(g) => self.eval_expr(&g.expr, hint),
            Expr::Field(_) => {
                let (root, chain) = extract_field_chain(expr)?;
                if root == "self" && chain.len() == 1 {
                    return self.self_fields.get(&chain[0]).cloned();
                }
                None
            }
            Expr::Path(ep) if ep.qself.is_none() && ep.path.segments.len() == 1 => {
                let name = ep.path.segments[0].ident.to_string();
                self.locals.get(&name).cloned()
            }
            Expr::Lit(el) => match &el.lit {
                Lit::Bool(lb) => Some(BvVal {
                    expr: if lb.value { "true" } else { "false" }.to_owned(),
                    ty: BvTy::Bool,
                }),
                Lit::Int(li) => {
                    let suffix = li.suffix();
                    let ty = if !suffix.is_empty() {
                        ScalarTy::from_ident(suffix).and_then(BvTy::from_scalar)?
                    } else if let Some(h @ BvTy::Bv { .. }) = hint {
                        h
                    } else {
                        BvTy::Bv { width: 64, signed: false }
                    };
                    let BvTy::Bv { width, .. } = ty else {
                        return None;
                    };
                    let n = li.base10_parse::<u128>().ok()?;
                    Some(BvVal {
                        expr: format!("({n}#{width})"),
                        ty,
                    })
                }
                _ => None,
            },
            Expr::Unary(u) => {
                let inner = self.eval_expr(&u.expr, hint)?;
                match (u.op, inner.ty) {
                    (UnOp::Not(_), BvTy::Bool) => Some(BvVal {
                        expr: format!("(!({}))", inner.expr),
                        ty: BvTy::Bool,
                    }),
                    (UnOp::Not(_), BvTy::Bv { .. }) => Some(BvVal {
                        expr: format!("(~~~({}))", inner.expr),
                        ty: inner.ty,
                    }),
                    (UnOp::Neg(_), BvTy::Bv { signed: true, .. }) => Some(BvVal {
                        expr: format!("(-({}))", inner.expr),
                        ty: inner.ty,
                    }),
                    _ => None,
                }
            }
            Expr::Binary(b) => self.eval_binary(b, hint),
            Expr::MethodCall(mc) => self.eval_method(mc, hint),
            _ => None,
        }
    }

    fn eval_binary(&self, b: &syn::ExprBinary, hint: Option<BvTy>) -> Option<BvVal> {
        match b.op {
            BinOp::And(_) => {
                let l = self.eval_bool(&b.left)?;
                let r = self.eval_bool(&b.right)?;
                return Some(BvVal {
                    expr: format!("(({l}) && ({r}))"),
                    ty: BvTy::Bool,
                });
            }
            BinOp::Or(_) => {
                let l = self.eval_bool(&b.left)?;
                let r = self.eval_bool(&b.right)?;
                return Some(BvVal {
                    expr: format!("(({l}) || ({r}))"),
                    ty: BvTy::Bool,
                });
            }
            _ => {}
        }

        let (lhs, rhs) = if is_unsuffixed_lit(&b.left) && !is_unsuffixed_lit(&b.right) {
            let r = self.eval_expr(&b.right, hint)?;
            let l = self.eval_expr(&b.left, Some(r.ty))?;
            (l, r)
        } else {
            let l = self.eval_expr(&b.left, hint)?;
            let r = self.eval_expr(&b.right, Some(l.ty))?;
            (l, r)
        };
        if lhs.ty != rhs.ty {
            return None;
        }
        match b.op {
            BinOp::Eq(_) => Some(BvVal {
                expr: format!("(({}) == ({}))", lhs.expr, rhs.expr),
                ty: BvTy::Bool,
            }),
            BinOp::Ne(_) => Some(BvVal {
                expr: format!("(({}) != ({}))", lhs.expr, rhs.expr),
                ty: BvTy::Bool,
            }),
            BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) => {
                let BvTy::Bv { signed, .. } = lhs.ty else {
                    return None;
                };
                let cmp = match (b.op, signed) {
                    (BinOp::Lt(_), false) => format!("BitVec.ult ({}) ({})", lhs.expr, rhs.expr),
                    (BinOp::Le(_), false) => format!("BitVec.ule ({}) ({})", lhs.expr, rhs.expr),
                    (BinOp::Gt(_), false) => format!("BitVec.ult ({}) ({})", rhs.expr, lhs.expr),
                    (BinOp::Ge(_), false) => format!("BitVec.ule ({}) ({})", rhs.expr, lhs.expr),
                    (BinOp::Lt(_), true) => format!("BitVec.slt ({}) ({})", lhs.expr, rhs.expr),
                    (BinOp::Le(_), true) => format!("BitVec.sle ({}) ({})", lhs.expr, rhs.expr),
                    (BinOp::Gt(_), true) => format!("BitVec.slt ({}) ({})", rhs.expr, lhs.expr),
                    (BinOp::Ge(_), true) => format!("BitVec.sle ({}) ({})", rhs.expr, lhs.expr),
                    _ => return None,
                };
                Some(BvVal {
                    expr: format!("({cmp})"),
                    ty: BvTy::Bool,
                })
            }
            BinOp::Add(_) => Some(BvVal {
                expr: format!("(({}) + ({}))", lhs.expr, rhs.expr),
                ty: lhs.ty,
            }),
            BinOp::Sub(_) => Some(BvVal {
                expr: format!("(({}) - ({}))", lhs.expr, rhs.expr),
                ty: lhs.ty,
            }),
            BinOp::Mul(_) => Some(BvVal {
                expr: format!("(({}) * ({}))", lhs.expr, rhs.expr),
                ty: lhs.ty,
            }),
            BinOp::BitAnd(_) => Some(BvVal {
                expr: format!("(({}) &&& ({}))", lhs.expr, rhs.expr),
                ty: lhs.ty,
            }),
            BinOp::BitOr(_) => Some(BvVal {
                expr: format!("(({}) ||| ({}))", lhs.expr, rhs.expr),
                ty: lhs.ty,
            }),
            _ => None,
        }
    }

    fn eval_method(&self, mc: &syn::ExprMethodCall, hint: Option<BvTy>) -> Option<BvVal> {
        let m = mc.method.to_string();
        let recv = self.eval_expr(&mc.receiver, hint)?;
        let BvTy::Bv { width, signed } = recv.ty else {
            return None;
        };
        match (m.as_str(), mc.args.len()) {
            ("wrapping_add", 1) => {
                let rhs = self.eval_expr(&mc.args[0], Some(recv.ty))?;
                Some(BvVal { expr: format!("(({}) + ({}))", recv.expr, rhs.expr), ty: recv.ty })
            }
            ("wrapping_sub", 1) => {
                let rhs = self.eval_expr(&mc.args[0], Some(recv.ty))?;
                Some(BvVal { expr: format!("(({}) - ({}))", recv.expr, rhs.expr), ty: recv.ty })
            }
            ("saturating_add", 1) if !signed => {
                let rhs = self.eval_expr(&mc.args[0], Some(recv.ty))?;
                Some(BvVal {
                    expr: format!(
                        "(if BitVec.uaddOverflow ({}) ({}) then BitVec.allOnes {width} else (({}) + ({})))",
                        recv.expr, rhs.expr, recv.expr, rhs.expr
                    ),
                    ty: recv.ty,
                })
            }
            ("saturating_sub", 1) if !signed => {
                let rhs = self.eval_expr(&mc.args[0], Some(recv.ty))?;
                Some(BvVal {
                    expr: format!(
                        "(if BitVec.usubOverflow ({}) ({}) then (0#{width}) else (({}) - ({})))",
                        recv.expr, rhs.expr, recv.expr, rhs.expr
                    ),
                    ty: recv.ty,
                })
            }
            ("max", 1) => {
                let rhs = self.eval_expr(&mc.args[0], Some(recv.ty))?;
                let cmp = if signed { "BitVec.sle" } else { "BitVec.ule" };
                Some(BvVal {
                    expr: format!(
                        "(if {cmp} ({}) ({}) then ({}) else ({}))",
                        recv.expr, rhs.expr, rhs.expr, recv.expr
                    ),
                    ty: recv.ty,
                })
            }
            ("min", 1) => {
                let rhs = self.eval_expr(&mc.args[0], Some(recv.ty))?;
                let cmp = if signed { "BitVec.sle" } else { "BitVec.ule" };
                Some(BvVal {
                    expr: format!(
                        "(if {cmp} ({}) ({}) then ({}) else ({}))",
                        recv.expr, rhs.expr, recv.expr, rhs.expr
                    ),
                    ty: recv.ty,
                })
            }
            ("clamp", 2) => {
                let lo = self.eval_expr(&mc.args[0], Some(recv.ty))?;
                let hi = self.eval_expr(&mc.args[1], Some(recv.ty))?;
                let cmp_lt = if signed { "BitVec.slt" } else { "BitVec.ult" };
                Some(BvVal {
                    expr: format!(
                        "(if {cmp_lt} ({}) ({}) then ({}) else if {cmp_lt} ({}) ({}) then ({}) else ({}))",
                        recv.expr, lo.expr, lo.expr, hi.expr, recv.expr, hi.expr, recv.expr
                    ),
                    ty: recv.ty,
                })
            }
            _ => None,
        }
    }
}

fn render_state_lean(obligations: &[PendingObligation]) -> String {
    let mut out = String::from("import Std.Tactic.BVDecide\n\n");
    for ob in obligations {
        let mut bs = String::new();
        for (lean_id, _, ty) in &ob.binders {
            bs.push_str(&format!(" ({lean_id} : {})", ty.lean_type()));
        }
        for (idx, pre) in ob.preconditions.iter().enumerate() {
            bs.push_str(&format!(" (h_pre_{idx} : {pre})"));
        }
        out.push_str(&format!(
            "theorem {}{bs} :\n    {} := by\n  bv_decide (config := {{ timeout := 3 }})\n\n",
            ob.theorem_name, ob.goal
        ));
    }
    out
}

fn invoke_lean_timed(
    lean_bin: &Path,
    lean_bin_dir: &Path,
    lean_file: &Path,
) -> Option<(String, String)> {
    let existing_path = std::env::var("PATH").unwrap_or_default();
    let new_path = if existing_path.is_empty() {
        lean_bin_dir.to_string_lossy().into_owned()
    } else {
        format!("{}:{existing_path}", lean_bin_dir.display())
    };
    let parent = lean_file.parent()?;
    let out_path = parent.join("sm.stdout");
    let err_path = parent.join("sm.stderr");
    let out_file = fs::File::create(&out_path).ok()?;
    let err_file = fs::File::create(&err_path).ok()?;
    let mut child = Command::new(lean_bin)
        .env("PATH", new_path)
        .arg(lean_file)
        .stdout(Stdio::from(out_file))
        .stderr(Stdio::from(err_file))
        .spawn()
        .ok()?;
    let deadline = Instant::now() + Duration::from_secs(15);
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    return None;
                }
                std::thread::sleep(Duration::from_millis(50));
            }
            Err(_) => {
                let _ = child.kill();
                let _ = child.wait();
                return None;
            }
        }
    }
    Some((
        fs::read_to_string(&out_path).unwrap_or_default(),
        fs::read_to_string(&err_path).unwrap_or_default(),
    ))
}

fn map_lines_to_theorems(source: &str) -> Vec<Option<String>> {
    let mut cur = None;
    let mut out = Vec::new();
    for line in source.lines() {
        if let Some(rest) = line.strip_prefix("theorem ")
            && let Some(name) = rest.split_whitespace().next()
        {
            cur = Some(name.to_owned());
        }
        out.push(cur.clone());
    }
    out
}

fn parse_lean_diagnostics(output: &str, line_map: &[Option<String>]) -> BTreeMap<String, String> {
    let mut diags: BTreeMap<String, String> = BTreeMap::new();
    let mut active: Option<String> = None;
    for line in output.lines() {
        if let Some(err_pos) = line.find(": error:") {
            let prefix = &line[..err_pos];
            let mut parts = prefix.rsplitn(3, ':');
            let _col = parts.next();
            let line_str = parts.next();
            if let Some(lnum) = line_str.and_then(|s| s.parse::<usize>().ok())
                && lnum >= 1
                && lnum <= line_map.len()
            {
                active = line_map[lnum - 1].clone();
            } else {
                active = None;
            }
            if let Some(thm) = &active {
                let e = diags.entry(thm.clone()).or_default();
                e.push_str(line);
                e.push('\n');
            }
        } else if let Some(thm) = &active {
            if line.starts_with('/') && line.contains(": warning:") {
                active = None;
                continue;
            }
            let e = diags.entry(thm.clone()).or_default();
            e.push_str(line);
            e.push('\n');
        }
    }
    diags
}

fn parse_counterexample(
    diag: &str,
    inv_src: &str,
    binders: &[(String, String, BvTy)],
) -> Option<Counterexample> {
    if diag.contains("potentially spurious counterexample") || diag.contains("timed out") {
        return None;
    }
    let marker = "consider the following assignment:";
    let pos = diag.find(marker)?;
    let tail = &diag[pos + marker.len()..];
    let map: BTreeMap<&str, (&str, BvTy)> = binders
        .iter()
        .map(|(lid, disp, ty)| (lid.as_str(), (disp.as_str(), *ty)))
        .collect();
    let mut assigned = Vec::new();
    let mut seen = BTreeSet::new();
    for line in tail.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            if !assigned.is_empty() {
                break;
            }
            continue;
        }
        let Some((lhs, rhs)) = trimmed.split_once('=') else {
            continue;
        };
        let var = lhs.trim();
        if let Some((disp, ty)) = map.get(var)
            && seen.insert(var)
        {
            assigned.push(format!("{disp}={}", format_val(rhs.trim(), *ty)));
        }
    }
    if assigned.is_empty() {
        return None;
    }
    Some(Counterexample {
        args: assigned.join(", "),
        panic_message: format!("Lean 4 bv_decide refuted state invariant `{inv_src}`"),
    })
}

fn format_val(raw: &str, ty: BvTy) -> String {
    let trimmed = raw.trim().trim_end_matches(',');
    match ty {
        BvTy::Bool => trimmed.to_owned(),
        BvTy::Bv { width, signed } => {
            if let Some((num_str, _)) = trimmed.split_once('#')
                && let Ok(uval) = num_str.trim().parse::<u128>()
            {
                if signed && width <= 64 {
                    let sign_bit = 1u128 << (width - 1);
                    if uval >= sign_bit {
                        let full = 1u128 << width;
                        return (-((full - uval) as i128)).to_string();
                    }
                }
                return uval.to_string();
            }
            trimmed.to_owned()
        }
    }
}

fn parse_plain_scalar(ty: &syn::Type) -> Option<ScalarTy> {
    if let syn::Type::Path(tp) = ty
        && tp.qself.is_none()
        && let Some(seg) = tp.path.segments.last()
        && seg.arguments.is_empty()
    {
        return ScalarTy::from_ident(&seg.ident.to_string());
    }
    None
}

fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

fn is_unsuffixed_lit(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(el) => matches!(&el.lit, Lit::Int(li) if li.suffix().is_empty()),
        Expr::Paren(p) => is_unsuffixed_lit(&p.expr),
        _ => false,
    }
}

fn block_always_returns(block: &syn::Block) -> bool {
    block.stmts.iter().any(|s| match s {
        Stmt::Expr(Expr::Return(_), _) => true,
        Stmt::Expr(Expr::Block(eb), _) => block_always_returns(&eb.block),
        _ => false,
    })
}

fn compound_to_plain(op: &BinOp) -> Option<BinOp> {
    match op {
        BinOp::AddAssign(_) => Some(BinOp::Add(Default::default())),
        BinOp::SubAssign(_) => Some(BinOp::Sub(Default::default())),
        BinOp::MulAssign(_) => Some(BinOp::Mul(Default::default())),
        BinOp::BitAndAssign(_) => Some(BinOp::BitAnd(Default::default())),
        BinOp::BitOrAssign(_) => Some(BinOp::BitOr(Default::default())),
        _ => None,
    }
}

// =========================================================================
// Lean 4 Kernel Deadlock-Freedom & Terminal Reachability Model Checking
// =========================================================================

fn run_lean_deadlock_freedom_proofs(
    repo_idx: &RepoTypeIndex,
    lean_bin: &Path,
    lean_bin_dir: &Path,
    tc: &ScanToolchain,
    summary: &mut StateMachineSummary,
) {
    if repo_idx.enum_transitions.is_empty() || repo_idx.enum_terminals.is_empty() {
        return;
    }

    struct EnumLivenessPlan {
        enum_name: String,
        terminals: Vec<String>,
        state_thms: Vec<(String, String)>, // (variant_name, theorem_name)
    }

    let mut lean_src = String::from("set_option linter.unusedVariables false\n\n");
    let mut plans: Vec<EnumLivenessPlan> = Vec::new();
    let mut all_thms: Vec<String> = Vec::new();

    for (idx, (ename, raw_trans)) in repo_idx.enum_transitions.iter().enumerate() {
        let Some(raw_terms) = repo_idx.enum_terminals.get(ename) else {
            continue;
        };
        let Some(uenum) = repo_idx.unit_enums.get(ename) else {
            continue;
        };
        let all_vars: Vec<String> = uenum.variants.clone();
        if all_vars.is_empty() {
            continue;
        }
        let var_set: BTreeSet<&str> = all_vars.iter().map(String::as_str).collect();

        // Parse declared terminal states (`A | B` or comma-separated).
        let mut terminals: BTreeSet<String> = BTreeSet::new();
        for tline in raw_terms {
            for tok in tline.split(['|', ',', ';']) {
                let v = tok.trim().rsplit("::").next().unwrap_or("").trim();
                if var_set.contains(v) {
                    terminals.insert(v.to_owned());
                }
            }
        }
        if terminals.is_empty() {
            continue;
        }

        // Parse declared edges `Src -> Dst1 | Dst2`.
        let mut edges: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for raw in raw_trans {
            for clause in raw.split(';') {
                let Some((lhs, rhs)) = clause.split_once("->") else {
                    continue;
                };
                let srcs: Vec<&str> = lhs.split('|').map(str::trim).collect();
                let dsts: Vec<&str> = rhs.split('|').map(str::trim).collect();
                for s in srcs {
                    let sn = s.rsplit("::").next().unwrap_or(s).trim();
                    if !var_set.contains(sn) {
                        continue;
                    }
                    let entry = edges.entry(sn.to_owned()).or_default();
                    for d in &dsts {
                        let dn = d.rsplit("::").next().unwrap_or(d).trim();
                        if var_set.contains(dn) && !entry.iter().any(|x| x == dn) {
                            entry.push(dn.to_owned());
                        }
                    }
                }
            }
        }

        // Emit Lean 4 inductive state type, transition list, terminal predicate,
        // and bounded fixed-point reachability checker verified in Lean's kernel!
        let ty_name = format!("SM_{idx}");
        lean_src.push_str(&format!("inductive {ty_name} where\n"));
        for v in &all_vars {
            lean_src.push_str(&format!("  | v_{}\n", sanitize_ident(v)));
        }
        lean_src.push_str("  deriving DecidableEq\n\n");

        lean_src.push_str(&format!("def isTerm_{idx} : {ty_name} → Bool\n"));
        for v in &all_vars {
            let b = if terminals.contains(v) { "true" } else { "false" };
            lean_src.push_str(&format!("  | .v_{} => {b}\n", sanitize_ident(v)));
        }
        lean_src.push('\n');

        lean_src.push_str(&format!("def nextStates_{idx} : {ty_name} → List {ty_name}\n"));
        for v in &all_vars {
            let dsts = edges
                .get(v)
                .map(|list| {
                    list.iter()
                        .map(|d| format!(".v_{}", sanitize_ident(d)))
                        .collect::<Vec<_>>()
                        .join(", ")
                })
                .unwrap_or_default();
            lean_src.push_str(&format!("  | .v_{} => [{dsts}]\n", sanitize_ident(v)));
        }
        lean_src.push('\n');

        lean_src.push_str(&format!(
            "def canReachTerm_{idx} : Nat → {ty_name} → Bool\n\
             | 0, s => isTerm_{idx} s\n\
             | n + 1, s => isTerm_{idx} s || (nextStates_{idx} s).any (canReachTerm_{idx} n)\n\n"
        ));

        let fuel = all_vars.len();
        let mut state_thms = Vec::new();
        for v in &all_vars {
            if terminals.contains(v) {
                continue;
            }
            let tname = format!("sm_live_{idx}_{}", sanitize_ident(v));
            lean_src.push_str(&format!(
                "theorem {tname} : canReachTerm_{idx} {fuel} {ty_name}.v_{} = true := by decide\n",
                sanitize_ident(v)
            ));
            all_thms.push(tname.clone());
            state_thms.push((v.clone(), tname));
        }
        lean_src.push('\n');

        plans.push(EnumLivenessPlan {
            enum_name: ename.clone(),
            terminals: terminals.into_iter().collect(),
            state_thms,
        });
    }

    if all_thms.is_empty() {
        return;
    }

    let Some(outcomes) = run_lean_kernel_file(lean_bin, lean_bin_dir, tc, &lean_src, &all_thms)
    else {
        return;
    };

    for plan in plans {
        summary.liveness_enums_checked += 1;
        let mut proved = 0usize;
        let mut deadlocked = Vec::new();
        for (vname, tname) in plan.state_thms {
            if outcomes.get(&tname).is_some_and(Option::is_none) {
                proved += 1;
            } else {
                deadlocked.push(vname);
            }
        }
        let deadlock_free = deadlocked.is_empty();
        if deadlock_free {
            summary.liveness_deadlock_free += 1;
        } else {
            summary.liveness_deadlocked += 1;
        }
        summary.liveness_results.push(StateMachineLivenessResult {
            enum_name: plan.enum_name,
            terminals: plan.terminals,
            reachable_states_proved: proved,
            deadlocked_states: deadlocked,
            deadlock_free,
        });
    }
}
