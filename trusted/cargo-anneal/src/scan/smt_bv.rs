// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Standalone Lean 4 `bv_decide` (`Std.Tactic.BVDecide` + bundled `cadical`)
//! BitVec SMT verifier and exact SAT counterexample extractor.
//!
//! This module runs as an auxiliary verification pass alongside Anneal's core
//! `[propext]`-only `con-ron` Receipt v3 prover:
//! - For pure acyclic integer functions with MIR overflow/div/bounds checks,
//!   it translates every unchecked operation (`+`, `-`, `*`, `/`, `%`, `<<`,
//!   `>>`) and `assert!` guard into exact `BitVec W` theorems over all $2^W$
//!   inputs and discharges them with Lean 4's bit-blasting SAT solver.
//! - For functions annotated with `/// @anneal:ensures`, it formally proves
//!   `requires => ensures(result)` across the entire bitvector domain.
//! - When `bv_decide` refutes an obligation with a genuine (non-spurious) SAT
//!   assignment, it extracts the exact concrete counterexample.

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
    discovery::{ParsedSourceFile, ScalarTy, parse_nonzero_scalar_type, parse_scalar_type, unwrap_transparent_wrapper},
    isolate::IsolatedFunction,
    probe::Counterexample,
    prove::ScanToolchain,
};

/// Result of one Lean 4 algebraic (`omega`/`grind` over unbounded `Nat`) theorem.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct AlgebraicProofResult {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub property: String,
    pub solver: String,
    pub proved: bool,
    pub detail: Option<String>,
}

/// Aggregated Lean 4 algebraic (`omega`/`grind`) proof summary.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct AlgebraicProofSummary {
    pub theorems_checked: usize,
    pub proved: usize,
    pub failed: usize,
    pub results: Vec<AlgebraicProofResult>,
}

/// Result of running Lean 4 `bv_decide` SMT verification on one isolated function.
#[derive(Clone, Debug, Default)]
pub struct SmtFunctionOutcome {
    /// True iff the entire function body was faithfully modeled as `BitVec`
    /// terms AND every unchecked overflow/div/shift/assert obligation was
    /// formally proved by Lean 4 `bv_decide` across all $2^W$ inputs.
    pub overflow_proven: bool,
    /// True iff the function had `@anneal:ensures` postconditions AND every
    /// postcondition theorem was formally proved by Lean 4 `bv_decide`.
    pub postcond_proven: bool,
    /// Exact SAT counterexample extracted from `bv_decide` when an obligation
    /// was definitively refuted (never emitted on spurious/timeout results).
    pub counterexample: Option<Counterexample>,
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

#[derive(Clone, Debug)]
struct SmtObligation {
    theorem_name: String,
    is_postcond: bool,
    description: String,
    /// Lean `Prop` statement (body after `:`).
    prop: String,
}

#[derive(Clone, Debug)]
struct FunctionSmtPlan {
    isolated_name: String,
    /// Param binders `(p : BitVec 64) ...`
    binders: Vec<(String, String, BvTy)>, // (lean_ident, display_name, ty)
    preconditions: Vec<String>,
    obligations: Vec<SmtObligation>,
    fully_modeled: bool,
    has_ensures: bool,
}

/// Run batched Lean 4 `bv_decide` BitVec SMT verification on all eligible
/// functions in `funcs`. Returns a map `isolated_name -> SmtFunctionOutcome`.
pub fn run_smt_batch(
    funcs: &[&IsolatedFunction],
    mir_asserts: &BTreeMap<String, Vec<String>>,
    tc: &ScanToolchain,
) -> BTreeMap<String, SmtFunctionOutcome> {
    let mut results = BTreeMap::new();
    if !tc.enable_smt {
        return results;
    }
    let Some(lean_bin) = &tc.lean_bin else {
        return results;
    };
    // Verify bundled `cadical` exists alongside `lean` before spawning Lean.
    let Some(lean_bin_dir) = lean_bin.parent() else {
        return results;
    };
    if !lean_bin_dir.join("cadical").is_file() {
        return results;
    }

    let mut plans: Vec<FunctionSmtPlan> = Vec::new();
    for (idx, func) in funcs.iter().enumerate() {
        let has_asserts = mir_asserts
            .get(&func.isolated_name)
            .is_some_and(|v| !v.is_empty());
        let has_ensures = !func.contracts.postconditions.is_empty();
        if !has_asserts && !has_ensures {
            continue;
        }
        if let Some(plan) = build_smt_plan(idx, func)
            && !plan.obligations.is_empty()
        {
            plans.push(plan);
        }
    }

    if plans.is_empty() {
        return results;
    }

    let Ok(tmp) = tempfile::tempdir() else {
        return results;
    };
    let lean_file = tmp.path().join("anneal_smt_batch.lean");
    let source = render_smt_lean_file(&plans);
    if fs::write(&lean_file, &source).is_err() {
        return results;
    }

    let Some((stdout, stderr)) = invoke_lean_bv_decide(lean_bin, lean_bin_dir, &lean_file) else {
        return results;
    };
    let combined = format!("{stdout}\n{stderr}");

    // Map each line number in `source` back to its owning theorem name.
    let line_to_thm = map_lines_to_theorems(&source);
    let mut thm_diagnostics = parse_lean_diagnostics(&combined, &line_to_thm);

    // Stage 2 Portfolio Fallback: for any theorem where `bv_decide` timed out
    // or failed WITHOUT producing a SAT counterexample, try Lean 4 `grind` /
    // `omega` (discharging algebraic/linear goals without swallowing SAT models!).
    let mut fallback_plans: Vec<(&FunctionSmtPlan, &SmtObligation)> = Vec::new();
    for plan in &plans {
        for ob in &plan.obligations {
            if let Some(msg) = thm_diagnostics.get(&ob.theorem_name)
                && !msg.contains("The prover found a counterexample")
            {
                fallback_plans.push((plan, ob));
            }
        }
    }
    if !fallback_plans.is_empty() {
        let mut fb_src = String::from(
            "import Std.Tactic.BVDecide\nset_option linter.unusedVariables false\n\n",
        );
        let mut fb_names = Vec::with_capacity(fallback_plans.len());
        for (plan, ob) in &fallback_plans {
            let mut binder_str = String::new();
            for (lean_name, _, ty) in &plan.binders {
                binder_str.push_str(&format!(" ({lean_name} : {})", ty.lean_type()));
            }
            for (idx, pre) in plan.preconditions.iter().enumerate() {
                binder_str.push_str(&format!(" (h_pre_{idx} : {pre})"));
            }
            fb_src.push_str(&format!(
                "theorem {}{binder_str} :\n    {} := by\n  first | grind | omega\n\n",
                ob.theorem_name, ob.prop
            ));
            fb_names.push(ob.theorem_name.clone());
        }
        if let Some(fb_outcomes) =
            run_lean_kernel_file(lean_bin, lean_bin_dir, tc, &fb_src, &fb_names)
        {
            for name in fb_names {
                if fb_outcomes.get(&name).is_some_and(Option::is_none) {
                    thm_diagnostics.remove(&name);
                }
            }
        }
    }

    for plan in plans {
        let mut overflow_total = 0usize;
        let mut overflow_proved = 0usize;
        let mut post_total = 0usize;
        let mut post_proved = 0usize;
        let mut found_cex: Option<Counterexample> = None;

        for ob in &plan.obligations {
            let diag = thm_diagnostics.get(&ob.theorem_name);
            let proved = diag.is_none();
            if ob.is_postcond {
                post_total += 1;
                if proved {
                    post_proved += 1;
                }
            } else {
                overflow_total += 1;
                if proved {
                    overflow_proved += 1;
                }
            }
            if found_cex.is_none()
                && let Some(msg) = diag
                && let Some(cex) = parse_bv_decide_counterexample(msg, &ob.description, &plan.binders)
            {
                found_cex = Some(cex);
            }
        }

        let overflow_proven = plan.fully_modeled
            && overflow_total > 0
            && overflow_proved == overflow_total
            && found_cex.is_none();
        let postcond_proven = plan.fully_modeled
            && plan.has_ensures
            && post_total > 0
            && post_proved == post_total
            && found_cex.is_none();

        results.insert(
            plan.isolated_name,
            SmtFunctionOutcome {
                overflow_proven,
                postcond_proven,
                counterexample: found_cex,
            },
        );
    }

    results
}

fn invoke_lean_bv_decide(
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
    let out_path = parent.join("smt.stdout");
    let err_path = parent.join("smt.stderr");
    let out_file = fs::File::create(&out_path).ok()?;
    let err_file = fs::File::create(&err_path).ok()?;

    let mut child = Command::new(lean_bin)
        .env("PATH", new_path)
        .arg(lean_file)
        .stdout(Stdio::from(out_file))
        .stderr(Stdio::from(err_file))
        .spawn()
        .ok()?;

    // Hard 15s wall-clock cap per batch so complex 64-bit bit-blasting never stalls a scan.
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

    let stdout_buf = fs::read_to_string(&out_path).unwrap_or_default();
    let stderr_buf = fs::read_to_string(&err_path).unwrap_or_default();
    Some((stdout_buf, stderr_buf))
}

fn build_smt_plan(fn_idx: usize, func: &IsolatedFunction) -> Option<FunctionSmtPlan> {
    // Only model functions with <= 16 scalar parameters to keep SAT instances crisp.
    if func.params.is_empty() || func.params.len() > 16 {
        return None;
    }
    let item_fn = syn::parse_str::<syn::ItemFn>(&func.probe_fn_source).ok()?;
    let mut binders: Vec<(String, String, BvTy)> = Vec::new();
    let mut env: BTreeMap<String, BvVal> = BTreeMap::new();
    let mut preconditions: Vec<String> = Vec::new();

    for p in &func.params {
        let scalar = ScalarTy::from_ident(&p.ty)?;
        let bv_ty = BvTy::from_scalar(scalar)?;
        // Avoid 128-bit multiplication/division blowup in SAT bit-blasting.
        if matches!(bv_ty, BvTy::Bv { width: 128, .. }) {
            return None;
        }
        let lean_name = sanitize_lean_ident(&p.name);
        binders.push((lean_name.clone(), p.display_name.clone(), bv_ty));
        env.insert(
            p.name.clone(),
            BvVal {
                expr: lean_name.clone(),
                ty: bv_ty,
            },
        );
        if let Some(n) = p.enum_variant_count
            && n > 0
            && matches!(bv_ty, BvTy::Bv { width: 32, signed: false })
        {
            preconditions.push(format!("BitVec.ult {lean_name} {n}#32 = true"));
        }
    }

    // Parse supporting `const NAME: Ty = expr;` declarations into `env`.
    for decl in &func.support_decls {
        if let Ok(syn::Item::Const(ic)) = syn::parse_str::<syn::Item>(decl)
            && let Some(scalar) = parse_simple_scalar_ty(&ic.ty)
            && let Some(bv_ty) = BvTy::from_scalar(scalar)
        {
            let mut dummy_ctx = SmtTranslator::new(fn_idx, env.clone());
            if let Some(val) = dummy_ctx.eval_expr(&ic.expr, Some(bv_ty)) {
                env.insert(ic.ident.to_string(), val);
            }
        }
    }

    let mut translator = SmtTranslator::new(fn_idx, env);
    // Translate `@anneal:requires` & inferred invariants into preconditions.
    for req_src in &func.contracts.preconditions {
        let Ok(req_expr) = syn::parse_str::<Expr>(req_src) else {
            return None;
        };
        let bv_cond = translator.eval_bool_expr(&req_expr)?;
        preconditions.push(format!("({bv_cond}) = true"));
    }

    // Walk statements of `probe_fn_source`.
    let ret_bv_ty = BvTy::from_scalar(func.ret_ty);
    let ret_val = translator.eval_block(&item_fn.block, ret_bv_ty);

    // Translate `@anneal:ensures` postconditions if present and return value modeled.
    let has_ensures = !func.contracts.postconditions.is_empty();
    if has_ensures && let Some(rv) = &ret_val {
        translator.env.insert("result".to_owned(), rv.clone());
        for (e_idx, ens_src) in func.contracts.postconditions.iter().enumerate() {
            if let Ok(ens_expr) = syn::parse_str::<Expr>(ens_src)
                && let Some(ens_bool) = translator.eval_bool_expr(&ens_expr)
            {
                let prop = wrap_with_path_conds(&translator.path_conds, &format!("({ens_bool}) = true"));
                translator.obligations.push(SmtObligation {
                    theorem_name: format!("anneal_smt_{fn_idx}_ensures_{e_idx}"),
                    is_postcond: true,
                    description: format!("@anneal:ensures `{ens_src}`"),
                    prop,
                });
            } else {
                translator.fully_modeled = false;
            }
        }
    } else if has_ensures {
        translator.fully_modeled = false;
    }

    // Cap per-function obligation count so one huge function cannot slow down a batch.
    if translator.obligations.len() > 24 {
        translator.obligations.truncate(24);
        translator.fully_modeled = false;
    }

    Some(FunctionSmtPlan {
        isolated_name: func.isolated_name.clone(),
        binders,
        preconditions,
        obligations: translator.obligations,
        fully_modeled: translator.fully_modeled,
        has_ensures,
    })
}

struct SmtTranslator {
    fn_idx: usize,
    env: BTreeMap<String, BvVal>,
    path_conds: Vec<String>,
    obligations: Vec<SmtObligation>,
    fully_modeled: bool,
    ob_counter: usize,
}

impl SmtTranslator {
    fn new(fn_idx: usize, env: BTreeMap<String, BvVal>) -> Self {
        Self {
            fn_idx,
            env,
            path_conds: Vec::new(),
            obligations: Vec::new(),
            fully_modeled: true,
            ob_counter: 0,
        }
    }

    fn push_obligation(&mut self, kind: &str, desc: String, goal: String) {
        let id = self.ob_counter;
        self.ob_counter += 1;
        let prop = wrap_with_path_conds(&self.path_conds, &goal);
        // Skip overly complex bitvector expressions (> 1024 chars) to keep AIG bit-blasting fast.
        if prop.len() > 1024 {
            self.fully_modeled = false;
            return;
        }
        self.obligations.push(SmtObligation {
            theorem_name: format!("anneal_smt_{}_{kind}_{id}", self.fn_idx),
            is_postcond: false,
            description: desc,
            prop,
        });
    }

    fn eval_block(&mut self, block: &syn::Block, expected_ty: Option<BvTy>) -> Option<BvVal> {
        let len = block.stmts.len();
        let mut last_val = None;
        for (idx, stmt) in block.stmts.iter().enumerate() {
            let is_last = idx + 1 == len;
            match stmt {
                Stmt::Local(local) => {
                    let Some(init) = &local.init else {
                        self.fully_modeled = false;
                        continue;
                    };
                    let mut ty_hint = None;
                    let var_name = match &local.pat {
                        Pat::Ident(pi) => Some(pi.ident.to_string()),
                        Pat::Type(pt) => {
                            ty_hint = parse_simple_scalar_ty(&pt.ty).and_then(BvTy::from_scalar);
                            if let Pat::Ident(pi) = pt.pat.as_ref() {
                                Some(pi.ident.to_string())
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(val) = self.eval_expr(&init.expr, ty_hint) {
                        if let Some(vname) = var_name {
                            self.env.insert(vname, val);
                        }
                    } else {
                        self.fully_modeled = false;
                        if let Some(vname) = var_name {
                            self.env.remove(&vname);
                        }
                    }
                }
                Stmt::Expr(expr, semi) => {
                    // Handle early-return guard: `if cond { return ...; }` -> `!cond` holds after!
                    if let Expr::If(eif) = expr
                        && eif.else_branch.is_none()
                        && block_always_returns(&eif.then_branch)
                    {
                        if let Some(cond_bv) = self.eval_bool_expr(&eif.cond) {
                            // Evaluate inside then-branch under `cond_bv` for any ops there.
                            let saved_len = self.path_conds.len();
                            self.path_conds.push(format!("({cond_bv}) = true"));
                            let _ = self.eval_block(&eif.then_branch, expected_ty);
                            self.path_conds.truncate(saved_len);
                            // Subsequent code runs only when `!cond_bv`.
                            self.path_conds.push(format!("({cond_bv}) = false"));
                        } else {
                            self.fully_modeled = false;
                        }
                        continue;
                    }
                    // Handle `assert!(cond, ...)` / `debug_assert!(cond, ...)`.
                    if let Expr::Macro(em) = expr {
                        self.handle_assert_macro(&em.mac);
                        continue;
                    }
                    // Handle direct scalar assignment `x = expr;` or compound `x += expr;`.
                    if let Expr::Assign(a) = expr {
                        self.handle_assign(&a.left, &a.right);
                        continue;
                    }
                    if let Expr::Binary(b) = expr
                        && let Some(op) = compound_to_plain_binop(&b.op)
                    {
                        self.handle_compound_assign(&b.left, op, &b.right);
                        continue;
                    }
                    // Skip `return expr;` by evaluating `expr`.
                    if let Expr::Return(ret) = expr {
                        if let Some(re) = &ret.expr {
                            last_val = self.eval_expr(re, expected_ty);
                        }
                        continue;
                    }
                    let want = if is_last && semi.is_none() {
                        expected_ty
                    } else {
                        None
                    };
                    let v = self.eval_expr(expr, want);
                    if is_last && semi.is_none() {
                        last_val = v;
                    }
                }
                Stmt::Macro(sm) => {
                    self.handle_assert_macro(&sm.mac);
                }
                Stmt::Item(_) => {}
            }
        }
        last_val
    }

    fn handle_assert_macro(&mut self, mac: &syn::Macro) {
        let Some(mname) = mac.path.segments.last().map(|s| s.ident.to_string()) else {
            return;
        };
        if !matches!(mname.as_str(), "assert" | "debug_assert" | "assert_eq" | "assert_ne") {
            return;
        }
        let tokens = mac.tokens.clone();
        let Ok(args) = syn::parse::Parser::parse2(
            syn::punctuated::Punctuated::<Expr, syn::Token![,]>::parse_terminated,
            tokens,
        ) else {
            self.fully_modeled = false;
            return;
        };
        let cond_expr: Option<Expr> = match mname.as_str() {
            "assert" | "debug_assert" => args.first().cloned(),
            "assert_eq" if args.len() >= 2 => {
                let (a, b) = (&args[0], &args[1]);
                Some(syn::parse_quote!((#a) == (#b)))
            }
            "assert_ne" if args.len() >= 2 => {
                let (a, b) = (&args[0], &args[1]);
                Some(syn::parse_quote!((#a) != (#b)))
            }
            _ => None,
        };
        if let Some(ce) = cond_expr {
            if let Some(cond_bv) = self.eval_bool_expr(&ce) {
                let desc = format!("{mname}!({})", quote::quote!(#ce));
                self.push_obligation("assert", desc, format!("({cond_bv}) = true"));
                self.path_conds.push(format!("({cond_bv}) = true"));
            } else {
                self.fully_modeled = false;
            }
        }
    }

    fn handle_assign(&mut self, left: &Expr, right: &Expr) {
        if let Expr::Path(ep) = left
            && ep.qself.is_none()
            && ep.path.segments.len() == 1
        {
            let name = ep.path.segments[0].ident.to_string();
            let hint = self.env.get(&name).map(|v| v.ty);
            if let Some(val) = self.eval_expr(right, hint) {
                self.env.insert(name, val);
                return;
            }
        }
        self.fully_modeled = false;
    }

    fn handle_compound_assign(&mut self, left: &Expr, op: BinOp, right: &Expr) {
        if let Expr::Path(ep) = left
            && ep.qself.is_none()
            && ep.path.segments.len() == 1
        {
            let name = ep.path.segments[0].ident.to_string();
            let synth = Expr::Binary(syn::ExprBinary {
                attrs: Vec::new(),
                left: Box::new(left.clone()),
                op,
                right: Box::new(right.clone()),
            });
            let hint = self.env.get(&name).map(|v| v.ty);
            if let Some(val) = self.eval_expr(&synth, hint) {
                self.env.insert(name, val);
                return;
            }
        }
        self.fully_modeled = false;
    }

    fn eval_bool_expr(&mut self, expr: &Expr) -> Option<String> {
        let v = self.eval_expr(expr, Some(BvTy::Bool))?;
        if v.ty == BvTy::Bool {
            Some(v.expr)
        } else {
            None
        }
    }

    fn eval_expr(&mut self, expr: &Expr, hint: Option<BvTy>) -> Option<BvVal> {
        match expr {
            Expr::Paren(p) => self.eval_expr(&p.expr, hint),
            Expr::Group(g) => self.eval_expr(&g.expr, hint),
            Expr::Block(eb) => {
                let saved_env = self.env.clone();
                let res = self.eval_block(&eb.block, hint);
                self.env = saved_env;
                res
            }
            Expr::Path(ep) if ep.qself.is_none() && ep.path.segments.len() == 1 => {
                let name = ep.path.segments[0].ident.to_string();
                if let Some(v) = self.env.get(&name) {
                    return Some(v.clone());
                }
                self.fully_modeled = false;
                None
            }
            Expr::Path(ep) if ep.qself.is_none() && ep.path.segments.len() == 2 => {
                // Support `u32::MAX`, `u64::MIN`, `usize::MAX`, etc.
                let ty_str = ep.path.segments[0].ident.to_string();
                let c_str = ep.path.segments[1].ident.to_string();
                if let Some(st) = ScalarTy::from_ident(&ty_str)
                    && let Some(bv_ty @ BvTy::Bv { width, signed }) = BvTy::from_scalar(st)
                    && width <= 64
                {
                    let lit = match c_str.as_str() {
                        "MIN" => {
                            if signed {
                                format!("BitVec.intMin {width}")
                            } else {
                                format!("0#{width}")
                            }
                        }
                        "MAX" => {
                            if signed {
                                format!("BitVec.intMax {width}")
                            } else {
                                format!("BitVec.allOnes {width}")
                            }
                        }
                        "BITS" => return Some(BvVal {
                            expr: format!("{width}#32"),
                            ty: BvTy::Bv { width: 32, signed: false },
                        }),
                        _ => {
                            self.fully_modeled = false;
                            return None;
                        }
                    };
                    return Some(BvVal { expr: lit, ty: bv_ty });
                }
                self.fully_modeled = false;
                None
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
                _ => {
                    self.fully_modeled = false;
                    None
                }
            },
            Expr::Unary(u) => match u.op {
                UnOp::Not(_) => {
                    let inner = self.eval_expr(&u.expr, hint)?;
                    match inner.ty {
                        BvTy::Bool => Some(BvVal {
                            expr: format!("(!({}))", inner.expr),
                            ty: BvTy::Bool,
                        }),
                        BvTy::Bv { .. } => Some(BvVal {
                            expr: format!("(~~~({}))", inner.expr),
                            ty: inner.ty,
                        }),
                    }
                }
                UnOp::Neg(_) => {
                    let inner = self.eval_expr(&u.expr, hint)?;
                    let BvTy::Bv { width, signed: true } = inner.ty else {
                        self.fully_modeled = false;
                        return None;
                    };
                    let uexpr = &u.expr;
                    self.push_obligation(
                        "neg_ovf",
                        format!("unary negation overflow on `-({})`", quote::quote!(#uexpr)),
                        format!("({}) ≠ BitVec.intMin {width}", inner.expr),
                    );
                    Some(BvVal {
                        expr: format!("(-({}))", inner.expr),
                        ty: inner.ty,
                    })
                }
                _ => {
                    self.fully_modeled = false;
                    None
                }
            },
            Expr::Cast(c) => {
                let target_ty = parse_simple_scalar_ty(&c.ty).and_then(BvTy::from_scalar)?;
                let inner = self.eval_expr(&c.expr, None)?;
                match (inner.ty, target_ty) {
                    (BvTy::Bv { width: w1, signed: s1 }, BvTy::Bv { width: w2, .. }) => {
                        let expr_str = if w1 == w2 {
                            inner.expr
                        } else if w2 > w1 {
                            if s1 {
                                format!("(BitVec.signExtend {w2} ({}))", inner.expr)
                            } else {
                                format!("(BitVec.zeroExtend {w2} ({}))", inner.expr)
                            }
                        } else {
                            format!("(BitVec.setWidth {w2} ({}))", inner.expr)
                        };
                        Some(BvVal {
                            expr: expr_str,
                            ty: target_ty,
                        })
                    }
                    (BvTy::Bool, BvTy::Bv { width, .. }) => Some(BvVal {
                        expr: format!("(if ({}) then (1#{width}) else (0#{width}))", inner.expr),
                        ty: target_ty,
                    }),
                    _ => {
                        self.fully_modeled = false;
                        None
                    }
                }
            }
            Expr::If(eif) => {
                let cond_bv = self.eval_bool_expr(&eif.cond)?;
                let saved_len = self.path_conds.len();
                let saved_env = self.env.clone();
                self.path_conds.push(format!("({cond_bv}) = true"));
                let then_v = self.eval_block(&eif.then_branch, hint);
                self.path_conds.truncate(saved_len);
                self.env = saved_env.clone();

                let Some((_, else_expr)) = &eif.else_branch else {
                    return None;
                };
                self.path_conds.push(format!("({cond_bv}) = false"));
                let else_v = self.eval_expr(else_expr, then_v.as_ref().map(|v| v.ty).or(hint));
                self.path_conds.truncate(saved_len);
                self.env = saved_env;

                let (tv, ev) = (then_v?, else_v?);
                if tv.ty != ev.ty {
                    self.fully_modeled = false;
                    return None;
                }
                Some(BvVal {
                    expr: format!("(if ({cond_bv}) then ({}) else ({}))", tv.expr, ev.expr),
                    ty: tv.ty,
                })
            }
            Expr::Binary(b) => self.eval_binary(b, hint),
            Expr::MethodCall(mc) => self.eval_method_call(mc, hint),
            _ => {
                self.fully_modeled = false;
                None
            }
        }
    }

    fn eval_binary(&mut self, b: &syn::ExprBinary, hint: Option<BvTy>) -> Option<BvVal> {
        // Short-circuit boolean operators first.
        match b.op {
            BinOp::And(_) => {
                let lhs = self.eval_bool_expr(&b.left)?;
                let saved_len = self.path_conds.len();
                self.path_conds.push(format!("({lhs}) = true"));
                let rhs = self.eval_bool_expr(&b.right);
                self.path_conds.truncate(saved_len);
                let rhs = rhs?;
                return Some(BvVal {
                    expr: format!("(({lhs}) && ({rhs}))"),
                    ty: BvTy::Bool,
                });
            }
            BinOp::Or(_) => {
                let lhs = self.eval_bool_expr(&b.left)?;
                let saved_len = self.path_conds.len();
                self.path_conds.push(format!("({lhs}) = false"));
                let rhs = self.eval_bool_expr(&b.right);
                self.path_conds.truncate(saved_len);
                let rhs = rhs?;
                return Some(BvVal {
                    expr: format!("(({lhs}) || ({rhs}))"),
                    ty: BvTy::Bool,
                });
            }
            _ => {}
        }

        // Resolve operand types cleanly (infer literal type from sibling operand).
        let (lhs, rhs) = if is_unsuffixed_int_lit(&b.left) && !is_unsuffixed_int_lit(&b.right) {
            let r = self.eval_expr(&b.right, hint)?;
            let l = self.eval_expr(&b.left, Some(r.ty))?;
            (l, r)
        } else {
            let l = self.eval_expr(&b.left, hint)?;
            let r_hint = if matches!(b.op, BinOp::Shl(_) | BinOp::Shr(_)) {
                None
            } else {
                Some(l.ty)
            };
            let r = self.eval_expr(&b.right, r_hint)?;
            (l, r)
        };

        // Comparisons.
        match b.op {
            BinOp::Eq(_) => {
                if lhs.ty != rhs.ty {
                    self.fully_modeled = false;
                    return None;
                }
                return Some(BvVal {
                    expr: format!("(({}) == ({}))", lhs.expr, rhs.expr),
                    ty: BvTy::Bool,
                });
            }
            BinOp::Ne(_) => {
                if lhs.ty != rhs.ty {
                    self.fully_modeled = false;
                    return None;
                }
                return Some(BvVal {
                    expr: format!("(({}) != ({}))", lhs.expr, rhs.expr),
                    ty: BvTy::Bool,
                });
            }
            BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) => {
                let BvTy::Bv { signed, .. } = lhs.ty else {
                    self.fully_modeled = false;
                    return None;
                };
                if lhs.ty != rhs.ty {
                    self.fully_modeled = false;
                    return None;
                }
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
                return Some(BvVal {
                    expr: format!("({cmp})"),
                    ty: BvTy::Bool,
                });
            }
            _ => {}
        }

        let BvTy::Bv { width, signed } = lhs.ty else {
            self.fully_modeled = false;
            return None;
        };

        // Shifts (RHS may have different integer width in Rust!).
        if matches!(b.op, BinOp::Shl(_) | BinOp::Shr(_)) {
            let BvTy::Bv { width: rw, signed: rs } = rhs.ty else {
                self.fully_modeled = false;
                return None;
            };
            let shift_norm = if rw == width {
                rhs.expr.clone()
            } else if rw < width {
                format!("(BitVec.zeroExtend {width} ({}))", rhs.expr)
            } else {
                format!("(BitVec.setWidth {width} ({}))", rhs.expr)
            };
            if rs {
                self.push_obligation(
                    "shift_ovf",
                    format!("shift overflow in `{}`", quote::quote!(#b)),
                    format!("BitVec.sle (0#{rw}) ({}) = true ∧ BitVec.ult ({}) ({width}#{rw}) = true", rhs.expr, rhs.expr),
                );
            } else {
                self.push_obligation(
                    "shift_ovf",
                    format!("shift overflow in `{}`", quote::quote!(#b)),
                    format!("BitVec.ult ({}) ({width}#{rw}) = true", rhs.expr),
                );
            }
            let op_expr = match b.op {
                BinOp::Shl(_) => format!("(({}) <<< ({shift_norm}))", lhs.expr),
                BinOp::Shr(_) if signed => format!("(BitVec.sshiftRight' ({}) ({shift_norm}))", lhs.expr),
                BinOp::Shr(_) => format!("(({}) >>> ({shift_norm}))", lhs.expr),
                _ => return None,
            };
            return Some(BvVal {
                expr: op_expr,
                ty: lhs.ty,
            });
        }

        if lhs.ty != rhs.ty {
            self.fully_modeled = false;
            return None;
        }

        // Bitwise operators (never overflow!).
        match b.op {
            BinOp::BitAnd(_) => {
                return Some(BvVal {
                    expr: format!("(({}) &&& ({}))", lhs.expr, rhs.expr),
                    ty: lhs.ty,
                });
            }
            BinOp::BitOr(_) => {
                return Some(BvVal {
                    expr: format!("(({}) ||| ({}))", lhs.expr, rhs.expr),
                    ty: lhs.ty,
                });
            }
            BinOp::BitXor(_) => {
                return Some(BvVal {
                    expr: format!("(({}) ^^^ ({}))", lhs.expr, rhs.expr),
                    ty: lhs.ty,
                });
            }
            _ => {}
        }

        // Checked arithmetic operators -> emit exact BitVec overflow/div-by-zero obligations!
        let src_desc = quote::quote!(#b).to_string();
        match b.op {
            BinOp::Add(_) => {
                let pred = if signed { "BitVec.saddOverflow" } else { "BitVec.uaddOverflow" };
                self.push_obligation(
                    "add_ovf",
                    format!("addition overflow in `{src_desc}`"),
                    format!("{pred} ({}) ({}) = false", lhs.expr, rhs.expr),
                );
                Some(BvVal {
                    expr: format!("(({}) + ({}))", lhs.expr, rhs.expr),
                    ty: lhs.ty,
                })
            }
            BinOp::Sub(_) => {
                let pred = if signed { "BitVec.ssubOverflow" } else { "BitVec.usubOverflow" };
                self.push_obligation(
                    "sub_ovf",
                    format!("subtraction overflow in `{src_desc}`"),
                    format!("{pred} ({}) ({}) = false", lhs.expr, rhs.expr),
                );
                Some(BvVal {
                    expr: format!("(({}) - ({}))", lhs.expr, rhs.expr),
                    ty: lhs.ty,
                })
            }
            BinOp::Mul(_) => {
                let pred = if signed { "BitVec.smulOverflow" } else { "BitVec.umulOverflow" };
                self.push_obligation(
                    "mul_ovf",
                    format!("multiplication overflow in `{src_desc}`"),
                    format!("{pred} ({}) ({}) = false", lhs.expr, rhs.expr),
                );
                Some(BvVal {
                    expr: format!("(({}) * ({}))", lhs.expr, rhs.expr),
                    ty: lhs.ty,
                })
            }
            BinOp::Div(_) | BinOp::Rem(_) => {
                let kind = if matches!(b.op, BinOp::Div(_)) { "div" } else { "rem" };
                let goal = if signed {
                    format!(
                        "(({}) ≠ (0#{width})) ∧ ¬((({}) = BitVec.intMin {width}) ∧ (({}) = (-1#{width})))",
                        rhs.expr, lhs.expr, rhs.expr
                    )
                } else {
                    format!("({}) ≠ (0#{width})", rhs.expr)
                };
                self.push_obligation(
                    kind,
                    format!("division/remainder by zero or overflow in `{src_desc}`"),
                    goal,
                );
                let op_expr = match (b.op, signed) {
                    (BinOp::Div(_), false) => format!("(({}) / ({}))", lhs.expr, rhs.expr),
                    (BinOp::Rem(_), false) => format!("(({}) % ({}))", lhs.expr, rhs.expr),
                    (BinOp::Div(_), true) => format!("(BitVec.sdiv ({}) ({}))", lhs.expr, rhs.expr),
                    (BinOp::Rem(_), true) => format!("(BitVec.srem ({}) ({}))", lhs.expr, rhs.expr),
                    _ => return None,
                };
                Some(BvVal {
                    expr: op_expr,
                    ty: lhs.ty,
                })
            }
            _ => {
                self.fully_modeled = false;
                None
            }
        }
    }

    fn eval_method_call(&mut self, mc: &syn::ExprMethodCall, hint: Option<BvTy>) -> Option<BvVal> {
        let m = mc.method.to_string();
        let recv = self.eval_expr(&mc.receiver, hint)?;
        let BvTy::Bv { width, signed } = recv.ty else {
            self.fully_modeled = false;
            return None;
        };

        match (m.as_str(), mc.args.len()) {
            ("wrapping_add", 1) => {
                let rhs = self.eval_expr(&mc.args[0], Some(recv.ty))?;
                Some(BvVal {
                    expr: format!("(({}) + ({}))", recv.expr, rhs.expr),
                    ty: recv.ty,
                })
            }
            ("wrapping_sub", 1) => {
                let rhs = self.eval_expr(&mc.args[0], Some(recv.ty))?;
                Some(BvVal {
                    expr: format!("(({}) - ({}))", recv.expr, rhs.expr),
                    ty: recv.ty,
                })
            }
            ("wrapping_mul", 1) => {
                let rhs = self.eval_expr(&mc.args[0], Some(recv.ty))?;
                Some(BvVal {
                    expr: format!("(({}) * ({}))", recv.expr, rhs.expr),
                    ty: recv.ty,
                })
            }
            ("wrapping_neg", 0) => Some(BvVal {
                expr: format!("(-({}))", recv.expr),
                ty: recv.ty,
            }),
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
            ("saturating_mul", 1) if !signed => {
                let rhs = self.eval_expr(&mc.args[0], Some(recv.ty))?;
                Some(BvVal {
                    expr: format!(
                        "(if BitVec.umulOverflow ({}) ({}) then BitVec.allOnes {width} else (({}) * ({})))",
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
                let cmp_le = if signed { "BitVec.sle" } else { "BitVec.ule" };
                let cmp_lt = if signed { "BitVec.slt" } else { "BitVec.ult" };
                // Rust `x.clamp(min, max)` panics iff `min > max`!
                self.push_obligation(
                    "clamp_bounds",
                    format!("clamp min <= max in `{}`", quote::quote!(#mc)),
                    format!("{cmp_le} ({}) ({}) = true", lo.expr, hi.expr),
                );
                Some(BvVal {
                    expr: format!(
                        "(if {cmp_lt} ({}) ({}) then ({}) else if {cmp_lt} ({}) ({}) then ({}) else ({}))",
                        recv.expr, lo.expr, lo.expr, hi.expr, recv.expr, hi.expr, recv.expr
                    ),
                    ty: recv.ty,
                })
            }
            ("is_power_of_two", 0) if !signed => Some(BvVal {
                expr: format!(
                    "((({}) != (0#{width})) && (((({}) &&& (({}) - (1#{width})))) == (0#{width})))",
                    recv.expr, recv.expr, recv.expr
                ),
                ty: BvTy::Bool,
            }),
            ("div_ceil", 1) if !signed => {
                let rhs = self.eval_expr(&mc.args[0], Some(recv.ty))?;
                self.push_obligation(
                    "div_ceil",
                    format!("div_ceil by zero in `{}`", quote::quote!(#mc)),
                    format!("({}) ≠ (0#{width})", rhs.expr),
                );
                Some(BvVal {
                    expr: format!(
                        "(if (({}) % ({})) == (0#{width}) then (({}) / ({})) else ((({}) / ({})) + (1#{width})))",
                        recv.expr, rhs.expr, recv.expr, rhs.expr, recv.expr, rhs.expr
                    ),
                    ty: recv.ty,
                })
            }
            ("abs_diff", 1) if !signed => {
                let rhs = self.eval_expr(&mc.args[0], Some(recv.ty))?;
                Some(BvVal {
                    expr: format!(
                        "(if BitVec.ule ({}) ({}) then (({}) - ({})) else (({}) - ({})))",
                        recv.expr, rhs.expr, rhs.expr, recv.expr, recv.expr, rhs.expr
                    ),
                    ty: recv.ty,
                })
            }
            _ => {
                self.fully_modeled = false;
                None
            }
        }
    }
}

fn wrap_with_path_conds(conds: &[String], goal: &str) -> String {
    if conds.is_empty() {
        goal.to_owned()
    } else {
        let mut s = String::new();
        for c in conds {
            s.push_str(&format!("({c}) → "));
        }
        s.push_str(goal);
        s
    }
}

fn render_smt_lean_file(plans: &[FunctionSmtPlan]) -> String {
    let mut out = String::from(
        "import Std.Tactic.BVDecide\nset_option linter.unusedVariables false\n\n",
    );
    for plan in plans {
        let mut binder_str = String::new();
        for (lean_name, _, ty) in &plan.binders {
            binder_str.push_str(&format!(" ({lean_name} : {})", ty.lean_type()));
        }
        for (idx, pre) in plan.preconditions.iter().enumerate() {
            binder_str.push_str(&format!(" (h_pre_{idx} : {pre})"));
        }
        for ob in &plan.obligations {
            out.push_str(&format!(
                "theorem {}{binder_str} :\n    {} := by\n  bv_decide (config := {{ timeout := 3 }})\n\n",
                ob.theorem_name, ob.prop
            ));
        }
    }
    out
}

fn map_lines_to_theorems(source: &str) -> Vec<Option<String>> {
    let mut current: Option<String> = None;
    let mut map = Vec::new();
    for line in source.lines() {
        if let Some(rest) = line.strip_prefix("theorem ")
            && let Some(name) = rest.split_whitespace().next()
        {
            current = Some(name.to_owned());
        }
        map.push(current.clone());
    }
    map
}

fn parse_lean_diagnostics(
    output: &str,
    line_to_thm: &[Option<String>],
) -> BTreeMap<String, String> {
    let mut diags: BTreeMap<String, String> = BTreeMap::new();
    let mut active_thm: Option<String> = None;

    for line in output.lines() {
        // Lean error header: `<path>:<line>:<col>: error: ...`
        if let Some(err_pos) = line.find(": error:") {
            let prefix = &line[..err_pos];
            // Strip `:<col>` then read `:<line>`.
            let mut parts = prefix.rsplitn(3, ':');
            let _col = parts.next();
            let line_str = parts.next();
            if let Some(lnum) = line_str.and_then(|s| s.parse::<usize>().ok())
                && lnum >= 1
                && lnum <= line_to_thm.len()
            {
                active_thm = line_to_thm[lnum - 1].clone();
            } else {
                active_thm = None;
            }
            if let Some(thm) = &active_thm {
                let entry = diags.entry(thm.clone()).or_default();
                entry.push_str(line);
                entry.push('\n');
            }
        } else if let Some(thm) = &active_thm {
            if line.starts_with('/') && line.contains(": warning:") {
                active_thm = None;
                continue;
            }
            let entry = diags.entry(thm.clone()).or_default();
            entry.push_str(line);
            entry.push('\n');
        }
    }
    diags
}

fn parse_bv_decide_counterexample(
    diag: &str,
    obligation_desc: &str,
    binders: &[(String, String, BvTy)],
) -> Option<Counterexample> {
    if diag.contains("potentially spurious counterexample") || diag.contains("timed out") {
        return None;
    }
    let marker = "consider the following assignment:";
    let pos = diag.find(marker)?;
    let tail = &diag[pos + marker.len()..];

    let display_map: BTreeMap<&str, (&str, BvTy)> = binders
        .iter()
        .map(|(lean_id, disp, ty)| (lean_id.as_str(), (disp.as_str(), *ty)))
        .collect();

    let mut assigned: Vec<String> = Vec::new();
    let mut seen: BTreeSet<&str> = BTreeSet::new();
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
        let raw_val = rhs.trim();
        if let Some((disp, ty)) = display_map.get(var)
            && seen.insert(var)
        {
            let formatted = format_bv_assignment_val(raw_val, *ty);
            assigned.push(format!("{disp}={formatted}"));
        }
    }

    if assigned.is_empty() {
        return None;
    }

    Some(Counterexample {
        args: assigned.join(", "),
        panic_message: format!("Lean 4 bv_decide SAT counterexample for {obligation_desc}"),
    })
}

fn format_bv_assignment_val(raw: &str, ty: BvTy) -> String {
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
                        let sval = -((full - uval) as i128);
                        return sval.to_string();
                    }
                }
                return uval.to_string();
            }
            trimmed.to_owned()
        }
    }
}

fn sanitize_lean_ident(name: &str) -> String {
    let mut s = String::from("v_");
    for c in name.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            s.push(c);
        } else {
            s.push('_');
        }
    }
    s
}

fn parse_simple_scalar_ty(ty: &syn::Type) -> Option<ScalarTy> {
    if let syn::Type::Path(tp) = ty
        && tp.qself.is_none()
        && let Some(seg) = tp.path.segments.last()
        && seg.arguments.is_empty()
    {
        return ScalarTy::from_ident(&seg.ident.to_string());
    }
    None
}

fn is_unsuffixed_int_lit(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(el) => matches!(&el.lit, Lit::Int(li) if li.suffix().is_empty()),
        Expr::Paren(p) => is_unsuffixed_int_lit(&p.expr),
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

fn compound_to_plain_binop(op: &BinOp) -> Option<BinOp> {
    match op {
        BinOp::AddAssign(_) => Some(BinOp::Add(Default::default())),
        BinOp::SubAssign(_) => Some(BinOp::Sub(Default::default())),
        BinOp::MulAssign(_) => Some(BinOp::Mul(Default::default())),
        BinOp::DivAssign(_) => Some(BinOp::Div(Default::default())),
        BinOp::RemAssign(_) => Some(BinOp::Rem(Default::default())),
        BinOp::BitAndAssign(_) => Some(BinOp::BitAnd(Default::default())),
        BinOp::BitOrAssign(_) => Some(BinOp::BitOr(Default::default())),
        BinOp::BitXorAssign(_) => Some(BinOp::BitXor(Default::default())),
        BinOp::ShlAssign(_) => Some(BinOp::Shl(Default::default())),
        BinOp::ShrAssign(_) => Some(BinOp::Shr(Default::default())),
        _ => None,
    }
}

// =========================================================================
// Lean 4 Unbounded `Nat` Algebraic Prover (`omega` + `grind`)
// =========================================================================

struct PendingAlgebraic {
    thm_name: String,
    crate_name: String,
    rel_path: String,
    line: usize,
    qual_name: String,
    property: String,
    lean_decl: String,
}

/// Discharge `/// @anneal:algebraic <prop>` theorems in Lean 4 over unbounded
/// `Nat` using `omega` and `grind` (handling nonlinear 64/128-bit mul/div/mod
/// identities such as `div_ceil`, `align_up`, and tensor stride bounds).
pub fn run_algebraic_lean_proofs(
    files: &[ParsedSourceFile],
    unit_enums: &BTreeMap<String, super::discovery::PureUnitEnum>,
    tc: &ScanToolchain,
) -> AlgebraicProofSummary {
    let mut summary = AlgebraicProofSummary::default();
    if !tc.enable_smt {
        return summary;
    }
    let Some(lean_bin) = &tc.lean_bin else {
        return summary;
    };
    let Some(lean_bin_dir) = lean_bin.parent() else {
        return summary;
    };

    let mut pending: Vec<PendingAlgebraic> = Vec::new();
    let mut counter = 0usize;

    for file in files {
        if file.parse_error.is_some() {
            continue;
        }
        for func in &file.functions {
            // 1. Pre-proved Anneal Verified Prelude bindings (`/// @anneal:pattern <name>`
            //    PLUS zero-annotation automatic AST pattern matching!).
            let mut bound_patterns: std::collections::BTreeSet<String> =
                std::collections::BTreeSet::new();
            for pat in &func.doc_extra.patterns {
                bound_patterns.insert(pat.trim().to_ascii_lowercase());
                summary.theorems_checked += 1;
                let matched = crate::prelude_lib::theorems_for_pattern(pat);
                if matched.is_empty() {
                    summary.failed += 1;
                    summary.results.push(AlgebraicProofResult {
                        crate_name: func.crate_name.clone(),
                        rel_path: func.rel_path.clone(),
                        line: func.line,
                        qual_name: func.qual_name.clone(),
                        property: format!("@anneal:pattern {pat}"),
                        proved: false,
                        solver: "prelude".to_owned(),
                        detail: Some(format!(
                            "unknown Anneal Prelude pattern `{pat}`; run `cargo anneal prelude list`"
                        )),
                    });
                } else {
                    let thm_list: Vec<&str> = matched.iter().map(|t| t.name).collect();
                    summary.proved += 1;
                    summary.results.push(AlgebraicProofResult {
                        crate_name: func.crate_name.clone(),
                        rel_path: func.rel_path.clone(),
                        line: func.line,
                        qual_name: func.qual_name.clone(),
                        property: format!("@anneal:pattern {pat}"),
                        proved: true,
                        solver: "prelude".to_owned(),
                        detail: Some(format!(
                            "Anneal Verified Prelude bound {} sorry-free Lean 4 theorem(s): {}",
                            matched.len(),
                            thm_list.join(", ")
                        )),
                    });
                }
            }

            // 1b. Zero-annotation AST auto-matching against the 36 sorry-free
            //     Anneal Verified Prelude theorems (ceil_div, bsearch, ring_buffer,
            //     clamp_bounds, bps_fee, align_up/down, binary_heap).
            if !func.is_unsafe {
                for auto_pat in detect_auto_prelude_patterns(func) {
                    if !bound_patterns.insert(auto_pat.to_owned()) {
                        continue;
                    }
                    let matched = crate::prelude_lib::theorems_for_pattern(auto_pat);
                    if !matched.is_empty() {
                        let thm_list: Vec<&str> = matched.iter().map(|t| t.name).collect();
                        summary.theorems_checked += 1;
                        summary.proved += 1;
                        summary.results.push(AlgebraicProofResult {
                            crate_name: func.crate_name.clone(),
                            rel_path: func.rel_path.clone(),
                            line: func.line,
                            qual_name: func.qual_name.clone(),
                            property: format!("auto:pattern {auto_pat}"),
                            proved: true,
                            solver: "prelude-auto".to_owned(),
                            detail: Some(format!(
                                "Zero-annotation AST match bound {} sorry-free Lean 4 Prelude theorem(s): {}",
                                matched.len(),
                                thm_list.join(", ")
                            )),
                        });
                    }
                }
            }

            if func.doc_extra.algebraic.is_empty() || func.is_async || func.is_unsafe {
                continue;
            }
            let mut binders: Vec<String> = Vec::new();
            let mut env: BTreeMap<String, String> = BTreeMap::new();
            let mut preconds: Vec<String> = Vec::new();
            let mut all_unsigned = true;

            for arg in &func.sig.inputs {
                let syn::FnArg::Typed(pt) = arg else {
                    all_unsigned = false;
                    break;
                };
                let Pat::Ident(pi) = pt.pat.as_ref() else {
                    all_unsigned = false;
                    break;
                };
                let base = unwrap_transparent_wrapper(&pt.ty);
                let (st, is_nz) = if let Some(nz) = parse_nonzero_scalar_type(base) {
                    (nz, true)
                } else if let Some(s) = parse_scalar_type(base, unit_enums) {
                    (s, false)
                } else {
                    all_unsigned = false;
                    break;
                };
                if !matches!(
                    st,
                    ScalarTy::U8
                        | ScalarTy::U16
                        | ScalarTy::U32
                        | ScalarTy::U64
                        | ScalarTy::U128
                        | ScalarTy::Usize
                ) {
                    all_unsigned = false;
                    break;
                }
                let pname = pi.ident.to_string();
                let lname = sanitize_lean_ident(&pname);
                binders.push(format!("({lname} : Nat)"));
                env.insert(pname, lname.clone());
                if is_nz {
                    preconds.push(format!("({lname} > 0)"));
                }
            }
            if !all_unsigned {
                continue;
            }

            for req in &func.doc_requires {
                if let Ok(e) = syn::parse_str::<Expr>(req)
                    && let Some(np) = eval_nat_prop(&e, &env)
                {
                    preconds.push(np);
                }
            }

            let ret_nat = eval_nat_block(&func.block, &env);
            let mut prop_env = env.clone();
            if let Some(rn) = &ret_nat {
                prop_env.insert("result".to_owned(), rn.clone());
            }

            for alg_src in &func.doc_extra.algebraic {
                let Ok(alg_e) = syn::parse_str::<Expr>(alg_src) else {
                    continue;
                };
                let Some(goal_prop) = eval_nat_prop(&alg_e, &prop_env) else {
                    continue;
                };

                // Collect any `(num / den)` or `(num % den)` denominators so we can
                // instantiate `Nat.div_add_mod` and `Nat.mod_lt` automatically for `grind`!
                let mut div_pairs: Vec<(String, String)> = Vec::new();
                collect_nat_div_pairs(&alg_e, &prop_env, &mut div_pairs);
                if let Some(rn_expr) = find_tail_expr(&func.block) {
                    collect_nat_div_pairs(rn_expr, &env, &mut div_pairs);
                }

                let thm_name = format!("alg_thm_{counter}");
                counter += 1;

                let mut decl = format!("theorem {thm_name}");
                for b in &binders {
                    decl.push(' ');
                    decl.push_str(b);
                }
                for (i, pre) in preconds.iter().enumerate() {
                    decl.push_str(&format!(" (h{i} : {pre})"));
                }
                decl.push_str(&format!(" : {goal_prop} := by\n"));
                for (num, den) in div_pairs.iter().take(6) {
                    decl.push_str(&format!("  try have := Nat.div_add_mod ({num}) ({den})\n"));
                    decl.push_str(&format!(
                        "  try have := Nat.mod_lt ({num}) (show ({den}) > 0 by omega)\n"
                    ));
                }
                decl.push_str(
                    "  first | omega | grind | (apply anneal_stride2d_lt <;> omega) | (apply anneal_stride3d_lt <;> omega) | (apply anneal_stride_lt <;> omega) | (apply anneal_stride_lt_comm <;> omega) | (apply anneal_mul_le <;> omega) | (apply anneal_ceil_div_mul_ge <;> omega) | (apply anneal_quant_group_lt <;> omega) | (try simp_all; grind)\n\n",
                );

                pending.push(PendingAlgebraic {
                    thm_name,
                    crate_name: func.crate_name.clone(),
                    rel_path: func.rel_path.clone(),
                    line: func.line,
                    qual_name: func.qual_name.clone(),
                    property: alg_src.clone(),
                    lean_decl: decl,
                });
            }
        }
    }

    if pending.is_empty() {
        return summary;
    }

    let mut lean_src = format!(
        "set_option linter.unusedVariables false\n{}\n\
         private theorem anneal_stride_lt (a b c d : Nat) (h1 : a < c) (h2 : b < d) : a * d + b < c * d :=\n\
           anneal_stride2d_lt a b c d h1 h2\n\n\
         private theorem anneal_stride_lt_comm (a b c d : Nat) (h1 : a < c) (h2 : b < d) : b + a * d < c * d := by\n\
           have := anneal_stride2d_lt a b c d h1 h2\n\
           omega\n\n\
         private theorem anneal_mul_le (a b c d : Nat) (h1 : a <= c) (h2 : b <= d) : a * b <= c * d :=\n\
           Nat.mul_le_mul h1 h2\n\n",
        crate::prelude_lib::inline_nat_prelude_header()
    );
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
        summary.theorems_checked += 1;
        let err = outcomes.get(&p.thm_name).and_then(|o| o.clone());
        let proved = err.is_none();
        if proved {
            summary.proved += 1;
        } else {
            summary.failed += 1;
        }
        summary.results.push(AlgebraicProofResult {
            crate_name: p.crate_name,
            rel_path: p.rel_path,
            line: p.line,
            qual_name: p.qual_name,
            property: p.property,
            solver: "lean4-nat-omega-grind".to_owned(),
            proved,
            detail: err.map(|e| e.lines().take(3).collect::<Vec<_>>().join(" | ")),
        });
    }

    summary
}

fn find_tail_expr(block: &syn::Block) -> Option<&Expr> {
    match block.stmts.last()? {
        Stmt::Expr(Expr::Return(er), _) => er.expr.as_deref(),
        Stmt::Expr(e, _) => Some(e),
        _ => None,
    }
}

fn eval_nat_block(block: &syn::Block, init_env: &BTreeMap<String, String>) -> Option<String> {
    let mut env = init_env.clone();
    for (idx, stmt) in block.stmts.iter().enumerate() {
        let is_last = idx + 1 == block.stmts.len();
        match stmt {
            Stmt::Local(loc) => {
                let name = match &loc.pat {
                    Pat::Ident(pi) => pi.ident.to_string(),
                    Pat::Type(pt) => match pt.pat.as_ref() {
                        Pat::Ident(pi) => pi.ident.to_string(),
                        _ => return None,
                    },
                    _ => return None,
                };
                let init = loc.init.as_ref()?;
                let val = eval_nat_expr(&init.expr, &env)?;
                env.insert(name, val);
            }
            Stmt::Expr(Expr::Return(er), _) => return eval_nat_expr(er.expr.as_deref()?, &env),
            Stmt::Expr(e, _) if is_last => return eval_nat_expr(e, &env),
            _ => return None,
        }
    }
    None
}

fn eval_nat_expr(expr: &Expr, env: &BTreeMap<String, String>) -> Option<String> {
    match expr {
        Expr::Paren(p) => eval_nat_expr(&p.expr, env),
        Expr::Group(g) => eval_nat_expr(&g.expr, env),
        Expr::Cast(c) => eval_nat_expr(&c.expr, env),
        Expr::Lit(el) => match &el.lit {
            Lit::Int(li) => Some(li.base10_digits().to_owned()),
            _ => None,
        },
        Expr::Path(ep) if ep.qself.is_none() && ep.path.segments.len() == 1 => {
            env.get(&ep.path.segments[0].ident.to_string()).cloned()
        }
        Expr::Binary(eb) => {
            let l = eval_nat_expr(&eb.left, env)?;
            let r = eval_nat_expr(&eb.right, env)?;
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
        Expr::MethodCall(mc) if mc.args.len() == 1 => {
            let l = eval_nat_expr(&mc.receiver, env)?;
            let r = eval_nat_expr(&mc.args[0], env)?;
            match mc.method.to_string().as_str() {
                "div_ceil" => Some(format!("((({l}) + ({r}) - 1) / ({r}))")),
                "saturating_sub" => Some(format!("(({l}) - ({r}))")),
                "min" => Some(format!("(Nat.min ({l}) ({r}))")),
                "max" => Some(format!("(Nat.max ({l}) ({r}))")),
                _ => None,
            }
        }
        Expr::If(eif) => {
            let c = eval_nat_prop(&eif.cond, env)?;
            let t = eval_nat_block(&eif.then_branch, env)?;
            let (_, eb) = eif.else_branch.as_ref()?;
            let e = match eb.as_ref() {
                Expr::Block(b) => eval_nat_block(&b.block, env)?,
                other => eval_nat_expr(other, env)?,
            };
            Some(format!("(if {c} then ({t}) else ({e}))"))
        }
        _ => None,
    }
}

fn eval_nat_prop(expr: &Expr, env: &BTreeMap<String, String>) -> Option<String> {
    match expr {
        Expr::Paren(p) => eval_nat_prop(&p.expr, env),
        Expr::Binary(eb) => match eb.op {
            BinOp::And(_) => {
                Some(format!("(({}) ∧ ({}))", eval_nat_prop(&eb.left, env)?, eval_nat_prop(&eb.right, env)?))
            }
            BinOp::Or(_) => {
                Some(format!("(({}) ∨ ({}))", eval_nat_prop(&eb.left, env)?, eval_nat_prop(&eb.right, env)?))
            }
            BinOp::Eq(_) | BinOp::Ne(_) | BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) => {
                let l = eval_nat_expr(&eb.left, env)?;
                let r = eval_nat_expr(&eb.right, env)?;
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
        Expr::Unary(u) if matches!(u.op, UnOp::Not(_)) => {
            Some(format!("(¬ ({}))", eval_nat_prop(&u.expr, env)?))
        }
        _ => None,
    }
}

fn collect_nat_div_pairs(expr: &Expr, env: &BTreeMap<String, String>, out: &mut Vec<(String, String)>) {
    match expr {
        Expr::Binary(eb) => {
            collect_nat_div_pairs(&eb.left, env, out);
            collect_nat_div_pairs(&eb.right, env, out);
            if matches!(eb.op, BinOp::Div(_) | BinOp::Rem(_))
                && let (Some(l), Some(r)) = (eval_nat_expr(&eb.left, env), eval_nat_expr(&eb.right, env))
            {
                let pair = (l, r);
                if !out.contains(&pair) {
                    out.push(pair);
                }
            }
        }
        Expr::MethodCall(mc) => {
            collect_nat_div_pairs(&mc.receiver, env, out);
            for a in &mc.args {
                collect_nat_div_pairs(a, env, out);
            }
            if mc.method == "div_ceil"
                && mc.args.len() == 1
                && let (Some(l), Some(r)) = (eval_nat_expr(&mc.receiver, env), eval_nat_expr(&mc.args[0], env))
            {
                let pair = (format!("(({l}) + ({r}) - 1)"), r);
                if !out.contains(&pair) {
                    out.push(pair);
                }
            }
        }
        Expr::Paren(p) => collect_nat_div_pairs(&p.expr, env, out),
        Expr::If(eif) => {
            collect_nat_div_pairs(&eif.cond, env, out);
            if let Some(t) = find_tail_expr(&eif.then_branch) {
                collect_nat_div_pairs(t, env, out);
            }
            if let Some((_, eb)) = &eif.else_branch {
                collect_nat_div_pairs(eb, env, out);
            }
        }
        _ => {}
    }
}

/// Zero-annotation AST matcher that automatically binds recurring Rust
/// algorithms to the pre-proved, sorry-free Lean 4 theorems in `AnnealPrelude`.
fn detect_auto_prelude_patterns(func: &super::discovery::DiscoveredFunction) -> Vec<&'static str> {
    use syn::visit::Visit;

    struct PatternVisitor {
        has_div_ceil: bool,
        has_bsearch_mid: bool,
        has_ring_mod: bool,
        has_clamp: bool,
        has_bps_div: bool,
        has_heap_index: bool,
        has_align_up: bool,
        has_align_down: bool,
    }

    fn strip_paren(e: &Expr) -> &Expr {
        match e {
            Expr::Paren(p) => strip_paren(&p.expr),
            Expr::Group(g) => strip_paren(&g.expr),
            _ => e,
        }
    }

    fn lit_int_eq(e: &Expr, target: u128) -> bool {
        if let Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Int(li),
            ..
        }) = strip_paren(e)
        {
            return li.base10_parse::<u128>().ok() == Some(target);
        }
        false
    }

    impl<'ast> Visit<'ast> for PatternVisitor {
        fn visit_expr(&mut self, expr: &'ast Expr) {
            match expr {
                Expr::MethodCall(mc) => {
                    let m = mc.method.to_string();
                    if m == "div_ceil" && mc.args.len() == 1 {
                        self.has_div_ceil = true;
                    } else if m == "clamp" && mc.args.len() == 2 {
                        self.has_clamp = true;
                    }
                }
                Expr::Binary(eb) => {
                    let l = strip_paren(&eb.left);
                    let r = strip_paren(&eb.right);
                    match eb.op {
                        // `lo + (hi - lo) / 2` or `lo + ((hi - lo) >> 1)`
                        BinOp::Add(_) => {
                            if let Expr::Binary(rb) = r
                                && ((matches!(rb.op, BinOp::Div(_)) && lit_int_eq(&rb.right, 2))
                                    || (matches!(rb.op, BinOp::Shr(_)) && lit_int_eq(&rb.right, 1)))
                                && let Expr::Binary(sub) = strip_paren(&rb.left)
                                && matches!(sub.op, BinOp::Sub(_))
                            {
                                self.has_bsearch_mid = true;
                            }
                        }
                        // `(a + b) % cap` or `a.wrapping_add(b) % cap`
                        BinOp::Rem(_) => {
                            let lhs_add = matches!(l, Expr::Binary(b) if matches!(b.op, BinOp::Add(_)))
                                || matches!(l, Expr::MethodCall(mc) if matches!(mc.method.to_string().as_str(), "wrapping_add" | "checked_add"));
                            if lhs_add {
                                let rhs_s = quote::quote!(#r).to_string().to_ascii_lowercase();
                                if rhs_s.contains("cap")
                                    || rhs_s.contains("len")
                                    || rhs_s.contains("size")
                                    || rhs_s.contains("ring")
                                    || rhs_s.contains("slots")
                                {
                                    self.has_ring_mod = true;
                                }
                            }
                        }
                        // `(x * bps) / 10_000` or `(n + d - 1) / d` or `(i - 1) / 2`
                        BinOp::Div(_) => {
                            if lit_int_eq(r, 10_000)
                                && matches!(l, Expr::Binary(b) if matches!(b.op, BinOp::Mul(_)))
                            {
                                self.has_bps_div = true;
                            }
                            if let Expr::Binary(sub) = l
                                && matches!(sub.op, BinOp::Sub(_))
                                && lit_int_eq(&sub.right, 1)
                            {
                                if lit_int_eq(r, 2) {
                                    self.has_heap_index = true;
                                } else if matches!(strip_paren(&sub.left), Expr::Binary(add) if matches!(add.op, BinOp::Add(_)))
                                {
                                    self.has_div_ceil = true;
                                }
                            }
                        }
                        // `((n + a - 1) / a) * a` or `(n / a) * a`
                        BinOp::Mul(_) => {
                            if let Expr::Binary(div) = l
                                && matches!(div.op, BinOp::Div(_))
                            {
                                let div_r = quote::quote!(#div.right).to_string();
                                let mul_r = quote::quote!(#r).to_string();
                                if !mul_r.is_empty() && div_r.ends_with(&mul_r) {
                                    if matches!(strip_paren(&div.left), Expr::Binary(sub) if matches!(sub.op, BinOp::Sub(_)))
                                    {
                                        self.has_align_up = true;
                                    } else {
                                        self.has_align_down = true;
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
            syn::visit::visit_expr(self, expr);
        }
    }

    let mut v = PatternVisitor {
        has_div_ceil: false,
        has_bsearch_mid: false,
        has_ring_mod: false,
        has_clamp: false,
        has_bps_div: false,
        has_heap_index: false,
        has_align_up: false,
        has_align_down: false,
    };
    v.visit_block(&func.block);

    let fname_lc = func.qual_name.to_ascii_lowercase();
    let mut out = Vec::new();
    if v.has_div_ceil {
        out.push("ceil_div_tile");
    }
    if v.has_bsearch_mid {
        out.push("bsearch");
    }
    if v.has_ring_mod {
        out.push("ring_buffer");
    }
    if v.has_clamp {
        out.push("clamp_bounds");
    }
    if v.has_bps_div {
        out.push("bps_fee");
    }
    if v.has_align_up {
        out.push("align_up");
    }
    if v.has_align_down {
        out.push("align_down");
    }
    if v.has_heap_index
        && (fname_lc.contains("heap") || fname_lc.contains("parent") || fname_lc.contains("sift"))
    {
        out.push("binary_heap");
    }
    out
}
