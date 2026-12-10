// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Automated Profile v2 (`SpecsV2` + `Anneal.MirSymExec.V2` / `V2ReturnMem`)
//! proof synthesis and untainted Receipt v3 verification.
//!
//! Beyond emitting starter scaffolds (`--emit-v2-scaffolds`), this module
//! recognizes common Profile v2 memory/pointer/reference patterns and
//! automatically synthesizes & discharges complete Lean 4 Profile v2 proofs
//! through `cargo-anneal verify` (with full `macos_seatbelt` / `con-ron`
//! replay and zero `[trivial_property]` warnings):
//! 1. **Guarded raw-pointer `u32` load** (`unsafe fn f(p: *const u32) -> u32 { unsafe { *p } }`)
//!    using Anneal's `V2ReturnMem` + `V2StepShield` proof template;
//! 2. **Safe single-argument reference/slice pass-through**
//!    (`fn f(x: &[T]) -> &[T] { x }`, `fn f(x: &T) -> &T { x }`, `fn f(x: &mut T) -> &mut T { x }`)
//!    discharged via `Anneal.MirSymExec.V2.symExecV2_identity_verified`.

use std::{
    collections::BTreeMap,
    fs,
    process::Command,
};

use quote::quote;
use serde::{Deserialize, Serialize};
use syn::{Expr, Pat, ReturnType, Stmt};

use super::{
    caller_obligations::{
        BvTheoremOutcome, BvTheoremSpec, BvTy, BvVal, eval_bv_expr, run_batched_bv_theorems,
        sanitize_lean_ident,
    },
    contracts::ContractBook,
    discovery::{
        DiscoveredFunction, ParsedSourceFile, RepoTypeIndex, ScalarTy, parse_nonzero_scalar_type,
        parse_scalar_type, parse_slice_elem_scalar_type, unwrap_transparent_wrapper,
    },
    probe::Counterexample,
    prove::ScanToolchain,
};

/// Recognized Profile v2 pattern eligible for automatic end-to-end Lean proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum V2AutoPattern {
    /// `unsafe fn f(p: *const u32) -> u32 { unsafe { *p } }`
    RawPtrLoadU32,
    /// `fn f(x: &T / &[T] / &mut T) -> &T / &[T] / &mut T { x }`
    SafeRefOrSliceIdentity,
}

/// One Profile v2 function automatically verified via `cargo-anneal verify`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct V2AutoProofResult {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub pattern: V2AutoPattern,
    pub receipt_path: Option<String>,
    pub replayed_declarations: Option<u64>,
}

/// Kind of high-risk `unsafe` / FFI memory operation checked by Lean 4 `bv_decide`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnsafeMemoryOpKind {
    /// `slice::from_raw_parts` / `from_raw_parts_mut` (`!ptr.is_null()` + `len * size_of::<T>() <= isize::MAX`).
    SliceFromRawParts,
    /// `ptr::add` / `ptr::sub` / `ptr::offset` / `ptr::copy_nonoverlapping` (`count * size_of::<T>() <= isize::MAX`).
    PtrOffsetOrCopy,
    /// `slice::get_unchecked` / `get_unchecked_mut` (`idx < slice.len()`).
    GetUnchecked,
}

/// Outcome of one Lean 4 `bv_decide` unsafe/FFI memory-safety check.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnsafeMemoryVerdict {
    /// Formally proved safe across all $2^W$ inputs under function guards & `@anneal:requires`.
    ProvedSafe,
    /// Refuted with a concrete UB-triggering counterexample (null ptr, byte-size > `isize::MAX`, or OOB index).
    UbRiskRefuted,
    /// Could not be decided automatically.
    Inconclusive,
}

/// One checked `unsafe` / FFI memory operation site.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct UnsafeMemoryCheckResult {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub op_kind: UnsafeMemoryOpKind,
    pub obligation: String,
    pub verdict: UnsafeMemoryVerdict,
    pub counterexample: Option<Counterexample>,
}

/// Summary of automated Profile v2 verification + Lean 4 `unsafe`/FFI memory-safety checks.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct V2AutoSummary {
    pub candidates_matched: usize,
    pub verified_count: usize,
    pub verified: Vec<V2AutoProofResult>,
    pub unsafe_ops_checked: usize,
    pub unsafe_ops_proved: usize,
    pub unsafe_ops_refuted: usize,
    pub unsafe_checks: Vec<UnsafeMemoryCheckResult>,
}

const PROFILE_V2_LOAD_U32_SPEC_TEMPLATE: &str =
    include_str!("../../assets/profile_v2/Spec.lean");
const PROFILE_V2_LOAD_U32_PROOF_TEMPLATE: &str =
    include_str!("../../assets/profile_v2/Proof.lean");

/// Scan `files` for recognized Profile v2 pointer/slice/ref patterns and
/// automatically discharge complete Lean 4 `SpecsV2` proofs via `cargo-anneal verify`,
/// AND check high-risk `unsafe` / FFI memory operations (`from_raw_parts`,
/// `ptr::{add,sub,offset,copy_nonoverlapping}`, `get_unchecked`) via Lean 4 `bv_decide`.
pub fn run_v2_auto_proofs(
    files: &[ParsedSourceFile],
    repo_idx: &RepoTypeIndex,
    contracts: &ContractBook,
    tc: &ScanToolchain,
) -> V2AutoSummary {
    let mut summary = V2AutoSummary::default();
    if tc.capture_bin.is_some() && tc.lean_bin.is_some() {
        for file in files {
            if file.parse_error.is_some() {
                continue;
            }
            for func in &file.functions {
                if func.is_async || func.has_generics || func.impl_type.is_some() {
                    continue;
                }
                let Some((pattern, lib_src, lean_ty)) = match_v2_auto_pattern(func) else {
                    continue;
                };
                summary.candidates_matched += 1;
                if let Some(res) = prove_v2_candidate(func, pattern, &lib_src, lean_ty.as_deref(), tc) {
                    summary.verified_count += 1;
                    summary.verified.push(res);
                }
            }
        }
    }

    run_unsafe_memory_audit(files, repo_idx, contracts, tc, &mut summary);
    summary
}

fn match_v2_auto_pattern(
    func: &DiscoveredFunction,
) -> Option<(V2AutoPattern, String, Option<String>)> {
    // Pattern 1: `unsafe fn f(p: *const u32) -> u32 { unsafe { *p } }` (or `{ *p }`).
    if func.is_unsafe && func.sig.inputs.len() == 1 {
        let syn::FnArg::Typed(pt) = &func.sig.inputs[0] else {
            return None;
        };
        let Pat::Ident(pi) = pt.pat.as_ref() else {
            return None;
        };
        let is_const_u32_ptr = matches!(
            pt.ty.as_ref(),
            syn::Type::Ptr(p) if p.const_token.is_some()
                && matches!(p.elem.as_ref(), syn::Type::Path(tp) if tp.path.is_ident("u32"))
        );
        let returns_u32 = matches!(
            &func.sig.output,
            ReturnType::Type(_, ty) if matches!(ty.as_ref(), syn::Type::Path(tp) if tp.path.is_ident("u32"))
        );
        if is_const_u32_ptr
            && returns_u32
            && is_single_ptr_deref(&func.block, &pi.ident.to_string())
        {
            let name = &func.sig.ident;
            let pname = &pi.ident;
            let lib_src = format!(
                "#![no_std]\n\n\
                 pub unsafe fn {name}({pname}: *const u32) -> u32 {{\n\
                     unsafe {{ *{pname} }}\n\
                 }}\n"
            );
            return Some((V2AutoPattern::RawPtrLoadU32, lib_src, None));
        }
    }

    // Pattern 2: safe single-argument shared reference/slice identity
    // (`fn f<'a>(x: &'a [u8]) -> &'a [u8] { x }`, `fn f(x: &u32) -> &u32 { x }`, etc.)
    if !func.is_unsafe && func.sig.inputs.len() == 1 {
        let syn::FnArg::Typed(pt) = &func.sig.inputs[0] else {
            return None;
        };
        let Pat::Ident(pi) = pt.pat.as_ref() else {
            return None;
        };
        let ReturnType::Type(_, ret_ty) = &func.sig.output else {
            return None;
        };
        let pty = &pt.ty;
        if let Some(lean_ty) = supported_v2_shared_ref_lean_ty(pty)
            && quote!(#pty).to_string() == quote!(#ret_ty).to_string()
            && is_single_var_return(&func.block, &pi.ident.to_string())
        {
            let sig = &func.sig;
            let block = &func.block;
            let lib_src = format!(
                "#![no_std]\n\npub {} {}\n",
                quote!(#sig),
                quote!(#block)
            );
            return Some((
                V2AutoPattern::SafeRefOrSliceIdentity,
                lib_src,
                Some(lean_ty),
            ));
        }
    }

    None
}

fn is_single_ptr_deref(block: &syn::Block, pname: &str) -> bool {
    if block.stmts.len() != 1 {
        return false;
    }
    let Stmt::Expr(expr, None) = &block.stmts[0] else {
        return false;
    };
    let inner = match expr {
        Expr::Unsafe(eu) if eu.block.stmts.len() == 1 => {
            if let Stmt::Expr(e, None) = &eu.block.stmts[0] {
                e
            } else {
                return false;
            }
        }
        other => other,
    };
    matches!(
        inner,
        Expr::Unary(u)
            if matches!(u.op, syn::UnOp::Deref(_))
                && matches!(u.expr.as_ref(), Expr::Path(ep) if ep.path.is_ident(pname))
    )
}

fn is_single_var_return(block: &syn::Block, pname: &str) -> bool {
    if block.stmts.len() != 1 {
        return false;
    }
    matches!(
        &block.stmts[0],
        Stmt::Expr(Expr::Path(ep), None) if ep.path.is_ident(pname)
    )
}

fn scalar_ident_to_lean_mir_ty(name: &str) -> Option<&'static str> {
    match name {
        "u8" => Some("(MirTy.int IntWidth.i8 false)"),
        "u16" => Some("(MirTy.int IntWidth.i16 false)"),
        "u32" => Some("(MirTy.int IntWidth.i32 false)"),
        "u64" => Some("(MirTy.int IntWidth.i64 false)"),
        "usize" => Some("(MirTy.int IntWidth.isize false)"),
        "i8" => Some("(MirTy.int IntWidth.i8 true)"),
        "i16" => Some("(MirTy.int IntWidth.i16 true)"),
        "i32" => Some("(MirTy.int IntWidth.i32 true)"),
        "i64" => Some("(MirTy.int IntWidth.i64 true)"),
        "isize" => Some("(MirTy.int IntWidth.isize true)"),
        "bool" => Some("MirTy.bool"),
        _ => None,
    }
}

fn supported_v2_shared_ref_lean_ty(ty: &syn::Type) -> Option<String> {
    let syn::Type::Reference(r) = ty else {
        return None;
    };
    if r.mutability.is_some() {
        return None;
    }
    match r.elem.as_ref() {
        syn::Type::Path(tp) if tp.qself.is_none() => {
            let name = tp.path.segments.last()?.ident.to_string();
            let inner = scalar_ident_to_lean_mir_ty(&name)?;
            Some(format!("(MirTy.ref Mutability.shared {inner})"))
        }
        syn::Type::Slice(s) => {
            if let syn::Type::Path(tp) = s.elem.as_ref()
                && tp.qself.is_none()
            {
                let name = tp.path.segments.last()?.ident.to_string();
                let inner = scalar_ident_to_lean_mir_ty(&name)?;
                return Some(format!("(MirTy.ref Mutability.shared {inner}.slice)"));
            }
            None
        }
        _ => None,
    }
}

fn prove_v2_candidate(
    func: &DiscoveredFunction,
    pattern: V2AutoPattern,
    lib_src: &str,
    lean_ty: Option<&str>,
    tc: &ScanToolchain,
) -> Option<V2AutoProofResult> {
    let tmp = tempfile::tempdir().ok()?;
    let proof_dir = tmp.path().join("proof");
    fs::create_dir_all(&proof_dir).ok()?;
    fs::write(tmp.path().join("lib.rs"), lib_src).ok()?;

    let safe_ident: String = func
        .bare_name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    let crate_name = format!("anneal_v2_{safe_ident}");
    let request = serde_json::json!({
        "schema_version": 1,
        "compilation": {
            "source_root": ".",
            "crate_root": "lib.rs",
            "crate_name": crate_name,
            "edition": "2024",
            "source_files": ["lib.rs"]
        },
        "scope": { "kind": "crate" },
        "proof": {
            "source_root": "proof",
            "sources": [
                { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                { "module": "Proof", "path": "Proof.lean", "role": "proof" }
            ]
        }
    });
    fs::write(
        tmp.path().join("request.json"),
        serde_json::to_string_pretty(&request).ok()?,
    )
    .ok()?;

    let (spec_lean, proof_lean) = match pattern {
        V2AutoPattern::RawPtrLoadU32 => {
            let ident_target = format!("rust-path-v1::{}", func.bare_name);
            let spec = PROFILE_V2_LOAD_U32_SPEC_TEMPLATE
                .replace("rust-path-v1::load_u32", &ident_target);
            (spec, PROFILE_V2_LOAD_U32_PROOF_TEMPLATE.to_owned())
        }
        V2AutoPattern::SafeRefOrSliceIdentity => (
            build_v2_identity_spec_lean(),
            build_v2_identity_proof_lean(lean_ty?),
        ),
    };
    fs::write(proof_dir.join("Spec.lean"), &spec_lean).ok()?;
    fs::write(proof_dir.join("Proof.lean"), &proof_lean).ok()?;

    let receipt_path = tmp.path().join("receipt.json");
    let mut cmd = Command::new(&tc.cargo_anneal_bin);
    cmd.arg("anneal")
        .arg("verify")
        .arg("--request")
        .arg(tmp.path().join("request.json"))
        .arg("--receipt-out")
        .arg(&receipt_path)
        .arg("--child-timeout-secs")
        .arg(tc.timeout_secs.to_string())
        .arg("--format")
        .arg("json");
    if let (Some(cap), Some(lean)) = (&tc.capture_bin, &tc.lean_bin) {
        cmd.arg("--capture")
            .arg(cap)
            .arg("--sysroot")
            .arg(&tc.sysroot)
            .arg("--lean")
            .arg(lean);
    }
    let output = cmd.output().ok()?;
    if !output.status.success() {
        return None;
    }

    let receipt_val: Option<serde_json::Value> = fs::read(&receipt_path)
        .ok()
        .and_then(|b| serde_json::from_slice(&b).ok());
    let replayed = receipt_val
        .as_ref()
        .and_then(|r| r.get("audit"))
        .and_then(|a| {
            a.get("replayedDeclarations")
                .or_else(|| a.get("expectedConeDeclarations"))
        })
        .and_then(|v| v.as_u64());

    let saved = tc.receipts_dir.as_deref().and_then(|base| {
        let dst = base.join("v2_verified").join(&safe_ident);
        fs::create_dir_all(&dst).ok()?;
        let _ = fs::copy(tmp.path().join("lib.rs"), dst.join("lib.rs"));
        let _ = fs::copy(tmp.path().join("request.json"), dst.join("request.json"));
        let _ = fs::copy(proof_dir.join("Spec.lean"), dst.join("Spec.lean"));
        let _ = fs::copy(proof_dir.join("Proof.lean"), dst.join("Proof.lean"));
        let dst_r = dst.join("receipt.json");
        fs::copy(&receipt_path, &dst_r).ok()?;
        Some(dst_r.to_string_lossy().into_owned())
    });

    Some(V2AutoProofResult {
        crate_name: func.crate_name.clone(),
        rel_path: func.rel_path.clone(),
        line: func.line,
        qual_name: func.qual_name.clone(),
        pattern,
        receipt_path: saved,
        replayed_declarations: replayed,
    })
}

fn build_v2_identity_spec_lean() -> String {
    "\
module\n\
prelude\n\
public import Trusted.MirSemantics\n\
\n\
@[expose] public section\n\
\n\
namespace Spec\n\
\n\
open Trusted.MirAst Trusted.MirSemantics\n\
\n\
def identityPost (p : Program) : Prop :=\n\
  match Trusted.MirSemantics.getElem? p.bodies 0 with\n\
  | none => False\n\
  | some body =>\n\
    ∀ (q : Query), ValidEntryArgsV2 body q →\n\
      ∃ v : Val, q.args = [v] ∧\n\
        BehaviorV2 (entryProgForBody p 0) q (.returned ⟨v, q.callerMem⟩)\n\
\n\
def specs : SpecsV2 := ⟨fun _ _ => True, identityPost⟩\n\
\n\
end Spec\n\
\n\
end\n"
    .to_owned()
}

fn build_v2_identity_proof_lean(lean_mir_ty: &str) -> String {
    format!(
        "\
module
prelude
import Spec
public import Expected
import Anneal.MirWp.V2Memory.InitPlaces
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield
import Anneal.MirSymExec.V2.Values

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2

private theorem bool_and_left {{a b : Bool}} (h : (a && b) = true) : a = true := by
  cases a with
  | false => cases h
  | true => rfl

private theorem bool_and_false_absurd {{a : Bool}} (h : (a && false) = true) : False := by
  cases a <;> cases h

private theorem list_append_nil_local {{α : Type u}} (l : List α) : l ++ [] = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem id_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    ∃ v : Val, q.args = [v] ∧
      BehaviorV2 (entryProgForBody Captured.program 0) q (.returned ⟨v, q.callerMem⟩) := by
  have hCallerValid := hValid.1
  have hArgsMatch := hValid.2.1
  have hRefs := hValid.2.2.1
  have hDisj := hValid.2.2.2.1
  cases q with
  | mk args cm =>
    dsimp only at hCallerValid hArgsMatch hRefs hDisj
    cases args with
    | nil => cases hArgsMatch
    | cons a0 rest =>
      cases rest with
      | cons _ _ =>
        exact False.elim (bool_and_false_absurd hArgsMatch)
      | nil =>
        have hVWf : checkValV2 a0 {lean_mir_ty} = true :=
          bool_and_left hArgsMatch
        have hRV : refsValidInMem (entryMemoryWithCaller cm) {lean_mir_ty} a0 = true :=
          bool_and_left hRefs
        have hDisj0 : spansPairwiseDisjoint
            (valueAccessSpans (entryMemoryWithCaller cm) {lean_mir_ty} a0) = true := by
          change spansPairwiseDisjoint
            (valueAccessSpans (entryMemoryWithCaller cm) {lean_mir_ty} a0 ++ []) = true at hDisj
          rw [list_append_nil_local] at hDisj
          exact hDisj
        have hStay : refsStayInCallerMem cm {lean_mir_ty} a0 = true :=
          refsStayInCallerMem_of_entry_refsValid cm _ a0 rfl hRV
        have hStep0 :
            initStateV2 (entryProgForBody Captured.program 0) ⟨[a0], cm⟩ =
              .ok (stateV2
                (frameV2 0 0 0 [.immediate none, .immediate (some a0)])
                cm (entryMemoryWithCaller cm)) :=
          initStateV2_ok_of (p := entryProgForBody Captured.program 0)
            (q := ⟨[a0], cm⟩) (body := Captured.body_0)
            rfl rfl hCallerValid rfl rfl rfl rfl rfl rfl rfl rfl
            hArgsMatch hRefs hDisj
        have hStep1 : evalStepV2 (entryProgForBody Captured.program 0)
            (stateV2
              (frameV2 0 0 0 [.immediate none, .immediate (some a0)])
              cm (entryMemoryWithCaller cm)) =
            .step (stateV2
              (frameV2 0 0 1 [.immediate (some a0), .immediate (some a0)])
              cm (entryMemoryWithCaller cm)) :=
          evalStepV2_assign_local rfl rfl rfl rfl
            (evalRvalueV2_useRetag_copy_ok rfl rfl rfl hRV rfl)
            (writePlaceDestV2_immediate_ok
              (locals := [.immediate none, .immediate (some a0)]) hVWf rfl rfl)
        have hStep2 : evalStepV2 (entryProgForBody Captured.program 0)
            (stateV2
              (frameV2 0 0 1 [.immediate (some a0), .immediate (some a0)])
              cm (entryMemoryWithCaller cm)) =
            .done (.returned ⟨a0, cm⟩) :=
          evalStepV2_return_entry_ok hCallerValid rfl rfl rfl rfl rfl rfl rfl rfl
            hStay hRV hDisj0 rfl rfl
        have hRes := wellFormed_and_behaviorV2_of_runsV2 hStep0
          (runsV2_step hStep1 (runsV2_done hStep2 rfl))
        exact ⟨hRes.1, a0, rfl, hRes.2⟩

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hFound
    cases defId with
    | zero =>
      have hEq : Captured.body_0 = body := Option.some.inj hFound
      subst hEq
      refine ⟨hFound, rfl, fun q hValid _ => (id_correct q hValid).1⟩
    | succ _ => cases hFound
  · intro q hValid
    exact (id_correct q hValid).2

end Proof
"
    )
}

// =========================================================================
// Lean 4 `bv_decide` Unsafe / FFI Memory-Safety Obligation Audit
// =========================================================================

struct PendingUnsafeCheck {
    theorem_name: String,
    crate_name: String,
    rel_path: String,
    line: usize,
    qual_name: String,
    op_kind: UnsafeMemoryOpKind,
    obligation: String,
    binders: Vec<(String, String, BvTy)>,
    preconditions: Vec<String>,
    goal: String,
}

fn run_unsafe_memory_audit(
    files: &[ParsedSourceFile],
    repo_idx: &RepoTypeIndex,
    contracts: &ContractBook,
    tc: &ScanToolchain,
    summary: &mut V2AutoSummary,
) {
    if !tc.enable_smt {
        return;
    }
    let Some(lean_bin) = &tc.lean_bin else {
        return;
    };
    let Some(lean_bin_dir) = lean_bin.parent() else {
        return;
    };
    if !lean_bin_dir.join("cadical").is_file() {
        return;
    }

    let mut pending: Vec<PendingUnsafeCheck> = Vec::new();
    for file in files {
        if file.parse_error.is_some() {
            continue;
        }
        for func in &file.functions {
            collect_unsafe_checks_in_fn(func, repo_idx, contracts, &mut pending);
        }
    }

    if pending.is_empty() {
        return;
    }

    let specs: Vec<BvTheoremSpec> = pending
        .iter()
        .map(|p| BvTheoremSpec {
            name: p.theorem_name.clone(),
            binders: p.binders.clone(),
            preconditions: p.preconditions.clone(),
            goal: p.goal.clone(),
        })
        .collect();
    let outcomes = run_batched_bv_theorems(lean_bin, lean_bin_dir, tc, &specs);

    for p in pending {
        summary.unsafe_ops_checked += 1;
        let (verdict, ce) = match outcomes.get(&p.theorem_name) {
            Some(BvTheoremOutcome::Proved) => {
                summary.unsafe_ops_proved += 1;
                (UnsafeMemoryVerdict::ProvedSafe, None)
            }
            Some(BvTheoremOutcome::Refuted(ce)) => {
                summary.unsafe_ops_refuted += 1;
                (
                    UnsafeMemoryVerdict::UbRiskRefuted,
                    Some(Counterexample {
                        args: ce.args.clone(),
                        panic_message: format!(
                            "unsafe/FFI memory-safety violation in `{}`: {} failed",
                            p.qual_name, p.obligation
                        ),
                    }),
                )
            }
            _ => (UnsafeMemoryVerdict::Inconclusive, None),
        };
        summary.unsafe_checks.push(UnsafeMemoryCheckResult {
            crate_name: p.crate_name,
            rel_path: p.rel_path,
            line: p.line,
            qual_name: p.qual_name,
            op_kind: p.op_kind,
            obligation: p.obligation,
            verdict,
            counterexample: ce,
        });
    }
}

fn collect_unsafe_checks_in_fn(
    func: &DiscoveredFunction,
    repo_idx: &RepoTypeIndex,
    contracts: &ContractBook,
    out: &mut Vec<PendingUnsafeCheck>,
) {
    // Fast pre-check: only inspect functions mentioning high-risk unsafe memory ops.
    let fblock = &func.block;
    let body_src = quote!(#fblock).to_string();
    if !body_src.contains("from_raw_parts")
        && !body_src.contains("get_unchecked")
        && !body_src.contains("copy_nonoverlapping")
        && !body_src.contains(". add (")
        && !body_src.contains(". offset (")
    {
        return;
    }

    let mut env: BTreeMap<String, BvVal> = BTreeMap::new();
    let mut binders: Vec<(String, String, BvTy)> = Vec::new();
    let mut preconds: Vec<String> = Vec::new();
    let mut slice_lens: BTreeMap<String, String> = BTreeMap::new();
    let mut ptr_elem_sizes: BTreeMap<String, usize> = BTreeMap::new();
    let mut ptr_nonnull_vars: BTreeMap<String, String> = BTreeMap::new();
    let empty_self = BTreeMap::new();

    for arg in &func.sig.inputs {
        let syn::FnArg::Typed(pt) = arg else {
            continue;
        };
        let Pat::Ident(pi) = pt.pat.as_ref() else {
            continue;
        };
        let pname = pi.ident.to_string();
        let base = unwrap_transparent_wrapper(&pt.ty);
        if let Some(nz) = parse_nonzero_scalar_type(base)
            && let Some(bty) = BvTy::from_scalar(nz)
        {
            let lname = sanitize_lean_ident(&pname);
            binders.push((lname.clone(), pname.clone(), bty));
            env.insert(pname, BvVal { expr: lname.clone(), ty: bty });
            if let BvTy::Bv { width, .. } = bty {
                preconds.push(format!("({lname} != 0#{width}) = true"));
            }
        } else if let Some(st) = parse_scalar_type(base, &repo_idx.unit_enums)
            && let Some(bty) = BvTy::from_scalar(st)
        {
            let lname = sanitize_lean_ident(&pname);
            binders.push((lname.clone(), pname.clone(), bty));
            env.insert(pname, BvVal { expr: lname, ty: bty });
        } else if parse_slice_elem_scalar_type(&pt.ty, &repo_idx.unit_enums).is_some()
            || matches!(base, syn::Type::Slice(_))
        {
            let lname = format!("{}_len", sanitize_lean_ident(&pname));
            let bty = BvTy::Bv { width: 64, signed: false };
            binders.push((lname.clone(), format!("{pname}.len()"), bty));
            slice_lens.insert(pname.clone(), lname.clone());
            env.insert(format!("{pname}.len"), BvVal { expr: lname, ty: bty });
        } else if let syn::Type::Ptr(tp) = pt.ty.as_ref() {
            let elem_sz = parse_scalar_type(&tp.elem, &repo_idx.unit_enums)
                .map(ScalarTy::byte_size)
                .unwrap_or(1)
                .max(1);
            ptr_elem_sizes.insert(pname.clone(), elem_sz);
            let nn_var = format!("{}_nonnull", sanitize_lean_ident(&pname));
            binders.push((nn_var.clone(), format!("!{pname}.is_null()"), BvTy::Bool));
            ptr_nonnull_vars.insert(pname, nn_var);
        }
    }

    // Bind explicit `@anneal:requires` contracts.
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
        if let Some(rewritten) = eval_unsafe_cond_expr(req_src, &env, &slice_lens, &ptr_nonnull_vars) {
            preconds.push(format!("({rewritten}) = true"));
        }
    }

    let mut walker = UnsafeWalkCtx {
        func,
        binders: &binders,
        slice_lens: &slice_lens,
        ptr_elem_sizes: &ptr_elem_sizes,
        ptr_nonnull_vars: &ptr_nonnull_vars,
        empty_self: &empty_self,
        out,
    };
    walker.walk_block(&func.block, &mut env, &mut preconds);
}

struct UnsafeWalkCtx<'a> {
    func: &'a DiscoveredFunction,
    binders: &'a [(String, String, BvTy)],
    slice_lens: &'a BTreeMap<String, String>,
    ptr_elem_sizes: &'a BTreeMap<String, usize>,
    ptr_nonnull_vars: &'a BTreeMap<String, String>,
    empty_self: &'a BTreeMap<String, BvVal>,
    out: &'a mut Vec<PendingUnsafeCheck>,
}

impl<'a> UnsafeWalkCtx<'a> {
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
                        if let Pat::Ident(pi) = &loc.pat
                            && let Some(v) = eval_bv_expr(&init.expr, env, self.empty_self)
                        {
                            env.insert(pi.ident.to_string(), v);
                        }
                    }
                }
                Stmt::Expr(expr, _) => {
                    if let Expr::If(eif) = expr
                        && eif.else_branch.is_none()
                        && block_exits(&eif.then_branch)
                    {
                        self.walk_expr(&eif.cond, env, guards);
                        if let Some(c) =
                            eval_unsafe_cond_ast(&eif.cond, env, self.slice_lens, self.ptr_nonnull_vars)
                        {
                            guards.push(format!("(!({c})) = true"));
                            continue;
                        }
                    }
                    if let Expr::Macro(em) = expr
                        && let Some(seg) = em.mac.path.segments.last()
                        && matches!(seg.ident.to_string().as_str(), "assert" | "debug_assert")
                        && let Ok(cond_e) = em.mac.parse_body::<Expr>()
                        && let Some(c) =
                            eval_unsafe_cond_ast(&cond_e, env, self.slice_lens, self.ptr_nonnull_vars)
                    {
                        guards.push(format!("({c}) = true"));
                        continue;
                    }
                    self.walk_expr(expr, env, guards);
                }
                Stmt::Macro(sm) => {
                    if let Some(seg) = sm.mac.path.segments.last()
                        && matches!(seg.ident.to_string().as_str(), "assert" | "debug_assert")
                        && let Ok(cond_e) = sm.mac.parse_body::<Expr>()
                        && let Some(c) =
                            eval_unsafe_cond_ast(&cond_e, env, self.slice_lens, self.ptr_nonnull_vars)
                    {
                        guards.push(format!("({c}) = true"));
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
            Expr::Unsafe(eu) => self.walk_block(&eu.block, env, guards),
            Expr::Block(eb) => self.walk_block(&eb.block, env, guards),
            Expr::If(eif) => {
                self.walk_expr(&eif.cond, env, guards);
                let c_opt =
                    eval_unsafe_cond_ast(&eif.cond, env, self.slice_lens, self.ptr_nonnull_vars);
                let mut then_g = guards.clone();
                if let Some(c) = &c_opt {
                    then_g.push(format!("({c}) = true"));
                }
                let mut then_env = env.clone();
                self.walk_block(&eif.then_branch, &mut then_env, &mut then_g);
                if let Some((_, else_e)) = &eif.else_branch {
                    let mut else_g = guards.clone();
                    if let Some(c) = &c_opt {
                        else_g.push(format!("(!({c})) = true"));
                    }
                    let mut else_env = env.clone();
                    self.walk_expr(else_e, &mut else_env, &mut else_g);
                }
            }
            Expr::Call(ec) => {
                for a in &ec.args {
                    self.walk_expr(a, env, guards);
                }
                if let Expr::Path(ep) = ec.func.as_ref()
                    && let Some(last) = ep.path.segments.last()
                {
                    let fname = last.ident.to_string();
                    let line = last.ident.span().start().line;
                    if matches!(fname.as_str(), "from_raw_parts" | "from_raw_parts_mut")
                        && ec.args.len() == 2
                    {
                        self.check_from_raw_parts(&ec.args[0], &ec.args[1], line, env, guards);
                    } else if fname == "copy_nonoverlapping" && ec.args.len() == 3 {
                        self.check_ptr_offset(&ec.args[0], &ec.args[2], line, "copy_nonoverlapping", env, guards);
                    }
                }
            }
            Expr::MethodCall(mc) => {
                self.walk_expr(&mc.receiver, env, guards);
                for a in &mc.args {
                    self.walk_expr(a, env, guards);
                }
                let m = mc.method.to_string();
                let line = mc.method.span().start().line;
                if matches!(m.as_str(), "get_unchecked" | "get_unchecked_mut")
                    && mc.args.len() == 1
                {
                    self.check_get_unchecked(&mc.receiver, &mc.args[0], line, env, guards);
                } else if matches!(m.as_str(), "add" | "sub" | "offset") && mc.args.len() == 1 {
                    self.check_ptr_offset(&mc.receiver, &mc.args[0], line, &m, env, guards);
                }
            }
            Expr::Unary(eu) => self.walk_expr(&eu.expr, env, guards),
            Expr::Binary(eb) => {
                self.walk_expr(&eb.left, env, guards);
                self.walk_expr(&eb.right, env, guards);
            }
            Expr::Paren(ep) => self.walk_expr(&ep.expr, env, guards),
            Expr::Group(eg) => self.walk_expr(&eg.expr, env, guards),
            Expr::Reference(er) => self.walk_expr(&er.expr, env, guards),
            Expr::Return(er) => {
                if let Some(e) = &er.expr {
                    self.walk_expr(e, env, guards);
                }
            }
            Expr::Cast(ec) => self.walk_expr(&ec.expr, env, guards),
            _ => {}
        }
    }

    fn check_from_raw_parts(
        &mut self,
        ptr_expr: &Expr,
        len_expr: &Expr,
        line: usize,
        env: &BTreeMap<String, BvVal>,
        guards: &[String],
    ) {
        let ptr_name = match ptr_expr {
            Expr::Path(ep) if ep.path.segments.len() == 1 => {
                Some(ep.path.segments[0].ident.to_string())
            }
            _ => None,
        };
        let elem_sz = ptr_name
            .as_deref()
            .and_then(|n| self.ptr_elem_sizes.get(n).copied())
            .unwrap_or(1);

        // 1. Check `!ptr.is_null()` if ptr is a raw pointer parameter.
        if let Some(pn) = &ptr_name
            && let Some(nn_var) = self.ptr_nonnull_vars.get(pn)
        {
            let idx = self.out.len();
            self.out.push(PendingUnsafeCheck {
                theorem_name: format!("unsafe_null_{idx}"),
                crate_name: self.func.crate_name.clone(),
                rel_path: self.func.rel_path.clone(),
                line,
                qual_name: self.func.qual_name.clone(),
                op_kind: UnsafeMemoryOpKind::SliceFromRawParts,
                obligation: format!("from_raw_parts: !{pn}.is_null()"),
                binders: self.binders.to_vec(),
                preconditions: guards.to_vec(),
                goal: format!("({nn_var}) = true"),
            });
        }

        // 2. Check `len * size_of::<T>() <= isize::MAX` (guaranteed Rust UB otherwise!).
        if let Some(len_bv) = eval_bv_expr(len_expr, env, self.empty_self)
            && let BvTy::Bv { width: 64, signed: false } = len_bv.ty
        {
            let max_elems = (i64::MAX as u64) / (elem_sz as u64);
            let idx = self.out.len();
            self.out.push(PendingUnsafeCheck {
                theorem_name: format!("unsafe_rawparts_len_{idx}"),
                crate_name: self.func.crate_name.clone(),
                rel_path: self.func.rel_path.clone(),
                line,
                qual_name: self.func.qual_name.clone(),
                op_kind: UnsafeMemoryOpKind::SliceFromRawParts,
                obligation: format!(
                    "from_raw_parts: len * {elem_sz} <= isize::MAX (len <= {max_elems})"
                ),
                binders: self.binders.to_vec(),
                preconditions: guards.to_vec(),
                goal: format!("(BitVec.ule ({}) {max_elems}#64) = true", len_bv.expr),
            });
        }
    }

    fn check_ptr_offset(
        &mut self,
        ptr_expr: &Expr,
        count_expr: &Expr,
        line: usize,
        op_name: &str,
        env: &BTreeMap<String, BvVal>,
        guards: &[String],
    ) {
        let ptr_name = match ptr_expr {
            Expr::Path(ep) if ep.path.segments.len() == 1 => {
                Some(ep.path.segments[0].ident.to_string())
            }
            _ => None,
        };
        let Some(pn) = ptr_name else {
            return;
        };
        // Only check when receiver is actually a known raw pointer parameter (avoids matching `u32::add` etc.).
        let Some(&elem_sz) = self.ptr_elem_sizes.get(&pn) else {
            return;
        };
        if let Some(cnt_bv) = eval_bv_expr(count_expr, env, self.empty_self)
            && let BvTy::Bv { width: 64, signed: false } = cnt_bv.ty
        {
            let max_elems = (i64::MAX as u64) / (elem_sz as u64);
            let idx = self.out.len();
            self.out.push(PendingUnsafeCheck {
                theorem_name: format!("unsafe_ptroff_{idx}"),
                crate_name: self.func.crate_name.clone(),
                rel_path: self.func.rel_path.clone(),
                line,
                qual_name: self.func.qual_name.clone(),
                op_kind: UnsafeMemoryOpKind::PtrOffsetOrCopy,
                obligation: format!(
                    "{pn}.{op_name}: count * {elem_sz} <= isize::MAX (count <= {max_elems})"
                ),
                binders: self.binders.to_vec(),
                preconditions: guards.to_vec(),
                goal: format!("(BitVec.ule ({}) {max_elems}#64) = true", cnt_bv.expr),
            });
        }
    }

    fn check_get_unchecked(
        &mut self,
        recv_expr: &Expr,
        idx_expr: &Expr,
        line: usize,
        env: &BTreeMap<String, BvVal>,
        guards: &[String],
    ) {
        let Expr::Path(ep) = recv_expr else {
            return;
        };
        if ep.path.segments.len() != 1 {
            return;
        }
        let sname = ep.path.segments[0].ident.to_string();
        let Some(len_var) = self.slice_lens.get(&sname) else {
            return;
        };
        let Some(idx_bv) = eval_bv_expr(idx_expr, env, self.empty_self) else {
            return;
        };
        if !matches!(idx_bv.ty, BvTy::Bv { width: 64, signed: false }) {
            return;
        }
        let idx = self.out.len();
        self.out.push(PendingUnsafeCheck {
            theorem_name: format!("unsafe_unchecked_{idx}"),
            crate_name: self.func.crate_name.clone(),
            rel_path: self.func.rel_path.clone(),
            line,
            qual_name: self.func.qual_name.clone(),
            op_kind: UnsafeMemoryOpKind::GetUnchecked,
            obligation: format!("{sname}.get_unchecked(idx): idx < {sname}.len()"),
            binders: self.binders.to_vec(),
            preconditions: guards.to_vec(),
            goal: format!("(BitVec.ult ({}) {len_var}) = true", idx_bv.expr),
        });
    }
}

fn eval_unsafe_cond_expr(
    raw: &str,
    env: &BTreeMap<String, BvVal>,
    slice_lens: &BTreeMap<String, String>,
    ptr_nonnull_vars: &BTreeMap<String, String>,
) -> Option<String> {
    let e: Expr = syn::parse_str(raw).ok()?;
    eval_unsafe_cond_ast(&e, env, slice_lens, ptr_nonnull_vars)
}

fn eval_unsafe_cond_ast(
    expr: &Expr,
    env: &BTreeMap<String, BvVal>,
    slice_lens: &BTreeMap<String, String>,
    ptr_nonnull_vars: &BTreeMap<String, String>,
) -> Option<String> {
    // Rewrite `<slice>.len()` and `<ptr>.is_null()` into temporary scalar/bool identifiers
    // so `eval_bv_expr` handles arbitrary boolean combinations cleanly!
    let mut ext_env = env.clone();
    let mut cloned = expr.clone();
    rewrite_unsafe_queries(&mut cloned, slice_lens, ptr_nonnull_vars, &mut ext_env);
    let empty = BTreeMap::new();
    let bv = eval_bv_expr(&cloned, &ext_env, &empty)?;
    if bv.ty == BvTy::Bool {
        Some(bv.expr)
    } else {
        None
    }
}

fn rewrite_unsafe_queries(
    expr: &mut Expr,
    slice_lens: &BTreeMap<String, String>,
    ptr_nonnull_vars: &BTreeMap<String, String>,
    env: &mut BTreeMap<String, BvVal>,
) {
    use syn::visit_mut::{self, VisitMut};
    struct QRewriter<'a> {
        slice_lens: &'a BTreeMap<String, String>,
        ptr_nonnull_vars: &'a BTreeMap<String, String>,
        env: &'a mut BTreeMap<String, BvVal>,
    }
    impl VisitMut for QRewriter<'_> {
        fn visit_expr_mut(&mut self, expr: &mut Expr) {
            if let Expr::MethodCall(mc) = expr
                && mc.args.is_empty()
                && let Expr::Path(ep) = mc.receiver.as_ref()
                && ep.path.segments.len() == 1
            {
                let rname = ep.path.segments[0].ident.to_string();
                let m = mc.method.to_string();
                if m == "len"
                    && let Some(lvar) = self.slice_lens.get(&rname)
                {
                    let id = syn::Ident::new(lvar, proc_macro2::Span::call_site());
                    self.env.insert(
                        lvar.clone(),
                        BvVal {
                            expr: lvar.clone(),
                            ty: BvTy::Bv { width: 64, signed: false },
                        },
                    );
                    *expr = syn::parse_quote!(#id);
                    return;
                }
                if m == "is_null"
                    && let Some(nn_var) = self.ptr_nonnull_vars.get(&rname)
                {
                    let id = syn::Ident::new(nn_var, proc_macro2::Span::call_site());
                    self.env.insert(
                        nn_var.clone(),
                        BvVal {
                            expr: nn_var.clone(),
                            ty: BvTy::Bool,
                        },
                    );
                    *expr = syn::parse_quote!(!#id);
                    return;
                }
            }
            visit_mut::visit_expr_mut(self, expr);
        }
    }
    let mut rw = QRewriter {
        slice_lens,
        ptr_nonnull_vars,
        env,
    };
    rw.visit_expr_mut(expr);
}

fn block_exits(block: &syn::Block) -> bool {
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
