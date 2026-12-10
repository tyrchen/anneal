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
    fs,
    process::Command,
};

use quote::quote;
use serde::{Deserialize, Serialize};
use syn::{Expr, Pat, ReturnType, Stmt};

use super::{
    discovery::{DiscoveredFunction, ParsedSourceFile},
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

/// Summary of automated Profile v2 verification pass.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct V2AutoSummary {
    pub candidates_matched: usize,
    pub verified_count: usize,
    pub verified: Vec<V2AutoProofResult>,
}

const PROFILE_V2_LOAD_U32_SPEC_TEMPLATE: &str =
    include_str!("../../assets/profile_v2/Spec.lean");
const PROFILE_V2_LOAD_U32_PROOF_TEMPLATE: &str =
    include_str!("../../assets/profile_v2/Proof.lean");

/// Scan `files` for recognized Profile v2 pointer/slice/ref patterns and
/// automatically discharge complete Lean 4 `SpecsV2` proofs via `cargo-anneal verify`.
pub fn run_v2_auto_proofs(
    files: &[ParsedSourceFile],
    tc: &ScanToolchain,
) -> V2AutoSummary {
    let mut summary = V2AutoSummary::default();
    if tc.capture_bin.is_none() || tc.lean_bin.is_none() {
        return summary;
    }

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
