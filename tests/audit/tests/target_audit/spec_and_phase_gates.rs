// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Specification acceptance, the phase 1 and phase 2 target audit, spec
//! warnings, and program arity.

use super::*;

/// Positive end-to-end check confirming rich pure specifications—including
/// `noncomputable section`, `@[local simp]`, `@[reducible, inline]`,
/// `deriving BEq, DecidableEq, Repr, Inhabited, Ord, Hashable`,
/// `set_option maxHeartbeats` / `linter.*`, `decide +kernel`, `decide +revert`,
/// `omega`, `open System.Platform (numBits)`, and well-founded recursion
/// (`termination_by`/`decreasing_by`, which generates paired
/// `wfRec._unsafe_rec`)—pass `"spec-preflight"` and `"target-audit"` cleanly.
#[test]
fn spec_preflight_and_target_audit_accept_rich_pure_specs_and_wf_recursion() {
    let mut f = Fixture::new(
        "import Expected\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f.set(
        "Spec",
        TargetRole::Specification,
        r#"import Model
set_option linter.unusedVariables false
open System.Platform (numBits)
noncomputable section SpecRich
structure Tag where
  val : Nat
deriving BEq, DecidableEq, Repr, Inhabited, Ord, Hashable
@[reducible, inline] def hostBits : Nat := numBits + System.Platform.numBits
@[local simp] theorem hostBits_pos : 0 < hostBits := by
  have h := System.Platform.numBits_eq
  rcases h with h32 | h64
  · simp [hostBits, h32]
  · simp [hostBits, h64]
set_option maxHeartbeats 200000 in
theorem dec_kernel_ok : 2 + 2 = 4 := by decide +kernel
theorem dec_revert_ok (b : Bool) : (b || !b) = true := by decide +revert
theorem omega_ok (n : Nat) : n + 1 > n := by omega
def wfHalf (n : Nat) : Nat :=
  if h : n = 0 then 0 else wfHalf (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
def optElem : Option Nat := [1, 2][0]?
def optHead : Option Nat := [1, 2].head?
def sumFor : Nat := Id.run do
  let mut acc := 0
  for x in [1, 2, 3] do
    acc := acc + x
  return acc
section
open BitVec
def bvLit (x : Nat) (h : x < 2^8) : BitVec 8 := x#'h
end
section
open BitVec hiding ofNat
def bvLitHide (x : Nat) (h : x < 2^8) : BitVec 8 := x#'h
end
section
open Int
def negSuccVal (n : Nat) : Int := -[n+1]
end
end SpecRich
def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p
"#,
    );
    let mut checker = f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    let report = checker.run_target(&f.request).unwrap();
    assert_eq!(report["replay"], true);
    assert_eq!(report["exactType"], true);
    assert_eq!(report["sorryDeclarations"], serde_json::json!([]));
}

/// Unified `"target-audit"` Phase 1 enforces whole-specification invariants
/// even on declarations unreferenced by `Spec.specs` (rejecting `opaque`,
/// `sorryAx` even when `allow_sorry_in_proof = true`, transitive `IO`,
/// `dbgTrace`, or `System.Platform.target`, forged unpaired `._unsafe_rec`, and
/// forged `Proof` references to a paired `._unsafe_rec`, plus companion
/// artifact parts).
#[test]
fn target_audit_phase1_enforces_whole_spec_opaque_effects_and_unsafe_rec_invariants() {
    use anneal_audit::ModuleArtifacts;
    use std::collections::BTreeMap;

    // Helper: compile ONE valid unpinned baseline via `run_target` (which
    // admits the full `Init` closure into `checker.admitted()`), then overwrite
    // and recompile `Spec` (and `Expected`/`Proof`) directly into `stage/lib`
    // to exercise `"target-audit"` Phase 1 directly without `"spec-preflight"`.
    let mut f = Fixture::new(
        "import Expected\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f.set(
        "Spec",
        TargetRole::Specification,
        "import Model\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    let mut checker = f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    checker.run_target(&f.request).unwrap();

    let mut audit_bypassing_preflight = |spec_src: &str,
                                         proof_src: &str,
                                         allow_sorry: bool,
                                         forge_companion: bool|
     -> Result<Json, Failure> {
        f.set("Spec", TargetRole::Specification, spec_src);
        f.set("Proof", TargetRole::Proof, proof_src);
        f.request.allow_sorry_in_proof = allow_sorry;
        for name in ["Spec", "Expected", "Proof"] {
            let m = f.request.modules.iter().find(|x| x.module == name).unwrap();
            let staged_src = checker.stage().join("ro").join(format!("{name}.lean"));
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                let _ = fs::set_permissions(&staged_src, fs::Permissions::from_mode(0o600));
            }
            fs::copy(&m.source, &staged_src).unwrap();
            let hdr_json = checker
                .inspect_headers(&[(name.to_string(), staged_src.clone())])
                .unwrap();
            let hdrs: cargo_anneal::PreflightResult = serde_json::from_value(hdr_json).unwrap();
            let header = hdrs.headers.into_iter().next().unwrap();
            let dest_olean = checker.stage().join("lib").join(format!("{name}.olean"));
            if dest_olean.exists() {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let _ = fs::set_permissions(&dest_olean, fs::Permissions::from_mode(0o600));
                }
            }
            checker
                .compile_lean_module(
                    name,
                    &staged_src,
                    header.imports,
                    header.is_module,
                    "lib",
                    false,
                    true,
                )
                .unwrap();
        }
        if forge_companion {
            let spec_olean = checker.stage().join("lib/Spec.olean");
            let fake_priv = checker.stage().join("lib/Spec.olean.private");
            fs::copy(&spec_olean, &fake_priv).unwrap();
            let mut avail = BTreeMap::new();
            avail.insert("olean", spec_olean.to_string_lossy().into_owned());
            avail.insert("olean.private", fake_priv.to_string_lossy().into_owned());
            let adm = checker.admitted_mut().unwrap();
            adm.artifacts.insert(
                "Spec".into(),
                ModuleArtifacts::from_available(&avail, "fixture", || "missing".into()).unwrap(),
            );
        }
        checker.inspect_target(&f.request)
    };

    let clean_proof = "import Expected\n\
        theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n";

    // 1. Unused `opaque` in `Spec` rejected in Phase 1.
    let err = audit_bypassing_preflight(
        "import Model\nopaque Spec.unusedOp : Nat := 0\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
        clean_proof,
        false,
        false,
    )
    .unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{err}");
    assert!(
        err.message.contains("opaque declaration Spec.unusedOp"),
        "{err}"
    );

    // 2. Unused `sorry` in `Spec` rejected in Phase 1 EVEN WITH
    //    `allow_sorry_in_proof = true`.
    let err = audit_bypassing_preflight(
        "import Model\ntheorem Spec.unusedSorry : True := sorry\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
        clean_proof,
        true,
        false,
    )
    .unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{err}");
    assert!(err.message.contains("unapproved axiom sorryAx"), "{err}");

    // 3. Unused `Spec` declaration transitively referencing `IO`, `dbgTrace`,
    //    or `System.Platform.target` rejected in Phase 1.
    for (label, decl, expected) in [
        (
            "io",
            "def Spec.unusedIo : IO Unit := pure ()\n",
            "disallowed constant IO",
        ),
        (
            "dbg-trace",
            "def Spec.unusedDbg : Nat := dbgTrace \"x\" (fun _ => 0)\n",
            "disallowed constant dbgTrace",
        ),
        (
            "platform-target",
            "def Spec.unusedTarget : String := System.Platform.target\n",
            "disallowed constant System.Platform.target",
        ),
        (
            "get-elem-bang",
            "def Spec.unusedGetElemBang : Nat := (#[] : Array Nat)[0]!\n",
            "cannot reference GetElem?.getElem!",
        ),
        (
            "list-head-bang",
            "def Spec.unusedHeadBang : Nat := ([] : List Nat).head!\n",
            "cannot reference List.head!",
        ),
        (
            "option-get-bang",
            "def Spec.unusedGetBang : Nat := (none : Option Nat).get!\n",
            "cannot reference Option.get!",
        ),
        (
            "do-while-loop",
            "def Spec.unusedWhile : Nat := Id.run do\n  let mut x := 5\n  while x > 0 do\n    x := x - 1\n  return x\n",
            "disallowed constant Lean.Loop",
        ),
        (
            "out-of-bounds",
            "def Spec.unusedOob : Nat := outOfBounds\n",
            "cannot reference outOfBounds",
        ),
        (
            "pos-slice-or-panic",
            "def Spec.unusedPosSliceOrPanic := @String.Pos.sliceOrPanic\n",
            "cannot reference String.Pos.sliceOrPanic",
        ),
        (
            "slice-pos-slice-or-panic",
            "def Spec.unusedSlicePosSliceOrPanic := @String.Slice.Pos.sliceOrPanic\n",
            "cannot reference String.Slice.Pos.sliceOrPanic",
        ),
        (
            "repeat-m",
            "def Spec.unusedRepeatM : Nat := Id.run (repeatM (fun _ => pure (Sum.inr 0)) ())\n",
            "disallowed constant repeatM",
        ),
    ] {
        let err = audit_bypassing_preflight(
            &format!(
                "import Model\n{decl}def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n"
            ),
            clean_proof,
            false,
            false,
        )
        .unwrap_err();
        assert_eq!(
            (err.code, err.phase.as_str()),
            (1, "target-audit"),
            "{label}: {err}"
        );
        assert!(err.message.contains(expected), "{label}: {err}");
    }

    // 4. Forged parentless `partial` `.defnInfo` `Spec.orphan._unsafe_rec` in
    //    `Spec.olean` exercises `pairedSpecUnsafeRecParent?`'s parent-lookup
    //    guard (`env.checked.get.find? parent` returning `none`) and is
    //    rejected in Phase 1 as `unsafe/partial` (not `opaque`). Lean
    //    `v4.35.0` refuses to elaborate an unpaired `._unsafe_rec` definition
    //    from source, so forge the `.olean` directly via `saveModuleData`.
    {
        let f_orphan = Fixture::new(
            "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
             theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
        );
        let mut c_orphan = f_orphan.accepted_checker();
        let spec_olean = c_orphan.stage().join("lib/Spec.olean");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&spec_olean, fs::Permissions::from_mode(0o600));
        }
        let orphan_script = c_orphan.stage().join("ForgeOrphanUnsafeRec.lean");
        run_lean_script(
            &mut c_orphan,
            "forge-orphan-unsafe-rec",
            &orphan_script,
            &format!(
                "import Lean\n\
                 open Lean in\n\
                 def main : IO Unit := do\n  \
                   let p := System.FilePath.mk {:?}\n  \
                   let (data, _) ← readModuleData p\n  \
                   let orphanCi : ConstantInfo := .defnInfo {{\n    \
                     name := `Spec.orphan._unsafe_rec\n    \
                     levelParams := []\n    \
                     type := .const `Nat []\n    \
                     value := .lit (.natVal 0)\n    \
                     hints := .abbrev\n    \
                     safety := .partial\n    \
                     all := [`Spec.orphan._unsafe_rec]\n  \
                   }}\n  \
                   let newNames := data.constNames.push `Spec.orphan._unsafe_rec\n  \
                   let newConsts := data.constants.push orphanCi\n  \
                   saveModuleData p `Spec \
                     {{ data with constNames := newNames, constants := newConsts }}\n",
                spec_olean.to_string_lossy()
            ),
        );
        reject_inspected(
            &mut c_orphan,
            f_orphan.request.clone(),
            "unsafe/partial logical dependency Spec.orphan._unsafe_rec",
        );
    }

    // 5a. Safe Proof referencing a legitimately paired
    //     `Spec.wfHalf._unsafe_rec` is already rejected by Lean's kernel during
    //     `compile-Proof`; an `unsafe def` in `Spec` referencing
    //     `Spec.wfHalf._unsafe_rec` (or an `unsafe def Spec.foo._unsafe_rec`
    //     paired by name with total `Spec.foo`) compiles cleanly and is
    //     rejected by `"target-audit"` Phase 1.
    let wf_spec = r#"import Model
def Spec.wfHalf (n : Nat) : Nat :=
  if h : n = 0 then 0 else Spec.wfHalf (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p
"#;
    let err = audit_bypassing_preflight(
        &format!("{wf_spec}unsafe def Spec.sneak (n : Nat) : Nat := Spec.wfHalf._unsafe_rec n\n"),
        clean_proof,
        false,
        false,
    )
    .unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{err}");
    assert!(
        err.message.contains("unsafe/partial") || err.message.contains("paired _unsafe_rec"),
        "{err}"
    );

    // 5b. `unsafe def Spec.foo._unsafe_rec` next to total `def Spec.foo` fails
    //     the `!ci.isUnsafe` pairing guard and is rejected by `"target-audit"`.
    let err = audit_bypassing_preflight(
        "import Model\ndef Spec.foo (n : Nat) : Nat := n\n\
         unsafe def Spec.foo._unsafe_rec (n : Nat) : Nat := n\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
        clean_proof,
        false,
        false,
    )
    .unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{err}");
    assert!(
        err.message
            .contains("unsafe/partial logical dependency Spec.foo._unsafe_rec"),
        "{err}"
    );

    // 6. Companion artifact part (`.olean.private`) on a target source module
    //    rejected by `"target-audit"`.
    let err = audit_bypassing_preflight(
        "import Model\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
        clean_proof,
        false,
        true,
    )
    .unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{err}");
    assert!(
        err.message.contains("companion artifact parts unsupported"),
        "{err}"
    );

    // 7. Forged `isModule = true` `.olean` on a target source module rejected
    //    by `"target-audit"`.
    let clean_spec = "import Model\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n";
    let _ = audit_bypassing_preflight(clean_spec, clean_proof, false, false).unwrap();
    let spec_olean = checker.stage().join("lib/Spec.olean");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(&spec_olean, fs::Permissions::from_mode(0o600));
    }
    let forge_script = checker.stage().join("ForgeIsModule.lean");
    fs::write(
        &forge_script,
        format!(
            r#"import Lean
open Lean in
def main : IO Unit := do
  let p := System.FilePath.mk {:?}
  let (data, _) ← readModuleData p
  saveModuleData p `Spec {{ data with isModule := true }}
"#,
            spec_olean.to_string_lossy()
        ),
    )
    .unwrap();
    checker
        .process(
            "forge-is-module",
            &[
                "--run".to_string(),
                forge_script.to_string_lossy().into_owned(),
            ],
        )
        .unwrap();
    let mut avail_single = BTreeMap::new();
    avail_single.insert("olean", spec_olean.to_string_lossy().into_owned());
    checker.admitted_mut().unwrap().artifacts.insert(
        "Spec".into(),
        ModuleArtifacts::from_available(&avail_single, "fixture", || "missing".into()).unwrap(),
    );
    let err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{err}");
    assert!(
        err.message.contains("module-system artifact unsupported in Spec"),
        "expected pre-import isModule mismatch rejection: {err}"
    );
}

/// Phase 2 `"target-audit"` with `allow_sorry_in_proof`:
/// - rejects proof `sorry` when `allow_sorry_in_proof = false`;
/// - admits proof-only `sorry` when `allow_sorry_in_proof = true` and records
///   ALL proof declarations that reference `sorryAx` (verifying per-edge
///   admission before `visited` short-circuiting);
/// - emits `"sorryDeclarations": []` without `"sorryAx"` in `"axioms"` when a
///   proof under `allow_sorry_in_proof = true` uses zero `sorry`s; and
/// - rejects `sorry` in `Model`, `Capture`, or `Expected` even when
///   `allow_sorry_in_proof = true`.
#[test]
fn target_audit_phase2_allow_sorry_in_proof_tracks_multiple_helpers_and_isolates_phase1() {
    let multi_sorry_proof = "prelude\nimport Expected\n\
        theorem Proof.helperA : Captured.program.toNat = 7 := sorry\n\
        theorem Proof.helperB : Spec.specs Captured.program := sorry\n\
        theorem Proof.verify : Expected.claim := And.intro Proof.helperA Proof.helperB\n";

    // 1. Default (`allow_sorry_in_proof = false`) rejects proof `sorry`.
    let f_strict = Fixture::new(multi_sorry_proof);
    f_strict.reject_audit("unapproved axiom sorryAx from Init.Prelude");

    // 2. `allow_sorry_in_proof = true` admits BOTH proof helpers and reports
    //    both in sorted `sorryDeclarations`.
    let mut f_allow = Fixture::new(multi_sorry_proof);
    f_allow.request.allow_sorry_in_proof = true;
    let report = f_allow.run().unwrap();
    assert_eq!(report["replay"], true);
    assert_eq!(report["exactType"], true);
    assert_eq!(
        report["sorryDeclarations"],
        serde_json::json!(["Proof.helperA", "Proof.helperB"])
    );
    assert!(
        report["axioms"]
            .as_array()
            .unwrap()
            .iter()
            .any(|a| a == "sorryAx"),
        "expected sorryAx in axioms: {report}"
    );

    // 3. Clean proof under `allow_sorry_in_proof = true` has empty
    //    `sorryDeclarations` and omits `sorryAx` from `axioms`.
    let mut f_clean = Fixture::new(PROOF);
    f_clean.request.allow_sorry_in_proof = true;
    let clean_report = f_clean.run().unwrap();
    assert_eq!(clean_report["sorryDeclarations"], serde_json::json!([]));
    assert!(
        clean_report["axioms"]
            .as_array()
            .unwrap()
            .iter()
            .all(|a| a != "sorryAx"),
        "unexpected sorryAx in clean axioms: {clean_report}"
    );

    // 4. `sorry` in `Capture`, `Model`, or `Expected` (Phase 1) is rejected
    //    EVEN WITH `allow_sorry_in_proof = true`.
    let mut f_bad_capture = Fixture::new(multi_sorry_proof);
    f_bad_capture.request.allow_sorry_in_proof = true;
    f_bad_capture.set(
        "Captured",
        TargetRole::Capture,
        "prelude\nimport Model\ndef Captured.program : BitVec 8 := sorry\n",
    );
    f_bad_capture.reject_audit("unapproved axiom sorryAx from Init.Prelude");

    let mut f_bad_model = Fixture::new(multi_sorry_proof);
    f_bad_model.request.allow_sorry_in_proof = true;
    f_bad_model.set(
        "Model",
        TargetRole::Model,
        "prelude\nimport Init.Prelude\nimport Init.Core\nimport Init.Data.BitVec.Basic\n\
         namespace Trusted.MirSemantics\n\
         structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
         theorem modelHelper : True := sorry\n\
         def UnitTheorem (c : Crate) : Prop := (fun _ : True => c.program.toNat = 7 ∧ c.specs c.program) modelHelper\n\
         end Trusted.MirSemantics\n",
    );
    f_bad_model.reject_audit("unapproved axiom sorryAx from Init.Prelude");

    let mut f_bad_expected = Fixture::new(multi_sorry_proof);
    f_bad_expected.request.allow_sorry_in_proof = true;
    f_bad_expected.set(
        "Expected",
        TargetRole::Expected,
        "prelude\nimport Model\nimport Captured\nimport Spec\n\
         theorem Expected.helper : True := sorry\n\
         def Expected.claim : Prop := (fun _ : True => Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)) Expected.helper\n",
    );
    f_bad_expected.reject_audit("unapproved axiom sorryAx from Init.Prelude");
}

#[test]
fn target_audit_reports_empty_and_unused_binding_spec_warnings() {
    let f_clean = Fixture::new(PROOF);
    let clean_report = f_clean.run().unwrap();
    assert_eq!(clean_report["specWarnings"], serde_json::json!([]));

    let mut f_unused = Fixture::new(PROOF);
    f_unused.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         def Spec.helper (unusedParam : Nat) (p : BitVec 8) : Prop := p &&& p = p\n\
         def Spec.specs (p : BitVec 8) : Prop := Spec.helper 0 p\n",
    );
    let unused_report = f_unused.run().unwrap();
    assert_eq!(unused_report["replay"], true);
    assert_eq!(
        unused_report["specWarnings"],
        serde_json::json!([{
            "code": "unused_spec_binding",
            "declaration": "Spec.helper",
            "message": "unused argument binding(s) in `Spec.helper`: unusedParam"
        }])
    );
}

#[test]
fn extract_captured_bodies_supports_schema_evolution_and_rejects_invalid_schemas() {
    let make_fixture = |mir_ast_decl: &str, prog_expr: &str, safety_expr: &str| {
        let mut f = Fixture::new(
            "prelude\nimport Expected\n\
             theorem Proof.verify : Expected.claim := And.intro (Or.inr True.intro) rfl\n",
        );
        f.set(
            "Model",
            TargetRole::Model,
            &format!(
                "prelude\nimport Init.Prelude\nimport Init.Core\nimport Init.Data.List.Basic\n\
                 namespace Trusted.MirAst\n\
                 {mir_ast_decl}\n\
                 end Trusted.MirAst\n\
                 namespace Trusted.MirSemantics\n\
                 structure Specs where\n  \
                   safety : String → List Nat → Prop\n  \
                   property : Trusted.MirAst.Program → Prop\n\
                 structure Crate where\n  \
                   program : Trusted.MirAst.Program\n  \
                   specs : Specs\n\
                 def UnitTheorem (c : Crate) : Prop :=\n  \
                   (c.specs.safety \"\" List.nil ∨ True) ∧ c.specs.property c.program\n\
                 end Trusted.MirSemantics\n"
            ),
        );
        f.set(
            "Captured",
            TargetRole::Capture,
            &format!(
                "prelude\nimport Model\n\
                 def Captured.program : Trusted.MirAst.Program :=\n  \
                   {prog_expr}\n"
            ),
        );
        f.set(
            "Spec",
            TargetRole::Specification,
            &format!(
                "prelude\nimport Model\n\
                 def Spec.specs : Trusted.MirSemantics.Specs :=\n  \
                   Trusted.MirSemantics.Specs.mk ({safety_expr}) (fun p => p.pointerWidthBits = 64)\n"
            ),
        );
        f.set(
            "Expected",
            TargetRole::Expected,
            "prelude\nimport Model\nimport Captured\nimport Spec\n\
             def Expected.claim : Prop :=\n  \
               Trusted.MirSemantics.UnitTheorem \
                 (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
        );
        f
    };

    // 1. Baseline 8-field `Program` and 7-field `Body` extraction works.
    let base_ast = "\
structure Body where
  argumentCount : Nat
  locals : List Nat
  basicBlocks : List Nat
  isUnsafe : Bool
  identity : String
  isExternal : Bool
  abi : Nat
structure Program where
  bodies : List Body
  entryDefId : Nat
  pointerWidthBits : Nat
  mirProfileVersion : Nat
  scope : Nat
  overflowChecks : Bool
  panicStrategy : Nat
  hasLocalPanicHandler : Bool";
    let base_prog = "Trusted.MirAst.Program.mk \
        [Trusted.MirAst.Body.mk 2 [] [] true \"demo::baseline\" false 0] \
        0 64 1 0 false 0 true";
    let base_unsat = make_fixture(
        base_ast,
        base_prog,
        "fun id _ => if id == \"demo::baseline\" then False else True",
    )
    .run()
    .unwrap();
    assert_eq!(base_unsat["replay"], true);
    let base_warnings = base_unsat["specWarnings"].as_array().unwrap();
    assert!(
        base_warnings.iter().any(|w| {
            w["code"] == "unsatisfiable_safety"
                && w["body"] == "demo::baseline"
                && w["message"].as_str().unwrap_or("").contains("(2 arg(s))")
        }),
        "expected baseline unsatisfiable_safety: {base_warnings:?}"
    );
    let base_ok = make_fixture(
        base_ast,
        base_prog,
        "fun id args => if id == \"demo::baseline\" then \
         (match args with | [_, _] => True | _ => False) else True",
    )
    .run()
    .unwrap();
    assert_eq!(base_ok["replay"], true);
    assert_eq!(base_ok["specWarnings"], serde_json::json!([]));

    // 2. Synthetic `Program` (9 fields, `vtables` before `bodies`) and `Body`
    //    (8 fields, reordered `identity`, `isUnsafe`, `argumentCount`) extract
    //    named fields cleanly without editing `TrustedBoundary.lean`.
    let shifted_ast = "\
structure Body where
  extraHead : Nat
  identity : String
  isUnsafe : Bool
  argumentCount : Nat
  locals : List Nat
  basicBlocks : List Nat
  isExternal : Bool
  extraTail : Bool
structure Program where
  vtables : List Nat
  bodies : List Body
  entryDefId : Nat
  pointerWidthBits : Nat
  mirProfileVersion : Nat
  scope : Nat
  overflowChecks : Bool
  panicStrategy : Nat
  targetProfile : Nat";
    let shifted_prog = "Trusted.MirAst.Program.mk [] \
        [Trusted.MirAst.Body.mk 9 \"demo::shifted\" true 3 [] [] false true] \
        0 64 1 0 false 0 42";
    let shifted_unsat = make_fixture(
        shifted_ast,
        shifted_prog,
        "fun id _ => if id == \"demo::shifted\" then False else True",
    )
    .run()
    .unwrap();
    assert_eq!(shifted_unsat["replay"], true);
    let shifted_warnings = shifted_unsat["specWarnings"].as_array().unwrap();
    assert!(
        shifted_warnings.iter().any(|w| {
            w["code"] == "unsatisfiable_safety"
                && w["body"] == "demo::shifted"
                && w["message"].as_str().unwrap_or("").contains("(3 arg(s))")
        }),
        "expected shifted-field unsatisfiable_safety: {shifted_warnings:?}"
    );
    let shifted_ok = make_fixture(
        shifted_ast,
        shifted_prog,
        "fun id args => if id == \"demo::shifted\" then \
         (match args with | [_, _, _] => True | _ => False) else True",
    )
    .run()
    .unwrap();
    assert_eq!(shifted_ok["replay"], true);
    assert_eq!(shifted_ok["specWarnings"], serde_json::json!([]));

    // 3. Smaller 7-field `Program` whose constructor matches its schema passes.
    let small_prog_ast = "\
structure Program where
  bodies : List Nat
  entryDefId : Nat
  pointerWidthBits : Nat
  mirProfileVersion : Nat
  scope : Nat
  overflowChecks : Bool
  panicStrategy : Nat";
    let small_ok = make_fixture(
        small_prog_ast,
        "Trusted.MirAst.Program.mk List.nil 0 64 1 0 false 0",
        "fun _ _ => True",
    )
    .run()
    .unwrap();
    assert_eq!(small_ok["replay"], true);

    // 4. Negative controls: missing required fields, multi-constructor
    //    inductives, wrong constructors, and duplicate field names fail closed.
    let neg_cases = [
        (
            "Program missing bodies",
            "structure Program where\n  bodyList : List Nat\n  pointerWidthBits : Nat",
            "Trusted.MirAst.Program.mk [] 64",
            "missing bodies field",
        ),
        (
            "Body missing argumentCount",
            "structure Body where\n  isUnsafe : Bool\n  identity : String\n\
             structure Program where\n  bodies : List Body\n  pointerWidthBits : Nat",
            "Trusted.MirAst.Program.mk [Trusted.MirAst.Body.mk true \"fn\"] 64",
            "missing argumentCount field",
        ),
        (
            "Body missing isUnsafe",
            "structure Body where\n  argumentCount : Nat\n  identity : String\n\
             structure Program where\n  bodies : List Body\n  pointerWidthBits : Nat",
            "Trusted.MirAst.Program.mk [Trusted.MirAst.Body.mk 1 \"fn\"] 64",
            "missing isUnsafe field",
        ),
        (
            "Body missing identity",
            "structure Body where\n  argumentCount : Nat\n  isUnsafe : Bool\n\
             structure Program where\n  bodies : List Body\n  pointerWidthBits : Nat",
            "Trusted.MirAst.Program.mk [Trusted.MirAst.Body.mk 1 true] 64",
            "missing identity field",
        ),
        (
            "Program multi-constructor inductive",
            "inductive Program where\n  | mk (bodies : List Nat) (pointerWidthBits : Nat)\n  \
             | alt (pointerWidthBits : Nat)\n\
             def Program.pointerWidthBits : Program → Nat\n  | .mk _ w => w\n  | .alt w => w",
            "Trusted.MirAst.Program.alt 64",
            "invalid Trusted.MirAst.Program structure constructors",
        ),
        (
            "Body multi-constructor inductive",
            "inductive Body where\n  \
               | mk (argumentCount : Nat) (isUnsafe : Bool) (identity : String)\n  | alt\n\
             structure Program where\n  bodies : List Body\n  pointerWidthBits : Nat",
            "Trusted.MirAst.Program.mk [] 64",
            "invalid Trusted.MirAst.Body structure constructors",
        ),
        (
            "Program duplicate field name",
            "inductive Program where\n  \
               | mk (bodies : List Nat) (bodies : List Nat) (pointerWidthBits : Nat)\n\
             def Program.pointerWidthBits : Program → Nat\n  | .mk _ _ w => w",
            "Trusted.MirAst.Program.mk [] [] 64",
            "duplicate or anonymous field",
        ),
        (
            "Body duplicate field name",
            "inductive Body where\n  \
               | mk (argumentCount : Nat) (isUnsafe : Bool) (identity : String) \
                 (identity : String)\n\
             structure Program where\n  bodies : List Body\n  pointerWidthBits : Nat",
            "Trusted.MirAst.Program.mk [] 64",
            "duplicate or anonymous field",
        ),
    ];
    for (label, ast_decl, prog_expr, want_err) in neg_cases {
        let f_bad = make_fixture(ast_decl, prog_expr, "fun _ _ => True");
        let err = f_bad.run().expect_err(&format!("{label} must fail closed"));
        assert_eq!(err.code, 1, "{label}: {err}");
        assert_eq!(err.phase, "target-audit", "{label}: {err}");
        assert!(err.message.contains(want_err), "{label}: expected `{want_err}`, got {err}");
    }
}

// Direct Lean unit probe exercising `extractCapturedBodies` on both an
// elaborated `Environment` (`Lean.getStructureInfo?` = `some`) and forged
// `.olean` `ModuleData` with mismatched `Program`/`Body` arities, wrong
// constructor, and mismatched `StructureInfo`.
#[test]
fn extract_captured_bodies_direct_struct_and_arity_guards() {
    let f = Fixture::new(PROOF);
    let mut checker = f.checker();
    let _ = checker.tool_admission().unwrap();
    let sysroot_lit =
        serde_json::to_string(&checker.admitted().unwrap().prefix.to_string_lossy().into_owned())
            .unwrap();
    let mod_lit = serde_json::to_string(
        &checker.stage().join("StructArityProbe.olean").to_string_lossy().into_owned(),
    )
    .unwrap();
    let src = format!(
        r#"
#eval do
  TrustedBoundary.initHermeticSearchPath {sysroot_lit}
  let req0 := Lean.Json.mkObj [("artifacts", Lean.Json.arr #[])]
  let baseEnv ← TrustedBoundary.importEnv req0 #[`Init.Prelude]
  let failProbe {{α : Type}} (label want : String) (act : IO α) : IO Unit := do
    let ok ← try let _ ← act; pure false catch e => pure ((e.toString.splitOn want).length > 1)
    unless ok do throw <| IO.userError s!"{{label}} did not fail with '{{want}}'"
  let natTy : Lean.Expr := .const `Nat []
  let boolTy : Lean.Expr := .const `Bool []
  let strTy : Lean.Expr := .const `String []
  let bodyConst : Lean.Expr := .const `Trusted.MirAst.Body []
  let listBodyTy : Lean.Expr := .app (.const `List [.zero]) bodyConst
  let bodyCtorTy : Lean.Expr :=
    .forallE `extraHead natTy
      (.forallE `identity strTy
        (.forallE `isUnsafe boolTy
          (.forallE `argumentCount natTy
            (.const `Trusted.MirAst.Body []) .default) .default) .default) .default
  let progCtorTy : Lean.Expr :=
    .forallE `extraTag natTy
      (.forallE `bodies listBodyTy
        (.const `Trusted.MirAst.Program []) .default) .default
  let bodyDecl : Lean.InductiveType := {{
    name := `Trusted.MirAst.Body
    type := .sort (.succ .zero)
    ctors := [{{ name := `Trusted.MirAst.Body.mk, type := bodyCtorTy }}]
  }}
  let progDecl : Lean.InductiveType := {{
    name := `Trusted.MirAst.Program
    type := .sort (.succ .zero)
    ctors := [{{ name := `Trusted.MirAst.Program.mk, type := progCtorTy }}]
  }}
  let addOk (kenv : Lean.Kernel.Environment) (d : Lean.Declaration) : IO Lean.Kernel.Environment :=
    match kenv.addDeclCore 0 0 d (cancelTk? := none) with
    | .ok next => pure next
    | .error _ => throw <| IO.userError "kernel addDecl failed"
  let mut kenv := baseEnv.toKernelEnv
  kenv ← addOk kenv (.inductDecl [] 0 [bodyDecl] false)
  kenv ← addOk kenv (.inductDecl [] 0 [progDecl] false)
  let mkBodyExpr : Lean.Expr :=
    Lean.mkAppN (.const `Trusted.MirAst.Body.mk [])
      #[.lit (.natVal 7), .lit (.strVal "probe::fn"), .const `Bool.true [], .lit (.natVal 2)]
  let listNilBody : Lean.Expr := .app (.const `List.nil [.zero]) bodyConst
  let listOneBody : Lean.Expr :=
    Lean.mkApp3 (.const `List.cons [.zero]) bodyConst mkBodyExpr listNilBody
  let mkProgExpr : Lean.Expr :=
    Lean.mkApp2 (.const `Trusted.MirAst.Program.mk []) (.lit (.natVal 1)) listOneBody
  kenv ← addOk kenv (.defnDecl {{
    name := `Captured.program, levelParams := [], type := .const `Trusted.MirAst.Program [],
    value := mkProgExpr, hints := .regular 0, safety := .safe, all := [`Captured.program]
  }})
  let kernelEnv := Lean.Environment.ofKernelEnv kenv
  -- Verify `getStructureInfo?` is `none` on `Environment.ofKernelEnv` and extraction works.
  unless (Lean.getStructureInfo? kernelEnv `Trusted.MirAst.Program).isNone do
    throw <| IO.userError "expected none StructureInfo on kernelEnv"
  let (kSummaries, kTrunc?) ← TrustedBoundary.extractCapturedBodies kernelEnv `Captured.program
  unless kTrunc?.isNone && kSummaries.size == 1 &&
      kSummaries[0]!.argumentCount == 2 && kSummaries[0]!.isUnsafe &&
      kSummaries[0]!.identityText == some "probe::fn" do
    throw <| IO.userError "kernelEnv extractCapturedBodies mismatch"
  -- Populate `StructureInfo` matching the constructors and check agreement + mismatch.
  let regStruct (env : Lean.Environment) (sName : Lean.Name) (fs : Array Lean.Name) : Lean.Environment :=
    Lean.registerStructure env {{
      structName := sName
      fields := fs.map fun fn => {{
        fieldName := fn, projFn := sName ++ fn, subobject? := none, binderInfo := .default
      }}
    }}
  let elabEnv := regStruct (regStruct kernelEnv `Trusted.MirAst.Body
    #[`extraHead, `identity, `isUnsafe, `argumentCount]) `Trusted.MirAst.Program #[`extraTag, `bodies]
  let (eSummaries, eTrunc?) ← TrustedBoundary.extractCapturedBodies elabEnv `Captured.program
  unless eTrunc?.isNone && eSummaries.size == 1 && eSummaries[0]!.argumentCount == 2 do
    throw <| IO.userError "elabEnv extractCapturedBodies mismatch"
  let badStructEnv := regStruct elabEnv `Trusted.MirAst.Program #[`bodies, `extraTag]
  failProbe "structure-info-mismatch" "StructureInfo mismatch" <|
    TrustedBoundary.extractCapturedBodies badStructEnv `Captured.program
  -- Forged `.olean` `ModuleData` exercising wrong `Program`/`Body` arity and wrong ctor.
  let some bodyIv := kenv.find? `Trusted.MirAst.Body
    | throw <| IO.userError "missing Body"
  let some bodyCv := kenv.find? `Trusted.MirAst.Body.mk
    | throw <| IO.userError "missing Body.mk"
  let some progIv := kenv.find? `Trusted.MirAst.Program
    | throw <| IO.userError "missing Program"
  let some progCv := kenv.find? `Trusted.MirAst.Program.mk
    | throw <| IO.userError "missing Program.mk"
  let wrongProgArityVal : Lean.Expr :=
    .app (.const `Trusted.MirAst.Program.mk []) (.lit (.natVal 1))
  let wrongBodyExpr : Lean.Expr :=
    Lean.mkApp2 (.const `Trusted.MirAst.Body.mk []) (.lit (.natVal 7)) (.lit (.strVal "short"))
  let wrongBodyList : Lean.Expr :=
    Lean.mkApp3 (.const `List.cons [.zero]) bodyConst wrongBodyExpr listNilBody
  let wrongBodyArityVal : Lean.Expr :=
    Lean.mkApp2 (.const `Trusted.MirAst.Program.mk []) (.lit (.natVal 1)) wrongBodyList
  let wrongProgCtorVal : Lean.Expr := .const `Nat.zero []
  let consts : Array Lean.ConstantInfo := #[
    bodyIv, bodyCv, progIv, progCv,
    .defnInfo {{ name := `Captured.wrongProgArity, levelParams := [], type := .const `Trusted.MirAst.Program [], value := wrongProgArityVal, hints := .regular 0, safety := .safe, all := [`Captured.wrongProgArity] }},
    .defnInfo {{ name := `Captured.wrongBodyArity, levelParams := [], type := .const `Trusted.MirAst.Program [], value := wrongBodyArityVal, hints := .regular 0, safety := .safe, all := [`Captured.wrongBodyArity] }},
    .defnInfo {{ name := `Captured.wrongProgCtor, levelParams := [], type := .const `Trusted.MirAst.Program [], value := wrongProgCtorVal, hints := .regular 0, safety := .safe, all := [`Captured.wrongProgCtor] }}
  ]
  let md : Lean.ModuleData := {{
    isModule := false
    imports := #[{{ module := `Init.Prelude }}]
    constNames := consts.map Lean.ConstantInfo.name
    constants := consts
    extraConstNames := #[]
    entries := #[]
  }}
  Lean.saveModuleData (System.FilePath.mk {mod_lit}) `StructArityProbe md
  let art := Lean.Json.arr #[Lean.Json.str "StructArityProbe", Lean.Json.arr #[Lean.Json.arr #[Lean.Json.str {mod_lit}], Lean.Json.arr #[]]]
  let forgedEnv ← TrustedBoundary.importEnv (Lean.Json.mkObj [("artifacts", Lean.Json.arr #[art])]) #[`StructArityProbe]
  failProbe "wrong-program-arity" "unexpected Program arity" <|
    TrustedBoundary.extractCapturedBodies forgedEnv `Captured.wrongProgArity
  failProbe "wrong-body-arity" "unexpected Body arity" <|
    TrustedBoundary.extractCapturedBodies forgedEnv `Captured.wrongBodyArity
  failProbe "wrong-program-ctor" "unexpected Program constructor" <|
    TrustedBoundary.extractCapturedBodies forgedEnv `Captured.wrongProgCtor
"#
    );
    run_trusted_boundary_probe(
        &mut checker,
        "direct-struct-arity",
        "DirectStructArityProbe.lean",
        &src,
    );
}
