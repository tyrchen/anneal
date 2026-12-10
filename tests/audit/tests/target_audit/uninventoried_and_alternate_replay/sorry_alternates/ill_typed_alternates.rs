// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Ill-typed `sorryAx`-bearing `.source .proof` alternates.

use super::*;

pub(in super::super) fn rejects_ill_typed_alternate() {
    // 3. Under `--allow-sorry-in-proof`, an ill-typed `sorryAx`-bearing
    //    `.source .proof` alternate (`idx == 1` overriding `.foundation`
    //    `flip.eq_1`) MUST still undergo fresh kernel typechecking via
    //    `checkAlternateProofs` and fail closed.
    let mut f_sorry_ill = Fixture::new(PROOF);
    f_sorry_ill.request.allow_sorry_in_proof = true;
    let mut c_sorry_ill = f_sorry_ill.accepted_checker();
    let sorry_ill_prefix = c_sorry_ill.admitted().unwrap().prefix.clone();
    let proof_sorry_ill_olean = c_sorry_ill.stage().join("lib/Proof.olean");
    let sorry_ill_script = c_sorry_ill.stage().join("ForgeProofSorryAltIllTyped.lean");
    run_lean_script(
        &mut c_sorry_ill,
        "forge-proof-sorry-alt-ill-typed",
        &sorry_ill_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               initSearchPath (System.FilePath.mk {:?})\n  \
               let env ← importModules #[{{ module := `Init.Core }}] {{}} \
                 (trustLevel := 0) (plugins := #[]) (loadExts := false) \
                 (level := .private)\n  \
               let some (.thmInfo flipTv) := env.checked.get.find? `flip.eq_1 \
                 | throw (IO.userError \"missing flip.eq_1\")\n  \
               let (data, _) ← readModuleData (System.FilePath.mk {:?})\n  \
               let sorryTerm := mkApp2 (.const `sorryAx [.zero]) \
                 (.const `True []) (.const `Bool.false [])\n  \
               let illBody := Expr.letE `_s (.const `True []) sorryTerm \
                 (.const `Bool.true []) false\n  \
               let forgedFlip : ConstantInfo := .thmInfo {{ flipTv with value := illBody }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Proof {{ data with\n    \
                 constNames := data.constNames.push `flip.eq_1,\n    \
                 constants := data.constants.push forgedFlip }}\n",
            sorry_ill_prefix.to_string_lossy(),
            proof_sorry_ill_olean.to_string_lossy(),
            proof_sorry_ill_olean.to_string_lossy()
        ),
    );
    let ill_err = c_sorry_ill
        .inspect(anneal_audit::InspectorRequest::TargetAudit {
            request: f_sorry_ill.request.clone(),
        })
        .unwrap_err();
    assert_eq!(ill_err.code, 2, "{ill_err}");
    assert!(
        ill_err
            .message
            .contains("kernel operation failed (alternate pinned theorem proof check flip.eq_1)")
            && ill_err.message.contains("declaration type mismatch"),
        "expected checkAlternateProofs rejection on ill-typed sorryAx alternate flip.eq_1, got: {ill_err}"
    );
}

pub(in super::super) fn rejects_ill_typed_first_proof_module_alternate() {
    // 4. Across two `.source .proof` modules (`ProofHelper` `idx == 0` and
    //    `Proof` `idx == 1`), when `Proof.verify` never references
    //    `ProofHelper.unused` and both exports carry `sorryAx`-bearing
    //    alternate bodies (`ProofHelper` ill-typed), `target-audit` enqueues
    //    `idx == 0` into `phase2Roots` and both into `sourceAlternateProofs`,
    //    rejecting fail-closed.
    let mut f_two_proof = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\nimport ProofHelper\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f_two_proof.set(
        "ProofHelper",
        TargetRole::Proof,
        "prelude\nimport Expected\ntheorem ProofHelper.unused : True := sorry\n",
    );
    f_two_proof.request.allow_sorry_in_proof = true;
    let mut c_two_proof = f_two_proof.accepted_checker();
    let helper_olean = c_two_proof.stage().join("lib/ProofHelper.olean");
    let main_proof_olean = c_two_proof.stage().join("lib/Proof.olean");
    let two_proof_script = c_two_proof.stage().join("ForgeTwoProofSorryAltIllTyped.lean");
    run_lean_script(
        &mut c_two_proof,
        "forge-two-proof-sorry-alt-ill-typed",
        &two_proof_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let helperPath := System.FilePath.mk {:?}\n  \
               let (helperData, _) ← readModuleData helperPath\n  \
               let sorryTrue := mkApp2 (.const `sorryAx [.zero]) \
                 (.const `True []) (.const `Bool.false [])\n  \
               let illBody := Expr.letE `_s (.const `True []) sorryTrue \
                 (.const `Bool.true []) false\n  \
               let helperAlt : ConstantInfo := .thmInfo {{\n    \
                 name := `ProofHelper.unused, levelParams := [],\n    \
                 type := .const `True [], value := illBody,\n    \
                 all := [`ProofHelper.unused] }}\n  \
               saveModuleData helperPath `ProofHelper {{ helperData with\n    \
                 constants := helperData.constants.map fun ci =>\n      \
                   if ci.name == `ProofHelper.unused then helperAlt else ci }}\n  \
               let mainPath := System.FilePath.mk {:?}\n  \
               let (mainData, _) ← readModuleData mainPath\n  \
               let otherSorry := Expr.letE `_t (.const `True []) sorryTrue \
                 (.const `True.intro []) false\n  \
               let mainAlt : ConstantInfo := .thmInfo {{\n    \
                 name := `ProofHelper.unused, levelParams := [],\n    \
                 type := .const `True [], value := otherSorry,\n    \
                 all := [`ProofHelper.unused] }}\n  \
               saveModuleData mainPath `Proof {{ mainData with\n    \
                 constNames := mainData.constNames.push `ProofHelper.unused,\n    \
                 constants := mainData.constants.push mainAlt }}\n",
            helper_olean.to_string_lossy(),
            main_proof_olean.to_string_lossy()
        ),
    );
    let two_err = c_two_proof
        .inspect(anneal_audit::InspectorRequest::TargetAudit {
            request: f_two_proof.request.clone(),
        })
        .unwrap_err();
    assert_eq!(two_err.code, 2, "{two_err}");
    assert!(
        two_err
            .message
            .contains("kernel replay rejected target dependency")
            && two_err.message.contains("ProofHelper.unused"),
        "expected kernel replay rejection on idx == 0 ill-typed sorryAx alternate ProofHelper.unused, got: {two_err}"
    );
}

#[test]
fn target_audit_replays_unreached_authored_proof_declarations_under_skip_kernel_tc() {
    // Canary (f): authored `Proof` modules are elaborated with
    // `-Ddebug.skipKernelTC=true`, so an unreached ill-typed theorem injected
    // into `Proof.olean` (which would have been rejected by Lean's kernel
    // during elaboration under `-Ddebug.skipKernelTC=false`) can reach
    // `"target-audit"` without being in `Proof.verify`'s dependency cone.
    // Target audit must still kernel-replay every replayable declaration in
    // authored proof modules and reject the ill-typed unreached theorem, while
    // leaving `replayedDeclarations` unaffected on valid proofs.
    let f_bad = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let mut checker = f_bad.accepted_checker();
    let proof_olean = checker.stage().join("lib/Proof.olean");
    let script = checker.stage().join("ForgeUnreachedBogusProof.lean");
    run_lean_script(
        &mut checker,
        "forge-unreached-bogus-proof",
        &script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let p := System.FilePath.mk {:?}\n  \
               let (data, _) ← readModuleData p\n  \
               let bogus : ConstantInfo := .thmInfo {{\n    \
                 name := `Proof.unreachedBogus, levelParams := [],\n    \
                 type := .const ``False [], value := .const ``True.intro [],\n    \
                 all := [`Proof.unreachedBogus] }}\n  \
               saveModuleData p `Proof {{ data with\n    \
                 constNames := data.constNames.push `Proof.unreachedBogus,\n    \
                 constants := data.constants.push bogus }}\n",
            proof_olean.to_string_lossy()
        ),
    );
    let err = checker
        .inspect(anneal_audit::InspectorRequest::TargetAudit { request: f_bad.request.clone() })
        .unwrap_err();
    assert_eq!(err.code, 2, "{err}");
    assert_eq!(err.phase, "target-audit", "{err}");
    assert!(
        err.message.contains("kernel replay rejected unreached authored proof declaration")
            && err.message.contains("Proof.unreachedBogus"),
        "expected completeness-replay rejection of unreached ill-typed Proof.unreachedBogus, got: {err}"
    );

    // Positive control: a valid unreached helper theorem in `Proof` passes
    // full end-to-end verification under `-Ddebug.skipKernelTC=true`, and
    // leaves `TrustedBoundary.lean`'s own `"target-audit"`
    // `replayedDeclarations` (as well as the end-to-end comparator report)
    // unchanged.
    let f_base = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let mut base_checker = f_base.cargo_checker();
    let base_report = base_checker
        .run_target_with_progress_and_options(&f_base.request, true, |_| {})
        .unwrap();
    let f_extra = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.unusedHelper : True := True.intro\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let mut extra_checker = f_extra.cargo_checker();
    let extra_report = extra_checker
        .run_target_with_progress_and_options(&f_extra.request, true, |_| {})
        .unwrap();
    assert_eq!(extra_report["exactType"], true);
    assert_eq!(extra_report["replayedDeclarations"], base_report["replayedDeclarations"]);

    // Query `TrustedBoundary.lean` directly via
    // `InspectorRequest::TargetAudit` so this assertion directly tests
    // `TrustedBoundary.lean`'s `replayMap.size` rather than only the NDJSON
    // comparator's `checked_declarations`.
    let base_tb = f_base
        .accepted_checker()
        .inspect(anneal_audit::InspectorRequest::TargetAudit { request: f_base.request.clone() })
        .unwrap();
    let extra_tb = f_extra
        .accepted_checker()
        .inspect(anneal_audit::InspectorRequest::TargetAudit { request: f_extra.request.clone() })
        .unwrap();
    assert_eq!(extra_tb["exactType"], true);
    assert!(
        base_tb["replayedDeclarations"].as_u64().unwrap_or(0) > 0,
        "expected non-zero TrustedBoundary replayedDeclarations, got: {base_tb}"
    );
    assert_eq!(extra_tb["replayedDeclarations"], base_tb["replayedDeclarations"]);
}

#[test]
fn target_audit_rejects_unreached_safe_referencing_unsafe_and_gates_export_under_skip_kernel_tc() {
    // Real `-Ddebug.skipKernelTC=true` elaboration path: Lean's elaborator
    // defers safe-references-`unsafe` and safe-references-`partial` checks to
    // the kernel, so surface syntax referencing an `unsafe` def or a `partial`
    // well-founded `._unsafe_rec` compiles under `-Ddebug.skipKernelTC=true`
    // and must be rejected by `"target-audit"` completeness replay with exit 2.
    let f_unsafe = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         unsafe def Proof.loop : False := Proof.loop\n\
         theorem Proof.bogus : False := Proof.loop\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let mut unsafe_checker = f_unsafe.cargo_checker();
    let unsafe_err = unsafe_checker
        .run_target_with_progress_and_options(&f_unsafe.request, true, |_| {})
        .unwrap_err();
    assert_eq!(unsafe_err.code, 2, "{unsafe_err}");
    assert_eq!(unsafe_err.phase, "target-audit", "{unsafe_err}");
    assert!(
        unsafe_err.message.contains("Proof.bogus")
            && unsafe_err.message.contains("references unsafe declaration Proof.loop"),
        "expected completeness-replay rejection of safe-calling-unsafe Proof.bogus, got: {unsafe_err}"
    );

    // Real `-Ddebug.skipKernelTC=true` safe-references-`partial` path: a
    // well-founded recursive definition generates a `DefinitionSafety.partial`
    // `._unsafe_rec` auxiliary (`isPartial = true`, `isUnsafe = false`).
    let f_partial = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         def Proof.wfHalf (n : Nat) : Nat := if n = 0 then 0 else Proof.wfHalf (n / 2)\n\
         def Proof.usePartial : Nat := Proof.wfHalf._unsafe_rec 0\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let mut partial_checker = f_partial.cargo_checker();
    let partial_err = partial_checker
        .run_target_with_progress_and_options(&f_partial.request, true, |_| {})
        .unwrap_err();
    assert_eq!(partial_err.code, 2, "{partial_err}");
    assert_eq!(partial_err.phase, "target-audit", "{partial_err}");
    assert!(
        partial_err.message.contains("Proof.usePartial")
            && partial_err
                .message
                .contains("references partial declaration Proof.wfHalf._unsafe_rec"),
        "expected completeness-replay rejection of safe-calling-partial Proof.usePartial, got: {partial_err}"
    );

    // Exporting authored `Proof.olean*` artifacts via `export_target_oleans`
    // fails closed after `run_target_with_progress_and_options(_, true, _)`,
    // while default `run_target` (`allow_skip_kernel_tc = false`) preserves
    // `export_target_oleans` compatibility.
    let f_export = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let mut skip_checker = f_export.cargo_checker();
    skip_checker.run_target_with_progress_and_options(&f_export.request, true, |_| {}).unwrap();
    let export_dir = tempfile::tempdir().unwrap();
    let export_err = skip_checker.export_target_oleans(export_dir.path()).unwrap_err();
    assert_eq!(export_err.code, 1, "{export_err}");
    assert_eq!(export_err.phase, "export-lean-lib", "{export_err}");
    assert!(export_err.message.contains("skipKernelTC=true"), "{export_err}");

    let mut full_checker = f_export.cargo_checker();
    full_checker.run_target(&f_export.request).unwrap();
    assert!(full_checker.export_target_oleans(export_dir.path()).unwrap());
}

#[test]
fn target_audit_recheck_fallback_preserves_proof_failed_on_bad_decide() {
    // Failing `decide +kernel` proof under `skipKernelTC=true`: elaboration
    // accepts the deferred `Eq.refl` certificate, `"target-audit"` rejects it
    // with exit 2 and `"kernel replay rejected "`, and re-running with
    // `allow_skip_kernel_tc = false` reproduces the incumbent `compile-Proof`
    // policy rejection (exit 1) used by `cargo anneal verify`'s fallback.
    let f_bad_decide = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.badDecide : (1 = 2) := by decide +kernel\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let mut bad_skip_checker = f_bad_decide.cargo_checker();
    let skip_decide_err = bad_skip_checker
        .run_target_with_progress_and_options(&f_bad_decide.request, true, |_| {})
        .unwrap_err();
    assert_eq!(skip_decide_err.code, 2, "{skip_decide_err}");
    assert_eq!(skip_decide_err.phase, "target-audit", "{skip_decide_err}");
    assert!(
        skip_decide_err.message.contains("kernel replay rejected "),
        "expected kernel replay rejection for bad decide, got: {skip_decide_err}"
    );
    let fallback_err = bad_skip_checker
        .run_target_with_progress_and_options(&f_bad_decide.request, false, |_| {})
        .unwrap_err();
    assert_eq!(fallback_err.code, 1, "{fallback_err}");
    assert_eq!(fallback_err.phase, "compile-Proof", "{fallback_err}");

    // Completeness replay also checks unreached authored theorems whose
    // closures reference `.opaqueInfo` (such as `partial def` or `opaque`) or
    // `.axiomInfo`, rejecting ill-typed `decide +kernel` bodies rather than
    // skipping them.
    let f_opaque_bogus = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         partial def Proof.pTag (n : Nat) : Nat := Proof.pTag (n + 1)\n\
         theorem Proof.unreachedPartialBogus :\n    \
           (fun (_ : Nat) => 1) (Proof.pTag 0) = 2 := by decide +kernel\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let mut opaque_checker = f_opaque_bogus.cargo_checker();
    let opaque_err = opaque_checker
        .run_target_with_progress_and_options(&f_opaque_bogus.request, true, |_| {})
        .unwrap_err();
    assert_eq!(opaque_err.code, 2, "{opaque_err}");
    assert_eq!(opaque_err.phase, "target-audit", "{opaque_err}");
    assert!(
        opaque_err.message.contains("kernel replay rejected unreached authored proof declaration"),
        "expected completeness replay to reject partial-def bogus theorem, got: {opaque_err}"
    );
}

#[test]
fn target_audit_in_place_fallback_reuses_admission_preflight_and_non_proof_oleans() {
    use cargo_anneal::TargetProgress;

    // 1. Failing `decide +kernel` proof under `skipKernelTC=true`: fallback
    //    retries in-place with `allow_skip_kernel_tc = false`, fires
    //    `Toolchain` and `SpecPreflight` strictly ONCE, avoids recompiling
    //    non-`Proof` modules (`Expected` stays cached), resets
    //    `last_proof_skipped_kernel_tc`, and surfaces incumbent `compile-Proof`
    //    policy rejection (`code == 1`).
    let f_bad_decide = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.badDecide : (1 = 2) := by decide +kernel\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let mut bad_checker = f_bad_decide.cargo_checker();
    let mut events_bad = Vec::new();
    let err = bad_checker
        .run_target_with_progress_and_skip_kernel_tc_fallback(&f_bad_decide.request, true, |ev| {
            events_bad.push(ev);
        })
        .unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert_eq!(err.phase, "compile-Proof", "{err}");
    assert_eq!(
        events_bad.iter().filter(|e| matches!(e, TargetProgress::Toolchain)).count(),
        1,
        "fallback must reuse admitted toolchain instead of re-running admission: {events_bad:?}"
    );
    assert_eq!(
        events_bad.iter().filter(|e| matches!(e, TargetProgress::SpecPreflight { .. })).count(),
        1,
        "fallback must reuse spec-preflight instead of re-running preflight: {events_bad:?}"
    );
    let elab_starts: Vec<(usize, usize, usize)> = events_bad
        .iter()
        .filter_map(|e| match *e {
            TargetProgress::Elaborate { done, total, cached } if done == cached => {
                Some((done, total, cached))
            }
            _ => None,
        })
        .collect();
    assert!(
        elab_starts.iter().any(|&(done, total, cached)| done > 0 && done == cached && done < total),
        "retry Elaborate must start with reused non-Proof modules already counted: {elab_starts:?}"
    );
    let export_dir = tempfile::tempdir().unwrap();
    assert!(
        bad_checker.export_target_oleans_gated(export_dir.path(), false).unwrap(),
        "non-Proof artifacts must remain exportable on compile-Proof failure"
    );

    // 2. Backtracking tactic recovery (`first | ... | ...`): under
    //    `skipKernelTC=true`, branch 1 elaborates `decide +kernel` and fails in
    //    `"target-audit"`; in-place fallback re-elaborates ONLY `Proof` with
    //    `-Ddebug.skipKernelTC=false`, backtracks to branch 2, passes
    //    `"target-audit"`, emits `Toolchain`/`SpecPreflight` ONCE, and allows
    //    `export_target_oleans`.
    let f_backtrack = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := by\n  \
           first\n  \
           | have h : 1 = 2 := by decide +kernel\n    \
             cases h\n  \
           | exact And.intro rfl BitVec.and_self\n",
    );
    let mut bt_checker = f_backtrack.cargo_checker();
    let mut events_bt = Vec::new();
    let bt_report = bt_checker
        .run_target_with_progress_and_skip_kernel_tc_fallback(&f_backtrack.request, true, |ev| {
            events_bt.push(ev);
        })
        .unwrap();
    assert_eq!(bt_report["exactType"], true);
    assert_eq!(
        events_bt.iter().filter(|e| matches!(e, TargetProgress::Toolchain)).count(),
        1,
        "{events_bt:?}"
    );
    assert_eq!(
        events_bt.iter().filter(|e| matches!(e, TargetProgress::SpecPreflight { .. })).count(),
        1,
        "{events_bt:?}"
    );
    let bt_export_dir = tempfile::tempdir().unwrap();
    assert!(
        bt_checker.export_target_oleans(bt_export_dir.path()).unwrap(),
        "after fallback re-elaboration with skipKernelTC=false, export_target_oleans must succeed"
    );
}
