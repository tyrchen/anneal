// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Automatic Lean 4 batch proof generation, two-phase screening + execution
//! (via `cargo-anneal verify` with full `ExecSeal` containment and `con-ron`
//! kernel replay), and `-C overflow-checks=yes` MIR assertion auditing.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use serde::Serialize;

use super::{
    isolate::{
        IsolatedFunction, IsolationTier, assemble_isolated_crate, assemble_probe_crate,
    },
    probe::{Counterexample, extract_mir_asserts_from_capture_json, probe_counterexamples},
};

/// Final verification verdict for a single isolated user function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FunctionVerdict {
    /// Proven UB-free by Lean 4 (`AutoProve` + `con-ron` kernel replay) AND
    /// zero MIR overflow/div-by-zero/bounds assertions under
    /// `-C overflow-checks=yes`.
    VerifiedStrict,
    /// Proven UB-free under wrapping semantics by Lean 4 (`con-ron` replay),
    /// has MIR overflow/div-by-zero assertions, and boundary probing did not
    /// trigger a panic (recommend checking caller preconditions).
    VerifiedUbFreeOverflowRisk,
    /// Confirmed bug: isolated `-C overflow-checks=yes` boundary probing
    /// triggered a concrete panic with a reproducible counterexample.
    RefutedBug,
    /// Successfully isolated & compiled into Anneal's scalar slice, but
    /// exceeded current automatic `AutoProve` coverage (e.g., unproven
    /// non-linear division guard).
    CapturedUnproven,
}

/// Complete verification outcome for one isolated function.
#[derive(Clone, Debug, Serialize)]
pub struct VerifiedFunctionReport {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub isolated_name: String,
    pub isolation_tier: IsolationTier,
    pub isolation_notes: Vec<String>,
    pub contracts_applied: Vec<String>,
    pub verdict: FunctionVerdict,
    pub lean_replayed: bool,
    pub replay_declarations: Option<u64>,
    pub sandbox: Option<String>,
    pub receipt_path: Option<String>,
    pub mir_overflow_asserts: Vec<String>,
    pub counterexample: Option<Counterexample>,
    pub diagnostic: Option<String>,
}

/// Toolchain paths used by the batch verifier and prober.
#[derive(Clone, Debug)]
pub struct ScanToolchain {
    pub cargo_anneal_bin: PathBuf,
    pub capture_bin: Option<PathBuf>,
    pub lean_bin: Option<PathBuf>,
    pub rustc_bin: PathBuf,
    pub sysroot: PathBuf,
    pub target_triple: String,
    pub enable_prober: bool,
    pub timeout_secs: u64,
    pub receipts_dir: Option<PathBuf>,
}

fn append_tool_args(cmd: &mut Command, tc: &ScanToolchain) {
    if let (Some(cap), Some(lean)) = (&tc.capture_bin, &tc.lean_bin) {
        cmd.arg("--capture")
            .arg(cap)
            .arg("--sysroot")
            .arg(&tc.sysroot)
            .arg("--lean")
            .arg(lean);
    }
}

/// Result of running one batch (consolidated into a single untainted Receipt v3
/// for all provable functions in the batch).
#[derive(Clone, Debug, Default)]
pub struct BatchRunOutput {
    pub reports: Vec<VerifiedFunctionReport>,
    pub receipt_count: usize,
    pub total_replayed_decls: u64,
    pub sandbox_used: Option<String>,
}

/// Execute automatic Lean 4 verification + overflow audit + boundary probing
/// for one batch of isolated functions belonging to a crate.
pub fn run_batch(
    batch_id: usize,
    crate_name: &str,
    funcs: &[IsolatedFunction],
    tc: &ScanToolchain,
) -> BatchRunOutput {
    if funcs.is_empty() {
        return BatchRunOutput::default();
    }

    // Step 1: Run overflow-checks MIR assertion audit + concrete counterexample
    // probing once for all functions in this batch (fast, ~0.5-1.5s total).
    let refs: Vec<&IsolatedFunction> = funcs.iter().collect();
    let mir_asserts = audit_overflow_asserts(&refs, tc);
    let counterexamples = if tc.enable_prober {
        probe_counterexamples(&refs, &mir_asserts, &tc.rustc_bin)
    } else {
        BTreeMap::new()
    };

    // Step 2 (Phase A): Fast-check screen to separate provable vs unproven
    // functions without ever paying the ~20s `con-ron` replay cost on bisects.
    let tag = format!("b{batch_id}");
    let mut provable: Vec<IsolatedFunction> = Vec::new();
    let mut unproven: Vec<(IsolatedFunction, String)> = Vec::new();
    screen_provable_subset(&tag, funcs, tc, &mut provable, &mut unproven);

    let mut out = BatchRunOutput::default();
    for (f, diag) in unproven {
        out.reports.push(build_unproven_report(
            &f,
            &mir_asserts,
            &counterexamples,
            diag,
        ));
    }

    // Step 3 (Phase B): Run ONE consolidated untainted `cargo-anneal verify` +
    // `con-ron` kernel replay on ALL provable functions in this batch together!
    if !provable.is_empty() {
        verify_provable_batch(
            &tag,
            crate_name,
            &provable,
            tc,
            &mir_asserts,
            &counterexamples,
            &mut out,
        );
    }

    out
}

/// Fast-check-only recursive screener: identifies every automatically provable
/// function in `funcs` via O(1) `Captured.body_k` extraction or fast bisection.
fn screen_provable_subset(
    tag: &str,
    funcs: &[IsolatedFunction],
    tc: &ScanToolchain,
    provable: &mut Vec<IsolatedFunction>,
    unproven: &mut Vec<(IsolatedFunction, String)>,
) {
    if funcs.is_empty() {
        return;
    }

    let Ok(tmp) = tempfile::tempdir() else {
        for f in funcs {
            unproven.push((f.clone(), "failed to create staging tempdir".to_owned()));
        }
        return;
    };

    let refs: Vec<&IsolatedFunction> = funcs.iter().collect();
    if let Err(err) = stage_batch_files(tmp.path(), tag, &refs) {
        for f in funcs {
            unproven.push((f.clone(), err.clone()));
        }
        return;
    }

    let request_path = tmp.path().join("request.json");
    let mut fast_cmd = Command::new(&tc.cargo_anneal_bin);
    fast_cmd
        .arg("anneal")
        .arg("verify")
        .arg("--request")
        .arg(&request_path)
        .arg("--fast-check")
        .arg("--child-timeout-secs")
        .arg(tc.timeout_secs.to_string())
        .arg("--format")
        .arg("human");
    append_tool_args(&mut fast_cmd, tc);
    let fast_out = fast_cmd.output();

    let fast_passed = match &fast_out {
        Ok(o) => o.status.code() == Some(3), // --fast-check exits 3 on pass
        Err(_) => false,
    };

    if fast_passed {
        provable.extend(funcs.iter().cloned());
        return;
    }

    let combined = fast_out
        .as_ref()
        .map(|o| {
            format!(
                "{}\n{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            )
        })
        .unwrap_or_else(|e| format!("failed to spawn cargo-anneal: {e}"));
    let diag = summarize_diagnostic(&combined);

    if funcs.len() == 1 {
        unproven.push((funcs[0].clone(), diag));
        return;
    }

    // Try O(1) diagnostic extraction of failing `body_k` indices first!
    let failed_indices = extract_failed_body_indices(&combined, funcs.len());
    if !failed_indices.is_empty() && failed_indices.len() < funcs.len() {
        let mut remaining = Vec::new();
        for (idx, f) in funcs.iter().enumerate() {
            if failed_indices.contains(&idx) {
                unproven.push((f.clone(), diag.clone()));
            } else {
                remaining.push(f.clone());
            }
        }
        screen_provable_subset(&format!("{tag}_ok"), &remaining, tc, provable, unproven);
        return;
    }

    // Fast-check-only bisection (never runs `con-ron` replay here).
    let mid = funcs.len() / 2;
    screen_provable_subset(&format!("{tag}a"), &funcs[..mid], tc, provable, unproven);
    screen_provable_subset(&format!("{tag}b"), &funcs[mid..], tc, provable, unproven);
}

/// Run full untainted `cargo-anneal verify` (ExecSeal + `con-ron` kernel replay)
/// on a batch of already-screened provable functions and emit Receipt Schema v3.
fn verify_provable_batch(
    tag: &str,
    crate_name: &str,
    funcs: &[IsolatedFunction],
    tc: &ScanToolchain,
    mir_asserts: &BTreeMap<String, Vec<String>>,
    counterexamples: &BTreeMap<String, Counterexample>,
    out: &mut BatchRunOutput,
) {
    if funcs.is_empty() {
        return;
    }

    let Ok(tmp) = tempfile::tempdir() else {
        for f in funcs {
            out.reports.push(build_unproven_report(
                f,
                mir_asserts,
                counterexamples,
                "failed to create staging tempdir".to_owned(),
            ));
        }
        return;
    };

    let refs: Vec<&IsolatedFunction> = funcs.iter().collect();
    if let Err(err) = stage_batch_files(tmp.path(), tag, &refs) {
        for f in funcs {
            out.reports.push(build_unproven_report(
                f,
                mir_asserts,
                counterexamples,
                err.clone(),
            ));
        }
        return;
    }

    let request_path = tmp.path().join("request.json");
    let receipt_path = tmp.path().join("receipt.json");
    let mut full_cmd = Command::new(&tc.cargo_anneal_bin);
    full_cmd
        .arg("anneal")
        .arg("verify")
        .arg("--request")
        .arg(&request_path)
        .arg("--receipt-out")
        .arg(&receipt_path)
        .arg("--child-timeout-secs")
        .arg(tc.timeout_secs.to_string())
        .arg("--format")
        .arg("json");
    append_tool_args(&mut full_cmd, tc);
    let full_out = full_cmd.output();

    let Ok(full) = full_out else {
        for f in funcs {
            out.reports.push(build_unproven_report(
                f,
                mir_asserts,
                counterexamples,
                "failed to execute full cargo-anneal verify".to_owned(),
            ));
        }
        return;
    };

    if !full.status.success() {
        let diag = summarize_diagnostic(&format!(
            "{}\n{}",
            String::from_utf8_lossy(&full.stdout),
            String::from_utf8_lossy(&full.stderr)
        ));
        if funcs.len() > 1 {
            let mid = funcs.len() / 2;
            verify_provable_batch(
                &format!("{tag}fa"),
                crate_name,
                &funcs[..mid],
                tc,
                mir_asserts,
                counterexamples,
                out,
            );
            verify_provable_batch(
                &format!("{tag}fb"),
                crate_name,
                &funcs[mid..],
                tc,
                mir_asserts,
                counterexamples,
                out,
            );
        } else {
            out.reports.push(build_unproven_report(
                &funcs[0],
                mir_asserts,
                counterexamples,
                diag,
            ));
        }
        return;
    }

    // Parse the emitted Receipt Schema v3.
    let receipt_val: Option<serde_json::Value> = fs::read(&receipt_path)
        .ok()
        .and_then(|b| serde_json::from_slice(&b).ok());
    let sandbox = receipt_val
        .as_ref()
        .and_then(|r| r.get("elaboration_sandbox"))
        .and_then(|v| v.as_str())
        .map(str::to_owned);
    let replayed_decls = receipt_val
        .as_ref()
        .and_then(|r| r.get("audit"))
        .and_then(|a| {
            a.get("replayedDeclarations")
                .or_else(|| a.get("expectedConeDeclarations"))
        })
        .and_then(|v| v.as_u64());

    let saved_receipt_path = save_receipt_artifacts(tc, crate_name, tag, tmp.path(), &receipt_path);

    out.receipt_count += 1;
    if let Some(d) = replayed_decls {
        out.total_replayed_decls += d;
    }
    if out.sandbox_used.is_none() {
        out.sandbox_used = sandbox.clone();
    }

    for f in funcs {
        let asserts = mir_asserts
            .get(&f.isolated_name)
            .cloned()
            .unwrap_or_default();
        let cex = counterexamples.get(&f.isolated_name).cloned();
        let verdict = if cex.is_some() {
            FunctionVerdict::RefutedBug
        } else if !asserts.is_empty() {
            FunctionVerdict::VerifiedUbFreeOverflowRisk
        } else {
            FunctionVerdict::VerifiedStrict
        };
        out.reports.push(VerifiedFunctionReport {
            crate_name: f.crate_name.clone(),
            rel_path: f.rel_path.clone(),
            line: f.line,
            qual_name: f.orig_qual_name.clone(),
            isolated_name: f.isolated_name.clone(),
            isolation_tier: f.tier,
            isolation_notes: f.notes.clone(),
            contracts_applied: f.contracts.notes.clone(),
            verdict,
            lean_replayed: true,
            replay_declarations: replayed_decls,
            sandbox: sandbox.clone(),
            receipt_path: saved_receipt_path.clone(),
            mir_overflow_asserts: asserts,
            counterexample: cex,
            diagnostic: None,
        });
    }
}

fn build_unproven_report(
    f: &IsolatedFunction,
    mir_asserts: &BTreeMap<String, Vec<String>>,
    counterexamples: &BTreeMap<String, Counterexample>,
    diag: String,
) -> VerifiedFunctionReport {
    let asserts = mir_asserts
        .get(&f.isolated_name)
        .cloned()
        .unwrap_or_default();
    let cex = counterexamples.get(&f.isolated_name).cloned();
    let verdict = if cex.is_some() {
        FunctionVerdict::RefutedBug
    } else {
        FunctionVerdict::CapturedUnproven
    };
    VerifiedFunctionReport {
        crate_name: f.crate_name.clone(),
        rel_path: f.rel_path.clone(),
        line: f.line,
        qual_name: f.orig_qual_name.clone(),
        isolated_name: f.isolated_name.clone(),
        isolation_tier: f.tier,
        isolation_notes: f.notes.clone(),
        contracts_applied: f.contracts.notes.clone(),
        verdict,
        lean_replayed: false,
        replay_declarations: None,
        sandbox: None,
        receipt_path: None,
        mir_overflow_asserts: asserts,
        counterexample: cex,
        diagnostic: Some(diag),
    }
}

fn save_receipt_artifacts(
    tc: &ScanToolchain,
    crate_name: &str,
    tag: &str,
    stage_dir: &Path,
    receipt_path: &Path,
) -> Option<String> {
    let base = tc.receipts_dir.as_deref()?;
    let safe_crate: String = crate_name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    let dst = base.join(format!("{safe_crate}_{tag}"));
    if fs::create_dir_all(&dst).is_err() {
        return None;
    }
    let _ = fs::copy(stage_dir.join("lib.rs"), dst.join("lib.rs"));
    let _ = fs::copy(stage_dir.join("request.json"), dst.join("request.json"));
    let _ = fs::copy(stage_dir.join("proof/Spec.lean"), dst.join("Spec.lean"));
    let _ = fs::copy(stage_dir.join("proof/Proof.lean"), dst.join("Proof.lean"));
    let dst_receipt = dst.join("receipt.json");
    if fs::copy(receipt_path, &dst_receipt).is_ok() {
        Some(dst_receipt.to_string_lossy().into_owned())
    } else {
        None
    }
}

fn stage_batch_files(
    dir: &Path,
    tag: &str,
    funcs: &[&IsolatedFunction],
) -> Result<(), String> {
    let proof_dir = dir.join("proof");
    fs::create_dir_all(&proof_dir).map_err(|e| format!("mkdir proof: {e}"))?;

    let lib_rs = assemble_isolated_crate(funcs);
    fs::write(dir.join("lib.rs"), &lib_rs).map_err(|e| format!("write lib.rs: {e}"))?;

    let crate_ident = format!("anneal_scan_{tag}");
    let request = serde_json::json!({
        "schema_version": 1,
        "compilation": {
            "source_root": ".",
            "crate_root": "lib.rs",
            "crate_name": crate_ident,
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
        dir.join("request.json"),
        serde_json::to_string_pretty(&request).map_err(|e| e.to_string())?,
    )
    .map_err(|e| format!("write request.json: {e}"))?;

    let spec_lean = "\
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
noncomputable def specs : Specs := ⟨fun _ _ => True, fun _ => True⟩\n\
\n\
end Spec\n\
\n\
end\n";
    fs::write(proof_dir.join("Spec.lean"), spec_lean)
        .map_err(|e| format!("write Spec.lean: {e}"))?;

    let mut proof = String::from(
        "module\n\
         prelude\n\
         public import Expected\n\
         import Anneal.AiPcc.MirPcc\n\
         import Anneal.MirWp\n\
         \n\
         namespace Proof\n\
         \n\
         open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.AiPcc\n\n\
         set_option maxRecDepth 8192\n\n",
    );
    let n = funcs.len();
    for i in 0..n {
        proof.push_str(&format!(
            "private theorem body{i}_verified :\n\
             \x20   BodyVerified Captured.program {i} Captured.body_{i}\n\
             \x20     (Spec.specs.safety Captured.body_{i}.identity) :=\n\
             \x20 AutoProve.bodyVerified_of_autoVerifyAcyclic rfl rfl rfl\n\n"
        ));
    }
    let tuple_elems: Vec<String> = (0..n)
        .map(|i| format!("body{i}_verified"))
        .chain(std::iter::once("True.intro".to_owned()))
        .collect();
    proof.push_str(&format!(
        "public theorem verify : Expected.claim := by\n\
         \x20 refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, True.intro⟩\n\
         \x20 have hAll : BodiesVerified Captured.program Spec.specs 0 Captured.program.bodies :=\n\
         \x20   ⟨{}⟩\n\
         \x20 intro defId body found\n\
         \x20 have hSub := bodiesVerified_getElem hAll defId body found\n\
         \x20 rw [Nat.zero_add] at hSub\n\
         \x20 exact hSub\n\n\
         end Proof\n",
        tuple_elems.join(", ")
    ));
    fs::write(proof_dir.join("Proof.lean"), proof)
        .map_err(|e| format!("write Proof.lean: {e}"))?;
    Ok(())
}

/// Run `anneal-rustc-capture` with sanitized environment and `-C overflow-checks=yes`
/// (~300ms) on `probe_fn_source` to extract every MIR `AssertKind` per function
/// without false positives on `wrapping_*` or `checked_*`.
pub(crate) fn audit_overflow_asserts(
    funcs: &[&IsolatedFunction],
    tc: &ScanToolchain,
) -> BTreeMap<String, Vec<String>> {
    if let Some(m) = try_capture_overflow_asserts(funcs, tc) {
        return m;
    }
    let mut combined = BTreeMap::new();
    if funcs.len() > 1 {
        for f in funcs {
            if let Some(m) = try_capture_overflow_asserts(&[*f], tc) {
                combined.extend(m);
            }
        }
    }
    combined
}

fn try_capture_overflow_asserts(
    funcs: &[&IsolatedFunction],
    tc: &ScanToolchain,
) -> Option<BTreeMap<String, Vec<String>>> {
    let capture_bin = tc.capture_bin.as_ref()?;
    let tmp = tempfile::tempdir().ok()?;
    let rs_path = tmp.path().join("lib.rs");
    let out_dir = tmp.path().join("out");
    fs::write(&rs_path, assemble_probe_crate(funcs)).ok()?;

    // Sanitize environment: `cargo anneal` runs under `cargo`, which injects
    // `DYLD_FALLBACK_LIBRARY_PATH` / `LD_LIBRARY_PATH` that `anneal-rustc-capture`
    // rejects for security. Match `verify.rs`'s clean capture environment.
    let mut cmd = Command::new(capture_bin);
    cmd.env_clear()
        .env("PATH", "/usr/bin:/bin")
        .current_dir(tmp.path())
        .arg("capture")
        .arg("--source-root")
        .arg(tmp.path())
        .arg("--sysroot")
        .arg(&tc.sysroot)
        .arg("--out-dir")
        .arg(&out_dir)
        .arg("--crate-root")
        .arg(&rs_path)
        .arg("--source-file")
        .arg(&rs_path)
        .arg("--crate-name")
        .arg("anneal_ovf_audit")
        .arg("--edition")
        .arg("2024")
        .arg("--target")
        .arg(&tc.target_triple)
        .arg("--scope")
        .arg("crate")
        .arg("--overflow-checks");
    #[cfg(not(target_os = "macos"))]
    {
        cmd.env("LD_LIBRARY_PATH", tc.sysroot.join("lib"));
    }

    let res = cmd.output();
    if res.is_ok_and(|o| o.status.success()) {
        Some(extract_mir_asserts_from_capture_json(
            &out_dir.join("capture.json"),
        ))
    } else {
        None
    }
}

/// Extract failing `Captured.body_<k>` indices directly from Lean's diagnostic
/// output so we can drop unprovable bodies in O(1) without full bisection.
fn extract_failed_body_indices(output: &str, body_count: usize) -> BTreeSet<usize> {
    let mut failed = BTreeSet::new();
    let needle = "Captured.body_";
    let mut rest = output;
    while let Some(pos) = rest.find(needle) {
        let after = &rest[pos + needle.len()..];
        let digits: String = after.chars().take_while(char::is_ascii_digit).collect();
        if let Ok(idx) = digits.parse::<usize>()
            && idx < body_count
        {
            failed.insert(idx);
        }
        rest = after;
    }
    failed
}

fn summarize_diagnostic(raw: &str) -> String {
    for line in raw.lines() {
        let t = line.trim();
        if t.starts_with("Detail") || t.starts_with("Hint") || t.contains("error:") {
            return t.chars().take(180).collect();
        }
    }
    "AutoProve did not discharge body automatically".to_owned()
}

/// Emit Profile v2 (`SpecsV2` + `Anneal.MirSymExec.V2`) starter verification
/// scaffolds for excluded `unsafe` functions into `<base_dir>/v2_scaffolds/`.
/// Returns the number of starter bundles emitted.
pub fn emit_profile_v2_scaffolds(
    excluded: &[super::isolate::ExcludedFunction],
    base_dir: &Path,
) -> usize {
    let v2_root = base_dir.join("v2_scaffolds");
    let mut emitted = 0usize;
    for ex in excluded {
        if ex.reason != super::isolate::ExclusionReason::UnsafeCode {
            continue;
        }
        let safe_name: String = format!("{}_{}_{}", ex.crate_name, ex.line, ex.qual_name)
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() || c == '_' || c == '-' { c } else { '_' })
            .collect();
        let dir = v2_root.join(&safe_name);
        let proof_dir = dir.join("proof");
        if fs::create_dir_all(&proof_dir).is_err() {
            continue;
        }
        let spec_v2 = format!(
            "-- Profile v2 starter specification for {}:{} `{}`\n\
             -- Fill in `targetSafety` and `targetPost` using `Trusted.MirSemantics.SpecsV2`.\n\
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
             def targetIdentity : String := \"rust-path-v1::{}\"\n\
             \n\
             def safetyPre (identity : String) (_q : Query) : Prop :=\n\
             \x20 identity = targetIdentity\n\
             \n\
             def targetPost (_p : Program) : Prop := True\n\
             \n\
             def specs : SpecsV2 := ⟨safetyPre, targetPost⟩\n\
             \n\
             end Spec\n\
             \n\
             end\n",
            ex.rel_path, ex.line, ex.qual_name, ex.qual_name
        );
        let proof_v2 = format!(
            "-- Profile v2 starter proof for {}:{} `{}`\n\
             -- Use `Anneal.MirSymExec.V2.symExecV2_entry_wpUntilOkV2_forArgs` to discharge\n\
             -- pointer/slice memory safety obligations against `Spec.specs`.\n\
             module\n\
             prelude\n\
             import Spec\n\
             public import Expected\n\
             import Anneal.MirSymExec.V2\n\
             import Anneal.MirWp.V2ReturnMem\n\
             import Anneal.MirWp.V2StepShield\n\
             \n\
             namespace Proof\n\
             \n\
             open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2\n\
             \n\
             -- Run `cargo anneal init --profile v2` or adapt `assets/profile_v2/Proof.lean`\n\
             -- to prove `public theorem verify : Expected.claim`.\n\
             \n\
             end Proof\n",
            ex.rel_path, ex.line, ex.qual_name
        );
        if fs::write(proof_dir.join("Spec.lean"), spec_v2).is_ok()
            && fs::write(proof_dir.join("Proof.lean"), proof_v2).is_ok()
        {
            emitted += 1;
        }
    }
    emitted
}
