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

use serde::{Deserialize, Serialize};

use crate::core::digest::sha256_bytes;

use super::{
    discovery::ParsedSourceFile,
    isolate::{
        IsolatedFunction, IsolationTier, assemble_isolated_crate, assemble_probe_crate,
    },
    probe::{Counterexample, extract_mir_asserts_from_capture_json, probe_counterexamples},
    smt_bv::{SmtFunctionOutcome, run_smt_batch},
};

/// Final verification verdict for a single isolated user function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FunctionVerdict {
    /// Proven UB-free by Lean 4 (`AutoProve` + `con-ron` kernel replay) AND
    /// either zero MIR overflow/div-by-zero/bounds assertions under
    /// `-C overflow-checks=yes` OR formally proven overflow-free across all
    /// inputs by Lean 4 `bv_decide`.
    VerifiedStrict,
    /// Proven UB-free under wrapping semantics by Lean 4 (`con-ron` replay),
    /// has MIR overflow/div-by-zero assertions, and neither `bv_decide` nor
    /// boundary probing triggered a panic (recommend checking caller preconditions).
    VerifiedUbFreeOverflowRisk,
    /// Confirmed bug: either `-C overflow-checks=yes` boundary probing OR
    /// Lean 4 `bv_decide` SAT solving produced a concrete counterexample.
    RefutedBug,
    /// Successfully isolated & compiled into Anneal's scalar slice, but
    /// exceeded current automatic `AutoProve` coverage (e.g., unproven
    /// non-linear division guard).
    CapturedUnproven,
}

/// Complete verification outcome for one isolated function.
#[derive(Clone, Debug, Serialize, Deserialize)]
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub receipt_sha256: Option<String>,
    #[serde(default)]
    pub mir_receipt_unified: bool,
    pub mir_overflow_asserts: Vec<String>,
    #[serde(default)]
    pub smt_overflow_proven: bool,
    #[serde(default)]
    pub smt_postcond_proven: bool,
    #[serde(default)]
    pub from_cache: bool,
    pub counterexample: Option<Counterexample>,
    pub diagnostic: Option<String>,
}

/// Toolchain paths used by the batch verifier, SMT prover, and prober.
#[derive(Clone, Debug)]
pub struct ScanToolchain {
    pub cargo_anneal_bin: PathBuf,
    pub capture_bin: Option<PathBuf>,
    pub lean_bin: Option<PathBuf>,
    pub rustc_bin: PathBuf,
    pub sysroot: PathBuf,
    pub target_triple: String,
    pub enable_prober: bool,
    pub enable_smt: bool,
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
    // probing + Lean 4 `bv_decide` BitVec SMT pass once for all functions in this batch.
    let refs: Vec<&IsolatedFunction> = funcs.iter().collect();
    let mir_asserts = audit_overflow_asserts(&refs, tc);
    let mut counterexamples = if tc.enable_prober {
        probe_counterexamples(&refs, &mir_asserts, &tc.rustc_bin)
    } else {
        BTreeMap::new()
    };
    let smt_outcomes = run_smt_batch(&refs, &mir_asserts, tc);
    for (iso_name, smt) in &smt_outcomes {
        if let Some(cex) = &smt.counterexample {
            counterexamples
                .entry(iso_name.clone())
                .or_insert_with(|| cex.clone());
        }
    }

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
            &smt_outcomes,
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
            &smt_outcomes,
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
#[allow(clippy::too_many_arguments)]
fn verify_provable_batch(
    tag: &str,
    crate_name: &str,
    funcs: &[IsolatedFunction],
    tc: &ScanToolchain,
    mir_asserts: &BTreeMap<String, Vec<String>>,
    counterexamples: &BTreeMap<String, Counterexample>,
    smt_outcomes: &BTreeMap<String, SmtFunctionOutcome>,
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
                smt_outcomes,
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
                smt_outcomes,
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
                smt_outcomes,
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
                smt_outcomes,
                out,
            );
            verify_provable_batch(
                &format!("{tag}fb"),
                crate_name,
                &funcs[mid..],
                tc,
                mir_asserts,
                counterexamples,
                smt_outcomes,
                out,
            );
        } else {
            out.reports.push(build_unproven_report(
                &funcs[0],
                mir_asserts,
                counterexamples,
                smt_outcomes,
                diag,
            ));
        }
        return;
    }

    // Parse the emitted Receipt Schema v3 and bind its cryptographic SHA-256 digest.
    let receipt_bytes = fs::read(&receipt_path).ok();
    let receipt_sha256 = receipt_bytes.as_deref().map(sha256_bytes);
    let receipt_val: Option<serde_json::Value> = receipt_bytes
        .as_deref()
        .and_then(|b| serde_json::from_slice(b).ok());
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

    let mut unified_entries = Vec::new();
    for f in funcs {
        let asserts = mir_asserts
            .get(&f.isolated_name)
            .cloned()
            .unwrap_or_default();
        let smt = smt_outcomes.get(&f.isolated_name);
        let smt_overflow_proven = smt.is_some_and(|s| s.overflow_proven);
        let smt_postcond_proven = smt.is_some_and(|s| s.postcond_proven);
        let cex = counterexamples.get(&f.isolated_name).cloned();
        let verdict = if cex.is_some() {
            FunctionVerdict::RefutedBug
        } else if asserts.is_empty() || smt_overflow_proven {
            FunctionVerdict::VerifiedStrict
        } else {
            FunctionVerdict::VerifiedUbFreeOverflowRisk
        };
        let mir_receipt_unified =
            verdict == FunctionVerdict::VerifiedStrict && receipt_sha256.is_some();
        if mir_receipt_unified {
            unified_entries.push(serde_json::json!({
                "qual_name": f.orig_qual_name,
                "isolated_name": f.isolated_name,
                "mir_asserts": asserts,
                "smt_overflow_proven": smt_overflow_proven,
                "smt_postcond_proven": smt_postcond_proven,
                "receipt_sha256": receipt_sha256,
            }));
        }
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
            receipt_sha256: receipt_sha256.clone(),
            mir_receipt_unified,
            mir_overflow_asserts: asserts,
            smt_overflow_proven,
            smt_postcond_proven,
            from_cache: false,
            counterexample: cex,
            diagnostic: None,
        });
    }

    if let Some(ref rpath) = saved_receipt_path
        && !unified_entries.is_empty()
        && let Some(dir) = Path::new(rpath).parent()
    {
        let cert = serde_json::json!({
            "schema": "anneal-unified-mir-cert-v1",
            "receipt_sha256": receipt_sha256,
            "replayed_declarations": replayed_decls,
            "sandbox": sandbox,
            "certified_functions": unified_entries,
        });
        if let Ok(json) = serde_json::to_string_pretty(&cert) {
            let _ = fs::write(dir.join("unified_certificate.json"), json);
        }
    }
}

fn build_unproven_report(
    f: &IsolatedFunction,
    mir_asserts: &BTreeMap<String, Vec<String>>,
    counterexamples: &BTreeMap<String, Counterexample>,
    smt_outcomes: &BTreeMap<String, SmtFunctionOutcome>,
    diag: String,
) -> VerifiedFunctionReport {
    let asserts = mir_asserts
        .get(&f.isolated_name)
        .cloned()
        .unwrap_or_default();
    let smt = smt_outcomes.get(&f.isolated_name);
    let smt_overflow_proven = smt.is_some_and(|s| s.overflow_proven);
    let smt_postcond_proven = smt.is_some_and(|s| s.postcond_proven);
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
        receipt_sha256: None,
        mir_receipt_unified: false,
        mir_overflow_asserts: asserts,
        smt_overflow_proven,
        smt_postcond_proven,
        from_cache: false,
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
noncomputable def batchAllWellFormed (p : Program) : Prop :=\n\
  p.bodies.isEmpty = false ∧\n\
  ∀ (defId : DefId) (body : Body),\n\
    Trusted.MirSemantics.getElem? p.bodies defId = some body →\n\
    BodyStaticAdmitted p body = true ∧\n\
    ∀ (args : List Val),\n\
      ValidEntryArgs body args →\n\
      WellFormed (entryProgForBody p defId) { args := args }\n\
\n\
noncomputable def specs : Specs := ⟨fun _ _ => True, batchAllWellFormed⟩\n\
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
         \x20 have hAll : BodiesVerified Captured.program Spec.specs 0 Captured.program.bodies :=\n\
         \x20   ⟨{}⟩\n\
         \x20 have hBodies : ∀ defId body,\n\
         \x20     Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body →\n\
         \x20     BodyVerified Captured.program defId body (Spec.specs.safety body.identity) := by\n\
         \x20   intro defId body found\n\
         \x20   have hSub := bodiesVerified_getElem hAll defId body found\n\
         \x20   rw [Nat.zero_add] at hSub\n\
         \x20   exact hSub\n\
         \x20 refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hBodies, ?_⟩\n\
         \x20 refine ⟨rfl, ?_⟩\n\
         \x20 intro defId body found\n\
         \x20 have hV := hBodies defId body found\n\
         \x20 exact ⟨hV.2.1, fun args hValid => hV.2.2 args hValid (fun _ => True.intro)⟩\n\n\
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

/// Summary of Profile v2 (`SpecsV2`) starter scaffold generation & capture
/// readiness probing for `unsafe` / pointer / slice functions.
#[derive(Clone, Copy, Debug, Default)]
pub struct V2ScaffoldSummary {
    pub emitted: usize,
    pub capture_ready: usize,
}

/// Emit Profile v2 (`SpecsV2` + `Anneal.MirSymExec.V2`) starter verification
/// bundles for excluded `unsafe` functions into `<base_dir>/v2_scaffolds/`,
/// and certify `mir_profile_version == 2` capture readiness via
/// `anneal-rustc-capture` whenever a pure pointer/slice `lib.rs` can be staged.
pub fn emit_profile_v2_scaffolds(
    excluded: &[super::isolate::ExcludedFunction],
    files: &[ParsedSourceFile],
    tc: &ScanToolchain,
    base_dir: &Path,
) -> V2ScaffoldSummary {
    let v2_root = base_dir.join("v2_scaffolds");
    let mut summary = V2ScaffoldSummary::default();

    // Index discovered `unsafe` AST items by `(rel_path, qual_name)` for standalone staging.
    let mut fn_lookup: BTreeMap<(&str, &str), &super::discovery::DiscoveredFunction> =
        BTreeMap::new();
    for file in files {
        for f in &file.functions {
            fn_lookup.insert((file.rel_path.as_str(), f.qual_name.as_str()), f);
        }
    }

    for ex in excluded {
        if ex.reason != super::isolate::ExclusionReason::UnsafeCode {
            continue;
        }
        let safe_name: String = format!("{}_{}_{}", ex.crate_name, ex.line, ex.qual_name)
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        let dir = v2_root.join(&safe_name);
        let proof_dir = dir.join("proof");
        if fs::create_dir_all(&proof_dir).is_err() {
            continue;
        }

        // Attempt to stage a standalone `#![no_std]` `lib.rs` if the function is
        // a pure pointer/slice/scalar `unsafe fn`, then test `anneal-rustc-capture`
        // for `mir_profile_version == 2`.
        let mut capture_ready = false;
        let mut identity_name = ex.qual_name.clone();
        if let Some(df) = fn_lookup.get(&(ex.rel_path.as_str(), ex.qual_name.as_str()))
            && df.impl_type.is_none()
            && !df.has_generics
            && !df.is_async
        {
            let sig = &df.sig;
            let block = &df.block;
            let lib_src = format!(
                "#![no_std]\n#![allow(dead_code, unused_variables, clippy::all)]\n\n\
                 pub {} {}\n",
                quote::quote!(#sig),
                quote::quote!(#block)
            );
            let lib_path = dir.join("lib.rs");
            if fs::write(&lib_path, &lib_src).is_ok() {
                identity_name = df.bare_name.clone();
                if check_profile_v2_capture_ready(&lib_path, &safe_name, tc) {
                    capture_ready = true;
                    summary.capture_ready += 1;
                }
            }
        }

        let crate_ident: String = format!("v2_{safe_name}")
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
            .collect();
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
        if let Ok(req_json) = serde_json::to_string_pretty(&request) {
            let _ = fs::write(dir.join("request.json"), req_json);
        }

        let capture_note = if capture_ready {
            "-- CERTIFIED: `anneal-rustc-capture` emitted `mir_profile_version = 2` for `lib.rs`.\n"
        } else {
            "-- NOTE: `lib.rs` requires manual isolation of external types before Profile v2 capture.\n"
        };
        let spec_v2 = format!(
            "-- Profile v2 starter specification for {}:{} `{}`\n\
             {capture_note}\
             -- Fill in pointer/slice allocation bounds in `safetyPre` and postconditions in `targetPost`.\n\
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
             def targetPost (p : Program) : Prop :=\n\
             \x20 p.bodies.isEmpty = false ∧\n\
             \x20 ∀ (defId : DefId) (body : Body),\n\
             \x20   Trusted.MirSemantics.getElem? p.bodies defId = some body →\n\
             \x20   ∀ (q : Query), ValidEntryArgsV2 body q →\n\
             \x20     safetyPre body.identity q →\n\
             \x20     WellFormedV2 (entryProgForBody p defId) q\n\
             \n\
             def specs : SpecsV2 := ⟨safetyPre, targetPost⟩\n\
             \n\
             end Spec\n\
             \n\
             end\n",
            ex.rel_path, ex.line, ex.qual_name, identity_name
        );
        let proof_v2 = format!(
            "-- Profile v2 starter proof for {}:{} `{}`\n\
             {capture_note}\
             -- Discharge pointer/slice memory safety obligations using `Anneal.MirSymExec.V2`.\n\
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
             -- Run `cargo anneal verify --request request.json` after completing `verify`.\n\
             \n\
             end Proof\n",
            ex.rel_path, ex.line, ex.qual_name
        );
        if fs::write(proof_dir.join("Spec.lean"), spec_v2).is_ok()
            && fs::write(proof_dir.join("Proof.lean"), proof_v2).is_ok()
        {
            summary.emitted += 1;
        }
    }
    summary
}

fn check_profile_v2_capture_ready(lib_path: &Path, safe_name: &str, tc: &ScanToolchain) -> bool {
    let Some(capture_bin) = &tc.capture_bin else {
        return false;
    };
    let Ok(tmp) = tempfile::tempdir() else {
        return false;
    };
    let Some(src_dir) = lib_path.parent() else {
        return false;
    };
    let out_dir = tmp.path().join("out");
    let crate_ident: String = format!("v2_chk_{safe_name}")
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    let mut cmd = Command::new(capture_bin);
    cmd.env_clear()
        .env("PATH", "/usr/bin:/bin")
        .current_dir(src_dir)
        .arg("capture")
        .arg("--source-root")
        .arg(src_dir)
        .arg("--sysroot")
        .arg(&tc.sysroot)
        .arg("--out-dir")
        .arg(&out_dir)
        .arg("--crate-root")
        .arg(lib_path)
        .arg("--source-file")
        .arg(lib_path)
        .arg("--crate-name")
        .arg(&crate_ident)
        .arg("--edition")
        .arg("2024")
        .arg("--target")
        .arg(&tc.target_triple)
        .arg("--scope")
        .arg("crate");
    #[cfg(not(target_os = "macos"))]
    {
        cmd.env("LD_LIBRARY_PATH", tc.sysroot.join("lib"));
    }
    let Ok(output) = cmd.output() else {
        return false;
    };
    if !output.status.success() {
        return false;
    }
    let Ok(bytes) = fs::read(out_dir.join("capture.json")) else {
        return false;
    };
    let Ok(val) = serde_json::from_slice::<serde_json::Value>(&bytes) else {
        return false;
    };
    val.get("program")
        .and_then(|p| p.get("mir_profile_version"))
        .and_then(|v| v.as_u64())
        == Some(2)
}
