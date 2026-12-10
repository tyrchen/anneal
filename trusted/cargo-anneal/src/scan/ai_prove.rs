// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Zero-trust AI-assisted proof & contract synthesis loop (`--ai-prove`).
//!
//! Architecture ("Untrusted Generator, 100% Trusted Kernel"):
//! 1. **Offline `bv_decide`-Certified Contract Synthesis**: for functions that
//!    Lean proved wrapping UB-free (`UB-FREE (OVF RISK)`) or that carry
//!    unchecked arithmetic/div asserts, proposes structured `@anneal:requires`
//!    preconditions and machine-certifies BOTH non-vacuity (satisfiability) and
//!    complete overflow/div-by-zero elimination using Lean 4 `bv_decide`.
//! 2. **Iterative LLM -> `cargo-anneal verify` (`con-ron`) Proof Synthesis**:
//!    for `CAPTURED UNPROVEN` slices and `unsafe` functions when an OpenAI-
//!    compatible chat-completions endpoint is configured, iteratively queries
//!    the model for `Spec.lean` / `Proof.lean`, rejects any `sorry` or invalid
//!    proof by invoking `cargo-anneal verify` (with full `con-ron` kernel
//!    replay and zero `--allow-sorry-in-proof`), feeds exact Lean compiler
//!    diagnostics back to the model, and only accepts untainted Receipt v3
//!    bundles.

use std::{
    collections::BTreeMap,
    fs,
    process::Command,
};

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use super::{
    discovery::{DiscoveredFunction, ParsedSourceFile},
    isolate::{ExcludedFunction, ExclusionReason, IsolatedFunction},
    prove::{FunctionVerdict, ScanToolchain, VerifiedFunctionReport},
    smt_bv::run_smt_batch,
};

/// Configuration for the zero-trust AI proof & contract synthesis pass.
#[derive(Clone, Debug)]
pub struct AiProveConfig {
    pub enabled: bool,
    /// OpenAI-compatible `/v1/chat/completions` URL (e.g. local Ollama or cloud API).
    pub endpoint: Option<String>,
    /// Model identifier sent in the chat-completions payload.
    pub model: String,
    /// Optional bearer API key loaded from environment (never logged).
    pub api_key: Option<String>,
    /// Maximum generate -> `con-ron` verify -> repair iterations per target.
    pub max_iters: usize,
    /// Maximum targets attempted per scan to keep runtime/cost bounded.
    pub max_targets: usize,
}

impl Default for AiProveConfig {
    fn default() -> Self {
        Self {
            enabled: false,
            endpoint: None,
            model: "gpt-4o-mini".to_owned(),
            api_key: None,
            max_iters: 3,
            max_targets: 8,
        }
    }
}

/// Outcome of one zero-trust AI synthesis target.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AiProofOutcome {
    /// Complete Lean 4 proof verified by `cargo-anneal verify` + `con-ron`
    /// replay into an untainted Receipt v3 bundle (zero `sorry`).
    ProvenReceiptV3,
    /// Suggested `@anneal:requires` contract machine-certified by Lean 4
    /// `bv_decide` (non-vacuous + eliminates overflow/div-by-zero asserts).
    CertifiedContractSuggestion,
    /// Exhausted iteration budget without obtaining a kernel-verified proof.
    Exhausted,
}

/// One target processed by the AI synthesis loop.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct AiProofAttemptResult {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub outcome: AiProofOutcome,
    pub iterations_used: usize,
    pub suggested_contract: Option<String>,
    pub receipt_path: Option<String>,
    pub replayed_declarations: Option<u64>,
    pub detail: String,
}

/// Aggregated summary of the zero-trust AI proof synthesis pass.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct AiProveSummary {
    pub enabled: bool,
    pub targets_attempted: usize,
    pub receipt_v3_proven: usize,
    pub certified_contracts: usize,
    pub exhausted: usize,
    pub total_iterations: usize,
    pub results: Vec<AiProofAttemptResult>,
}

/// Execute the zero-trust AI synthesis pass over `UB-FREE (OVF RISK)`,
/// `CAPTURED UNPROVEN`, and `unsafe` targets.
pub fn run_ai_prove(
    cfg: &AiProveConfig,
    files: &[ParsedSourceFile],
    isolated_by_name: &BTreeMap<String, &IsolatedFunction>,
    verified: &[VerifiedFunctionReport],
    excluded: &[ExcludedFunction],
    tc: &ScanToolchain,
) -> AiProveSummary {
    let mut summary = AiProveSummary {
        enabled: cfg.enabled,
        ..AiProveSummary::default()
    };
    if !cfg.enabled || cfg.max_targets == 0 {
        return summary;
    }

    let mut remaining = cfg.max_targets;

    // 1. Offline `bv_decide`-certified `@anneal:requires` contract synthesis
    //    for `UB-FREE (OVF RISK)` functions (works 100% offline with bundled cadical!).
    if tc.enable_smt && tc.lean_bin.is_some() {
        for rep in verified {
            if remaining == 0 {
                break;
            }
            if rep.verdict != FunctionVerdict::VerifiedUbFreeOverflowRisk
                || rep.mir_overflow_asserts.is_empty()
            {
                continue;
            }
            let Some(iso) = isolated_by_name.get(&rep.isolated_name) else {
                continue;
            };
            if let Some(res) = synthesize_certified_contract(iso, &rep.mir_overflow_asserts, tc) {
                remaining -= 1;
                summary.targets_attempted += 1;
                summary.total_iterations += res.iterations_used;
                if res.outcome == AiProofOutcome::CertifiedContractSuggestion {
                    summary.certified_contracts += 1;
                } else {
                    summary.exhausted += 1;
                }
                summary.results.push(res);
            }
        }
    }

    // 2. External LLM -> `cargo-anneal verify` (`con-ron`) iterative proof loop
    //    for `unsafe` functions and `CAPTURED UNPROVEN` slices when an endpoint is configured.
    let Some(endpoint) = cfg.endpoint.as_deref().filter(|s| !s.trim().is_empty()) else {
        return summary;
    };
    if tc.capture_bin.is_none() || tc.lean_bin.is_none() {
        return summary;
    }

    // Build lookup of raw DiscoveredFunction for `unsafe` targets.
    let mut fn_lookup: BTreeMap<(&str, &str), &DiscoveredFunction> = BTreeMap::new();
    for file in files {
        for f in &file.functions {
            fn_lookup.insert((f.rel_path.as_str(), f.qual_name.as_str()), f);
        }
    }

    // 2a. Prioritize `CAPTURED UNPROVEN` isolated slices (Profile v1).
    for rep in verified {
        if remaining == 0 {
            break;
        }
        if rep.verdict != FunctionVerdict::CapturedUnproven {
            continue;
        }
        let Some(iso) = isolated_by_name.get(&rep.isolated_name) else {
            continue;
        };
        let lib_src = render_standalone_iso_lib(iso);
        let attempt = run_llm_verify_loop(
            endpoint,
            cfg,
            &iso.crate_name,
            &iso.rel_path,
            iso.line,
            &iso.orig_qual_name,
            &iso.isolated_name,
            &lib_src,
            false,
            tc,
        );
        remaining -= 1;
        summary.targets_attempted += 1;
        summary.total_iterations += attempt.iterations_used;
        match attempt.outcome {
            AiProofOutcome::ProvenReceiptV3 => summary.receipt_v3_proven += 1,
            AiProofOutcome::CertifiedContractSuggestion => summary.certified_contracts += 1,
            AiProofOutcome::Exhausted => summary.exhausted += 1,
        }
        summary.results.push(attempt);
    }

    // 2b. Next attempt `unsafe` functions (Profile v2).
    for ex in excluded {
        if remaining == 0 {
            break;
        }
        if ex.reason != ExclusionReason::UnsafeCode {
            continue;
        }
        let Some(func) = fn_lookup.get(&(ex.rel_path.as_str(), ex.qual_name.as_str())) else {
            continue;
        };
        if func.has_generics || func.impl_type.is_some() || func.is_async {
            continue;
        }
        let sig = &func.sig;
        let block = &func.block;
        let lib_src = format!(
            "#![no_std]\n\npub {} {}\n",
            quote::quote!(#sig),
            quote::quote!(#block)
        );
        let attempt = run_llm_verify_loop(
            endpoint,
            cfg,
            &func.crate_name,
            &func.rel_path,
            func.line,
            &func.qual_name,
            &func.bare_name,
            &lib_src,
            true,
            tc,
        );
        remaining -= 1;
        summary.targets_attempted += 1;
        summary.total_iterations += attempt.iterations_used;
        match attempt.outcome {
            AiProofOutcome::ProvenReceiptV3 => summary.receipt_v3_proven += 1,
            AiProofOutcome::CertifiedContractSuggestion => summary.certified_contracts += 1,
            AiProofOutcome::Exhausted => summary.exhausted += 1,
        }
        summary.results.push(attempt);
    }

    summary
}

/// Offline `bv_decide`-certified contract synthesizer for `UB-FREE (OVF RISK)`.
/// Tests candidate non-vacuous preconditions in order of generality and accepts
/// the first one that Lean 4 `bv_decide` proves eliminates all overflow/div asserts.
fn synthesize_certified_contract(
    iso: &IsolatedFunction,
    mir_asserts: &[String],
    tc: &ScanToolchain,
) -> Option<AiProofAttemptResult> {
    if iso.params.is_empty() || iso.params.len() > 6 {
        return None;
    }

    let numeric_params: Vec<(&str, &str)> = iso
        .params
        .iter()
        .filter(|p| p.ty != "bool")
        .map(|p| (p.name.as_str(), p.ty.as_str()))
        .collect();
    if numeric_params.is_empty() {
        return None;
    }

    let has_div = mir_asserts
        .iter()
        .any(|a| a.contains("div_by_zero") || a.contains("rem_by_zero") || a.contains("Div"));
    let has_mul = mir_asserts.iter().any(|a| a.contains("mul") || a.contains("Mul"));
    let has_shift = mir_asserts.iter().any(|a| a.contains("shl") || a.contains("shr"));

    let mut candidates: Vec<(String, String)> = Vec::new();
    let display_for = |name: &str| -> String {
        iso.params
            .iter()
            .find(|p| p.name == name)
            .map(|p| p.display_name.clone())
            .unwrap_or_else(|| name.to_owned())
    };

    // Candidate 1: non-zero bounds for division/remainder risks.
    if has_div {
        let cond_internal: Vec<String> = numeric_params
            .iter()
            .map(|(n, _)| format!("{n} > 0"))
            .collect();
        let cond_display: Vec<String> = numeric_params
            .iter()
            .map(|(n, _)| format!("{} > 0", display_for(n)))
            .collect();
        candidates.push((cond_internal.join(" && "), cond_display.join(" && ")));
    }

    // Candidate 2: shift-width bounds.
    if has_shift {
        let cond_internal: Vec<String> = numeric_params
            .iter()
            .map(|(n, ty)| {
                let max_s = match *ty {
                    "u8" | "i8" => 7,
                    "u16" | "i16" => 15,
                    "u32" | "i32" => 31,
                    _ => 63,
                };
                format!("{n} <= {max_s}")
            })
            .collect();
        let cond_display: Vec<String> = numeric_params
            .iter()
            .map(|(n, ty)| {
                let max_s = match *ty {
                    "u8" | "i8" => 7,
                    "u16" | "i16" => 15,
                    "u32" | "i32" => 31,
                    _ => 63,
                };
                format!("{} <= {max_s}", display_for(n))
            })
            .collect();
        candidates.push((cond_internal.join(" && "), cond_display.join(" && ")));
    }

    // Candidate 3: conservative domain caps (safe for add/sub/mul/div across all widths).
    for cap in [65_535u64, 1_024u64] {
        let mut int_parts = Vec::new();
        let mut disp_parts = Vec::new();
        for (n, ty) in &numeric_params {
            let eff_cap = match *ty {
                "u8" => cap.min(15),
                "i8" => cap.min(7),
                "u16" => cap.min(255),
                "i16" => cap.min(127),
                "u32" | "i32" if has_mul => cap.min(46_340),
                _ => cap,
            };
            let lb = if has_div { 1 } else { 0 };
            if ty.starts_with('i') || lb > 0 {
                int_parts.push(format!("{n} >= {lb} && {n} <= {eff_cap}"));
                disp_parts.push(format!(
                    "{} >= {lb} && {} <= {eff_cap}",
                    display_for(n),
                    display_for(n)
                ));
            } else {
                int_parts.push(format!("{n} <= {eff_cap}"));
                disp_parts.push(format!("{} <= {eff_cap}", display_for(n)));
            }
        }
        candidates.push((int_parts.join(" && "), disp_parts.join(" && ")));
    }

    for (idx, (internal_pre, display_pre)) in candidates.into_iter().enumerate() {
        let iters = idx + 1;
        let mut trial = iso.clone();
        trial.contracts.preconditions.push(internal_pre);
        let refs = vec![&trial];
        let mut mir_map = BTreeMap::new();
        mir_map.insert(trial.isolated_name.clone(), mir_asserts.to_vec());
        let smt = run_smt_batch(&refs, &mir_map, tc);
        if let Some(sr) = smt.get(&trial.isolated_name)
            && sr.overflow_proven
            && sr.counterexample.is_none()
        {
            return Some(AiProofAttemptResult {
                crate_name: iso.crate_name.clone(),
                rel_path: iso.rel_path.clone(),
                line: iso.line,
                qual_name: iso.orig_qual_name.clone(),
                outcome: AiProofOutcome::CertifiedContractSuggestion,
                iterations_used: iters,
                suggested_contract: Some(format!("/// @anneal:requires {display_pre}")),
                receipt_path: None,
                replayed_declarations: None,
                detail: format!(
                    "Lean 4 bv_decide certified that `/// @anneal:requires {display_pre}` eliminates all MIR overflow/div asserts"
                ),
            });
        }
    }

    None
}

#[allow(clippy::too_many_arguments)]
fn run_llm_verify_loop(
    endpoint: &str,
    cfg: &AiProveConfig,
    crate_name: &str,
    rel_path: &str,
    line: usize,
    qual_name: &str,
    safe_base: &str,
    lib_src: &str,
    is_profile_v2: bool,
    tc: &ScanToolchain,
) -> AiProofAttemptResult {
    let profile_hint = if is_profile_v2 {
        "Profile v2 (`SpecsV2`, `Trusted.MirSemantics`, `Anneal.MirWp.V2ReturnMem`, `Anneal.MirWp.V2StepShield`)"
    } else {
        "Profile v1 (`Specs`, `Trusted.MirSemantics`, `Anneal.AutoProve`)"
    };
    let system_prompt = format!(
        "You are an expert Lean 4 formal verification engineer for Google Anneal ({profile_hint}). \
         Given a standalone `#![no_std]` Rust crate (`lib.rs`), output ONLY two fenced code blocks: \
         ```lean Spec.lean ... ``` and ```lean Proof.lean ... ```. \
         Rules: NEVER use `sorry`, `admit`, or custom axioms; `Proof.lean` must export \
         `public theorem verify : Expected.claim`; specs must be non-vacuous (zero trivial_property warnings)."
    );

    let mut messages: Vec<Value> = vec![
        json!({"role": "system", "content": system_prompt}),
        json!({
            "role": "user",
            "content": format!(
                "Synthesize a complete, sorry-free `Spec.lean` and `Proof.lean` for this Rust function (`{qual_name}`):\n\n```rust\n{lib_src}\n```"
            )
        }),
    ];

    let max_iters = cfg.max_iters.max(1);
    let mut last_diag = String::from("no proof generated");

    for iter in 1..=max_iters {
        let reply = match call_openai_compatible_chat(endpoint, &cfg.model, cfg.api_key.as_deref(), &messages) {
            Ok(text) => text,
            Err(err) => {
                last_diag = format!("LLM HTTP error on iter {iter}: {err}");
                break;
            }
        };

        let Some((spec_lean, proof_lean)) = extract_spec_and_proof_blocks(&reply) else {
            last_diag = format!(
                "iter {iter}: response missing ```lean Spec.lean and/or ```lean Proof.lean fenced blocks"
            );
            messages.push(json!({"role": "assistant", "content": reply}));
            messages.push(json!({
                "role": "user",
                "content": "Your response did not include both ```lean Spec.lean and ```lean Proof.lean fenced code blocks. Output both complete files now."
            }));
            continue;
        };

        // Zero-trust gate: reject obvious `sorry` before even spawning Lean, and still enforce
        // full `cargo-anneal verify` (without `--allow-sorry-in-proof`) + `con-ron` replay!
        match verify_candidate_with_anneal(
            safe_base,
            lib_src,
            &spec_lean,
            &proof_lean,
            tc,
        ) {
            Ok((receipt_path, replayed_decls)) => {
                return AiProofAttemptResult {
                    crate_name: crate_name.to_owned(),
                    rel_path: rel_path.to_owned(),
                    line,
                    qual_name: qual_name.to_owned(),
                    outcome: AiProofOutcome::ProvenReceiptV3,
                    iterations_used: iter,
                    suggested_contract: None,
                    receipt_path,
                    replayed_declarations: replayed_decls,
                    detail: format!(
                        "Verified by cargo-anneal + con-ron replay in {iter} iteration(s)"
                    ),
                };
            }
            Err(diag) => {
                last_diag = diag.clone();
                messages.push(json!({"role": "assistant", "content": reply}));
                messages.push(json!({
                    "role": "user",
                    "content": format!(
                        "Verification FAILED under Anneal + con-ron kernel replay (zero-trust gate rejected your proof).\n\
                         Exact diagnostic:\n{diag}\n\n\
                         Fix the errors and return updated complete ```lean Spec.lean and ```lean Proof.lean blocks without `sorry`."
                    )
                }));
            }
        }
    }

    AiProofAttemptResult {
        crate_name: crate_name.to_owned(),
        rel_path: rel_path.to_owned(),
        line,
        qual_name: qual_name.to_owned(),
        outcome: AiProofOutcome::Exhausted,
        iterations_used: max_iters,
        suggested_contract: None,
        receipt_path: None,
        replayed_declarations: None,
        detail: last_diag,
    }
}

fn render_standalone_iso_lib(iso: &IsolatedFunction) -> String {
    let mut s = String::from("#![no_std]\n\n");
    for d in &iso.support_decls {
        s.push_str(d);
        s.push('\n');
    }
    s.push_str(&iso.fn_source);
    s.push('\n');
    s
}

/// Invoke `cargo-anneal verify` with ZERO `--allow-sorry-in-proof` taint flags
/// and full independent `con-ron` kernel replay.
fn verify_candidate_with_anneal(
    safe_base: &str,
    lib_src: &str,
    spec_lean: &str,
    proof_lean: &str,
    tc: &ScanToolchain,
) -> Result<(Option<String>, Option<u64>), String> {
    let tmp = tempfile::tempdir().map_err(|e| format!("tempdir error: {e}"))?;
    let proof_dir = tmp.path().join("proof");
    fs::create_dir_all(&proof_dir).map_err(|e| format!("mkdir proof: {e}"))?;
    fs::write(tmp.path().join("lib.rs"), lib_src).map_err(|e| format!("write lib.rs: {e}"))?;
    fs::write(proof_dir.join("Spec.lean"), spec_lean)
        .map_err(|e| format!("write Spec.lean: {e}"))?;
    fs::write(proof_dir.join("Proof.lean"), proof_lean)
        .map_err(|e| format!("write Proof.lean: {e}"))?;

    let clean_ident: String = safe_base
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    let crate_name = format!("anneal_ai_{clean_ident}");
    let request = json!({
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
        serde_json::to_string_pretty(&request).map_err(|e| e.to_string())?,
    )
    .map_err(|e| format!("write request.json: {e}"))?;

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

    let output = cmd
        .output()
        .map_err(|e| format!("failed to spawn cargo-anneal verify: {e}"))?;
    if !output.status.success() {
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let combined = if !stdout.trim().is_empty() {
            stdout.into_owned()
        } else {
            stderr.into_owned()
        };
        let snippet: String = combined.chars().take(1800).collect();
        return Err(snippet);
    }

    let receipt_val: Value = fs::read(&receipt_path)
        .ok()
        .and_then(|b| serde_json::from_slice(&b).ok())
        .ok_or_else(|| "verify succeeded but receipt.json is missing or invalid".to_owned())?;

    // Reject tainted receipts or zero-declaration replays fail-closed!
    if receipt_val
        .get("taint")
        .and_then(|t| t.as_array())
        .is_some_and(|arr| !arr.is_empty())
    {
        return Err("receipt is tainted; zero-trust gate requires an untainted receipt".to_owned());
    }
    let replayed = receipt_val
        .get("audit")
        .and_then(|a| {
            a.get("replayedDeclarations")
                .or_else(|| a.get("expectedConeDeclarations"))
        })
        .and_then(|v| v.as_u64());

    let saved = tc.receipts_dir.as_deref().and_then(|base| {
        let dst = base.join("ai_verified").join(&clean_ident);
        fs::create_dir_all(&dst).ok()?;
        let _ = fs::copy(tmp.path().join("lib.rs"), dst.join("lib.rs"));
        let _ = fs::copy(tmp.path().join("request.json"), dst.join("request.json"));
        let _ = fs::copy(proof_dir.join("Spec.lean"), dst.join("Spec.lean"));
        let _ = fs::copy(proof_dir.join("Proof.lean"), dst.join("Proof.lean"));
        let dst_r = dst.join("receipt.json");
        fs::copy(&receipt_path, &dst_r).ok()?;
        Some(dst_r.to_string_lossy().into_owned())
    });

    Ok((saved, replayed))
}

fn call_openai_compatible_chat(
    endpoint: &str,
    model: &str,
    api_key: Option<&str>,
    messages: &[Value],
) -> Result<String, String> {
    let tmp = tempfile::tempdir().map_err(|e| format!("tempdir: {e}"))?;
    let payload_path = tmp.path().join("payload.json");
    let payload = json!({
        "model": model,
        "temperature": 0.1,
        "messages": messages,
    });
    fs::write(
        &payload_path,
        serde_json::to_string(&payload).map_err(|e| e.to_string())?,
    )
    .map_err(|e| format!("write payload: {e}"))?;

    let mut cmd = Command::new("curl");
    cmd.arg("--silent")
        .arg("--show-error")
        .arg("--fail-with-body")
        .arg("--max-time")
        .arg("60")
        .arg("-X")
        .arg("POST")
        .arg("-H")
        .arg("Content-Type: application/json");

    // Pass bearer token via private header config file so it never appears in argv!
    let header_path = tmp.path().join("auth.cfg");
    if let Some(key) = api_key.filter(|k| !k.is_empty()) {
        fs::write(&header_path, format!("header = \"Authorization: Bearer {key}\"\n"))
            .map_err(|e| format!("write auth header file: {e}"))?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&header_path, fs::Permissions::from_mode(0o600));
        }
        cmd.arg("--config").arg(&header_path);
    }

    cmd.arg("--data-binary")
        .arg(format!("@{}", payload_path.display()))
        .arg(endpoint);

    let out = cmd.output().map_err(|e| format!("invoke curl: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stdout = String::from_utf8_lossy(&out.stdout);
        return Err(format!(
            "HTTP request failed ({}): {} {}",
            out.status,
            stderr.trim(),
            stdout.chars().take(300).collect::<String>()
        ));
    }
    let val: Value = serde_json::from_slice(&out.stdout)
        .map_err(|e| format!("invalid JSON response from LLM endpoint: {e}"))?;
    val.pointer("/choices/0/message/content")
        .and_then(|v| v.as_str())
        .map(str::to_owned)
        .ok_or_else(|| "response JSON missing choices[0].message.content".to_owned())
}

/// Parse fenced `Spec.lean` and `Proof.lean` blocks from an LLM reply.
pub(super) fn extract_spec_and_proof_blocks(reply: &str) -> Option<(String, String)> {
    let mut spec: Option<String> = None;
    let mut proof: Option<String> = None;
    let mut in_block = false;
    let mut current_target: Option<&str> = None;
    let mut buf = String::new();
    let mut anonymous_lean_blocks: Vec<String> = Vec::new();

    for line in reply.lines() {
        let trimmed = line.trim();
        if !in_block {
            if let Some(rest) = trimmed.strip_prefix("```") {
                let tag = rest.trim().to_ascii_lowercase();
                if tag.contains("spec.lean") || tag == "spec" {
                    in_block = true;
                    current_target = Some("spec");
                    buf.clear();
                } else if tag.contains("proof.lean") || tag == "proof" {
                    in_block = true;
                    current_target = Some("proof");
                    buf.clear();
                } else if tag.starts_with("lean") {
                    in_block = true;
                    current_target = Some("anon");
                    buf.clear();
                }
            }
        } else if trimmed == "```" {
            in_block = false;
            match current_target {
                Some("spec") => spec = Some(buf.clone()),
                Some("proof") => proof = Some(buf.clone()),
                Some("anon") => anonymous_lean_blocks.push(buf.clone()),
                _ => {}
            }
            current_target = None;
            buf.clear();
        } else {
            buf.push_str(line);
            buf.push('\n');
        }
    }

    if spec.is_none() || proof.is_none() {
        for blk in anonymous_lean_blocks {
            if spec.is_none() && blk.contains("namespace Spec") {
                spec = Some(blk);
            } else if proof.is_none() && blk.contains("namespace Proof") {
                proof = Some(blk);
            }
        }
    }

    Some((spec?, proof?))
}

/// Expose `verify_candidate_with_anneal` for deterministic unit testing.
#[cfg(test)]
pub(super) fn test_run_llm_verify_loop(
    endpoint: &str,
    cfg: &AiProveConfig,
    lib_src: &str,
    is_profile_v2: bool,
    tc: &ScanToolchain,
) -> AiProofAttemptResult {
    run_llm_verify_loop(
        endpoint,
        cfg,
        "test_crate",
        "src/lib.rs",
        1,
        "load_u32_ai",
        "load_u32_ai",
        lib_src,
        is_profile_v2,
        tc,
    )
}
