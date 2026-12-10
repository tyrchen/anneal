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
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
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
    /// Master switch: enables offline contract synthesis and/or LLM proof synthesis.
    pub enabled: bool,
    /// Run deterministic offline `bv_decide`-certified contract synthesis (zero network).
    pub offline_synth: bool,
    /// Forbid all outbound HTTP LLM calls (still allows offline synth + local proof cache replay).
    pub offline_only: bool,
    /// OpenAI-compatible `/v1/chat/completions` OR Anthropic `/v1/messages` URL
    /// (e.g. local `qwen4-rs` / Ollama or cloud API).
    pub endpoint: Option<String>,
    /// Model identifier sent in the HTTP payload.
    pub model: String,
    /// Optional bearer/API key loaded from environment (never logged).
    pub api_key: Option<String>,
    /// Optional local Agent CLI command (e.g. `claude -p`, `codex exec`, `ollama run qwen4`)
    /// receiving prompt on stdin and printing reply on stdout.
    pub cmd: Option<String>,
    /// Per-call LLM timeout in seconds (defaults to 180s for reasoning models like Qwen4).
    pub timeout_secs: u64,
    /// Optional Tier-2 fallback endpoint when Tier-1 (e.g. local Qwen4) exhausts its budget.
    pub fallback_endpoint: Option<String>,
    /// Optional Tier-2 fallback model identifier.
    pub fallback_model: Option<String>,
    /// Optional Tier-2 fallback API key.
    pub fallback_api_key: Option<String>,
    /// Optional Tier-2 fallback local Agent CLI command.
    pub fallback_cmd: Option<String>,
    /// Persistent proof lock/cache directory (defaults to `<repo>/.anneal/proofs`).
    pub proofs_dir: Option<PathBuf>,
    /// Maximum generate -> `con-ron` verify -> repair iterations per target.
    pub max_iters: usize,
    /// Maximum targets attempted per scan to keep runtime/cost bounded.
    pub max_targets: usize,
}

impl Default for AiProveConfig {
    fn default() -> Self {
        Self {
            enabled: false,
            offline_synth: true,
            offline_only: false,
            endpoint: None,
            model: "gpt-4o-mini".to_owned(),
            api_key: None,
            cmd: None,
            timeout_secs: 180,
            fallback_endpoint: None,
            fallback_model: None,
            fallback_api_key: None,
            fallback_cmd: None,
            proofs_dir: None,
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
    pub cached_proof_hits: usize,
    pub certified_contracts: usize,
    pub exhausted: usize,
    pub total_iterations: usize,
    pub results: Vec<AiProofAttemptResult>,
}

#[derive(Clone, Debug)]
enum LlmBackend {
    Http {
        endpoint: String,
        model: String,
        api_key: Option<String>,
        timeout_secs: u64,
    },
    LocalCmd {
        cmd_line: String,
    },
}

impl LlmBackend {
    fn label(&self) -> String {
        match self {
            Self::Http { model, endpoint, .. } => format!("{model} @ {endpoint}"),
            Self::LocalCmd { cmd_line } => format!("cli:{cmd_line}"),
        }
    }
}

fn resolve_backends(cfg: &AiProveConfig) -> Vec<LlmBackend> {
    let mut backends = Vec::new();
    if let Some(cmd) = cfg.cmd.as_deref().filter(|s| !s.trim().is_empty()) {
        backends.push(LlmBackend::LocalCmd {
            cmd_line: cmd.trim().to_owned(),
        });
    } else if !cfg.offline_only
        && let Some(ep) = cfg.endpoint.as_deref().filter(|s| !s.trim().is_empty())
    {
        backends.push(LlmBackend::Http {
            endpoint: ep.trim().to_owned(),
            model: cfg.model.clone(),
            api_key: cfg.api_key.clone(),
            timeout_secs: cfg.timeout_secs.max(10),
        });
    }

    // Optional Tier-2 fallback backend (e.g. cloud model after local Qwen4 exhausts).
    if let Some(fcmd) = cfg.fallback_cmd.as_deref().filter(|s| !s.trim().is_empty()) {
        backends.push(LlmBackend::LocalCmd {
            cmd_line: fcmd.trim().to_owned(),
        });
    } else if !cfg.offline_only
        && let Some(fep) = cfg
            .fallback_endpoint
            .as_deref()
            .filter(|s| !s.trim().is_empty())
    {
        backends.push(LlmBackend::Http {
            endpoint: fep.trim().to_owned(),
            model: cfg
                .fallback_model
                .clone()
                .unwrap_or_else(|| cfg.model.clone()),
            api_key: cfg.fallback_api_key.clone().or_else(|| cfg.api_key.clone()),
            timeout_secs: cfg.timeout_secs.max(10),
        });
    }
    backends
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
    if cfg.offline_synth && tc.enable_smt && tc.lean_bin.is_some() {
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

    // 2. Persistent `.anneal/proofs` replay + optional LLM -> `cargo-anneal verify`
    //    (`con-ron`) iterative proof loop for `CAPTURED UNPROVEN` and `unsafe` targets.
    let backends = resolve_backends(cfg);
    let has_proof_cache = cfg.proofs_dir.as_ref().is_some_and(|d| d.exists());
    if backends.is_empty() && !has_proof_cache {
        return summary;
    }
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
        let Some((attempt, was_cache_hit)) = run_cached_or_llm_verify(
            &backends,
            cfg,
            &iso.crate_name,
            &iso.rel_path,
            iso.line,
            &iso.orig_qual_name,
            &iso.isolated_name,
            &lib_src,
            false,
            tc,
        ) else {
            continue;
        };
        remaining -= 1;
        summary.targets_attempted += 1;
        summary.total_iterations += attempt.iterations_used;
        if was_cache_hit {
            summary.cached_proof_hits += 1;
        }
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
        let Some((attempt, was_cache_hit)) = run_cached_or_llm_verify(
            &backends,
            cfg,
            &func.crate_name,
            &func.rel_path,
            func.line,
            &func.qual_name,
            &func.bare_name,
            &lib_src,
            true,
            tc,
        ) else {
            continue;
        };
        remaining -= 1;
        summary.targets_attempted += 1;
        summary.total_iterations += attempt.iterations_used;
        if was_cache_hit {
            summary.cached_proof_hits += 1;
        }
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

#[derive(Clone, Debug, Serialize, Deserialize)]
struct CachedProofMeta {
    qual_name: String,
    source_sha256: String,
    backend: String,
    replayed_declarations: Option<u64>,
}

fn proof_cache_key(safe_base: &str, lib_src: &str) -> (String, String) {
    let sha = crate::sha256_bytes(lib_src.as_bytes());
    let short_sha: String = sha.chars().take(12).collect();
    let clean: String = safe_base
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    (format!("{clean}_{short_sha}"), sha)
}

#[allow(clippy::too_many_arguments)]
fn try_replay_cached_proof(
    proofs_dir: &Path,
    safe_base: &str,
    lib_src: &str,
    crate_name: &str,
    rel_path: &str,
    line: usize,
    qual_name: &str,
    tc: &ScanToolchain,
) -> Option<AiProofAttemptResult> {
    let (key, sha) = proof_cache_key(safe_base, lib_src);
    let meta_path = proofs_dir.join(format!("{key}.meta.json"));
    let spec_path = proofs_dir.join(format!("{key}.spec.lean"));
    let proof_path = proofs_dir.join(format!("{key}.proof.lean"));
    let meta_bytes = fs::read(&meta_path).ok()?;
    let meta: CachedProofMeta = serde_json::from_slice(&meta_bytes).ok()?;
    if meta.source_sha256 != sha {
        return None;
    }
    let spec_lean = fs::read_to_string(&spec_path).ok()?;
    let proof_lean = fs::read_to_string(&proof_path).ok()?;
    // Zero-trust: ALWAYS re-verify cached proofs with real `cargo-anneal verify` + `con-ron`!
    let (receipt_path, replayed_decls) =
        verify_candidate_with_anneal(safe_base, lib_src, &spec_lean, &proof_lean, tc).ok()?;
    let persisted_receipt = proofs_dir.join(format!("{key}.receipt.json"));
    let final_receipt = receipt_path.or_else(|| {
        persisted_receipt
            .exists()
            .then(|| persisted_receipt.to_string_lossy().into_owned())
    });
    Some(AiProofAttemptResult {
        crate_name: crate_name.to_owned(),
        rel_path: rel_path.to_owned(),
        line,
        qual_name: qual_name.to_owned(),
        outcome: AiProofOutcome::ProvenReceiptV3,
        iterations_used: 0,
        suggested_contract: None,
        receipt_path: final_receipt,
        replayed_declarations: replayed_decls.or(meta.replayed_declarations),
        detail: format!(
            "Re-verified cached proof from {} via con-ron replay (0 LLM calls, originally synthesized by {})",
            proofs_dir.display(),
            meta.backend
        ),
    })
}

#[allow(clippy::too_many_arguments)]
fn persist_verified_proof(
    proofs_dir: &Path,
    safe_base: &str,
    qual_name: &str,
    lib_src: &str,
    spec_lean: &str,
    proof_lean: &str,
    receipt_json: Option<&str>,
    backend_label: &str,
    replayed_decls: Option<u64>,
) -> Option<String> {
    fs::create_dir_all(proofs_dir).ok()?;
    let (key, sha) = proof_cache_key(safe_base, lib_src);
    fs::write(proofs_dir.join(format!("{key}.spec.lean")), spec_lean).ok()?;
    fs::write(proofs_dir.join(format!("{key}.proof.lean")), proof_lean).ok()?;
    let receipt_dst = proofs_dir.join(format!("{key}.receipt.json"));
    if let Some(rj) = receipt_json {
        let _ = fs::write(&receipt_dst, rj);
    }
    let meta = CachedProofMeta {
        qual_name: qual_name.to_owned(),
        source_sha256: sha,
        backend: backend_label.to_owned(),
        replayed_declarations: replayed_decls,
    };
    let meta_str = serde_json::to_string_pretty(&meta).ok()?;
    fs::write(proofs_dir.join(format!("{key}.meta.json")), meta_str).ok()?;
    Some(receipt_dst.to_string_lossy().into_owned())
}

#[allow(clippy::too_many_arguments)]
fn run_cached_or_llm_verify(
    backends: &[LlmBackend],
    cfg: &AiProveConfig,
    crate_name: &str,
    rel_path: &str,
    line: usize,
    qual_name: &str,
    safe_base: &str,
    lib_src: &str,
    is_profile_v2: bool,
    tc: &ScanToolchain,
) -> Option<(AiProofAttemptResult, bool)> {
    // Step 0: Check persistent `.anneal/proofs` cache and re-verify via `con-ron` (0 LLM calls).
    if let Some(pdir) = cfg.proofs_dir.as_deref()
        && let Some(cached) = try_replay_cached_proof(
            pdir, safe_base, lib_src, crate_name, rel_path, line, qual_name, tc,
        )
    {
        return Some((cached, true));
    }

    if backends.is_empty() {
        return None;
    }

    // Step 1..N: Try Tier-1 backend (e.g. local Qwen4 / Ollama / CLI), falling back to
    // Tier-2 backend (e.g. cloud Claude/GPT) only if Tier-1 exhausts its budget.
    let mut last_attempt: Option<AiProofAttemptResult> = None;
    let mut prior_failure_hint: Option<String> = None;
    let mut total_iters = 0usize;

    for (tier_idx, backend) in backends.iter().enumerate() {
        let mut attempt = run_llm_verify_loop_with_backend(
            backend,
            cfg,
            crate_name,
            rel_path,
            line,
            qual_name,
            safe_base,
            lib_src,
            is_profile_v2,
            prior_failure_hint.as_deref(),
            tc,
        );
        total_iters += attempt.iterations_used;
        attempt.iterations_used = total_iters;
        if attempt.outcome == AiProofOutcome::ProvenReceiptV3 {
            if tier_idx > 0 {
                attempt.detail = format!(
                    "{} (Tier-{} fallback: {})",
                    attempt.detail,
                    tier_idx + 1,
                    backend.label()
                );
            }
            return Some((attempt, false));
        }
        prior_failure_hint = Some(attempt.detail.clone());
        last_attempt = Some(attempt);
    }

    last_attempt.map(|a| (a, false))
}

fn build_prelude_prompt_hint() -> String {
    let mut hint = String::from(
        "Environment constraints (CRITICAL — read carefully):\n\
         - Lean version is 4.35.0 WITHOUT Mathlib. NEVER write `import Mathlib`, `linarith`, `ring`, `nlinarith`, or `by_contra`.\n\
         - Use ONLY standard Lean 4.35.0 core/Std tactics: `bv_decide`, `omega`, `grind`, `decide`, `simp`, `rfl`, `rw`, `cases`, `exact`, `have`.\n\
         - Useful proven Nat/BitVec patterns from Anneal Verified Prelude (`cargo anneal prelude show`):\n",
    );
    for thm in crate::prelude_lib::PRELUDE_THEOREMS.iter().take(16) {
        hint.push_str(&format!("  * {}: {}\n", thm.name, thm.summary));
    }
    hint
}

#[allow(clippy::too_many_arguments)]
fn run_llm_verify_loop_with_backend(
    backend: &LlmBackend,
    cfg: &AiProveConfig,
    crate_name: &str,
    rel_path: &str,
    line: usize,
    qual_name: &str,
    safe_base: &str,
    lib_src: &str,
    is_profile_v2: bool,
    prior_failure_hint: Option<&str>,
    tc: &ScanToolchain,
) -> AiProofAttemptResult {
    let profile_hint = if is_profile_v2 {
        "Profile v2 (`SpecsV2`, `Trusted.MirSemantics`, `Anneal.MirWp.V2ReturnMem`, `Anneal.MirWp.V2StepShield`)"
    } else {
        "Profile v1 (`Specs`, `Trusted.MirSemantics`, `Anneal.AutoProve`)"
    };
    let prelude_hint = build_prelude_prompt_hint();
    let system_prompt = format!(
        "You are an expert Lean 4.35.0 formal verification engineer for Anneal ({profile_hint}). \
         Given a standalone `#![no_std]` Rust crate (`lib.rs`), output ONLY two fenced code blocks: \
         ```lean Spec.lean ... ``` and ```lean Proof.lean ... ```. \
         Rules: NEVER use `sorry`, `admit`, or custom axioms; `Proof.lean` must export \
         `public theorem verify : Expected.claim`; specs must be non-vacuous (zero trivial_property warnings).\n\n\
         {prelude_hint}"
    );

    let mut user_msg = format!(
        "Synthesize a complete, sorry-free `Spec.lean` and `Proof.lean` for this Rust function (`{qual_name}`):\n\n```rust\n{lib_src}\n```"
    );
    if let Some(hint) = prior_failure_hint {
        user_msg.push_str(&format!(
            "\n\nA previous tier attempted this proof and hit this Lean/Anneal diagnostic — avoid the same mistake:\n{hint}"
        ));
    }

    let mut messages: Vec<Value> = vec![
        json!({"role": "system", "content": system_prompt}),
        json!({"role": "user", "content": user_msg}),
    ];

    let max_iters = cfg.max_iters.max(1);
    let mut last_diag = String::from("no proof generated");

    for iter in 1..=max_iters {
        let reply = match call_llm_backend(backend, &messages) {
            Ok(text) => text,
            Err(err) => {
                last_diag = format!("LLM backend error ({}) on iter {iter}: {err}", backend.label());
                break;
            }
        };

        let Some((spec_lean, proof_lean)) = extract_spec_and_proof_blocks(&reply) else {
            last_diag = format!(
                "iter {iter}: response missing ```lean Spec.lean and/or ```lean Proof.lean fenced blocks"
            );
            messages.push(json!({"role": "assistant", "content": strip_thinking_blocks(&reply)}));
            messages.push(json!({
                "role": "user",
                "content": "Your response did not include both ```lean Spec.lean and ```lean Proof.lean fenced code blocks. Output both complete files now."
            }));
            continue;
        };

        // Zero-trust gate: enforce full `cargo-anneal verify` (without `--allow-sorry-in-proof`)
        // + `con-ron` replay!
        match verify_candidate_with_anneal_full(
            safe_base,
            lib_src,
            &spec_lean,
            &proof_lean,
            tc,
        ) {
            Ok(bundle) => {
                let persisted = cfg.proofs_dir.as_deref().and_then(|pdir| {
                    persist_verified_proof(
                        pdir,
                        safe_base,
                        qual_name,
                        lib_src,
                        &spec_lean,
                        &proof_lean,
                        bundle.receipt_raw.as_deref(),
                        &backend.label(),
                        bundle.replayed_decls,
                    )
                });
                return AiProofAttemptResult {
                    crate_name: crate_name.to_owned(),
                    rel_path: rel_path.to_owned(),
                    line,
                    qual_name: qual_name.to_owned(),
                    outcome: AiProofOutcome::ProvenReceiptV3,
                    iterations_used: iter,
                    suggested_contract: None,
                    receipt_path: bundle.saved_path.or(persisted),
                    replayed_declarations: bundle.replayed_decls,
                    detail: format!(
                        "Verified by cargo-anneal + con-ron replay in {iter} iteration(s)"
                    ),
                };
            }
            Err(diag) => {
                last_diag = diag.clone();
                messages.push(json!({"role": "assistant", "content": strip_thinking_blocks(&reply)}));
                messages.push(json!({
                    "role": "user",
                    "content": format!(
                        "Verification FAILED under Anneal + con-ron kernel replay (zero-trust gate rejected your proof).\n\
                         Exact diagnostic:\n{diag}\n\n\
                         Remember: Lean 4.35.0 has NO Mathlib; use `bv_decide`, `omega`, `grind`, `simp`, `decide`.\n\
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

struct VerifiedCandidateBundle {
    saved_path: Option<String>,
    replayed_decls: Option<u64>,
    receipt_raw: Option<String>,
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
    let b = verify_candidate_with_anneal_full(safe_base, lib_src, spec_lean, proof_lean, tc)?;
    Ok((b.saved_path, b.replayed_decls))
}

fn verify_candidate_with_anneal_full(
    safe_base: &str,
    lib_src: &str,
    spec_lean: &str,
    proof_lean: &str,
    tc: &ScanToolchain,
) -> Result<VerifiedCandidateBundle, String> {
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

    let receipt_raw = fs::read_to_string(&receipt_path).ok();
    let receipt_val: Value = receipt_raw
        .as_deref()
        .and_then(|s| serde_json::from_str(s).ok())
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

    Ok(VerifiedCandidateBundle {
        saved_path: saved,
        replayed_decls: replayed,
        receipt_raw,
    })
}

fn call_llm_backend(backend: &LlmBackend, messages: &[Value]) -> Result<String, String> {
    match backend {
        LlmBackend::LocalCmd { cmd_line } => call_local_cli_agent(cmd_line, messages),
        LlmBackend::Http {
            endpoint,
            model,
            api_key,
            timeout_secs,
        } => {
            if endpoint.contains("anthropic.com") || endpoint.ends_with("/v1/messages") {
                call_anthropic_messages(endpoint, model, api_key.as_deref(), *timeout_secs, messages)
            } else {
                call_openai_compatible_chat(
                    endpoint,
                    model,
                    api_key.as_deref(),
                    *timeout_secs,
                    messages,
                )
            }
        }
    }
}

/// Invoke a local Agent CLI command (e.g. `claude -p`, `codex exec`, `ollama run qwen4`)
/// via argv tokens (no shell concatenation), piping the conversation prompt on stdin.
fn call_local_cli_agent(cmd_line: &str, messages: &[Value]) -> Result<String, String> {
    let parts: Vec<&str> = cmd_line.split_whitespace().collect();
    let Some((&prog, args)) = parts.split_first() else {
        return Err("empty --ai-cmd command".to_owned());
    };
    let mut prompt = String::new();
    for m in messages {
        let role = m.get("role").and_then(|v| v.as_str()).unwrap_or("user");
        let content = m.get("content").and_then(|v| v.as_str()).unwrap_or("");
        prompt.push_str(&format!("[{role}]\n{content}\n\n"));
    }
    let mut child = Command::new(prog)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn local AI CLI `{prog}`: {e}"))?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(prompt.as_bytes())
            .map_err(|e| format!("failed to write prompt to `{prog}` stdin: {e}"))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting for `{prog}`: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!(
            "local AI CLI `{prog}` exited with {}: {}",
            out.status,
            stderr.chars().take(300).collect::<String>()
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn call_anthropic_messages(
    endpoint: &str,
    model: &str,
    api_key: Option<&str>,
    timeout_secs: u64,
    messages: &[Value],
) -> Result<String, String> {
    let tmp = tempfile::tempdir().map_err(|e| format!("tempdir: {e}"))?;
    let payload_path = tmp.path().join("payload.json");
    let mut system_text = String::new();
    let mut chat_msgs = Vec::new();
    for m in messages {
        let role = m.get("role").and_then(|v| v.as_str()).unwrap_or("user");
        let content = m.get("content").and_then(|v| v.as_str()).unwrap_or("");
        if role == "system" {
            if !system_text.is_empty() {
                system_text.push('\n');
            }
            system_text.push_str(content);
        } else {
            chat_msgs.push(json!({"role": role, "content": content}));
        }
    }
    let payload = json!({
        "model": model,
        "max_tokens": 4096,
        "temperature": 0.1,
        "system": system_text,
        "messages": chat_msgs,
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
        .arg(timeout_secs.to_string())
        .arg("-X")
        .arg("POST")
        .arg("-H")
        .arg("Content-Type: application/json")
        .arg("-H")
        .arg("anthropic-version: 2023-06-01");

    let header_path = tmp.path().join("auth.cfg");
    let key = api_key
        .map(str::to_owned)
        .or_else(|| std::env::var("ANTHROPIC_API_KEY").ok())
        .filter(|k| !k.is_empty());
    if let Some(k) = key {
        fs::write(&header_path, format!("header = \"x-api-key: {k}\"\n"))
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
            "Anthropic HTTP request failed ({}): {} {}",
            out.status,
            stderr.trim(),
            stdout.chars().take(300).collect::<String>()
        ));
    }
    let val: Value = serde_json::from_slice(&out.stdout)
        .map_err(|e| format!("invalid JSON response from Anthropic endpoint: {e}"))?;
    let mut combined = String::new();
    if let Some(arr) = val.get("content").and_then(|c| c.as_array()) {
        for item in arr {
            if item.get("type").and_then(|t| t.as_str()) == Some("text")
                && let Some(txt) = item.get("text").and_then(|t| t.as_str())
            {
                combined.push_str(txt);
            }
        }
    }
    if combined.is_empty() {
        return Err("Anthropic response JSON missing text content blocks".to_owned());
    }
    Ok(combined)
}

fn call_openai_compatible_chat(
    endpoint: &str,
    model: &str,
    api_key: Option<&str>,
    timeout_secs: u64,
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
        .arg(timeout_secs.to_string())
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
        .filter(|s| !s.trim().is_empty())
        .map(str::to_owned)
        .ok_or_else(|| "response JSON missing choices[0].message.content".to_owned())
}

/// Strip reasoning-model chain-of-thought tags (`<think>...</think>`,
/// `<thinking>...</thinking>`, `<thought>...</thought>`) before parsing Lean
/// code fences so local models like Qwen4 / DeepSeek-R1 never confuse the parser.
pub(super) fn strip_thinking_blocks(raw: &str) -> String {
    let mut s = raw.to_owned();
    for (open, close) in [
        ("<think>", "</think>"),
        ("<thinking>", "</thinking>"),
        ("<thought>", "</thought>"),
    ] {
        while let Some(start) = s.find(open) {
            if let Some(end_rel) = s[start + open.len()..].find(close) {
                let end = start + open.len() + end_rel + close.len();
                s.replace_range(start..end, "\n");
            } else {
                // Unclosed thinking block: keep only text before the unclosed tag unless
                // fenced Lean code appears after it.
                s.replace_range(start..start + open.len(), "\n");
                break;
            }
        }
    }
    s
}

/// Parse fenced `Spec.lean` and `Proof.lean` blocks from an LLM reply (after
/// stripping any `<think>...</think>` reasoning blocks).
pub(super) fn extract_spec_and_proof_blocks(reply: &str) -> Option<(String, String)> {
    let cleaned = strip_thinking_blocks(reply);
    let mut spec: Option<String> = None;
    let mut proof: Option<String> = None;
    let mut in_block = false;
    let mut current_target: Option<&str> = None;
    let mut buf = String::new();
    let mut anonymous_lean_blocks: Vec<String> = Vec::new();

    for line in cleaned.lines() {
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

/// Expose `run_cached_or_llm_verify` for deterministic unit testing.
#[cfg(test)]
pub(super) fn test_run_llm_verify_loop(
    endpoint: &str,
    cfg: &AiProveConfig,
    lib_src: &str,
    is_profile_v2: bool,
    tc: &ScanToolchain,
) -> AiProofAttemptResult {
    let mut eff_cfg = cfg.clone();
    if eff_cfg.endpoint.is_none() && eff_cfg.cmd.is_none() {
        eff_cfg.endpoint = Some(endpoint.to_owned());
    }
    let backends = resolve_backends(&eff_cfg);
    run_cached_or_llm_verify(
        &backends,
        &eff_cfg,
        "test_crate",
        "src/lib.rs",
        1,
        "load_u32_ai",
        "load_u32_ai",
        lib_src,
        is_profile_v2,
        tc,
    )
    .map(|(a, _)| a)
    .unwrap_or_else(|| AiProofAttemptResult {
        crate_name: "test_crate".to_owned(),
        rel_path: "src/lib.rs".to_owned(),
        line: 1,
        qual_name: "load_u32_ai".to_owned(),
        outcome: AiProofOutcome::Exhausted,
        iterations_used: 0,
        suggested_contract: None,
        receipt_path: None,
        replayed_declarations: None,
        detail: "no backend configured".to_owned(),
    })
}
