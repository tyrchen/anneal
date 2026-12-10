// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Whole-repository dependency-isolated Lean 4 formal verification and
//! coverage scanner (`cargo anneal scan`).

pub mod ai_prove;
pub mod cache;
pub mod caller_obligations;
pub mod callgraph;
pub mod collection_proofs;
pub mod concurrency;
pub mod contracts;
pub mod discovery;
pub mod fix_emit;
pub mod float_audit;
pub mod gpu_ffi;
pub mod isolate;
pub mod kani_export;
pub mod loop_invariants;
pub mod probe;
pub mod prove;
pub mod relational;
pub mod report;
pub mod sarif;
pub mod security_flow;
mod slice_l4;
pub mod smt_bv;
pub mod state_machine;
pub mod summaries;
pub mod testgen;
pub mod v2_prove;

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
    sync::Mutex,
    time::Instant,
};

use clap::{Args, ValueEnum};

use self::{
    ai_prove::{AiProveConfig, AiProveSummary, run_ai_prove},
    cache::{ScanCache, compute_git_diff_files, compute_tool_fingerprint},
    caller_obligations::{CallerObligationSummary, run_caller_obligations_audit},
    callgraph::WorkspaceCallGraph,
    collection_proofs::{CollectionProofSummary, run_collection_lean_proofs},
    concurrency::run_concurrency_and_protocol_audit,
    contracts::ContractBook,
    discovery::{RiskClass, discover_repo},
    fix_emit::write_deterministic_fixes,
    float_audit::{FloatAuditSummary, run_float_audit},
    gpu_ffi::run_gpu_ffi_audit,
    isolate::{IsolatedFunction, isolate_repo},
    kani_export::write_kani_harnesses,
    loop_invariants::{LoopInvariantSummary, run_loop_invariant_audit},
    prove::{
        BatchRunOutput, FunctionVerdict, ScanToolchain, V2ScaffoldSummary,
        emit_profile_v2_scaffolds, run_batch,
    },
    relational::{RelationalSummary, run_relational_audit},
    report::{ScanExtraMetrics, build_report, render_human_report},
    sarif::render_sarif_report,
    security_flow::run_security_flow_audit,
    smt_bv::{AlgebraicProofSummary, run_algebraic_lean_proofs},
    state_machine::{StateMachineSummary, run_state_machine_audit},
    summaries::FunctionSummaryBook,
    testgen::write_regression_tests,
    v2_prove::{V2AutoSummary, run_v2_auto_proofs},
};

/// Output format for `cargo anneal scan`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum)]
pub enum ScanFormat {
    /// Human-readable coverage tables and diagnostic cards.
    #[default]
    Human,
    /// Structured JSON report on stdout.
    Json,
    /// GitHub Code Scanning / IDE compatible SARIF 2.1.0 JSON on stdout.
    Sarif,
}

/// CLI arguments for `cargo anneal scan`.
#[derive(Args, Debug)]
pub struct ScanArgs {
    /// Path to the Rust repository or Cargo workspace root (defaults to `.`).
    #[arg(value_name = "PATH", default_value = ".")]
    pub path: PathBuf,

    /// Restrict scanning to one or more workspace crate names (repeatable).
    #[arg(long = "crate", value_name = "NAME")]
    pub crates: Vec<String>,

    /// Number of concurrent Lean 4 verification worker threads.
    #[arg(long, default_value_t = default_scan_jobs(), value_name = "N")]
    pub jobs: usize,

    /// Maximum isolated functions packed into one Lean 4 verification batch.
    #[arg(long, default_value_t = 20, value_name = "N")]
    pub batch_size: usize,

    /// Primary stdout output format (`human`, `json`, or `sarif`).
    #[arg(long, value_enum, default_value_t = ScanFormat::Human)]
    pub format: ScanFormat,

    /// Write the full structured JSON coverage & diagnostic report to PATH.
    #[arg(long, value_name = "PATH")]
    pub report_out: Option<PathBuf>,

    /// Write a SARIF 2.1.0 report (GitHub Code Scanning / IDE) to PATH.
    #[arg(long, value_name = "PATH")]
    pub sarif_out: Option<PathBuf>,

    /// Generate copyable Rust regression `#[test]` functions for every refuted
    /// bug, violated state invariant, and float panic at PATH.
    #[arg(long, value_name = "PATH")]
    pub emit_tests: Option<PathBuf>,

    /// Export `#[cfg(kani)]` bounded proof harnesses for high-risk functions
    /// outside Anneal's Lean 4 integer/DAG scope (`unsafe`, loops, complex slices).
    #[arg(long, value_name = "PATH")]
    pub emit_kani: Option<PathBuf>,

    /// Emit deterministic unified-diff patches (`git apply` compatible) for
    /// high-confidence refuted defects (OOM allocation caps, ARM64 Relaxed
    /// atomics, zero-dimension GPU dispatch guards) to PATH.
    #[arg(long, value_name = "PATH")]
    pub emit_fixes: Option<PathBuf>,

    /// Disable default offline deterministic synthesis (loop-invariant
    /// synthesis and `bv_decide`-certified `@anneal:requires` suggestions).
    #[arg(long)]
    pub no_auto_synth: bool,

    /// Forbid all outbound HTTP LLM calls (still allows offline deterministic
    /// synthesis and local `.anneal/proofs` `con-ron` replay).
    #[arg(long)]
    pub offline: bool,

    /// Enable zero-trust AI proof & contract synthesis (offline synthesis is
    /// already enabled by default; setting `--ai-endpoint`, `--ai-cmd`, or
    /// `ANNEAL_AI_ENDPOINT`/`ANNEAL_AI_CMD` activates the LLM -> `con-ron` loop).
    #[arg(long)]
    pub ai_prove: bool,

    /// Optional OpenAI-compatible `/v1/chat/completions` OR Anthropic `/v1/messages`
    /// URL for `--ai-prove` (falls back to `ANNEAL_AI_ENDPOINT`, e.g. local `qwen4-rs` / Ollama).
    #[arg(long, value_name = "URL")]
    pub ai_endpoint: Option<String>,

    /// Model name for `--ai-prove` (falls back to `ANNEAL_AI_MODEL` or `gpt-4o-mini`).
    #[arg(long, value_name = "MODEL")]
    pub ai_model: Option<String>,

    /// Environment variable holding the API key for `--ai-endpoint`
    /// (defaults to `OPENAI_API_KEY`; Anthropic endpoints also check `ANTHROPIC_API_KEY`).
    #[arg(long, default_value = "OPENAI_API_KEY", value_name = "ENV")]
    pub ai_api_key_env: String,

    /// Optional local Agent CLI command (e.g. `claude -p`, `codex exec`, `ollama run qwen4`)
    /// receiving prompts on stdin and printing replies on stdout (falls back to `ANNEAL_AI_CMD`).
    #[arg(long, value_name = "CMD")]
    pub ai_cmd: Option<String>,

    /// Per-call LLM timeout in seconds (falls back to `ANNEAL_AI_TIMEOUT` or 180s for
    /// local reasoning models such as Qwen4).
    #[arg(long, value_name = "SECS")]
    pub ai_timeout: Option<u64>,

    /// Optional Tier-2 fallback HTTP endpoint used only when Tier-1 exhausts its budget.
    #[arg(long, value_name = "URL")]
    pub ai_fallback_endpoint: Option<String>,

    /// Optional Tier-2 fallback model identifier.
    #[arg(long, value_name = "MODEL")]
    pub ai_fallback_model: Option<String>,

    /// Optional Tier-2 fallback local Agent CLI command.
    #[arg(long, value_name = "CMD")]
    pub ai_fallback_cmd: Option<String>,

    /// Persistent proof cache directory for verified AI `Spec.lean`/`Proof.lean`/Receipt v3
    /// bundles (defaults to `<repo>/.anneal/proofs`).
    #[arg(long, value_name = "DIR")]
    pub proofs_dir: Option<PathBuf>,

    /// Disable persistent `.anneal/proofs` replay and storage.
    #[arg(long)]
    pub no_proof_cache: bool,

    /// Maximum generate -> `con-ron` verify -> repair iterations per target in `--ai-prove`.
    #[arg(long, default_value_t = 3, value_name = "N")]
    pub ai_max_iters: usize,

    /// Maximum targets attempted per scan in `--ai-prove`.
    #[arg(long, default_value_t = 8, value_name = "N")]
    pub ai_max_targets: usize,

    /// Persist per-batch Receipt Schema v3 files and isolated sources in DIR.
    #[arg(long, value_name = "DIR")]
    pub receipts_dir: Option<PathBuf>,

    /// Disable the `-C overflow-checks=yes` boundary counterexample prober.
    #[arg(long)]
    pub no_prober: bool,

    /// Optional cap on the number of Lean batches to execute (useful for quick previews).
    #[arg(long, value_name = "N")]
    pub max_batches: Option<usize>,

    /// Per-batch Lean child timeout in seconds.
    #[arg(long, default_value_t = 120, value_name = "SECS")]
    pub timeout_secs: u64,

    /// Optional JSON contract overlay file (defaults to `<repo>/.anneal-scan.json` if present).
    #[arg(long, value_name = "PATH")]
    pub contracts: Option<PathBuf>,

    /// Disable automatic struct invariant inference from `Struct::validate(&self)`.
    #[arg(long)]
    pub no_infer_invariants: bool,

    /// Emit Profile v2 (`SpecsV2` + `MirSymExec.V2`) starter scaffolds for `unsafe` functions under `--receipts-dir`.
    #[arg(long)]
    pub emit_v2_scaffolds: bool,

    /// PR / incremental mode: scan only `.rs` files changed relative to `BASE_REF`
    /// (plus their 1-hop direct callers via the workspace call graph).
    #[arg(long, value_name = "BASE_REF")]
    pub diff: Option<String>,

    /// Disable the SHA-256 content-addressed incremental verification cache.
    #[arg(long)]
    pub no_cache: bool,

    /// Override the content-addressed scan cache directory.
    #[arg(long, value_name = "DIR")]
    pub cache_dir: Option<PathBuf>,

    /// Disable the standalone Lean 4 `bv_decide` BitVec SMT overflow/postcondition prover.
    #[arg(long)]
    pub no_smt: bool,

    /// Disable the dynamic IEEE-754 floating-point adversarial safety auditor.
    #[arg(long)]
    pub no_float_audit: bool,

    /// Disable inductive Lean 4 `bv_decide` struct state-machine invariant proofs.
    #[arg(long)]
    pub no_state_machine: bool,

    /// Disable automated Profile v2 (`SpecsV2`) proof generation & verification.
    #[arg(long)]
    pub no_v2_auto: bool,
}

fn default_scan_jobs() -> usize {
    let cpus = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(4);
    (cpus / 2).clamp(1, 4)
}

/// Execute `cargo anneal scan` end-to-end and return the process exit code:
/// - `0`: scan completed with zero refuted bugs;
/// - `1`: scan completed and refuted at least one concrete bug;
/// - `2`: operational/tooling error.
pub fn run(args: ScanArgs, quiet: bool, verbose: bool) -> ExitCode {
    match run_inner(args, quiet, verbose) {
        Ok(has_bugs) => {
            if has_bugs {
                ExitCode::from(1)
            } else {
                ExitCode::SUCCESS
            }
        }
        Err(err) => {
            eprintln!("error: scan: {err}");
            ExitCode::from(2)
        }
    }
}

fn run_inner(args: ScanArgs, quiet: bool, verbose: bool) -> Result<bool, String> {
    let started = Instant::now();
    if args.batch_size == 0 {
        return Err("--batch-size must be >= 1".to_owned());
    }
    if args.jobs == 0 {
        return Err("--jobs must be >= 1".to_owned());
    }

    let toolchain = resolve_scan_toolchain(&args)?;

    if !quiet {
        eprintln!(
            "[scan 1/4] Discovering workspace and parsing Rust AST in {} ...",
            args.path.display()
        );
    }
    let census = discover_repo(&args.path, &args.crates)?;
    let crate_names: Vec<String> = census.crates.iter().map(|c| c.name.clone()).collect();
    let raw_fn_count: usize = census.files.iter().map(|f| f.functions.len()).sum();

    let contract_book = ContractBook::build(
        &census.repo_root,
        &census.files,
        args.contracts.as_deref(),
        !args.no_infer_invariants,
    )?;
    let call_graph = WorkspaceCallGraph::build(&census.files, &census.type_index);
    let summary_book = FunctionSummaryBook::build(&census.files, &contract_book);

    // Optional `--diff <BASE_REF>` PR-mode filtering with 1-hop reverse-caller closure.
    let mut diff_changed_files = 0usize;
    let mut diff_affected_functions = 0usize;
    let diff_filter: Option<BTreeSet<(String, String)>> = match &args.diff {
        Some(base_ref) => {
            let changed = compute_git_diff_files(&census.repo_root, base_ref)?;
            diff_changed_files = changed.len();
            let expanded = call_graph.expand_diff_targets(&census.files, &changed);
            diff_affected_functions = expanded.len();
            Some(expanded)
        }
        None => None,
    };

    if !quiet {
        eprintln!(
            "[scan 2/4] Isolating dependencies across {} crate(s), {} file(s), {} function(s) (contracts={}, inferred_invariants={}, summaries={}, ws_helpers={}, ws_methods={}) ...",
            census.crates.len(),
            census.files.len(),
            raw_fn_count,
            contract_book.explicit_contract_count,
            contract_book.inferred_invariant_count(),
            summary_book.summary_count(),
            call_graph.helpers.len(),
            call_graph.pure_methods.len()
        );
    }
    let isolation = isolate_repo(
        &census.files,
        &census.type_index,
        &call_graph,
        &contract_book,
        &summary_book,
        diff_filter.as_ref(),
        &toolchain.rustc_bin,
        &toolchain.target_triple,
    );

    // Pillar #4: Content-addressed SHA-256 incremental cache lookup.
    // Note: when `--receipts-dir` is requested, always execute Lean batches so
    // fresh Receipt v3 bundles are written to disk, while still updating cache.
    let cache = ScanCache::open(args.cache_dir.as_deref(), !args.no_cache);
    let allow_cache_read = cache.is_enabled() && toolchain.receipts_dir.is_none();
    let tool_fp = if cache.is_enabled() {
        compute_tool_fingerprint(&toolchain)
    } else {
        String::new()
    };

    let isolated_snapshot: Vec<IsolatedFunction> = isolation.isolated.clone();
    let mut cached_reports = Vec::new();
    let mut uncached_funcs = Vec::new();
    let mut func_cache_keys: BTreeMap<String, String> = BTreeMap::new();
    for f in isolation.isolated {
        if cache.is_enabled() {
            let key = cache.compute_key(&f, &tool_fp);
            if allow_cache_read
                && let Some(hit) = cache.get(&key, &f)
            {
                cached_reports.push(hit);
                continue;
            }
            func_cache_keys.insert(f.isolated_name.clone(), key);
        }
        uncached_funcs.push(f);
    }
    let cache_hits = cached_reports.len();
    let cache_misses = uncached_funcs.len();

    // Group uncached isolated functions by crate and slice into verification batches.
    let mut by_crate: BTreeMap<String, Vec<IsolatedFunction>> = BTreeMap::new();
    for f in uncached_funcs {
        by_crate.entry(f.crate_name.clone()).or_default().push(f);
    }

    let mut work_batches: Vec<(usize, String, Vec<IsolatedFunction>)> = Vec::new();
    let mut batch_id = 0usize;
    for (cname, funcs) in by_crate {
        for chunk in funcs.chunks(args.batch_size) {
            if args.max_batches.is_some_and(|cap| work_batches.len() >= cap) {
                break;
            }
            work_batches.push((batch_id, cname.clone(), chunk.to_vec()));
            batch_id += 1;
        }
    }

    let total_batches = work_batches.len();
    let total_isolated_queued: usize = work_batches.iter().map(|(_, _, fs)| fs.len()).sum();
    if !quiet {
        eprintln!(
            "[scan 3/4] Running Lean 4 AutoProve + bv_decide SMT + con-ron replay ({} fresh fn(s) in {} batch(es), {} cache hit(s), jobs={}) ...",
            total_isolated_queued, total_batches, cache_hits, args.jobs
        );
    }

    let queue = Mutex::new(work_batches.into_iter());
    let results_acc = Mutex::new(Vec::<BatchRunOutput>::new());
    let completed = Mutex::new(0usize);
    let worker_count = args.jobs.min(total_batches.max(1));

    if total_batches > 0 {
        std::thread::scope(|scope| {
            for _ in 0..worker_count {
                scope.spawn(|| loop {
                    let next = {
                        let mut guard = match queue.lock() {
                            Ok(g) => g,
                            Err(e) => e.into_inner(),
                        };
                        guard.next()
                    };
                    let Some((bid, cname, chunk)) = next else {
                        break;
                    };
                    let batch_out = run_batch(bid, &cname, &chunk, &toolchain);
                    let done_now = {
                        let mut c = match completed.lock() {
                            Ok(g) => g,
                            Err(e) => e.into_inner(),
                        };
                        *c += 1;
                        *c
                    };
                    if !quiet {
                        eprintln!(
                            "  [{done_now}/{total_batches}] batch `{cname}#b{bid}` ({} fn(s)) -> {} receipt(s)",
                            chunk.len(),
                            batch_out.receipt_count
                        );
                    }
                    let mut acc = match results_acc.lock() {
                        Ok(g) => g,
                        Err(e) => e.into_inner(),
                    };
                    acc.push(batch_out);
                });
            }
        });
    }

    let batch_outputs = results_acc.into_inner().unwrap_or_else(|e| e.into_inner());
    let mut all_verified = cached_reports;
    let mut total_receipts = 0usize;
    let mut total_decls = 0u64;
    let mut sandbox_used = all_verified.iter().find_map(|r| r.sandbox.clone());
    for bo in batch_outputs {
        for r in bo.reports {
            if cache.is_enabled()
                && let Some(key) = func_cache_keys.get(&r.isolated_name)
            {
                cache.put(key, &r);
            }
            all_verified.push(r);
        }
        total_receipts += bo.receipt_count;
        total_decls += bo.total_replayed_decls;
        if sandbox_used.is_none() && bo.sandbox_used.is_some() {
            sandbox_used = bo.sandbox_used;
        }
    }

    if !quiet {
        eprintln!(
            "[scan 4/4] Running caller obligations, loop induction, concurrency/state protocols, unsafe/v2 proofs & float audit ..."
        );
    }

    let state_machine_invariants = if !args.no_state_machine && !args.no_smt {
        run_state_machine_audit(&census.files, &census.type_index, &contract_book, &toolchain)
    } else {
        StateMachineSummary::default()
    };

    let caller_obligations = if !args.no_smt {
        run_caller_obligations_audit(&census.files, &census.type_index, &contract_book, &toolchain)
    } else {
        CallerObligationSummary::default()
    };

    let auto_synth_enabled = !args.no_auto_synth;
    let loop_invariants = if !args.no_smt {
        run_loop_invariant_audit(
            &census.files,
            &census.type_index,
            &contract_book,
            &toolchain,
            auto_synth_enabled || args.ai_prove,
        )
    } else {
        LoopInvariantSummary::default()
    };

    let concurrency_protocol = run_concurrency_and_protocol_audit(&census.files, &census.type_index);

    let relational = if !args.no_smt {
        run_relational_audit(&census.files, &census.type_index, &toolchain)
    } else {
        RelationalSummary::default()
    };

    let security_flow = run_security_flow_audit(&census.files, &census.type_index, &toolchain);

    let algebraic_proofs = if !args.no_smt {
        run_algebraic_lean_proofs(&census.files, &census.type_index.unit_enums, &toolchain)
    } else {
        AlgebraicProofSummary::default()
    };

    let collection_proofs = if !args.no_smt {
        run_collection_lean_proofs(&census.files, &census.type_index, &toolchain)
    } else {
        CollectionProofSummary::default()
    };

    let gpu_ffi = run_gpu_ffi_audit(
        &census.repo_root,
        &census.files,
        &census.type_index,
        &contract_book,
        &toolchain,
    );

    let v2_auto_proofs = if !args.no_v2_auto {
        run_v2_auto_proofs(&census.files, &census.type_index, &contract_book, &toolchain)
    } else {
        V2AutoSummary::default()
    };

    let float_audit = if !args.no_float_audit && !args.no_prober {
        run_float_audit(
            &census.files,
            &isolation.excluded,
            &census.type_index,
            &toolchain.rustc_bin,
        )
    } else {
        FloatAuditSummary::default()
    };

    let v2_summary = if args.emit_v2_scaffolds
        && let Some(rdir) = &toolchain.receipts_dir
    {
        emit_profile_v2_scaffolds(&isolation.excluded, &census.files, &toolchain, rdir)
    } else {
        V2ScaffoldSummary::default()
    };

    let isolated_by_name: BTreeMap<String, &IsolatedFunction> = isolated_snapshot
        .iter()
        .map(|f| (f.isolated_name.clone(), f))
        .collect();

    // Compute risk-weighted core-logic coverage (excluding pure IO/glue from risk denominator).
    let mut risk_by_fn: BTreeMap<(String, String), RiskClass> = BTreeMap::new();
    for file in &census.files {
        for f in &file.functions {
            risk_by_fn.insert((f.rel_path.clone(), f.qual_name.clone()), f.risk_class);
        }
    }
    let mut critical_logic_functions = 0usize;
    let mut pure_glue_io_functions = 0usize;
    let mut critical_isolated_functions = 0usize;
    let mut critical_verified_functions = 0usize;
    for r in &all_verified {
        // Every function that passed Anneal's anti-vacuity isolation bar contains
        // meaningful scalar/guard/bounds logic and belongs to the critical set.
        critical_logic_functions += 1;
        critical_isolated_functions += 1;
        if matches!(
            r.verdict,
            FunctionVerdict::VerifiedStrict
                | FunctionVerdict::VerifiedUbFreeOverflowRisk
                | FunctionVerdict::RefutedBug
        ) {
            critical_verified_functions += 1;
        }
    }
    for ex in &isolation.excluded {
        let rc = risk_by_fn
            .get(&(ex.rel_path.clone(), ex.qual_name.clone()))
            .copied()
            .unwrap_or(RiskClass::CriticalLogic);
        match rc {
            RiskClass::CriticalLogic => critical_logic_functions += 1,
            RiskClass::PureGlueIo => pure_glue_io_functions += 1,
        }
    }

    let endpoint = args
        .ai_endpoint
        .clone()
        .or_else(|| std::env::var("ANNEAL_AI_ENDPOINT").ok())
        .filter(|s| !s.trim().is_empty());
    let ai_cmd = args
        .ai_cmd
        .clone()
        .or_else(|| std::env::var("ANNEAL_AI_CMD").ok())
        .filter(|s| !s.trim().is_empty());
    let proofs_dir = if args.no_proof_cache {
        None
    } else {
        Some(
            args.proofs_dir
                .clone()
                .unwrap_or_else(|| census.repo_root.join(".anneal").join("proofs")),
        )
    };
    let llm_requested = args.ai_prove || endpoint.is_some() || ai_cmd.is_some();
    let has_cached_proofs = proofs_dir.as_ref().is_some_and(|d| d.exists());
    let ai_prove = if auto_synth_enabled || llm_requested || has_cached_proofs {
        let model = args
            .ai_model
            .clone()
            .or_else(|| std::env::var("ANNEAL_AI_MODEL").ok())
            .filter(|s| !s.trim().is_empty())
            .unwrap_or_else(|| "gpt-4o-mini".to_owned());
        let api_key = std::env::var(&args.ai_api_key_env)
            .ok()
            .filter(|s| !s.trim().is_empty());
        let timeout_secs = args
            .ai_timeout
            .or_else(|| {
                std::env::var("ANNEAL_AI_TIMEOUT")
                    .ok()
                    .and_then(|s| s.parse::<u64>().ok())
            })
            .unwrap_or(180);
        let fallback_endpoint = args
            .ai_fallback_endpoint
            .clone()
            .or_else(|| std::env::var("ANNEAL_AI_FALLBACK_ENDPOINT").ok())
            .filter(|s| !s.trim().is_empty());
        let fallback_model = args
            .ai_fallback_model
            .clone()
            .or_else(|| std::env::var("ANNEAL_AI_FALLBACK_MODEL").ok())
            .filter(|s| !s.trim().is_empty());
        let fallback_cmd = args
            .ai_fallback_cmd
            .clone()
            .or_else(|| std::env::var("ANNEAL_AI_FALLBACK_CMD").ok())
            .filter(|s| !s.trim().is_empty());
        let fallback_api_key = std::env::var("ANNEAL_AI_FALLBACK_API_KEY")
            .ok()
            .or_else(|| std::env::var("ANTHROPIC_API_KEY").ok())
            .filter(|s| !s.trim().is_empty());
        let ai_cfg = AiProveConfig {
            enabled: true,
            offline_synth: auto_synth_enabled || args.ai_prove,
            offline_only: args.offline,
            endpoint: if llm_requested { endpoint } else { None },
            model,
            api_key,
            cmd: if llm_requested { ai_cmd } else { None },
            timeout_secs,
            fallback_endpoint: if llm_requested { fallback_endpoint } else { None },
            fallback_model,
            fallback_api_key,
            fallback_cmd: if llm_requested { fallback_cmd } else { None },
            proofs_dir,
            max_iters: args.ai_max_iters,
            max_targets: args.ai_max_targets,
        };
        run_ai_prove(
            &ai_cfg,
            &census.files,
            &isolated_by_name,
            &all_verified,
            &isolation.excluded,
            &toolchain,
        )
    } else {
        AiProveSummary::default()
    };

    let extra = ScanExtraMetrics {
        explicit_contracts: contract_book.explicit_contract_count,
        inferred_invariants: contract_book.inferred_invariant_count(),
        assume_guarantee_summaries: summary_book.summary_count(),
        v2_scaffolds_emitted: v2_summary.emitted,
        v2_capture_ready: v2_summary.capture_ready,
        cache_hits,
        cache_misses,
        diff_base: args.diff.clone(),
        diff_changed_files,
        diff_affected_functions,
        float_audit,
        state_machine_invariants,
        caller_obligations,
        loop_invariants,
        concurrency_protocol,
        relational,
        security_flow,
        gpu_ffi,
        algebraic_proofs,
        collection_proofs,
        v2_auto_proofs,
        critical_logic_functions,
        pure_glue_io_functions,
        critical_isolated_functions,
        critical_verified_functions,
        ai_prove,
        kani_harnesses_emitted: 0,
    };

    let mut report = build_report(
        census.repo_root.to_string_lossy().into_owned(),
        &crate_names,
        census.external_dep_count,
        all_verified,
        isolation.excluded,
        total_receipts,
        total_decls,
        extra,
        sandbox_used,
        started.elapsed().as_millis(),
    );

    if let Some(kani_path) = &args.emit_kani {
        let count = write_kani_harnesses(&report, &census.files, &isolated_by_name, kani_path)?;
        report.summary.kani_harnesses_emitted = count;
        if !quiet {
            eprintln!(
                "  Emitted {count} Kani proof harness(es) to {}",
                kani_path.display()
            );
        }
    }

    if let Some(fix_path) = &args.emit_fixes {
        let count = write_deterministic_fixes(&census.repo_root, &report, fix_path)?;
        if !quiet {
            eprintln!(
                "  Emitted {count} deterministic unified-diff fix(es) to {}",
                fix_path.display()
            );
        }
    }

    if let Some(out_path) = &args.report_out {
        if let Some(parent) = out_path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)
                .map_err(|e| format!("cannot create report parent dir {}: {e}", parent.display()))?;
        }
        let json = serde_json::to_string_pretty(&report)
            .map_err(|e| format!("serialize report JSON: {e}"))?;
        fs::write(out_path, json)
            .map_err(|e| format!("write report {}: {e}", out_path.display()))?;
    }

    if let Some(sarif_path) = &args.sarif_out {
        if let Some(parent) = sarif_path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)
                .map_err(|e| format!("cannot create SARIF parent dir {}: {e}", parent.display()))?;
        }
        let sarif = render_sarif_report(&report)?;
        fs::write(sarif_path, sarif)
            .map_err(|e| format!("write SARIF {}: {e}", sarif_path.display()))?;
    }

    if let Some(tests_path) = &args.emit_tests {
        let count = write_regression_tests(&report, tests_path)?;
        if !quiet {
            eprintln!(
                "  Emitted {count} regression unit test(s) to {}",
                tests_path.display()
            );
        }
    }

    match args.format {
        ScanFormat::Human => {
            print!("{}", render_human_report(&report, verbose));
        }
        ScanFormat::Json => {
            let json = serde_json::to_string_pretty(&report)
                .map_err(|e| format!("serialize report JSON: {e}"))?;
            println!("{json}");
        }
        ScanFormat::Sarif => {
            let sarif = render_sarif_report(&report)?;
            println!("{sarif}");
        }
    }

    let s = &report.summary;
    Ok(s.refuted_bugs > 0
        || s.state_invariants_violated > 0
        || s.liveness_deadlocked > 0
        || s.caller_obligations_violated > 0
        || s.loop_invariants_refuted > 0
        || s.alloc_bounds_refuted > 0
        || s.relational_refuted > 0
        || s.security_findings > 0
        || s.float_interval_failed > 0
        || s.sync_locks_across_await > 0
        || s.lock_order_cycles > 0
        || s.weak_atomic_orderings > 0
        || s.channel_liveness_risks > 0
        || s.illegal_transitions > 0
        || s.abi_mismatches > 0
        || s.gpu_dispatches_refuted > 0
        || s.kernel_violations > 0
        || s.barrier_divergences > 0
        || s.algebraic_failed > 0
        || s.collection_failed > 0
        || s.unsafe_ops_refuted > 0)
}

fn resolve_scan_toolchain(args: &ScanArgs) -> Result<ScanToolchain, String> {
    let cargo_anneal_bin = std::env::current_exe()
        .map_err(|e| format!("cannot locate current cargo-anneal executable: {e}"))?;

    // Discover installed bundle tools (capture + pinned rust sysroot + lean).
    #[cfg(feature = "setup")]
    let (mut capture_bin, mut bundle_sysroot, mut lean_bin) = {
        let installed = crate::setup::installed_bundle()?;
        let tools = crate::setup::resolve_tools(
            crate::setup::ToolOverrides::default(),
            installed.as_ref(),
            Ok(cargo_anneal_bin.clone()),
        )?;
        let cap = if tools.capture.is_file() {
            Some(tools.capture)
        } else {
            None
        };
        (cap, tools.sysroot, tools.lean)
    };
    #[cfg(not(feature = "setup"))]
    let (mut capture_bin, mut bundle_sysroot, mut lean_bin): (
        Option<PathBuf>,
        Option<PathBuf>,
        Option<PathBuf>,
    ) = (None, None, None);

    // Fallback: scan user cache for an existing complete Anneal toolchain bundle
    // (handles dev rebuilds whose Cargo.toml digest differs from the installed slug).
    if (bundle_sysroot.as_ref().is_none_or(|p| !p.is_dir())
        || lean_bin.as_ref().is_none_or(|p| !p.is_file()))
        && let Some((cap, sr, lean)) = discover_cached_toolchain_bundle()
    {
        capture_bin = Some(cap);
        bundle_sysroot = Some(sr);
        lean_bin = Some(lean);
    }

    let sysroot = match bundle_sysroot {
        Some(sr) if sr.is_dir() => sr,
        _ => resolve_host_rustc_sysroot()?,
    };
    let rustc_bin = {
        let bundled_rustc = sysroot.join("bin/rustc");
        if bundled_rustc.is_file() {
            bundled_rustc
        } else {
            PathBuf::from("rustc")
        }
    };

    let receipts_dir = match &args.receipts_dir {
        Some(d) => {
            fs::create_dir_all(d)
                .map_err(|e| format!("cannot create --receipts-dir {}: {e}", d.display()))?;
            Some(fs::canonicalize(d).unwrap_or_else(|_| d.clone()))
        }
        None => None,
    };

    Ok(ScanToolchain {
        cargo_anneal_bin,
        capture_bin,
        lean_bin,
        rustc_bin,
        sysroot,
        target_triple: "x86_64-unknown-linux-gnu".to_owned(),
        enable_prober: !args.no_prober,
        enable_smt: !args.no_smt,
        timeout_secs: args.timeout_secs,
        receipts_dir,
    })
}

fn discover_cached_toolchain_bundle() -> Option<(PathBuf, PathBuf, PathBuf)> {
    let mut candidate_roots = Vec::new();
    if let Ok(xdg) = std::env::var("XDG_CACHE_HOME")
        && !xdg.is_empty()
    {
        candidate_roots.push(PathBuf::from(xdg).join("anneal/toolchain"));
    }
    if let Ok(home) = std::env::var("HOME")
        && !home.is_empty()
    {
        let h = PathBuf::from(&home);
        candidate_roots.push(h.join("Library/Caches/anneal/toolchain"));
        candidate_roots.push(h.join(".cache/anneal/toolchain"));
    }
    for root in candidate_roots {
        let Ok(entries) = fs::read_dir(&root) else {
            continue;
        };
        let mut dirs: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.is_dir())
            .collect();
        dirs.sort();
        for dir in dirs.into_iter().rev() {
            let cap = dir.join("bin/anneal-rustc-capture");
            let sr = dir.join("rust");
            let lean = dir.join("lean/bin/lean");
            if cap.is_file() && sr.is_dir() && lean.is_file() {
                return Some((cap, sr, lean));
            }
        }
    }
    None
}

fn resolve_host_rustc_sysroot() -> Result<PathBuf, String> {
    let out = Command::new("rustc")
        .arg("--print")
        .arg("sysroot")
        .output()
        .map_err(|e| format!("cannot invoke rustc --print sysroot: {e}"))?;
    if !out.status.success() {
        return Err("rustc --print sysroot failed".to_owned());
    }
    let s = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    let p = PathBuf::from(&s);
    if Path::new(&p).is_dir() {
        Ok(p)
    } else {
        Err(format!("invalid rustc sysroot path: {s}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scan::{
        isolate::{ExclusionReason, IsolationTier},
        probe::probe_counterexamples,
    };

    #[test]
    fn isolates_l0_l1_l2_l3_and_detects_overflow_bugs_end_to_end() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub const ALIGN: usize = 256;

#[derive(Clone, Copy)]
pub enum Mode { Shared, Private }

impl Mode {
    pub const fn is_private(self) -> bool {
        matches!(self, Self::Private)
    }
    pub const fn tag(self) -> Option<u32> {
        match self {
            Self::Shared => None,
            Self::Private => Some(1),
        }
    }
}

pub struct FakeBuf {
    pub raw_handle: String,
    pub base_offset: usize,
    pub len_bytes: usize,
    pub mode: Mode,
}

impl FakeBuf {
    pub const fn len_bytes(&self) -> usize {
        self.len_bytes
    }
    pub fn slice_owned(&self, rel_offset: usize, len_bytes: usize) -> Result<Self, String> {
        if rel_offset
            .checked_add(len_bytes)
            .is_none_or(|end| end > self.len_bytes)
        {
            return Err(format!("oob"));
        }
        Ok(Self {
            raw_handle: self.raw_handle.clone(),
            base_offset: self.base_offset + rel_offset,
            len_bytes,
            mode: self.mode,
        })
    }
}

pub struct FakeSlot {
    pub offset: usize,
    pub len_bytes: usize,
}

pub struct FakeArena {
    pub buf: FakeBuf,
    pub cursor: usize,
    pub peak: usize,
}

impl FakeArena {
    pub const fn checkpoint(&self) -> usize {
        self.cursor
    }
    pub fn reserve(&mut self, len_bytes: usize) -> Result<FakeSlot, String> {
        let start = align_up(self.cursor, ALIGN);
        let aligned_len = align_up(len_bytes.max(16), ALIGN);
        let end = start
            .checked_add(aligned_len)
            .ok_or_else(|| "overflow".to_owned())?;
        if end > self.buf.len_bytes() {
            return Err(format!("exhausted"));
        }
        self.cursor = end;
        if end > self.peak {
            self.peak = end;
        }
        Ok(FakeSlot { offset: start, len_bytes })
    }
}

pub fn align_up(val: usize, align: usize) -> usize {
    (val + align - 1) & !(align - 1)
}

pub fn splitmix64(mut v: u64) -> u64 {
    v = v.wrapping_add(0x9e37_79b9_7f4a_7c15);
    v = (v ^ (v >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    v ^ (v >> 31)
}

pub async fn io_call() -> usize { 0 }
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        assert_eq!(census.files.len(), 1);
        assert_eq!(census.files[0].functions.len(), 9);

        let sysroot = resolve_host_rustc_sysroot().unwrap();
        let rustc = sysroot.join("bin/rustc");
        let rustc = if rustc.is_file() {
            rustc
        } else {
            PathBuf::from("rustc")
        };
        let host_triple = if cfg!(target_os = "macos") && cfg!(target_arch = "aarch64") {
            "aarch64-apple-darwin"
        } else {
            "x86_64-unknown-linux-gnu"
        };
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let iso = isolate_repo(&census.files, &census.type_index, &WorkspaceCallGraph::build(&census.files, &census.type_index), &contracts, &summaries, None, &rustc, host_triple);
        assert_eq!(
            iso.isolated.len(),
            8,
            "isolated={:?}, excluded={:?}",
            iso.isolated
                .iter()
                .map(|f| (&f.orig_qual_name, f.tier))
                .collect::<Vec<_>>(),
            iso.excluded
        );
        assert_eq!(iso.excluded.len(), 1);
        assert_eq!(iso.excluded[0].reason, ExclusionReason::AsyncFn);

        let by_name: BTreeMap<&str, &IsolatedFunction> = iso
            .isolated
            .iter()
            .map(|f| (f.orig_qual_name.as_str(), f))
            .collect();
        assert_eq!(by_name["align_up"].tier, IsolationTier::L0ExactPure);
        assert_eq!(by_name["FakeArena::checkpoint"].tier, IsolationTier::L1FieldProjected);
        assert_eq!(by_name["Mode::tag"].tier, IsolationTier::L2ErrorStripped);
        assert_eq!(by_name["FakeArena::reserve"].tier, IsolationTier::L3BoundaryProjected);
        assert_eq!(by_name["FakeBuf::slice_owned"].tier, IsolationTier::L3BoundaryProjected);

        // Verify counterexample prober catches all 3 real overflow bugs (align_up,
        // FakeArena::reserve, FakeBuf::slice_owned) AND does NOT false-positive on splitmix64!
        let refs: Vec<&IsolatedFunction> = iso.isolated.iter().collect();
        let empty_mir: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let cex = probe_counterexamples(&refs, &empty_mir, &rustc);
        assert!(cex.contains_key(&by_name["align_up"].isolated_name));
        assert!(cex.contains_key(&by_name["FakeArena::reserve"].isolated_name));
        assert!(cex.contains_key(&by_name["FakeBuf::slice_owned"].isolated_name));
        assert!(!cex.contains_key(&by_name["splitmix64"].isolated_name));
    }

    #[test]
    fn isolates_l4_effect_stripped_async_gpu_and_loops_without_vacuity() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub struct TileParams {
    pub n: u32,
    pub s: u32,
    pub eps: f32,
}

pub struct FakeBatch;
impl FakeBatch {
    pub fn set_buffer(&mut self, _idx: u32) -> Result<(), String> { Ok(()) }
    pub fn dispatch(&mut self, _grid: (usize, usize, usize)) -> Result<(), String> { Ok(()) }
}

pub fn encode_tile(batch: &mut FakeBatch, params: TileParams) -> Result<(), String> {
    batch.set_buffer(0)?;
    let grid_x = ((params.n as usize) + 255) / 256;
    batch.dispatch((grid_x, params.s as usize, 1))
}

pub async fn fetch_page(page: usize, per_page: usize) -> Result<usize, String> {
    if per_page == 0 {
        return Err("empty page".to_owned());
    }
    let offset = page * per_page;
    Ok(offset)
}

pub struct View<'a> {
    pub marker: &'a str,
    pub offset: usize,
    pub len: usize,
}

impl<'a> View<'a> {
    pub const fn offset(&self) -> usize {
        self.offset
    }
}

pub struct PureIoHandle {
    pub name: String,
}

impl PureIoHandle {
    pub fn close(&self) {
        let _ = self.name.as_str();
    }
}

pub unsafe fn raw_ptr_op(x: usize) -> usize {
    x + 1
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let sysroot = resolve_host_rustc_sysroot().unwrap();
        let rustc = sysroot.join("bin/rustc");
        let rustc = if rustc.is_file() {
            rustc
        } else {
            PathBuf::from("rustc")
        };
        let host_triple = if cfg!(target_os = "macos") && cfg!(target_arch = "aarch64") {
            "aarch64-apple-darwin"
        } else {
            "x86_64-unknown-linux-gnu"
        };
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let iso = isolate_repo(&census.files, &census.type_index, &WorkspaceCallGraph::build(&census.files, &census.type_index), &contracts, &summaries, None, &rustc, host_triple);
        let by_name: BTreeMap<&str, &IsolatedFunction> = iso
            .isolated
            .iter()
            .map(|f| (f.orig_qual_name.as_str(), f))
            .collect();

        // Lifetime-only `View<'a>::offset` is L1 (NOT excluded as generic_item!).
        assert_eq!(by_name["View::offset"].tier, IsolationTier::L1FieldProjected);
        // Side-effecting GPU encoder & async fn are isolated cleanly at L4.
        assert_eq!(by_name["encode_tile"].tier, IsolationTier::L4EffectStripped);
        assert_eq!(by_name["fetch_page"].tier, IsolationTier::L4EffectStripped);
        // Anti-vacuity: pure IO glue & unsafe fn MUST NOT be isolated.
        assert!(!by_name.contains_key("PureIoHandle::close"));
        assert!(!by_name.contains_key("raw_ptr_op"));
        // Single-exit Lean source must have zero early `return` tokens!
        assert!(!by_name["fetch_page"].fn_source.contains("return "));

        // Prober catches `page * per_page` overflow in async `fetch_page`!
        let refs: Vec<&IsolatedFunction> = iso.isolated.iter().collect();
        let empty_mir: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let cex = probe_counterexamples(&refs, &empty_mir, &rustc);
        assert!(cex.contains_key(&by_name["fetch_page"].isolated_name));
    }

    #[test]
    fn verifies_contracts_inferred_invariants_and_slice_bounds_end_to_end() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
use std::num::NonZeroU32;

pub struct ValidatedCfg {
    pub divisor: u32,
    pub max_items: u32,
}

impl ValidatedCfg {
    pub fn validate(&self) -> Result<(), String> {
        if self.divisor == 0 || self.max_items > 1024 {
            return Err("invalid".to_owned());
        }
        Ok(())
    }

    pub fn buckets(&self, n: u32) -> u32 {
        n / self.divisor
    }
}

/// @anneal:requires denom > 0
/// @anneal:ensures result <= numer
pub fn safe_div_contracted(numer: u32, denom: u32) -> u32 {
    numer / denom
}

/// @anneal:ensures result > x
pub fn broken_postcond(x: u32) -> u32 {
    x
}

pub fn nonzero_div(x: u32, d: NonZeroU32) -> u32 {
    x / d.get()
}

pub fn unchecked_slice_read(data: &[u32], idx: usize) -> u32 {
    data[idx]
}

pub fn guarded_slice_read(data: &[u32], idx: usize) -> u32 {
    if idx >= data.len() {
        return 0;
    }
    data[idx]
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        assert_eq!(contracts.inferred_invariant_count(), 2);

        let sysroot = resolve_host_rustc_sysroot().unwrap();
        let rustc = sysroot.join("bin/rustc");
        let rustc = if rustc.is_file() {
            rustc
        } else {
            PathBuf::from("rustc")
        };
        let host_triple = if cfg!(target_os = "macos") && cfg!(target_arch = "aarch64") {
            "aarch64-apple-darwin"
        } else {
            "x86_64-unknown-linux-gnu"
        };
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let iso = isolate_repo(&census.files, &census.type_index, &WorkspaceCallGraph::build(&census.files, &census.type_index), &contracts, &summaries, None, &rustc, host_triple);
        let by_name: BTreeMap<&str, &IsolatedFunction> = iso
            .isolated
            .iter()
            .map(|f| (f.orig_qual_name.as_str(), f))
            .collect();

        assert!(by_name.contains_key("ValidatedCfg::buckets"));
        assert!(by_name.contains_key("safe_div_contracted"));
        assert!(by_name.contains_key("broken_postcond"));
        assert!(by_name.contains_key("nonzero_div"));
        assert!(by_name.contains_key("unchecked_slice_read"));
        assert!(by_name.contains_key("guarded_slice_read"));

        let refs: Vec<&IsolatedFunction> = iso.isolated.iter().collect();
        let empty_mir: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let cex = probe_counterexamples(&refs, &empty_mir, &rustc);

        // Inferred `ValidatedCfg::validate` (`divisor != 0`), `@anneal:requires denom > 0`,
        // `NonZeroU32`, and guarded slice read all pass with ZERO counterexamples!
        assert!(!cex.contains_key(&by_name["ValidatedCfg::buckets"].isolated_name));
        assert!(!cex.contains_key(&by_name["safe_div_contracted"].isolated_name));
        assert!(!cex.contains_key(&by_name["nonzero_div"].isolated_name));
        assert!(!cex.contains_key(&by_name["guarded_slice_read"].isolated_name));

        // Violated `@anneal:ensures` postcondition AND unchecked `data[idx]` are BOTH caught!
        let post_bug = cex
            .get(&by_name["broken_postcond"].isolated_name)
            .expect("should catch violated @anneal:ensures postcondition");
        assert!(post_bug.panic_message.contains("postcondition violated"));

        let oob_bug = cex
            .get(&by_name["unchecked_slice_read"].isolated_name)
            .expect("should catch out-of-bounds slice indexing");
        assert!(oob_bug.panic_message.contains("index out of bounds"));
    }

    fn test_rustc_and_triple() -> (PathBuf, &'static str) {
        let sysroot = resolve_host_rustc_sysroot().unwrap();
        let rustc = sysroot.join("bin/rustc");
        let rustc = if rustc.is_file() {
            rustc
        } else {
            PathBuf::from("rustc")
        };
        let host_triple = if cfg!(target_os = "macos") && cfg!(target_arch = "aarch64") {
            "aarch64-apple-darwin"
        } else {
            "x86_64-unknown-linux-gnu"
        };
        (rustc, host_triple)
    }

    #[test]
    fn pillars_1_and_4_cross_file_inlining_cache_and_diff_closure() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("config.rs"),
            r#"
pub struct ModelCfg {
    pub hidden_size: usize,
    pub num_heads: usize,
}
impl ModelCfg {
    pub fn validate(&self) -> Result<(), String> {
        if self.num_heads == 0 {
            return Err("zero heads".to_owned());
        }
        Ok(())
    }
    pub fn head_dim(&self) -> usize {
        self.hidden_size / self.num_heads
    }
}
"#,
        )
        .unwrap();
        fs::write(
            src_dir.join("math.rs"),
            r#"
pub fn round_up_16(x: usize) -> usize {
    x.wrapping_add(15) & !15usize
}
"#,
        )
        .unwrap();
        fs::write(
            src_dir.join("kernel.rs"),
            r#"
pub fn kv_stride(cfg: &ModelCfg, seq_len: usize) -> usize {
    let hd = cfg.head_dim();
    math::round_up_16(hd.wrapping_mul(seq_len))
}
"#,
        )
        .unwrap();
        fs::write(
            src_dir.join("unrelated.rs"),
            r#"
pub fn idle_add(a: u32, b: u32) -> u32 {
    a.wrapping_add(b)
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        assert!(cg.get_pure_method("ModelCfg", "head_dim").is_some());
        assert!(cg.helpers.contains_key("round_up_16"));

        // Pillar #4: `--diff` expands changed `src/config.rs` to include direct caller `kv_stride`
        // in `src/kernel.rs`, while excluding `src/unrelated.rs::idle_add`!
        let mut changed = BTreeSet::new();
        changed.insert("src/config.rs".to_owned());
        let diff_targets = cg.expand_diff_targets(&census.files, &changed);
        assert!(diff_targets.contains(&("src/config.rs".to_owned(), "ModelCfg::head_dim".to_owned())));
        assert!(diff_targets.contains(&("src/kernel.rs".to_owned(), "kv_stride".to_owned())));
        assert!(!diff_targets.contains(&("src/unrelated.rs".to_owned(), "idle_add".to_owned())));

        // Pillar #1: `kv_stride` inlines BOTH `cfg.head_dim()` and `math::round_up_16(...)`!
        let (rustc, host_triple) = test_rustc_and_triple();
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            Some(&diff_targets),
            &rustc,
            host_triple,
        );
        let by_name: BTreeMap<&str, &IsolatedFunction> = iso
            .isolated
            .iter()
            .map(|f| (f.orig_qual_name.as_str(), f))
            .collect();
        let kv = by_name
            .get("kv_stride")
            .expect("kv_stride must be isolated via cross-file inlining");
        assert!(kv.notes.iter().any(|n| n.contains("ModelCfg::head_dim")));
        assert!(!by_name.contains_key("idle_add"));

        // Pillar #4: Content-addressed SHA-256 cache hit + automatic invalidation on edit.
        let cache_tmp = tempfile::tempdir().unwrap();
        let cache = ScanCache::open(Some(cache_tmp.path()), true);
        let key1 = cache.compute_key(kv, "tool-fp-v6");
        let fake_report = crate::scan::prove::VerifiedFunctionReport {
            crate_name: kv.crate_name.clone(),
            rel_path: kv.rel_path.clone(),
            line: kv.line,
            qual_name: kv.orig_qual_name.clone(),
            isolated_name: kv.isolated_name.clone(),
            isolation_tier: kv.tier,
            isolation_notes: kv.notes.clone(),
            contracts_applied: kv.contracts.notes.clone(),
            verdict: crate::scan::prove::FunctionVerdict::VerifiedStrict,
            lean_replayed: true,
            replay_declarations: Some(1234),
            sandbox: Some("macos_seatbelt".to_owned()),
            receipt_path: None,
            receipt_sha256: None,
            mir_receipt_unified: false,
            mir_overflow_asserts: Vec::new(),
            smt_overflow_proven: true,
            smt_postcond_proven: false,
            from_cache: false,
            counterexample: None,
            diagnostic: None,
        };
        cache.put(&key1, &fake_report);
        let hit = cache.get(&key1, kv).expect("cache should hit");
        assert!(hit.from_cache);
        assert!(hit.smt_overflow_proven);
        assert_eq!(hit.replay_declarations, Some(1234));

        let mut modified = (*kv).clone();
        modified.fn_source.push_str(" /* edited */");
        let key2 = cache.compute_key(&modified, "tool-fp-v6");
        assert_ne!(key1, key2);
        assert!(cache.get(&key2, &modified).is_none());
    }

    #[test]
    fn pillars_5_and_6_loops_iterators_adt_generics_and_float_audit() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub enum Span {
    Empty,
    Single(u32),
    Range { start: usize, end: usize },
}

pub fn span_len(s: Span) -> usize {
    match s {
        Span::Empty => 0usize,
        Span::Single(x) => (x as usize) + 1usize,
        Span::Range { start, end } => end - start,
    }
}

pub fn unrolled_accum(stride: usize) -> usize {
    let mut acc = 0usize;
    for i in 0..4 {
        acc += i * stride;
    }
    acc
}

pub fn bad_chunks(data: &[u32], k: usize) -> usize {
    let mut count = 0usize;
    for _c in data.chunks(k) {
        count = count.wrapping_add(1);
    }
    count
}

pub fn map_sum_overflow(data: &[u32]) -> u32 {
    data.iter().map(|x| x * 2u32).sum()
}

pub fn generic_byte_len<T: Copy>(data: &[T]) -> usize {
    data.len() * std::mem::size_of::<T>()
}

pub fn float_bad_clamp(x: f32, lo: f32, hi: f32) -> f32 {
    x.clamp(lo, hi)
}

pub fn float_bad_div(a: f32, b: f32) -> f32 {
    a / b
}

pub fn float_safe_half(x: f32) -> f32 {
    if x.is_finite() { x * 0.5f32 } else { 0.0f32 }
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        assert!(census.type_index.adt_enums.contains_key("Span"));
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let (rustc, host_triple) = test_rustc_and_triple();
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        let by_name: BTreeMap<&str, &IsolatedFunction> = iso
            .isolated
            .iter()
            .map(|f| (f.orig_qual_name.as_str(), f))
            .collect();

        // Pillar #5a: stateful constant-bound loop unrolled cleanly (no `for` in Lean source!).
        let unrolled = by_name
            .get("unrolled_accum")
            .expect("unrolled_accum should isolate");
        assert!(!unrolled.fn_source.contains("for "));
        assert!(unrolled.notes.iter().any(|n| n.contains("unrolled")));

        // Pillar #5b: iterator `.chunks(k)` & `.map(...).sum()` isolated!
        assert!(by_name.contains_key("bad_chunks"));
        assert!(by_name.contains_key("map_sum_overflow"));

        // Pillar #6a: data-carrying ADT enum `Span` isolated!
        let span_fn = by_name.get("span_len").expect("span_len ADT should isolate");
        assert!(span_fn.notes.iter().any(|n| n.contains("ADT")));

        // Pillar #6b: generic `generic_byte_len<T: Copy>` monomorphized with `size_of::<T>() -> 4usize`!
        let gen_fn = by_name
            .get("generic_byte_len")
            .expect("generic_byte_len should monomorphize");
        assert!(gen_fn.notes.iter().any(|n| n.contains("monomorphized<T=u32>")));

        // Prober catches ALL 5 real bugs: `end - start` underflow, unrolled `i * stride` overflow,
        // `chunks(0)` panic, `map(|x| x * 2).sum()` overflow, and `data.len() * 4` overflow!
        let refs: Vec<&IsolatedFunction> = iso.isolated.iter().collect();
        let empty_mir: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let cex = probe_counterexamples(&refs, &empty_mir, &rustc);
        assert!(cex.contains_key(&span_fn.isolated_name), "should catch ADT Range underflow");
        assert!(cex.contains_key(&unrolled.isolated_name), "should catch unrolled loop overflow");
        assert!(
            cex.get(&by_name["bad_chunks"].isolated_name)
                .is_some_and(|c| c.panic_message.contains("zero chunk")),
            "should catch chunks(0) panic"
        );
        assert!(
            cex.contains_key(&by_name["map_sum_overflow"].isolated_name),
            "should catch iterator map/sum overflow"
        );
        assert!(
            cex.contains_key(&gen_fn.isolated_name),
            "should catch monomorphized generic byte_len overflow"
        );

        // Pillar #6c: IEEE-754 float safety auditor catches clamp panic, NaN-from-finite (0/0),
        // and Inf-from-finite (1/0), while confirming `float_safe_half` is clean!
        let fa = run_float_audit(&census.files, &iso.excluded, &census.type_index, &rustc);
        assert_eq!(fa.float_functions_audited, 3);
        assert_eq!(fa.clean_functions, 1);
        assert!(fa.panic_findings >= 1);
        assert!(fa.nan_findings >= 1);
        assert!(fa.inf_findings >= 1);
    }

    #[test]
    fn pillar_2_lean_bv_decide_proves_overflow_freedom_and_finds_hidden_sat_bug() {
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            // Skip gracefully on CI environments without the local Lean + cadical bundle.
            return;
        };
        if !lean.parent().is_some_and(|d| d.join("cadical").is_file()) {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
/// @anneal:requires a <= 1000u32 && b <= 1000u32
/// @anneal:ensures result >= a
pub fn safe_bounded_add(a: u32, b: u32) -> u32 {
    a + b
}

pub fn hidden_needle_overflow(x: u32) -> u32 {
    if x == 305419896u32 {
        x + 4294967295u32
    } else {
        x
    }
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let (rustc, host_triple) = test_rustc_and_triple();
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        let by_name: BTreeMap<&str, &IsolatedFunction> = iso
            .isolated
            .iter()
            .map(|f| (f.orig_qual_name.as_str(), f))
            .collect();

        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 30,
            receipts_dir: None,
        };

        let refs: Vec<&IsolatedFunction> = iso.isolated.iter().collect();
        let mut fake_mir = BTreeMap::new();
        for f in &refs {
            fake_mir.insert(f.isolated_name.clone(), vec!["Overflow(Add)".to_owned()]);
        }

        let smt = crate::scan::smt_bv::run_smt_batch(&refs, &fake_mir, &tc);
        let safe_res = smt
            .get(&by_name["safe_bounded_add"].isolated_name)
            .expect("safe_bounded_add should have SMT result");
        assert!(
            safe_res.overflow_proven,
            "bv_decide must formally prove safe_bounded_add overflow-free"
        );
        assert!(
            safe_res.postcond_proven,
            "bv_decide must formally prove @anneal:ensures result >= a"
        );
        assert!(safe_res.counterexample.is_none());

        let bug_res = smt
            .get(&by_name["hidden_needle_overflow"].isolated_name)
            .expect("hidden_needle_overflow should have SMT result");
        assert!(!bug_res.overflow_proven);
        let cex = bug_res
            .counterexample
            .as_ref()
            .expect("bv_decide SAT solver must find hidden needle x=305419896");
        assert!(
            cex.args.contains("305419896"),
            "unexpected SAT witness: {:?}",
            cex
        );
    }

    #[test]
    fn pillar_3_profile_v2_scaffold_certifies_capture_readiness() {
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub unsafe fn load_u32_ptr(p: *const u32) -> u32 {
    unsafe { *p }
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let (rustc, host_triple) = test_rustc_and_triple();
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        assert_eq!(iso.excluded.len(), 1);
        assert_eq!(iso.excluded[0].reason, ExclusionReason::UnsafeCode);

        let out_dir = tempfile::tempdir().unwrap();
        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: false,
            timeout_secs: 30,
            receipts_dir: None,
        };
        let v2 = emit_profile_v2_scaffolds(&iso.excluded, &census.files, &tc, out_dir.path());
        assert_eq!(v2.emitted, 1);
        assert_eq!(
            v2.capture_ready, 1,
            "pure pointer unsafe fn must certify mir_profile_version == 2 capture readiness"
        );
    }

    #[test]
    fn v7_section1_sarif_2_1_0_and_regression_testgen() {
        use crate::scan::{
            float_audit::{FloatAuditSummary, FloatFinding, FloatFindingKind},
            probe::Counterexample,
            prove::{FunctionVerdict, VerifiedFunctionReport},
            sarif::build_sarif_value,
            state_machine::{StateInvariantResult, StateInvariantVerdict, StateMachineSummary},
            testgen::render_regression_tests,
        };

        let verified = vec![VerifiedFunctionReport {
            crate_name: "demo".to_owned(),
            rel_path: "src/math.rs".to_owned(),
            line: 42,
            qual_name: "bad_add".to_owned(),
            isolated_name: "iso_bad_add".to_owned(),
            isolation_tier: IsolationTier::L0ExactPure,
            isolation_notes: Vec::new(),
            contracts_applied: Vec::new(),
            verdict: FunctionVerdict::RefutedBug,
            lean_replayed: false,
            replay_declarations: None,
            sandbox: None,
            receipt_path: None,
            receipt_sha256: None,
            mir_receipt_unified: false,
            mir_overflow_asserts: vec!["Overflow(Add)".to_owned()],
            smt_overflow_proven: false,
            smt_postcond_proven: false,
            from_cache: false,
            counterexample: Some(Counterexample {
                args: "a=18446744073709551615, b=1".to_owned(),
                panic_message: "attempt to add with overflow".to_owned(),
            }),
            diagnostic: None,
        }];
        let sm = StateMachineSummary {
            structs_checked: 1,
            obligations_checked: 1,
            proven_inductive: 0,
            violated: 1,
            inconclusive: 0,
            results: vec![StateInvariantResult {
                crate_name: "demo".to_owned(),
                rel_path: "src/state.rs".to_owned(),
                line: 18,
                struct_name: "RingBuf".to_owned(),
                method_qual_name: "RingBuf::push_unchecked".to_owned(),
                is_constructor: false,
                invariant: "self.len <= self.cap".to_owned(),
                verdict: StateInvariantVerdict::Violated,
                counterexample: Some(Counterexample {
                    args: "self.len=4, self.cap=4".to_owned(),
                    panic_message: "state invariant `self.len <= self.cap` violated after `RingBuf::push_unchecked`".to_owned(),
                }),
            }],
            ..StateMachineSummary::default()
        };
        let fa = FloatAuditSummary {
            float_functions_discovered: 1,
            float_functions_audited: 1,
            clean_functions: 0,
            panic_findings: 1,
            nan_findings: 0,
            inf_findings: 0,
            findings: vec![FloatFinding {
                crate_name: "demo".to_owned(),
                rel_path: "src/fp.rs".to_owned(),
                line: 9,
                qual_name: "clamp_bad".to_owned(),
                kind: FloatFindingKind::Panic,
                sample_args: "x=0.0, lo=1.0, hi=-1.0".to_owned(),
                detail: "min > max".to_owned(),
            }],
            ..FloatAuditSummary::default()
        };

        let report = build_report(
            "/tmp/demo".to_owned(),
            &["demo".to_owned()],
            0,
            verified,
            Vec::new(),
            0,
            0,
            ScanExtraMetrics {
                float_audit: fa,
                state_machine_invariants: sm,
                ..ScanExtraMetrics::default()
            },
            None,
            10,
        );

        let sarif = build_sarif_value(&report);
        assert_eq!(sarif["version"], "2.1.0");
        let results = sarif["runs"][0]["results"].as_array().unwrap();
        assert_eq!(results.len(), 3);
        let rule_ids: Vec<&str> = results
            .iter()
            .map(|r| r["ruleId"].as_str().unwrap())
            .collect();
        assert!(rule_ids.contains(&"anneal/refuted-overflow"));
        assert!(rule_ids.contains(&"anneal/refuted-invariant"));
        assert!(rule_ids.contains(&"anneal/float-panic"));

        let (tests_src, count) = render_regression_tests(&report);
        assert_eq!(count, 3);
        assert!(tests_src.contains("mod anneal_regression_tests"));
        assert!(tests_src.contains("18446744073709551615_u128"));
        assert!(tests_src.contains("RingBuf::push_unchecked"));
        assert!(tests_src.contains("clamp_bad"));
    }

    #[test]
    fn v7_section2_state_machine_invariants_and_assume_guarantee() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
/// @anneal:invariant self.cur <= self.cap
pub struct BoundedCounter {
    pub cur: u32,
    pub cap: u32,
}

impl BoundedCounter {
    pub fn new(cap: u32) -> Self {
        Self { cur: 0, cap }
    }

    pub fn safe_inc(&mut self) {
        if self.cur < self.cap {
            self.cur = self.cur + 1;
        }
    }

    pub fn broken_inc(&mut self) {
        self.cur = self.cur + 1;
    }
}

pub struct RemoteSvc {
    pub endpoint: String,
}
impl RemoteSvc {
    /// @anneal:ensures result >= 1
    pub fn batch_stride(&self, raw: usize) -> usize {
        let _ = self.endpoint.as_str();
        raw.max(1)
    }
}

pub fn divide_by_remote_stride(svc: &RemoteSvc, total: usize, raw: usize) -> usize {
    let s = svc.batch_stride(raw);
    total / s
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        assert!(
            summaries.summary_count() >= 1,
            "must extract Assume-Guarantee summary for RemoteSvc::batch_stride"
        );

        let (rustc, host_triple) = test_rustc_and_triple();
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        let by_name: BTreeMap<&str, &IsolatedFunction> = iso
            .isolated
            .iter()
            .map(|f| (f.orig_qual_name.as_str(), f))
            .collect();

        // Assume-Guarantee propagation eliminates false div-by-zero in caller!
        let caller = by_name
            .get("divide_by_remote_stride")
            .unwrap_or_else(|| {
                panic!(
                    "divide_by_remote_stride should isolate; isolated={:?}, excluded={:?}",
                    by_name.keys().collect::<Vec<_>>(),
                    iso.excluded
                )
            });
        assert!(
            caller
                .contracts
                .notes
                .iter()
                .any(|n| n.starts_with("assume-guarantee:")),
            "expected assume-guarantee precondition note, got {:?}",
            caller.contracts.notes
        );
        let refs = vec![*caller];
        let cex = probe_counterexamples(&refs, &BTreeMap::new(), &rustc);
        assert!(
            !cex.contains_key(&caller.isolated_name),
            "assume-guarantee `result >= 1` should prevent div-by-zero counterexample"
        );

        // State-machine inductive invariant verification via Lean 4 `bv_decide`!
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        if !lean.parent().is_some_and(|d| d.join("cadical").is_file()) {
            return;
        }
        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 30,
            receipts_dir: None,
        };
        let sm = run_state_machine_audit(&census.files, &census.type_index, &contracts, &tc);
        assert_eq!(sm.structs_checked, 1);
        assert!(
            sm.proven_inductive >= 2,
            "new and safe_inc must be ProvenInductive; got {:?}",
            sm
        );
        assert_eq!(
            sm.violated, 1,
            "broken_inc must be refuted as Violated; got {:?}",
            sm
        );
        let viol = sm
            .results
            .iter()
            .find(|r| r.method_qual_name == "BoundedCounter::broken_inc")
            .expect("broken_inc result");
        assert_eq!(
            viol.verdict,
            crate::scan::state_machine::StateInvariantVerdict::Violated
        );
        assert!(viol.counterexample.is_some());
    }

    #[test]
    fn v7_section3_let_else_struct_slice_and_call_free_checked_ops() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub struct ChunkMeta {
    pub offset: usize,
    pub count: usize,
}

pub fn let_else_opt(opt: Option<u32>) -> u32 {
    let Some(x) = opt else {
        return 0;
    };
    x.saturating_add(1)
}

pub fn let_else_checked_mul(a: usize, b: usize) -> usize {
    let Some(p) = a.checked_mul(b) else {
        return 0;
    };
    p.saturating_sub(1)
}

pub fn let_else_slice_get(data: &[u32], idx: usize) -> u32 {
    let Some(v) = data.get(idx) else {
        return 0;
    };
    v.wrapping_add(1)
}

pub fn match_opt_scalar(opt: Option<u32>, k: u32) -> u32 {
    match opt {
        Some(v) => v.saturating_add(k),
        None => 0,
    }
}

pub fn sum_chunk_counts(items: &[ChunkMeta]) -> usize {
    let mut total = 0usize;
    for item in items {
        total += item.count;
    }
    total
}

pub fn hardened_math(a: usize, b: usize) -> usize {
    let q = a.div_ceil(b.max(1));
    let d = a.abs_diff(b);
    let m = if a.is_multiple_of(4) { 1usize } else { 0usize };
    q.saturating_add(d).saturating_add(m)
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let (rustc, host_triple) = test_rustc_and_triple();
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        let by_name: BTreeMap<&str, &IsolatedFunction> = iso
            .isolated
            .iter()
            .map(|f| (f.orig_qual_name.as_str(), f))
            .collect();

        for expected in [
            "let_else_opt",
            "let_else_checked_mul",
            "let_else_slice_get",
            "match_opt_scalar",
            "sum_chunk_counts",
            "hardened_math",
        ] {
            assert!(
                by_name.contains_key(expected),
                "expected `{expected}` to isolate cleanly; isolated={:?}, excluded={:?}",
                by_name.keys().collect::<Vec<_>>(),
                iso.excluded
            );
        }

        // Call-free Lean lowering: `hardened_math` and `let_else_checked_mul` must NOT
        // contain `div_ceil` / `abs_diff` / `is_multiple_of` / `saturating_add` / `checked_mul`
        // method calls in `fn_source`!
        let hm = by_name["hardened_math"];
        for forbidden in ["div_ceil", "abs_diff", "is_multiple_of", "saturating_add"] {
            assert!(
                !hm.fn_source.contains(forbidden),
                "fn_source should lower `{forbidden}` call-free:\n{}",
                hm.fn_source
            );
        }
        let lcm = by_name["let_else_checked_mul"];
        let lcm_body = lcm.fn_source.split_once('{').map(|(_, b)| b).unwrap_or("");
        assert!(
            !lcm_body.contains("checked_mul") && !lcm_body.contains("saturating_sub"),
            "fn_source body should lower checked_mul & saturating_sub call-free:\n{}",
            lcm.fn_source
        );

        // Prober catches real overflow in `sum_chunk_counts` (`total += item.count`)!
        let refs: Vec<&IsolatedFunction> = iso.isolated.iter().collect();
        let cex = probe_counterexamples(&refs, &BTreeMap::new(), &rustc);
        assert!(
            cex.contains_key(&by_name["sum_chunk_counts"].isolated_name),
            "must catch overflow in struct-slice loop sum_chunk_counts"
        );
        assert!(
            !cex.contains_key(&hm.isolated_name),
            "hardened_math must have zero counterexamples"
        );
    }

    #[test]
    fn v7_section2_profile_v2_auto_proofs_end_to_end() {
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        let cargo_anneal_bin = std::env::var_os("HOME")
            .map(|h| PathBuf::from(h).join(".cargo/bin/cargo-anneal"))
            .filter(|p| p.is_file());
        let Some(cargo_anneal_bin) = cargo_anneal_bin else {
            return;
        };
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub unsafe fn load_u32_auto(p: *const u32) -> u32 {
    unsafe { *p }
}

pub fn slice_identity<'a>(s: &'a [u8]) -> &'a [u8] {
    s
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let receipts_dir = tempfile::tempdir().unwrap();
        let tc = ScanToolchain {
            cargo_anneal_bin,
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: false,
            timeout_secs: 60,
            receipts_dir: Some(receipts_dir.path().to_path_buf()),
        };
        let v2 = run_v2_auto_proofs(&census.files, &census.type_index, &ContractBook::default(), &tc);
        assert_eq!(v2.candidates_matched, 2);
        assert_eq!(
            v2.verified_count, 2,
            "both RawPtrLoadU32 and SafeRefOrSliceIdentity must produce untainted Profile v2 Receipt v3; got {:?}",
            v2
        );
    }

    #[test]
    fn handles_rust_raw_identifiers_without_panicking() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub struct CliArgs {
    pub r#continue: usize,
    pub r#type: u32,
    pub name: String,
}

pub fn dispatch_raw_ident(args: &CliArgs, r#match: usize) -> usize {
    let _ = args.name.len();
    args.r#continue.saturating_add(r#match).saturating_add(args.r#type as usize)
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let (rustc, host_triple) = test_rustc_and_triple();
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        assert!(
            iso.isolated
                .iter()
                .any(|f| f.orig_qual_name == "dispatch_raw_ident"),
            "raw-identifier fields & params must isolate without panicking; excluded={:?}",
            iso.excluded
        );
    }

    #[test]
    fn v8_dir1_risk_weighted_await_projection_and_str_bounds() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub struct RemoteResp {
    pub count: usize,
    pub payload: String,
}

pub async fn fetch_remote_count() -> Result<usize, String> {
    Ok(42)
}

pub async fn fetch_remote_resp() -> Result<RemoteResp, String> {
    Ok(RemoteResp { count: 1, payload: String::new() })
}

pub fn pure_glue_label(name: String) -> String {
    name
}

pub async fn async_compute_stride(stride: usize) -> Result<usize, String> {
    let n = fetch_remote_count().await?;
    Ok(n * stride)
}

pub async fn async_resp_overflow(extra: usize) -> Result<usize, String> {
    let resp = fetch_remote_resp().await?;
    Ok(resp.count + extra)
}

pub fn str_unchecked_slice(s: &str, start: usize, end: usize) -> usize {
    s[start..end].len()
}

pub fn str_unchecked_split(s: &str, mid: usize) -> usize {
    let (a, _b) = s.split_at(mid);
    a.len()
}

pub fn str_guarded_split(s: &str, mid: usize) -> usize {
    if mid > s.len() {
        return 0;
    }
    let _ = s.split_at(mid);
    mid
}

pub fn align_next_mult(a: usize, b: usize) -> usize {
    a.next_multiple_of(b.max(1))
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        // Verify RiskClass separates pure IO/glue from critical arithmetic/bounds logic!
        let risk_map: BTreeMap<&str, RiskClass> = census.files[0]
            .functions
            .iter()
            .map(|f| (f.qual_name.as_str(), f.risk_class))
            .collect();
        assert_eq!(risk_map["pure_glue_label"], RiskClass::PureGlueIo);
        assert_eq!(risk_map["async_compute_stride"], RiskClass::CriticalLogic);
        assert_eq!(risk_map["str_unchecked_slice"], RiskClass::CriticalLogic);

        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let (rustc, host_triple) = test_rustc_and_triple();
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        let by_name: BTreeMap<&str, &IsolatedFunction> = iso
            .isolated
            .iter()
            .map(|f| (f.orig_qual_name.as_str(), f))
            .collect();

        for expected in [
            "async_compute_stride",
            "async_resp_overflow",
            "str_unchecked_slice",
            "str_unchecked_split",
            "str_guarded_split",
            "align_next_mult",
        ] {
            assert!(
                by_name.contains_key(expected),
                "expected `{expected}` to isolate; isolated={:?}, excluded={:?}",
                by_name.keys().collect::<Vec<_>>(),
                iso.excluded
            );
        }

        // `align_next_mult` must lower `next_multiple_of` and `max` call-free in Lean mode!
        let nm_body = by_name["align_next_mult"]
            .fn_source
            .split_once('{')
            .map(|(_, b)| b)
            .unwrap_or("");
        assert!(
            !nm_body.contains("next_multiple_of") && !nm_body.contains(".max("),
            "expected call-free Lean lowering, got:\n{}",
            by_name["align_next_mult"].fn_source
        );

        let refs: Vec<&IsolatedFunction> = iso.isolated.iter().collect();
        let cex = probe_counterexamples(&refs, &BTreeMap::new(), &rustc);
        assert!(
            cex.contains_key(&by_name["async_compute_stride"].isolated_name),
            "must catch multiplication overflow after `.await?`"
        );
        assert!(
            cex.contains_key(&by_name["async_resp_overflow"].isolated_name),
            "must catch addition overflow on struct returned by `.await?`"
        );
        assert!(
            cex.contains_key(&by_name["str_unchecked_slice"].isolated_name),
            "must catch out-of-bounds `&str[start..end]` slice panic"
        );
        assert!(
            cex.contains_key(&by_name["str_unchecked_split"].isolated_name),
            "must catch out-of-bounds `str::split_at(mid)` panic"
        );
        assert!(
            !cex.contains_key(&by_name["str_guarded_split"].isolated_name),
            "guarded `if mid > s.len()` split_at must not false-positive"
        );
    }

    #[test]
    fn v8_dir2_zero_trust_ai_prove_offline_contract_and_mock_llm_conron_loop() {
        use std::{
            io::{Read as _, Write as _},
            net::TcpListener,
        };
        use crate::scan::ai_prove::{
            AiProofOutcome, AiProveConfig, run_ai_prove, test_run_llm_verify_loop,
        };

        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        if !lean.parent().is_some_and(|d| d.join("cadical").is_file()) {
            return;
        }
        let (rustc, host_triple) = test_rustc_and_triple();

        // Part A: Offline `bv_decide`-certified `@anneal:requires` synthesis!
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub fn div_needs_precond(a: u32, b: u32) -> u32 {
    a / b
}
"#,
        )
        .unwrap();
        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        let target_iso = &iso.isolated[0];
        let mut iso_map = BTreeMap::new();
        iso_map.insert(target_iso.isolated_name.clone(), target_iso);
        let fake_verified = vec![crate::scan::prove::VerifiedFunctionReport {
            crate_name: target_iso.crate_name.clone(),
            rel_path: target_iso.rel_path.clone(),
            line: target_iso.line,
            qual_name: target_iso.orig_qual_name.clone(),
            isolated_name: target_iso.isolated_name.clone(),
            isolation_tier: target_iso.tier,
            isolation_notes: Vec::new(),
            contracts_applied: Vec::new(),
            verdict: FunctionVerdict::VerifiedUbFreeOverflowRisk,
            lean_replayed: true,
            replay_declarations: Some(1000),
            sandbox: Some("macos_seatbelt".to_owned()),
            receipt_path: None,
            receipt_sha256: None,
            mir_receipt_unified: false,
            mir_overflow_asserts: vec!["div_by_zero".to_owned()],
            smt_overflow_proven: false,
            smt_postcond_proven: false,
            from_cache: false,
            counterexample: None,
            diagnostic: None,
        }];
        let tc = ScanToolchain {
            cargo_anneal_bin: std::env::var_os("HOME")
                .map(|h| PathBuf::from(h).join(".cargo/bin/cargo-anneal"))
                .filter(|p| p.is_file())
                .unwrap_or_else(|| PathBuf::from("cargo-anneal")),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 60,
            receipts_dir: None,
        };
        let offline_summary = run_ai_prove(
            &AiProveConfig {
                enabled: true,
                endpoint: None,
                ..AiProveConfig::default()
            },
            &census.files,
            &iso_map,
            &fake_verified,
            &[],
            &tc,
        );
        assert_eq!(offline_summary.certified_contracts, 1);
        assert!(
            offline_summary.results[0]
                .suggested_contract
                .as_deref()
                .is_some_and(|c| c.contains("b > 0")),
            "expected certified non-zero divisor suggestion, got {:?}",
            offline_summary
        );

        // Part B: Zero-trust Mock LLM -> `cargo-anneal verify` (`con-ron`) loop!
        // Iter 1 returns a proof with `sorry` (MUST BE REJECTED by `con-ron`!),
        // Iter 2 returns a genuine sorry-free Profile v2 proof (MUST SUCCEED with Receipt v3!).
        if !tc.cargo_anneal_bin.is_file() {
            return;
        }
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let valid_spec = include_str!("../../assets/profile_v2/Spec.lean")
            .replace("rust-path-v1::load_u32", "rust-path-v1::load_u32_ai");
        let valid_proof = include_str!("../../assets/profile_v2/Proof.lean").to_owned();

        let server = std::thread::spawn(move || {
            for round in 1..=2 {
                let Ok((mut stream, _)) = listener.accept() else {
                    break;
                };
                let mut req_buf = [0u8; 16_384];
                let _ = stream.read(&mut req_buf);
                let content = if round == 1 {
                    format!(
                        "```lean Spec.lean\n{valid_spec}\n```\n```lean Proof.lean\nmodule\nprelude\nimport Spec\npublic import Expected\nnamespace Proof\npublic theorem verify : Expected.claim := by sorry\nend Proof\n```"
                    )
                } else {
                    format!("```lean Spec.lean\n{valid_spec}\n```\n```lean Proof.lean\n{valid_proof}\n```")
                };
                let body = serde_json::json!({
                    "choices": [{ "message": { "content": content } }]
                })
                .to_string();
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                    body.len()
                );
                let _ = stream.write_all(resp.as_bytes());
                let _ = stream.flush();
            }
        });

        let ai_res = test_run_llm_verify_loop(
            &format!("http://{addr}/v1/chat/completions"),
            &AiProveConfig {
                enabled: true,
                endpoint: Some(format!("http://{addr}/v1/chat/completions")),
                model: "mock-prover".to_owned(),
                api_key: None,
                max_iters: 3,
                max_targets: 1,
                ..AiProveConfig::default()
            },
            "#![no_std]\npub unsafe fn load_u32_ai(p: *const u32) -> u32 { unsafe { *p } }\n",
            true,
            &tc,
        );
        let _ = server.join();
        assert_eq!(
            ai_res.outcome,
            AiProofOutcome::ProvenReceiptV3,
            "zero-trust loop must reject iter 1 sorry and verify iter 2 via con-ron; got {:?}",
            ai_res
        );
        assert_eq!(ai_res.iterations_used, 2);
        assert!(ai_res.replayed_declarations.unwrap_or(0) > 1000);
    }

    #[test]
    fn v8_dir3_kani_export_generates_compilable_harnesses() {
        use crate::scan::kani_export::render_kani_harnesses;

        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
/// @anneal:requires n > 0
pub unsafe fn raw_read_at(p: *const u32, n: usize) -> u32 {
    unsafe { *p.add(n - 1) }
}

pub fn unbounded_loop_sum(data: &[u32], n: usize) -> u32 {
    let mut s = 0u32;
    let mut i = 0usize;
    while i < n && i < data.len() {
        s = s + data[i];
        i += 1;
    }
    s
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let (rustc, host_triple) = test_rustc_and_triple();
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        let report = build_report(
            tmp.path().to_string_lossy().into_owned(),
            &["demo".to_owned()],
            0,
            Vec::new(),
            iso.excluded,
            0,
            0,
            ScanExtraMetrics::default(),
            None,
            1,
        );
        let (src, count) = render_kani_harnesses(&report, &census.files, &BTreeMap::new());
        assert!(
            count >= 2,
            "must emit Kani harnesses for unsafe & unbounded loop critical functions; got {count}\n{src}"
        );
        assert!(src.contains("#[cfg(kani)]"));
        assert!(src.contains("#[kani::proof]"));
        assert!(src.contains("raw_read_at"));
        assert!(src.contains("unbounded_loop_sum"));

        // Verify the emitted file compiles cleanly with zero warnings under normal rustc!
        let kani_file = tmp.path().join("kani_harnesses.rs");
        fs::write(&kani_file, &src).unwrap();
        let status = Command::new(&rustc)
            .arg("--edition=2024")
            .arg("--crate-type=lib")
            .arg("--emit=metadata")
            .arg("-D")
            .arg("warnings")
            .arg("-o")
            .arg(tmp.path().join("kani.rmeta"))
            .arg(&kani_file)
            .status()
            .unwrap();
        assert!(status.success(), "emitted Kani harness file must compile cleanly under rustc");
    }

    #[test]
    fn handles_multi_workspace_monorepo_and_anon_const_assertions() {
        let tmp = tempfile::tempdir().unwrap();
        // Root has NO Cargo.toml — two independent sub-workspaces live underneath!
        let app_a = tmp.path().join("app-a");
        let app_b = tmp.path().join("app-b");
        fs::create_dir_all(app_a.join("src")).unwrap();
        fs::create_dir_all(app_b.join("src")).unwrap();
        fs::write(
            app_a.join("Cargo.toml"),
            "[package]\nname = \"app-a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        fs::write(
            app_b.join("Cargo.toml"),
            "[package]\nname = \"app-b\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        // Include compile-time `const _: usize = ...` referencing an external struct AND
        // a single-letter const `const a: usize = ...` that previously poisoned every slice!
        fs::write(
            app_a.join("src/lib.rs"),
            r#"
pub struct ExternalMarker;
const _: usize = core::mem::size_of::<ExternalMarker>();
const A: usize = 42;
pub fn add_a(x: usize) -> usize {
    x + A
}
"#,
        )
        .unwrap();
        fs::write(
            app_b.join("src/lib.rs"),
            r#"
const _: bool = core::mem::size_of::<usize>() >= 4;
pub fn mul_b(x: u32, y: u32) -> u32 {
    x * y
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        assert_eq!(
            census.crates.len(),
            2,
            "must discover both independent sub-workspaces in monorepo; got {:?}",
            census.crates.iter().map(|c| &c.name).collect::<Vec<_>>()
        );

        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let (rustc, host_triple) = test_rustc_and_triple();
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        assert_eq!(
            iso.isolated.len(),
            2,
            "neither app-a::add_a nor app-b::mul_b may fail preflight due to `const _` or substring const matching; excluded={:?}",
            iso.excluded
        );
        assert!(
            iso.excluded
                .iter()
                .all(|e| e.reason != ExclusionReason::IsolationCompileFailed)
        );
    }

    #[test]
    fn v9_unwrap_await_chain_duration_vec_map_combinators_and_const_generics() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
use std::collections::HashMap;
use std::ops::Range;
use std::time::Duration;

pub async fn fetch_quota() -> Result<usize, String> { Ok(10) }
pub async fn next_chunk() -> Option<usize> { Some(1) }

// #1: unwrap / expect proofs & refutations
pub fn opt_unguarded_unwrap(opt: Option<u32>) -> u32 {
    opt.unwrap()
}

pub fn opt_guarded_unwrap(opt: Option<u32>) -> u32 {
    if opt.is_none() {
        return 0;
    }
    opt.unwrap()
}

pub fn slice_first_unguarded(data: &[u32]) -> u32 {
    *data.first().unwrap()
}

pub fn slice_first_guarded(data: &[u32]) -> u32 {
    if data.is_empty() {
        return 0;
    }
    *data.first().unwrap()
}

pub fn checked_mul_unwrap(a: usize, b: usize) -> usize {
    a.checked_mul(b).unwrap()
}

// #2: anyhow/Result `.await.context()?` chain + async `while let Some(x)` stream loop
pub async fn async_context_chain(mult: usize) -> Result<usize, String> {
    let q = fetch_quota().await.map_err(|e| e)?;
    Ok(q * mult)
}

pub async fn async_stream_accum() -> usize {
    let mut total = 0usize;
    while let Some(chunk) = next_chunk().await {
        total += chunk;
    }
    total
}

// #3: Vec mutation bounds, HashMap indexing, Duration arithmetic, Range & tuple params
pub fn vec_remove_unchecked(v: &mut Vec<u32>, idx: usize) -> u32 {
    v.remove(idx)
}

pub fn map_index_unguarded(m: &HashMap<u32, usize>, k: u32) -> usize {
    m[&k]
}

pub fn map_index_guarded(m: &HashMap<u32, usize>, k: u32) -> usize {
    if !m.contains_key(&k) {
        return 0;
    }
    m[&k]
}

pub fn duration_sub_underflow(a: Duration, b: Duration) -> u64 {
    let diff = a - b;
    diff.as_secs()
}

pub fn range_and_tuple_math((lo, hi): (usize, usize), r: Range<usize>) -> usize {
    let span = r.len();
    lo.saturating_add(hi).saturating_add(span)
}

// #4: Option/Iterator combinators & call-free checked_*.unwrap_or
pub fn opt_map_unwrap_or(opt: Option<u32>) -> u32 {
    opt.map(|x| x * 2u32).unwrap_or(0)
}

pub fn checked_add_unwrap_or_safe(a: usize, b: usize) -> usize {
    a.checked_add(b).unwrap_or(0)
}

pub fn iter_enumerate_overflow(data: &[usize]) -> usize {
    let mut acc = 0usize;
    for (i, x) in data.iter().enumerate() {
        acc += i * x;
    }
    acc
}

// #5: Multi-generic + `const N: usize` monomorphization
pub fn const_generic_bytes<T: Copy, const N: usize>(count: usize) -> usize {
    count * N * std::mem::size_of::<T>()
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let (rustc, host_triple) = test_rustc_and_triple();
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        let by_name: BTreeMap<&str, &IsolatedFunction> = iso
            .isolated
            .iter()
            .map(|f| (f.orig_qual_name.as_str(), f))
            .collect();

        for expected in [
            "opt_unguarded_unwrap",
            "opt_guarded_unwrap",
            "slice_first_unguarded",
            "slice_first_guarded",
            "checked_mul_unwrap",
            "async_context_chain",
            "async_stream_accum",
            "vec_remove_unchecked",
            "map_index_unguarded",
            "map_index_guarded",
            "duration_sub_underflow",
            "range_and_tuple_math",
            "opt_map_unwrap_or",
            "checked_add_unwrap_or_safe",
            "iter_enumerate_overflow",
            "const_generic_bytes",
        ] {
            assert!(
                by_name.contains_key(expected),
                "expected `{expected}` to isolate; isolated={:?}, excluded={:?}",
                by_name.keys().collect::<Vec<_>>(),
                iso.excluded
            );
        }

        // `checked_add_unwrap_or_safe` must lower call-free in Lean mode!
        let ca_body = by_name["checked_add_unwrap_or_safe"]
            .fn_source
            .split_once('{')
            .map(|(_, b)| b)
            .unwrap_or("");
        assert!(
            !ca_body.contains("checked_add") && !ca_body.contains("unwrap_or"),
            "expected call-free Lean lowering for checked_add().unwrap_or(), got:\n{}",
            by_name["checked_add_unwrap_or_safe"].fn_source
        );
        assert!(
            by_name["const_generic_bytes"]
                .notes
                .iter()
                .any(|n| n.contains("N=4usize"))
        );

        let refs: Vec<&IsolatedFunction> = iso.isolated.iter().collect();
        let cex = probe_counterexamples(&refs, &BTreeMap::new(), &rustc);

        // Unguarded bugs MUST be caught:
        for must_catch in [
            "opt_unguarded_unwrap",
            "slice_first_unguarded",
            "checked_mul_unwrap",
            "async_context_chain",
            "async_stream_accum",
            "vec_remove_unchecked",
            "map_index_unguarded",
            "duration_sub_underflow",
            "opt_map_unwrap_or",
            "iter_enumerate_overflow",
            "const_generic_bytes",
        ] {
            assert!(
                cex.contains_key(&by_name[must_catch].isolated_name),
                "must catch concrete counterexample for `{must_catch}`"
            );
        }

        // Guarded & safe functions MUST have ZERO false positives:
        for must_be_clean in [
            "opt_guarded_unwrap",
            "slice_first_guarded",
            "map_index_guarded",
            "range_and_tuple_math",
            "checked_add_unwrap_or_safe",
        ] {
            assert!(
                !cex.contains_key(&by_name[must_be_clean].isolated_name),
                "guarded/safe `{must_be_clean}` must NOT false-positive; got {:?}",
                cex.get(&by_name[must_be_clean].isolated_name)
            );
        }
    }

    #[test]
    fn v9_float_slice_audit_and_partial_cmp_unwrap_panic() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub fn sort_scores_nan_bomb(scores: &mut [f64]) {
    scores.sort_by(|a, b| a.partial_cmp(b).unwrap());
}

pub fn slice_mean_empty_nan(vals: &[f64]) -> f64 {
    let mut sum = 0.0f64;
    for &x in vals {
        sum += x;
    }
    sum / (vals.len() as f64)
}

pub fn slice_exp_overflow_inf(vals: &[f64]) -> Vec<f64> {
    vals.iter().map(|x| x.exp()).collect()
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let (rustc, host_triple) = test_rustc_and_triple();
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        let fa = run_float_audit(&census.files, &iso.excluded, &census.type_index, &rustc);
        assert_eq!(fa.float_functions_audited, 3, "got {:?}", fa);
        assert!(
            fa.findings
                .iter()
                .any(|f| f.qual_name == "sort_scores_nan_bomb"
                    && f.kind == crate::scan::float_audit::FloatFindingKind::Panic),
            "must catch NaN partial_cmp().unwrap() panic; got {:?}",
            fa.findings
        );
        assert!(
            fa.findings
                .iter()
                .any(|f| f.qual_name == "slice_mean_empty_nan"
                    && f.kind == crate::scan::float_audit::FloatFindingKind::NanFromFinite),
            "must catch empty-slice 0.0/0.0 NaN; got {:?}",
            fa.findings
        );
        assert!(
            fa.findings
                .iter()
                .any(|f| f.qual_name == "slice_exp_overflow_inf"
                    && f.kind == crate::scan::float_audit::FloatFindingKind::InfFromFinite),
            "must catch exp(MAX) -> Infinity; got {:?}",
            fa.findings
        );
    }

    #[test]
    fn v10_big_fish_1_cross_crate_newtypes_aliases_extractors_and_eco_types() {
        let tmp = tempfile::tempdir().unwrap();
        let core_src = tmp.path().join("crates/core/src");
        let api_src = tmp.path().join("apps/api/src");
        fs::create_dir_all(&core_src).unwrap();
        fs::create_dir_all(&api_src).unwrap();
        fs::write(
            tmp.path().join("Cargo.toml"),
            "[workspace]\nmembers = [\"crates/core\", \"apps/api\"]\nresolver = \"2\"\n",
        )
        .unwrap();
        fs::write(
            tmp.path().join("crates/core/Cargo.toml"),
            "[package]\nname = \"demo_core\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        fs::write(
            tmp.path().join("apps/api/Cargo.toml"),
            "[package]\nname = \"demo_api\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        fs::write(
            core_src.join("lib.rs"),
            r#"
pub type TokenBudget = u64;
pub struct UserId(pub u64);

pub struct QuotaConfig {
    pub max_tokens: TokenBudget,
    pub owner: UserId,
}
"#,
        )
        .unwrap();
        fs::write(
            api_src.join("lib.rs"),
            r#"
pub fn handle_quota(State(cfg): State<QuotaConfig>, used: TokenBudget, uid: UserId) -> u64 {
    let base = cfg.max_tokens - used;
    base + uid.0
}

pub fn split_frame_unguarded(mut buf: Bytes, n: usize) -> usize {
    let _head = buf.split_to(n);
    n + 1
}

pub fn ts_delta(a: DateTime<Utc>, b: DateTime<Utc>) -> i64 {
    a.timestamp() - b.timestamp()
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        assert_eq!(census.type_index.type_aliases.get("TokenBudget"), Some(&crate::scan::discovery::ScalarTy::U64));
        assert_eq!(census.type_index.newtype_scalars.get("UserId"), Some(&crate::scan::discovery::ScalarTy::U64));

        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let (rustc, host_triple) = test_rustc_and_triple();
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        for fname in ["handle_quota", "split_frame_unguarded", "ts_delta"] {
            assert!(
                iso.isolated.iter().any(|f| f.orig_qual_name == fname),
                "expected `{fname}` to isolate across crates/eco-types; excluded={:?}",
                iso.excluded
            );
        }
    }

    #[test]
    fn v10_big_fish_2_caller_obligations_proves_guarded_and_refutes_unguarded() {
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
/// @anneal:requires d > 0 && d <= 100
pub fn div_scaled(x: u64, d: u64) -> u64 {
    x / d
}

pub fn good_caller(a: u64, b: u64) -> u64 {
    if b == 0 || b > 100 {
        return 0;
    }
    div_scaled(a, b)
}

pub fn bad_caller(a: u64, b: u64) -> u64 {
    div_scaled(a, b)
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 60,
            receipts_dir: None,
        };
        let co = run_caller_obligations_audit(&census.files, &census.type_index, &contracts, &tc);
        assert_eq!(co.callees_with_requires, 1, "got {:?}", co);
        assert_eq!(co.proven, 1, "good_caller must be PROVEN; got {:?}", co);
        assert_eq!(co.violated, 1, "bad_caller must be VIOLATED; got {:?}", co);
        assert!(
            co.results.iter().any(|r| r.caller_qual_name == "bad_caller"
                && r.verdict == crate::scan::caller_obligations::CallerObligationVerdict::Violated),
            "got {:?}",
            co.results
        );
    }

    #[test]
    fn v10_big_fish_3_unbounded_loop_invariant_induction_and_synthesis() {
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
/// @anneal:requires n <= 1_000_000
/// @anneal:ensures result == n
pub fn count_to_good(n: u64) -> u64 {
    let mut i: u64 = 0;
    // @anneal:loop_invariant i <= n
    while i < n {
        i += 1;
    }
    i
}

/// @anneal:requires n <= 1_000_000
pub fn count_to_bad_step(n: u64) -> u64 {
    let mut i: u64 = 0;
    // @anneal:loop_invariant i <= n
    while i < n {
        i += 2;
    }
    i
}

/// @anneal:requires n <= 1_000_000
pub fn count_to_auto_synth(n: u64) -> u64 {
    let mut i: u64 = 0;
    while i < n {
        i += 1;
    }
    i
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 60,
            receipts_dir: None,
        };
        let li = run_loop_invariant_audit(&census.files, &census.type_index, &contracts, &tc, true);
        assert!(
            li.results.iter().any(|r| r.qual_name == "count_to_good"
                && r.verdict == crate::scan::loop_invariants::LoopInvariantVerdict::ProvenInductive
                && r.postcond_proved),
            "count_to_good must be PROVEN INDUCTIVE + postcondition; got {:?}",
            li
        );
        assert!(
            li.results.iter().any(|r| r.qual_name == "count_to_bad_step"
                && r.verdict == crate::scan::loop_invariants::LoopInvariantVerdict::Refuted
                && r.failure_stage.as_deref() == Some("inductive_step")),
            "count_to_bad_step must be REFUTED at inductive_step; got {:?}",
            li
        );
        assert!(
            li.results.iter().any(|r| r.qual_name == "count_to_auto_synth"
                && r.verdict == crate::scan::loop_invariants::LoopInvariantVerdict::ProvenInductive
                && r.synthesized),
            "count_to_auto_synth must auto-synthesize and prove i <= n; got {:?}",
            li
        );
    }

    #[test]
    fn v10_big_fish_4_concurrency_locks_and_enum_state_transitions() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
/// @anneal:transitions Pending -> Paid | Cancelled; Paid -> Shipped | Refunded; Shipped -> Delivered
#[derive(PartialEq, Eq)]
pub enum OrderState {
    Pending,
    Paid,
    Shipped,
    Delivered,
    Cancelled,
    Refunded,
}

pub struct OrderService {
    pub state: OrderState,
    pub lock_a: std::sync::Mutex<u64>,
    pub lock_b: std::sync::Mutex<u64>,
}

impl OrderService {
    pub async fn bad_hold_sync_lock(&self) {
        let g = self.lock_a.lock().unwrap();
        let _ = *g;
        do_io().await;
    }

    pub async fn good_drop_sync_lock(&self) {
        let g = self.lock_a.lock().unwrap();
        let _ = *g;
        drop(g);
        do_io().await;
    }

    pub fn transfer_ab(&self) {
        let _a = self.lock_a.lock().unwrap();
        let _b = self.lock_b.lock().unwrap();
    }

    pub fn transfer_ba(&self) {
        let _b = self.lock_b.lock().unwrap();
        let _a = self.lock_a.lock().unwrap();
    }

    pub async fn ship_order_guarded(&mut self) {
        if self.state != OrderState::Paid {
            return;
        }
        do_io().await;
        self.state = OrderState::Shipped;
    }

    pub fn refund_order_unguarded(&mut self) {
        self.state = OrderState::Refunded;
    }
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let cp = run_concurrency_and_protocol_audit(&census.files, &census.type_index);
        assert_eq!(
            cp.sync_locks_across_await.len(),
            1,
            "only bad_hold_sync_lock should trigger sync_locks_across_await; got {:?}",
            cp
        );
        assert_eq!(cp.sync_locks_across_await[0].qual_name, "OrderService::bad_hold_sync_lock");
        assert_eq!(
            cp.lock_order_cycles.len(),
            1,
            "transfer_ab + transfer_ba must yield 1 lock-order deadlock cycle; got {:?}",
            cp
        );
        assert_eq!(cp.transitions_proved, 1, "ship_order_guarded must be proved; got {:?}", cp);
        assert_eq!(
            cp.illegal_transitions.len(),
            1,
            "refund_order_unguarded must be flagged; got {:?}",
            cp
        );
        assert_eq!(
            cp.illegal_transitions[0].method_qual_name,
            "OrderService::refund_order_unguarded"
        );
    }

    #[test]
    fn v10_big_fish_5_unsafe_ffi_memory_safety_bv_decide() {
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub unsafe fn bad_raw_parts<'a>(ptr: *const u64, len: usize) -> &'a [u64] {
    unsafe { std::slice::from_raw_parts(ptr, len) }
}

pub unsafe fn good_raw_parts<'a>(ptr: *const u64, len: usize) -> &'a [u64] {
    if ptr.is_null() || len > 1024 {
        return &[];
    }
    unsafe { std::slice::from_raw_parts(ptr, len) }
}

pub unsafe fn bad_unchecked(s: &[u32], idx: usize) -> u32 {
    unsafe { *s.get_unchecked(idx) }
}

pub fn good_unchecked(s: &[u32], idx: usize) -> u32 {
    if idx >= s.len() {
        return 0;
    }
    unsafe { *s.get_unchecked(idx) }
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 60,
            receipts_dir: None,
        };
        let v2 = run_v2_auto_proofs(&census.files, &census.type_index, &contracts, &tc);
        assert_eq!(v2.unsafe_ops_checked, 6, "got {:?}", v2);
        assert_eq!(v2.unsafe_ops_proved, 3, "good_raw_parts (2) + good_unchecked (1) must be proved; got {:?}", v2);
        assert_eq!(v2.unsafe_ops_refuted, 3, "bad_raw_parts (2) + bad_unchecked (1) must be refuted; got {:?}", v2);
    }

    #[test]
    fn v11_pillar_1_termination_decreases_and_allocation_bounds() {
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub fn halving_terminates(mut n: u64) -> u64 {
    // @anneal:decreases n
    while n > 0 {
        n = n >> 1;
    }
    n
}

/// @anneal:decreases n
pub fn rec_countdown_good(n: u64) -> u64 {
    if n == 0 {
        return 0;
    }
    rec_countdown_good(n - 1)
}

/// @anneal:decreases n
pub fn rec_countdown_bad(n: u64) -> u64 {
    if n == 0 {
        return 0;
    }
    rec_countdown_bad(n)
}

pub fn alloc_unbounded(n: usize) -> Vec<u8> {
    Vec::with_capacity(n)
}

pub fn alloc_bounded(n: usize) -> Vec<u8> {
    if n > 65536 {
        return Vec::new();
    }
    Vec::with_capacity(n)
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 60,
            receipts_dir: None,
        };
        let li = run_loop_invariant_audit(&census.files, &census.type_index, &contracts, &tc, false);
        assert_eq!(li.termination_proved, 2, "halving + rec_countdown_good must prove termination; got {:?}", li);
        assert_eq!(li.termination_refuted, 1, "rec_countdown_bad must refute termination; got {:?}", li);
        assert_eq!(li.alloc_bounds_proved, 1, "alloc_bounded must be proved bounded; got {:?}", li);
        assert_eq!(li.alloc_bounds_refuted, 1, "alloc_unbounded must be flagged; got {:?}", li);
    }

    #[test]
    fn v11_pillar_2_relational_equiv_idempotent_roundtrip_monotonic() {
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub fn mul8_ref(x: u32) -> u32 {
    x * 8
}

/// @anneal:equiv mul8_ref
pub fn mul8_fast(x: u32) -> u32 {
    x << 3
}

/// @anneal:equiv mul8_ref
pub fn mul8_buggy(x: u32) -> u32 {
    x << 2
}

/// @anneal:idempotent
pub fn clamp_100(x: u64) -> u64 {
    if x > 100 { 100 } else { x }
}

/// @anneal:roundtrip xor_decode
pub fn xor_encode(x: u32) -> u32 {
    x ^ 0x5A5A5A5A
}

pub fn xor_decode(y: u32) -> u32 {
    y ^ 0x5A5A5A5A
}

/// @anneal:requires x <= 1_000_000
/// @anneal:monotonic
pub fn linear_fee(x: u64) -> u64 {
    x * 3 + 10
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 60,
            receipts_dir: None,
        };
        let rel = run_relational_audit(&census.files, &census.type_index, &tc);
        assert_eq!(rel.properties_checked, 5, "got {:?}", rel);
        assert_eq!(rel.proved, 4, "mul8_fast, clamp_100, xor_encode, linear_fee must be PROVED; got {:?}", rel);
        assert_eq!(rel.refuted, 1, "mul8_buggy must be REFUTED; got {:?}", rel);
    }

    #[test]
    fn v11_pillar_3_security_secret_timing_taint_and_authz() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub fn bad_auth(api_secret: SecretString, provided: &str) -> bool {
    info!("checking {}", api_secret);
    api_secret == provided
}

pub fn bad_handler(Query(fname): Query<String>) {
    let sql = format!("SELECT * FROM users WHERE name = '{}'", fname);
    let _ = sql;
    let _ = std::fs::read(fname);
}

pub fn good_handler(Query(fname): Query<String>) -> Result<Vec<u8>, ()> {
    if fname.contains("..") {
        return Err(());
    }
    Ok(std::fs::read(fname).unwrap_or_default())
}

/// @anneal:requires_authz check_tenant
pub fn good_delete(tenant: u64, id: u64) -> Result<(), ()> {
    check_tenant(tenant)?;
    Ok(())
}

/// @anneal:requires_authz check_tenant
pub fn bad_delete(is_admin_hint: bool, tenant: u64) -> Result<(), ()> {
    if is_admin_hint {
        return Ok(());
    }
    check_tenant(tenant)?;
    Ok(())
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: None,
            lean_bin: None,
            rustc_bin: rustc,
            sysroot: PathBuf::new(),
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: false,
            timeout_secs: 60,
            receipts_dir: None,
        };
        let sf = run_security_flow_audit(&census.files, &census.type_index, &tc);
        assert!(
            sf.findings.iter().any(|f| f.kind == crate::scan::security_flow::SecurityFindingKind::SecretLeak),
            "must detect secret logged via info!; got {:?}",
            sf
        );
        assert!(
            sf.findings.iter().any(|f| f.kind == crate::scan::security_flow::SecurityFindingKind::TimingSideChannel),
            "must detect == on secret; got {:?}",
            sf
        );
        assert!(
            sf.findings.iter().filter(|f| f.kind == crate::scan::security_flow::SecurityFindingKind::TaintUnsanitized && f.qual_name == "bad_handler").count() >= 2,
            "must detect SQL format! + fs::read taint in bad_handler; got {:?}",
            sf
        );
        assert!(
            !sf.findings.iter().any(|f| f.qual_name == "good_handler"),
            "sanitized good_handler must be clean; got {:?}",
            sf
        );
        assert_eq!(sf.authz_contracts_checked, 2);
        assert_eq!(sf.authz_contracts_proved, 1, "good_delete proved, bad_delete flagged; got {:?}", sf);
        assert!(
            sf.findings.iter().any(|f| f.qual_name == "bad_delete" && f.kind == crate::scan::security_flow::SecurityFindingKind::MissingAuthzGuard),
            "got {:?}",
            sf
        );
    }

    #[test]
    fn v11_pillar_4_formal_float_interval_proofs() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
/// @anneal:float_domain x in [-8.0, 8.0]
/// @anneal:float_ensures finite
pub fn silu_safe(x: f64) -> f64 {
    x / (1.0 + (-x).exp())
}

/// @anneal:float_domain x in [-1.0, 1.0]
/// @anneal:float_ensures finite
pub fn div_zero_unsafe(x: f64) -> f64 {
    1.0 / x
}

pub fn ref_quad(x: f64) -> f64 {
    x * x + 1.0
}

/// @anneal:float_domain x in [-1.0, 1.0]
/// @anneal:float_approx ref_quad eps=0.1
pub fn approx_quad_ok(x: f64) -> f64 {
    x * x + 1.01
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let fa = run_float_audit(&census.files, &[], &census.type_index, &rustc);
        assert_eq!(fa.interval_proofs_checked, 3, "got {:?}", fa);
        assert_eq!(fa.interval_proofs_proved, 2, "silu_safe + approx_quad_ok must be proved; got {:?}", fa);
        assert_eq!(fa.interval_proofs_failed, 1, "div_zero_unsafe must fail finite proof; got {:?}", fa);
    }

    #[test]
    fn v11_pillar_5_arm64_atomics_and_channel_liveness() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
pub fn bad_publish(ptr: *mut u64, ready: &AtomicBool) {
    unsafe { *ptr = 42; }
    ready.store(true, Ordering::Relaxed);
}

pub fn bad_subscribe(ptr: *const u64, ready: &AtomicBool) -> u64 {
    while !ready.load(Ordering::Relaxed) {}
    unsafe { *ptr }
}

pub fn bad_send_under_lock(mu: &std::sync::Mutex<u64>, tx: &std::sync::mpsc::SyncSender<u64>) {
    let g = mu.lock().unwrap();
    let _ = tx.send(*g);
}

pub fn good_send_after_drop(mu: &std::sync::Mutex<u64>, tx: &std::sync::mpsc::SyncSender<u64>) {
    let g = mu.lock().unwrap();
    let v = *g;
    drop(g);
    let _ = tx.send(v);
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let cp = run_concurrency_and_protocol_audit(&census.files, &census.type_index);
        assert_eq!(cp.weak_atomic_orderings.len(), 2, "both bad_publish and bad_subscribe must be caught; got {:?}", cp);
        assert_eq!(cp.channel_liveness_risks.len(), 1, "only bad_send_under_lock must be caught; got {:?}", cp);
        assert_eq!(cp.channel_liveness_risks[0].qual_name, "bad_send_under_lock");
    }

    #[test]
    fn v11_pillar_6_rust_metal_abi_layout_and_gpu_dispatch() {
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        let shaders_dir = tmp.path().join("shaders");
        fs::create_dir_all(&src_dir).unwrap();
        fs::create_dir_all(&shaders_dir).unwrap();

        fs::write(
            shaders_dir.join("ops.metal"),
            r#"
struct GoodParams {
    uint s;
    uint d;
    float eps;
};

struct BadParams {
    uint s;
    ulong d;
    float eps;
};
"#,
        )
        .unwrap();

        fs::write(
            src_dir.join("lib.rs"),
            r#"
#[repr(C)]
pub struct GoodParams {
    pub s: u32,
    pub d: u32,
    pub eps: f32,
}

#[repr(C)]
pub struct BadParams {
    pub s: u32,
    pub d: u32,
    pub eps: f32,
}

pub fn dispatch_good(batch: &mut Batch, d: usize) {
    if d == 0 {
        return;
    }
    let tg_x = d.min(256);
    batch.dispatch_threads((d, 1usize, 1usize), (tg_x, 1usize, 1usize));
}

pub fn dispatch_bad(batch: &mut Batch, d: usize) {
    let tg_x = d.min(256);
    batch.dispatch_threads((d, 1usize, 1usize), (tg_x, 1usize, 1usize));
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 60,
            receipts_dir: None,
        };
        let gf = run_gpu_ffi_audit(tmp.path(), &census.files, &census.type_index, &contracts, &tc);
        assert_eq!(gf.abi_layouts_checked, 2, "got {:?}", gf);
        assert_eq!(gf.abi_layouts_proved, 1, "GoodParams must match byte-for-byte; got {:?}", gf);
        assert_eq!(gf.abi_mismatches, 1, "BadParams (u32 vs ulong) must mismatch; got {:?}", gf);
        assert_eq!(gf.gpu_dispatches_checked, 2, "got {:?}", gf);
        assert_eq!(gf.gpu_dispatches_proved, 1, "dispatch_good must be proved safe; got {:?}", gf);
        assert_eq!(gf.gpu_dispatches_refuted, 1, "dispatch_bad (d=0 -> tg_x=0) must be refuted; got {:?}", gf);
    }

    #[test]
    fn v12_frontier_1_lean_2safety_noninterference_implicit_flow() {
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
/// @anneal:noninterference secret
pub fn safe_public_only(public_id: u64, secret: u64) -> u64 {
    let _masked = secret ^ secret;
    public_id.wrapping_add(1)
}

/// @anneal:noninterference secret
pub fn leaky_implicit_flow(public_id: u64, secret: u64) -> u64 {
    if secret == 42 {
        public_id.wrapping_add(1)
    } else {
        public_id.wrapping_add(2)
    }
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 60,
            receipts_dir: None,
        };
        let sf = run_security_flow_audit(&census.files, &census.type_index, &tc);
        assert_eq!(sf.noninterference_checked, 2, "got {:?}", sf);
        assert_eq!(sf.noninterference_proved, 1, "safe_public_only must be proved non-interferent; got {:?}", sf);
        assert_eq!(sf.noninterference_refuted, 1, "leaky_implicit_flow must be refuted; got {:?}", sf);
        assert!(
            sf.findings.iter().any(|f| f.qual_name == "leaky_implicit_flow"
                && f.kind == crate::scan::security_flow::SecurityFindingKind::NonInterferenceViolation),
            "got {:?}",
            sf.findings
        );
    }

    #[test]
    fn v12_frontier_2_lean_state_machine_deadlock_freedom() {
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
/// @anneal:transitions Pending -> Paid | Cancelled; Paid -> Delivered | Refunded
/// @anneal:terminal Delivered | Cancelled | Refunded
pub enum GoodOrder {
    Pending,
    Paid,
    Delivered,
    Cancelled,
    Refunded,
}

/// @anneal:transitions Init -> Running; Running -> StuckA; StuckA -> StuckB; StuckB -> StuckA
/// @anneal:terminal Done
pub enum DeadlockedJob {
    Init,
    Running,
    StuckA,
    StuckB,
    Done,
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 60,
            receipts_dir: None,
        };
        let sm = run_state_machine_audit(&census.files, &census.type_index, &contracts, &tc);
        assert_eq!(sm.liveness_enums_checked, 2, "got {:?}", sm);
        assert_eq!(sm.liveness_deadlock_free, 1, "GoodOrder must be proved deadlock-free; got {:?}", sm);
        assert_eq!(sm.liveness_deadlocked, 1, "DeadlockedJob must be caught; got {:?}", sm);
        let bad = sm.liveness_results.iter().find(|r| r.enum_name == "DeadlockedJob").unwrap();
        assert!(bad.deadlocked_states.contains(&"StuckA".to_owned()), "got {:?}", bad);
    }

    #[test]
    fn v12_frontier_4_gpu_kernel_lean_bounds_race_and_barrier_divergence() {
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        let shaders_dir = tmp.path().join("shaders");
        fs::create_dir_all(&src_dir).unwrap();
        fs::create_dir_all(&shaders_dir).unwrap();
        fs::write(src_dir.join("lib.rs"), "pub fn placeholder() -> u32 { 0 }\n").unwrap();
        fs::write(
            shaders_dir.join("test_ops.metal"),
            r#"
kernel void good_2d_kernel(
    device float* out [[buffer(0)]],
    constant uint& cols [[buffer(1)]],
    constant uint& rows [[buffer(2)]],
    uint2 gid [[thread_position_in_grid]]
) {
    uint c = gid.x;
    uint r = gid.y;
    if (c >= cols || r >= rows) return;
    out[r * cols + c] = 1.0f;
}

kernel void racy_2d_kernel(
    device float* out [[buffer(0)]],
    constant uint& rows [[buffer(1)]],
    uint2 gid [[thread_position_in_grid]]
) {
    uint c = gid.x;
    uint r = gid.y;
    if (r >= rows) return;
    out[r] = 1.0f;
}

kernel void divergent_barrier_kernel(
    device float* out [[buffer(0)]],
    uint tid [[thread_position_in_threadgroup]]
) {
    if (tid < 16) {
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    out[tid] = 0.0f;
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 60,
            receipts_dir: None,
        };
        let gf = run_gpu_ffi_audit(tmp.path(), &census.files, &census.type_index, &contracts, &tc);
        assert_eq!(gf.gpu_kernels_analyzed, 3, "got {:?}", gf);
        assert!(
            gf.kernel_results.iter().any(|r| r.kernel_name == "good_2d_kernel" && r.bounds_proved && r.race_free_proved),
            "good_2d_kernel must prove BOTH bounds & race-freedom in Lean 4; got {:?}",
            gf.kernel_results
        );
        assert!(
            gf.kernel_results.iter().any(|r| r.kernel_name == "racy_2d_kernel" && !r.race_free_proved),
            "racy_2d_kernel must fail write-race injectivity; got {:?}",
            gf.kernel_results
        );
        assert_eq!(gf.barrier_divergences.len(), 1, "divergent_barrier_kernel must be caught; got {:?}", gf.barrier_divergences);
        assert_eq!(gf.barrier_divergences[0].kernel_name, "divergent_barrier_kernel");
    }

    #[test]
    fn v12_frontier_5_and_6_collections_and_unbounded_nat_algebraic_lean_proofs() {
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
/// @anneal:requires b > 0
/// @anneal:algebraic result * b >= a
pub fn div_ceil_nat(a: u64, b: u64) -> u64 {
    a.div_ceil(b)
}

/// @anneal:requires cols > 0 && c < cols && r < rows
/// @anneal:algebraic result < rows * cols
pub fn flat_2d_index(r: usize, c: usize, rows: usize, cols: usize) -> usize {
    r * cols + c
}

/// @anneal:preserves_len
pub fn map_double_good(xs: &[u64]) -> Vec<u64> {
    xs.iter().map(|x| x.saturating_mul(2)).collect()
}

/// @anneal:preserves_len
pub fn filter_pos_bad(xs: &[u64]) -> Vec<u64> {
    xs.iter().copied().filter(|x| *x > 0).collect()
}

/// @anneal:binary_search
pub fn bsearch_good(xs: &[u64], target: u64) -> Option<usize> {
    let mut lo = 0usize;
    let mut hi = xs.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if xs[mid] == target {
            return Some(mid);
        } else if xs[mid] < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    None
}

/// @anneal:sorted
pub fn prefix_sum_sorted(xs: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut acc = 0u64;
    for &x in xs {
        acc = acc.saturating_add(x);
        out.push(acc);
    }
    out
}

/// @anneal:requires cap > 0
/// @anneal:collection_inv (head + len) % cap < cap
pub fn ring_write_slot(head: usize, len: usize, cap: usize) -> usize {
    (head + len) % cap
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 60,
            receipts_dir: None,
        };

        let alg = run_algebraic_lean_proofs(&census.files, &census.type_index.unit_enums, &tc);
        let explicit_nat: Vec<_> = alg
            .results
            .iter()
            .filter(|r| r.solver == "lean4-nat-omega-grind")
            .collect();
        assert_eq!(explicit_nat.len(), 2, "got {:?}", alg);
        assert!(
            explicit_nat.iter().all(|r| r.proved) && alg.failed == 0,
            "both div_ceil_nat and flat_2d_index must be proved by Lean 4 Nat omega/grind; got {:?}",
            alg
        );

        let col = run_collection_lean_proofs(&census.files, &census.type_index, &tc);
        assert_eq!(col.properties_checked, 5, "got {:?}", col);
        assert_eq!(col.proved, 4, "map_double_good, bsearch_good, prefix_sum_sorted, ring_write_slot must be proved; got {:?}", col);
        assert_eq!(col.failed, 1, "filter_pos_bad must fail preserves_len; got {:?}", col);
    }

    #[test]
    fn v13_prelude_patterns_generic_monomorphization_mut_slice_and_deep_gpu_kernels() {
        use crate::scan::gpu_ffi::run_gpu_ffi_audit;
        use crate::scan::smt_bv::run_algebraic_lean_proofs;

        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };

        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            tmp.path().join("Cargo.toml"),
            "[package]\nname = \"v13_demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
use std::path::Path;

pub struct RingBuf<T> {
    pub head: usize,
    pub len: usize,
    pub cap: usize,
    _marker: core::marker::PhantomData<T>,
}

impl<T> RingBuf<T> {
    /// @anneal:pattern ring_buffer
    /// @anneal:requires self.cap > 0
    pub fn next_slot(&self) -> usize {
        self.head.wrapping_add(self.len) % self.cap
    }
}

/// @anneal:pattern ceil_div_tile
pub fn load_with_path(p: impl AsRef<Path>, n: usize, tile: usize) -> usize {
    let _ = p.as_ref();
    if tile == 0 { return 0; }
    n / tile
}

pub fn write_and_swap(buf: &mut [u64], i: usize, j: usize, v: u64) {
    if i < buf.len() && j < buf.len() {
        buf[i] = v;
        buf.swap(i, j);
    }
}
"#,
        )
        .unwrap();

        fs::write(
            tmp.path().join("kernels.metal"),
            r#"
struct KParams {
    uint S;
    uint HC;
    uint D;
    uint dst_off;
    uint count;
};

kernel void copy_offset_1d(
    device ushort4* dst [[buffer(0)]],
    constant KParams& p [[buffer(1)]],
    uint gid [[thread_position_in_grid]]
) {
    if (gid >= p.count) {
        return;
    }
    dst[p.dst_off + gid] = ushort4(0);
}

kernel void fused_3d_grid_stride(
    device bfloat* out [[buffer(0)]],
    constant KParams& p [[buffer(1)]],
    uint tid [[thread_index_in_threadgroup]],
    uint lane [[thread_index_in_simdgroup]],
    uint sg_id [[simdgroup_index_in_threadgroup]],
    uint3 tgid [[threadgroup_position_in_grid]]
) {
    uint c = tgid.y;
    uint s = tgid.z;
    if (c >= p.HC || s >= p.S) {
        return;
    }
    size_t base = (size_t(s) * size_t(p.HC) + size_t(c)) * size_t(p.D);
    device bfloat4* out4 = reinterpret_cast<device bfloat4*>(out + base);
    uint d4 = p.D >> 2;
    threadgroup float sg_sums[8];
    if (lane == 0) {
        sg_sums[0] = 1.0f;
    }
    for (uint i = tid; i < d4; i += 256) {
        out4[i] = bfloat4(0);
    }
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let cg = WorkspaceCallGraph::build(&census.files, &census.type_index);
        let summaries = FunctionSummaryBook::build(&census.files, &contracts);
        let (rustc, host_triple) = test_rustc_and_triple();
        let iso = isolate_repo(
            &census.files,
            &census.type_index,
            &cg,
            &contracts,
            &summaries,
            None,
            &rustc,
            host_triple,
        );
        let isolated_names: Vec<&str> = iso
            .isolated
            .iter()
            .map(|f| f.orig_qual_name.as_str())
            .collect();
        assert!(
            isolated_names.iter().any(|n| n.contains("next_slot")),
            "impl<T> RingBuf<T>::next_slot must auto-monomorphize and isolate; got {isolated_names:?}, excluded={:?}",
            iso.excluded
        );
        assert!(
            isolated_names.iter().any(|n| n.contains("load_with_path")),
            "impl AsRef<Path> parameter function must auto-monomorphize and isolate; got {isolated_names:?}"
        );
        assert!(
            isolated_names.iter().any(|n| n.contains("write_and_swap")),
            "&mut [u64] indexed write + swap must isolate; got {isolated_names:?}"
        );

        let tc = ScanToolchain {
            cargo_anneal_bin: PathBuf::from("cargo-anneal"),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 60,
            receipts_dir: None,
        };

        let alg = run_algebraic_lean_proofs(&census.files, &census.type_index.unit_enums, &tc);
        assert_eq!(alg.proved, 2, "both @anneal:pattern bindings must verify; got {:?}", alg);
        assert_eq!(alg.failed, 0);

        let gpu = run_gpu_ffi_audit(tmp.path(), &census.files, &census.type_index, &contracts, &tc);
        assert_eq!(gpu.gpu_kernels_analyzed, 2);
        assert!(
            gpu.kernel_bounds_proved >= 3 && gpu.kernel_race_free_proved >= 3,
            "1D offset + 3D grid-stride pointer alias + threadgroup shared write must all be proved in Lean 4; got {:?}",
            gpu.kernel_results
        );
        assert_eq!(gpu.kernel_violations, 0, "got {:?}", gpu.kernel_results);
    }

    #[test]
    fn v14_zero_annotation_prelude_think_strip_proof_cache_and_emit_fixes() {
        use std::io::{Read, Write};
        use std::net::TcpListener;

        use crate::scan::ai_prove::{
            AiProofOutcome, AiProveConfig, extract_spec_and_proof_blocks, strip_thinking_blocks,
            test_run_llm_verify_loop,
        };
        use crate::scan::fix_emit::render_deterministic_fixes;
        use crate::scan::smt_bv::run_algebraic_lean_proofs;

        // 1. Verify `<think>...</think>` stripping for reasoning models (Qwen4 / DeepSeek-R1).
        let raw_qwen_reply = "<think>\nLet me analyze the MIR semantics...\n```lean\nnot a real block\n```\n</think>\n\
            ```lean Spec.lean\nnamespace Spec\nend Spec\n```\n\
            ```lean Proof.lean\nnamespace Proof\nend Proof\n```";
        let stripped = strip_thinking_blocks(raw_qwen_reply);
        assert!(!stripped.contains("not a real block"));
        let (sp, pr) = extract_spec_and_proof_blocks(raw_qwen_reply)
            .expect("must extract Spec.lean and Proof.lean after stripping <think>");
        assert!(sp.contains("namespace Spec"));
        assert!(pr.contains("namespace Proof"));

        // 2. Verify zero-annotation AST auto-matching against AnnealPrelude + `--emit-fixes`.
        let Some((cap, sysroot, lean)) = discover_cached_toolchain_bundle() else {
            return;
        };
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(
            tmp.path().join("Cargo.toml"),
            "[package]\nname = \"v14_demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        fs::write(
            src_dir.join("lib.rs"),
            r#"
use std::sync::atomic::{AtomicBool, Ordering};

pub fn tile_count(n: usize, tile: usize) -> usize {
    n.div_ceil(tile)
}

pub fn midpoint(lo: usize, hi: usize) -> usize {
    lo + (hi - lo) / 2
}

pub fn fee_bps(amount: u64, bps: u64) -> u64 {
    (amount * bps) / 10_000
}

pub fn ring_next(head: usize, cap: usize) -> usize {
    (head + 1) % cap
}

pub fn bounded_val(x: u64, lo: u64, hi: u64) -> u64 {
    x.clamp(lo, hi)
}

pub fn alloc_unbounded(n: usize) -> Vec<u8> {
    Vec::with_capacity(n)
}

pub fn wait_ready(ready: &AtomicBool, data: *const u64) -> u64 {
    while !ready.load(Ordering::Relaxed) {}
    unsafe { *data }
}
"#,
        )
        .unwrap();

        let census = discover_repo(tmp.path(), &[]).unwrap();
        let contracts = ContractBook::build(tmp.path(), &census.files, None, true).unwrap();
        let (rustc, _) = test_rustc_and_triple();
        let tc = ScanToolchain {
            cargo_anneal_bin: std::env::var_os("HOME")
                .map(|h| PathBuf::from(h).join(".cargo/bin/cargo-anneal"))
                .filter(|p| p.is_file())
                .unwrap_or_else(|| PathBuf::from("cargo-anneal")),
            capture_bin: Some(cap),
            lean_bin: Some(lean),
            rustc_bin: rustc,
            sysroot,
            target_triple: "x86_64-unknown-linux-gnu".to_owned(),
            enable_prober: false,
            enable_smt: true,
            timeout_secs: 60,
            receipts_dir: None,
        };

        let alg = run_algebraic_lean_proofs(&census.files, &census.type_index.unit_enums, &tc);
        assert!(
            alg.proved >= 5,
            "zero-annotation AST auto-match must bind ceil_div_tile, bsearch, bps_fee, ring_buffer, clamp_bounds; got {:?}",
            alg
        );
        assert_eq!(alg.failed, 0);

        let loop_inv = run_loop_invariant_audit(&census.files, &census.type_index, &contracts, &tc, true);
        let conc = run_concurrency_and_protocol_audit(&census.files, &census.type_index);
        let extra = ScanExtraMetrics {
            loop_invariants: loop_inv,
            concurrency_protocol: conc,
            ..ScanExtraMetrics::default()
        };
        let report = build_report(
            tmp.path().to_string_lossy().into_owned(),
            &["v14_demo".to_owned()],
            0,
            Vec::new(),
            Vec::new(),
            0,
            0,
            extra,
            None,
            1,
        );
        let (diff, patch_cnt) = render_deterministic_fixes(tmp.path(), &report);
        assert!(
            patch_cnt >= 2,
            "must emit deterministic fixes for unbounded Vec::with_capacity and ARM64 Ordering::Relaxed; got {patch_cnt}\n{diff}"
        );
        assert!(diff.contains(".min(1_048_576)"), "missing alloc cap fix:\n{diff}");
        assert!(diff.contains("Ordering::Acquire"), "missing ARM64 Acquire fix:\n{diff}");

        // 3. Verify `<think>`-wrapped LLM proof -> persistent `.anneal/proofs` -> 0-LLM cached `con-ron` replay!
        if !tc.cargo_anneal_bin.is_file() {
            return;
        }
        let proofs_dir = tmp.path().join(".anneal").join("proofs");
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let valid_spec = include_str!("../../assets/profile_v2/Spec.lean")
            .replace("rust-path-v1::load_u32", "rust-path-v1::load_u32_ai");
        let valid_proof = include_str!("../../assets/profile_v2/Proof.lean").to_owned();
        let server = std::thread::spawn(move || {
            if let Ok((mut stream, _)) = listener.accept() {
                let mut req_buf = [0u8; 32_768];
                let _ = stream.read(&mut req_buf);
                let content = format!(
                    "<think>Checking Lean 4.35.0 Profile v2 without Mathlib...</think>\n\
                     ```lean Spec.lean\n{valid_spec}\n```\n```lean Proof.lean\n{valid_proof}\n```"
                );
                let body = serde_json::json!({
                    "choices": [{ "message": { "content": content } }]
                })
                .to_string();
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                    body.len()
                );
                let _ = stream.write_all(resp.as_bytes());
                let _ = stream.flush();
            }
        });

        let lib_src = "#![no_std]\npub unsafe fn load_u32_ai(p: *const u32) -> u32 { unsafe { *p } }\n";
        let cfg = AiProveConfig {
            enabled: true,
            endpoint: Some(format!("http://{addr}/v1/chat/completions")),
            model: "qwen4-local".to_owned(),
            proofs_dir: Some(proofs_dir.clone()),
            max_iters: 2,
            max_targets: 1,
            ..AiProveConfig::default()
        };
        let first = test_run_llm_verify_loop(
            &format!("http://{addr}/v1/chat/completions"),
            &cfg,
            lib_src,
            true,
            &tc,
        );
        let _ = server.join();
        assert_eq!(first.outcome, AiProofOutcome::ProvenReceiptV3, "first run failed: {:?}", first);
        assert_eq!(first.iterations_used, 1);

        // Second run with NO network endpoint (`offline_only: true`): MUST hit `.anneal/proofs`
        // and re-verify via real `con-ron` with 0 LLM calls!
        let offline_cfg = AiProveConfig {
            enabled: true,
            offline_only: true,
            endpoint: None,
            proofs_dir: Some(proofs_dir),
            max_iters: 1,
            max_targets: 1,
            ..AiProveConfig::default()
        };
        let second = test_run_llm_verify_loop("", &offline_cfg, lib_src, true, &tc);
        assert_eq!(second.outcome, AiProofOutcome::ProvenReceiptV3, "cached replay failed: {:?}", second);
        assert_eq!(second.iterations_used, 0, "cached replay must make 0 LLM calls");
        assert!(second.detail.contains("0 LLM calls"), "got {:?}", second);
    }
}
