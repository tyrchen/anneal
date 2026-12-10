// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Coverage summary aggregation and human/JSON report formatting for
//! `cargo anneal scan`.

use std::{collections::BTreeMap, fmt::Write as _};

use serde::Serialize;

use super::{
    ai_prove::{AiProofOutcome, AiProveSummary},
    caller_obligations::{CallerObligationSummary, CallerObligationVerdict},
    collection_proofs::CollectionProofSummary,
    concurrency::ConcurrencyProtocolSummary,
    float_audit::{FloatAuditSummary, FloatFindingKind},
    gpu_ffi::GpuFfiSummary,
    isolate::{ExcludedFunction, ExclusionReason, IsolationTier},
    loop_invariants::{LoopInvariantSummary, LoopInvariantVerdict},
    prove::{FunctionVerdict, VerifiedFunctionReport},
    relational::{RelationalSummary, RelationalVerdict},
    security_flow::{SecurityFindingKind, SecurityFlowSummary},
    smt_bv::AlgebraicProofSummary,
    state_machine::{StateInvariantVerdict, StateMachineSummary},
    v2_prove::{UnsafeMemoryVerdict, V2AutoSummary},
};

/// Auxiliary scan metrics aggregated into [`ScanSummary`].
#[derive(Clone, Debug, Default)]
pub struct ScanExtraMetrics {
    pub explicit_contracts: usize,
    pub inferred_invariants: usize,
    pub assume_guarantee_summaries: usize,
    pub v2_scaffolds_emitted: usize,
    pub v2_capture_ready: usize,
    pub v2_auto_proofs: V2AutoSummary,
    pub cache_hits: usize,
    pub cache_misses: usize,
    pub diff_base: Option<String>,
    pub diff_changed_files: usize,
    pub diff_affected_functions: usize,
    pub float_audit: FloatAuditSummary,
    pub state_machine_invariants: StateMachineSummary,
    pub caller_obligations: CallerObligationSummary,
    pub loop_invariants: LoopInvariantSummary,
    pub concurrency_protocol: ConcurrencyProtocolSummary,
    pub relational: RelationalSummary,
    pub security_flow: SecurityFlowSummary,
    pub gpu_ffi: GpuFfiSummary,
    pub algebraic_proofs: AlgebraicProofSummary,
    pub collection_proofs: CollectionProofSummary,
    pub critical_logic_functions: usize,
    pub pure_glue_io_functions: usize,
    pub critical_isolated_functions: usize,
    pub critical_verified_functions: usize,
    pub ai_prove: AiProveSummary,
    pub kani_harnesses_emitted: usize,
}

/// Per-crate verification and coverage counts.
#[derive(Clone, Debug, Default, Serialize)]
pub struct CrateCoverageRow {
    pub crate_name: String,
    pub total_functions: usize,
    pub isolated_functions: usize,
    pub verified_strict: usize,
    pub verified_ub_free_overflow_risk: usize,
    pub refuted_bugs: usize,
    pub captured_unproven: usize,
    pub excluded_functions: usize,
    pub lean_coverage_pct: f64,
}

/// Top-level summary metrics for the entire repository scan.
#[derive(Clone, Debug, Serialize)]
pub struct ScanSummary {
    pub repo_root: String,
    pub user_crates: usize,
    pub external_deps_isolated: usize,
    pub total_functions: usize,
    pub isolated_total: usize,
    pub isolated_l0_exact_pure: usize,
    pub isolated_l1_field_projected: usize,
    pub isolated_l2_error_stripped: usize,
    pub isolated_l3_boundary_projected: usize,
    pub isolated_l4_effect_stripped: usize,
    pub lean_verified_total: usize,
    pub verified_strict: usize,
    pub verified_ub_free_overflow_risk: usize,
    pub refuted_bugs: usize,
    pub captured_unproven: usize,
    pub excluded_total: usize,
    pub isolation_coverage_pct: f64,
    pub lean_verified_coverage_pct: f64,
    pub critical_logic_functions: usize,
    pub pure_glue_io_functions: usize,
    pub critical_isolated_functions: usize,
    pub critical_verified_functions: usize,
    pub critical_isolation_coverage_pct: f64,
    pub critical_verified_coverage_pct: f64,
    pub receipts_emitted: usize,
    pub total_replayed_declarations: u64,
    pub smt_overflow_proven: usize,
    pub smt_postcond_proven: usize,
    pub explicit_contracts: usize,
    pub inferred_invariants: usize,
    pub assume_guarantee_summaries: usize,
    pub state_invariants_proven: usize,
    pub state_invariants_violated: usize,
    pub liveness_deadlock_free: usize,
    pub liveness_deadlocked: usize,
    pub mir_receipt_unified_count: usize,
    pub noninterference_proved: usize,
    pub noninterference_refuted: usize,
    pub caller_obligations_proven: usize,
    pub caller_obligations_violated: usize,
    pub loop_invariants_proven: usize,
    pub loop_invariants_refuted: usize,
    pub termination_proved: usize,
    pub alloc_bounds_proved: usize,
    pub alloc_bounds_refuted: usize,
    pub relational_proved: usize,
    pub relational_refuted: usize,
    pub security_findings: usize,
    pub authz_contracts_proved: usize,
    pub float_interval_proved: usize,
    pub float_interval_failed: usize,
    pub sync_locks_across_await: usize,
    pub lock_order_cycles: usize,
    pub weak_atomic_orderings: usize,
    pub channel_liveness_risks: usize,
    pub transitions_proved: usize,
    pub illegal_transitions: usize,
    pub abi_layouts_proved: usize,
    pub abi_mismatches: usize,
    pub gpu_dispatches_proved: usize,
    pub gpu_dispatches_refuted: usize,
    pub kernel_bounds_proved: usize,
    pub kernel_race_free_proved: usize,
    pub kernel_violations: usize,
    pub barrier_divergences: usize,
    pub algebraic_proved: usize,
    pub algebraic_failed: usize,
    pub collection_proved: usize,
    pub collection_failed: usize,
    pub unsafe_ops_proved: usize,
    pub unsafe_ops_refuted: usize,
    pub v2_scaffolds_emitted: usize,
    pub v2_capture_ready: usize,
    pub v2_verified_count: usize,
    pub ai_receipt_v3_proven: usize,
    pub ai_certified_contracts: usize,
    pub kani_harnesses_emitted: usize,
    pub cache_hits: usize,
    pub cache_misses: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diff_base: Option<String>,
    pub diff_changed_files: usize,
    pub diff_affected_functions: usize,
    pub sandbox: String,
    pub elapsed_ms: u128,
}

/// Complete machine-readable report emitted by `cargo anneal scan`.
#[derive(Clone, Debug, Serialize)]
pub struct RepoScanReport {
    pub schema_version: u32,
    pub summary: ScanSummary,
    pub per_crate: Vec<CrateCoverageRow>,
    pub exclusion_breakdown: BTreeMap<String, usize>,
    pub refuted_bugs: Vec<VerifiedFunctionReport>,
    pub overflow_risks: Vec<VerifiedFunctionReport>,
    pub verified_functions: Vec<VerifiedFunctionReport>,
    pub unproven_functions: Vec<VerifiedFunctionReport>,
    pub excluded_functions: Vec<ExcludedFunction>,
    pub float_audit: FloatAuditSummary,
    pub state_machine_invariants: StateMachineSummary,
    pub caller_obligations: CallerObligationSummary,
    pub loop_invariants: LoopInvariantSummary,
    pub concurrency_protocol: ConcurrencyProtocolSummary,
    pub relational: RelationalSummary,
    pub security_flow: SecurityFlowSummary,
    pub gpu_ffi: GpuFfiSummary,
    pub algebraic_proofs: AlgebraicProofSummary,
    pub collection_proofs: CollectionProofSummary,
    pub v2_auto_proofs: V2AutoSummary,
    pub ai_prove: AiProveSummary,
}

/// Aggregate raw per-function verification and exclusion records into a
/// [`RepoScanReport`].
#[allow(clippy::too_many_arguments)]
pub fn build_report(
    repo_root: String,
    crate_names: &[String],
    external_deps_isolated: usize,
    mut results: Vec<VerifiedFunctionReport>,
    mut excluded: Vec<ExcludedFunction>,
    receipts_emitted: usize,
    total_replayed_declarations: u64,
    extra: ScanExtraMetrics,
    sandbox: Option<String>,
    elapsed_ms: u128,
) -> RepoScanReport {
    results.sort_by(|a, b| {
        a.crate_name
            .cmp(&b.crate_name)
            .then(a.rel_path.cmp(&b.rel_path))
            .then(a.line.cmp(&b.line))
            .then(a.qual_name.cmp(&b.qual_name))
    });
    excluded.sort_by(|a, b| {
        a.crate_name
            .cmp(&b.crate_name)
            .then(a.rel_path.cmp(&b.rel_path))
            .then(a.line.cmp(&b.line))
    });

    let mut crate_map: BTreeMap<String, CrateCoverageRow> = BTreeMap::new();
    for cname in crate_names {
        crate_map.insert(
            cname.clone(),
            CrateCoverageRow {
                crate_name: cname.clone(),
                ..CrateCoverageRow::default()
            },
        );
    }

    let mut isolated_l0 = 0usize;
    let mut isolated_l1 = 0usize;
    let mut isolated_l2 = 0usize;
    let mut isolated_l3 = 0usize;
    let mut isolated_l4 = 0usize;
    let mut verified_strict = 0usize;
    let mut verified_risk = 0usize;
    let mut refuted_count = 0usize;
    let mut unproven_count = 0usize;
    let mut smt_overflow_proven = 0usize;
    let mut smt_postcond_proven = 0usize;
    let mut mir_receipt_unified_count = 0usize;

    let mut refuted_bugs = Vec::new();
    let mut overflow_risks = Vec::new();
    let mut verified_functions = Vec::new();
    let mut unproven_functions = Vec::new();

    for r in results {
        if r.smt_overflow_proven {
            smt_overflow_proven += 1;
        }
        if r.smt_postcond_proven {
            smt_postcond_proven += 1;
        }
        if r.mir_receipt_unified {
            mir_receipt_unified_count += 1;
        }
        match r.isolation_tier {
            IsolationTier::L0ExactPure => isolated_l0 += 1,
            IsolationTier::L1FieldProjected => isolated_l1 += 1,
            IsolationTier::L2ErrorStripped => isolated_l2 += 1,
            IsolationTier::L3BoundaryProjected => isolated_l3 += 1,
            IsolationTier::L4EffectStripped => isolated_l4 += 1,
        }
        let row = crate_map
            .entry(r.crate_name.clone())
            .or_insert_with(|| CrateCoverageRow {
                crate_name: r.crate_name.clone(),
                ..CrateCoverageRow::default()
            });
        row.total_functions += 1;
        row.isolated_functions += 1;

        match r.verdict {
            FunctionVerdict::VerifiedStrict => {
                verified_strict += 1;
                row.verified_strict += 1;
                verified_functions.push(r);
            }
            FunctionVerdict::VerifiedUbFreeOverflowRisk => {
                verified_risk += 1;
                row.verified_ub_free_overflow_risk += 1;
                overflow_risks.push(r);
            }
            FunctionVerdict::RefutedBug => {
                refuted_count += 1;
                row.refuted_bugs += 1;
                refuted_bugs.push(r);
            }
            FunctionVerdict::CapturedUnproven => {
                unproven_count += 1;
                row.captured_unproven += 1;
                unproven_functions.push(r);
            }
        }
    }

    let mut exclusion_breakdown: BTreeMap<String, usize> = BTreeMap::new();
    for ex in &excluded {
        *exclusion_breakdown
            .entry(ex.reason.as_str().to_owned())
            .or_insert(0) += 1;
        let row = crate_map
            .entry(ex.crate_name.clone())
            .or_insert_with(|| CrateCoverageRow {
                crate_name: ex.crate_name.clone(),
                ..CrateCoverageRow::default()
            });
        row.total_functions += 1;
        row.excluded_functions += 1;
    }

    let isolated_total = isolated_l0 + isolated_l1 + isolated_l2 + isolated_l3 + isolated_l4;
    let excluded_total = excluded.len();
    let total_functions = isolated_total + excluded_total;
    let lean_verified_total = verified_strict + verified_risk;

    let pct = |num: usize, den: usize| -> f64 {
        if den == 0 {
            0.0
        } else {
            ((num as f64) * 1000.0 / (den as f64)).round() / 10.0
        }
    };

    let mut per_crate: Vec<CrateCoverageRow> = crate_map.into_values().collect();
    for row in &mut per_crate {
        let verified_in_crate =
            row.verified_strict + row.verified_ub_free_overflow_risk + row.refuted_bugs;
        row.lean_coverage_pct = pct(verified_in_crate, row.total_functions);
    }

    let summary = ScanSummary {
        repo_root,
        user_crates: per_crate.len(),
        external_deps_isolated,
        total_functions,
        isolated_total,
        isolated_l0_exact_pure: isolated_l0,
        isolated_l1_field_projected: isolated_l1,
        isolated_l2_error_stripped: isolated_l2,
        isolated_l3_boundary_projected: isolated_l3,
        isolated_l4_effect_stripped: isolated_l4,
        lean_verified_total,
        verified_strict,
        verified_ub_free_overflow_risk: verified_risk,
        refuted_bugs: refuted_count,
        captured_unproven: unproven_count,
        excluded_total,
        isolation_coverage_pct: pct(isolated_total, total_functions),
        lean_verified_coverage_pct: pct(lean_verified_total + refuted_count, total_functions),
        critical_logic_functions: extra.critical_logic_functions,
        pure_glue_io_functions: extra.pure_glue_io_functions,
        critical_isolated_functions: extra.critical_isolated_functions,
        critical_verified_functions: extra.critical_verified_functions,
        critical_isolation_coverage_pct: pct(
            extra.critical_isolated_functions,
            extra.critical_logic_functions,
        ),
        critical_verified_coverage_pct: pct(
            extra.critical_verified_functions,
            extra.critical_logic_functions,
        ),
        receipts_emitted,
        total_replayed_declarations,
        smt_overflow_proven,
        smt_postcond_proven,
        explicit_contracts: extra.explicit_contracts,
        inferred_invariants: extra.inferred_invariants,
        assume_guarantee_summaries: extra.assume_guarantee_summaries,
        state_invariants_proven: extra.state_machine_invariants.proven_inductive,
        state_invariants_violated: extra.state_machine_invariants.violated,
        liveness_deadlock_free: extra.state_machine_invariants.liveness_deadlock_free,
        liveness_deadlocked: extra.state_machine_invariants.liveness_deadlocked,
        mir_receipt_unified_count,
        noninterference_proved: extra.security_flow.noninterference_proved,
        noninterference_refuted: extra.security_flow.noninterference_refuted,
        caller_obligations_proven: extra.caller_obligations.proven,
        caller_obligations_violated: extra.caller_obligations.violated,
        loop_invariants_proven: extra.loop_invariants.proven_inductive,
        loop_invariants_refuted: extra.loop_invariants.refuted,
        termination_proved: extra.loop_invariants.termination_proved,
        alloc_bounds_proved: extra.loop_invariants.alloc_bounds_proved,
        alloc_bounds_refuted: extra.loop_invariants.alloc_bounds_refuted,
        relational_proved: extra.relational.proved,
        relational_refuted: extra.relational.refuted,
        security_findings: extra.security_flow.findings.len(),
        authz_contracts_proved: extra.security_flow.authz_contracts_proved,
        float_interval_proved: extra.float_audit.interval_proofs_proved,
        float_interval_failed: extra.float_audit.interval_proofs_failed,
        sync_locks_across_await: extra.concurrency_protocol.sync_locks_across_await.len(),
        lock_order_cycles: extra.concurrency_protocol.lock_order_cycles.len(),
        weak_atomic_orderings: extra.concurrency_protocol.weak_atomic_orderings.len(),
        channel_liveness_risks: extra.concurrency_protocol.channel_liveness_risks.len(),
        transitions_proved: extra.concurrency_protocol.transitions_proved,
        illegal_transitions: extra.concurrency_protocol.illegal_transitions.len(),
        abi_layouts_proved: extra.gpu_ffi.abi_layouts_proved,
        abi_mismatches: extra.gpu_ffi.abi_mismatches,
        gpu_dispatches_proved: extra.gpu_ffi.gpu_dispatches_proved,
        gpu_dispatches_refuted: extra.gpu_ffi.gpu_dispatches_refuted,
        kernel_bounds_proved: extra.gpu_ffi.kernel_bounds_proved,
        kernel_race_free_proved: extra.gpu_ffi.kernel_race_free_proved,
        kernel_violations: extra.gpu_ffi.kernel_violations,
        barrier_divergences: extra.gpu_ffi.barrier_divergences.len(),
        algebraic_proved: extra.algebraic_proofs.proved,
        algebraic_failed: extra.algebraic_proofs.failed,
        collection_proved: extra.collection_proofs.proved,
        collection_failed: extra.collection_proofs.failed,
        unsafe_ops_proved: extra.v2_auto_proofs.unsafe_ops_proved,
        unsafe_ops_refuted: extra.v2_auto_proofs.unsafe_ops_refuted,
        v2_scaffolds_emitted: extra.v2_scaffolds_emitted,
        v2_capture_ready: extra.v2_capture_ready,
        v2_verified_count: extra.v2_auto_proofs.verified_count,
        ai_receipt_v3_proven: extra.ai_prove.receipt_v3_proven,
        ai_certified_contracts: extra.ai_prove.certified_contracts,
        kani_harnesses_emitted: extra.kani_harnesses_emitted,
        cache_hits: extra.cache_hits,
        cache_misses: extra.cache_misses,
        diff_base: extra.diff_base,
        diff_changed_files: extra.diff_changed_files,
        diff_affected_functions: extra.diff_affected_functions,
        sandbox: sandbox.unwrap_or_else(|| "none".to_owned()),
        elapsed_ms,
    };

    RepoScanReport {
        schema_version: 7,
        summary,
        per_crate,
        exclusion_breakdown,
        refuted_bugs,
        overflow_risks,
        verified_functions,
        unproven_functions,
        excluded_functions: excluded,
        float_audit: extra.float_audit,
        state_machine_invariants: extra.state_machine_invariants,
        caller_obligations: extra.caller_obligations,
        loop_invariants: extra.loop_invariants,
        concurrency_protocol: extra.concurrency_protocol,
        relational: extra.relational,
        security_flow: extra.security_flow,
        gpu_ffi: extra.gpu_ffi,
        algebraic_proofs: extra.algebraic_proofs,
        collection_proofs: extra.collection_proofs,
        v2_auto_proofs: extra.v2_auto_proofs,
        ai_prove: extra.ai_prove,
    }
}

/// Render a human-readable terminal summary report.
pub fn render_human_report(report: &RepoScanReport, verbose: bool) -> String {
    let s = &report.summary;
    let mut out = String::new();
    let has_any_bug = s.refuted_bugs > 0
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
        || s.unsafe_ops_refuted > 0;
    let has_any_proof = s.lean_verified_total > 0
        || s.v2_verified_count > 0
        || s.liveness_deadlock_free > 0
        || s.noninterference_proved > 0
        || s.caller_obligations_proven > 0
        || s.loop_invariants_proven > 0
        || s.relational_proved > 0
        || s.authz_contracts_proved > 0
        || s.float_interval_proved > 0
        || s.transitions_proved > 0
        || s.abi_layouts_proved > 0
        || s.gpu_dispatches_proved > 0
        || s.kernel_bounds_proved > 0
        || s.algebraic_proved > 0
        || s.collection_proved > 0
        || s.unsafe_ops_proved > 0;
    let badge = if has_any_bug {
        "[BUGS FOUND]"
    } else if has_any_proof {
        "[VERIFIED]"
    } else {
        "[NO VERIFIED UNITS]"
    };

    let _ = writeln!(out, "======================================================================");
    let _ = writeln!(out, "{badge} ANNEAL REPOSITORY LEAN 4 SCAN REPORT");
    let _ = writeln!(out, "======================================================================");
    let _ = writeln!(out, "  Repository : {}", s.repo_root);
    let _ = writeln!(
        out,
        "  Workspace  : {} user crate(s) ({} external dep crate(s) isolated)",
        s.user_crates, s.external_deps_isolated
    );
    let _ = writeln!(
        out,
        "  Containment: {} ({} Receipt v3 bundle(s), {} con-ron replayed decls)",
        s.sandbox, s.receipts_emitted, s.total_replayed_declarations
    );
    if s.smt_overflow_proven > 0 || s.smt_postcond_proven > 0 {
        let _ = writeln!(
            out,
            "  BitVec SMT : {} overflow-free proof(s), {} @anneal:ensures postcondition proof(s) via Lean 4 bv_decide",
            s.smt_overflow_proven, s.smt_postcond_proven
        );
    }
    if s.explicit_contracts > 0
        || s.inferred_invariants > 0
        || s.assume_guarantee_summaries > 0
        || s.v2_scaffolds_emitted > 0
        || s.v2_verified_count > 0
    {
        let _ = writeln!(
            out,
            "  Contracts  : {} explicit, {} validate() invariants, {} assume-guarantee summaries | Profile v2: {} verified, {} scaffolds ({} capture-ready)",
            s.explicit_contracts,
            s.inferred_invariants,
            s.assume_guarantee_summaries,
            s.v2_verified_count,
            s.v2_scaffolds_emitted,
            s.v2_capture_ready
        );
    }
    if s.state_invariants_proven > 0 || s.state_invariants_violated > 0 {
        let _ = writeln!(
            out,
            "  State Inv  : {} inductively proven, {} violated across {} struct(s) via Lean 4 bv_decide",
            s.state_invariants_proven,
            s.state_invariants_violated,
            report.state_machine_invariants.structs_checked
        );
    }
    if s.cache_hits > 0 || s.diff_base.is_some() {
        let diff_str = match &s.diff_base {
            Some(base) => format!(
                " | diff({base}): {} file(s), {} fn(s)",
                s.diff_changed_files, s.diff_affected_functions
            ),
            None => String::new(),
        };
        let _ = writeln!(
            out,
            "  Incremental: {} cache hit(s), {} freshly verified{diff_str}",
            s.cache_hits, s.cache_misses
        );
    }
    let _ = writeln!(out, "  Timing     : {:.2}s", (s.elapsed_ms as f64) / 1000.0);
    let _ = writeln!(out);

    let _ = writeln!(out, "Coverage Summary:");
    let _ = writeln!(out, "  Total production functions : {}", s.total_functions);
    if s.critical_logic_functions > 0 {
        let _ = writeln!(
            out,
            "  Core Risk Coverage         : {}/{} critical logic fn(s) isolated ({:.1}%), {}/{} Lean-decided ({:.1}%) [excluded {} pure IO/glue fn(s) from risk denominator]",
            s.critical_isolated_functions,
            s.critical_logic_functions,
            s.critical_isolation_coverage_pct,
            s.critical_verified_functions,
            s.critical_logic_functions,
            s.critical_verified_coverage_pct,
            s.pure_glue_io_functions
        );
    }
    let _ = writeln!(
        out,
        "  Isolated into Lean slices  : {} ({:.1}%)  [L0={}, L1={}, L2={}, L3={}, L4={}]",
        s.isolated_total,
        s.isolation_coverage_pct,
        s.isolated_l0_exact_pure,
        s.isolated_l1_field_projected,
        s.isolated_l2_error_stripped,
        s.isolated_l3_boundary_projected,
        s.isolated_l4_effect_stripped
    );
    let _ = writeln!(
        out,
        "  Lean 4 Checked / Decided   : {} ({:.1}%)",
        s.lean_verified_total + s.refuted_bugs,
        s.lean_verified_coverage_pct
    );
    let _ = writeln!(
        out,
        "    - VERIFIED STRICT        : {}  (Lean UB-free + 0 overflow/div-by-zero asserts)",
        s.verified_strict
    );
    let _ = writeln!(
        out,
        "    - UB-FREE (OVF RISK)     : {}  (Lean wrapping UB-free; MIR has unchecked arith assert)",
        s.verified_ub_free_overflow_risk
    );
    let _ = writeln!(
        out,
        "    - REFUTED BUGS           : {}  (concrete overflow/div-by-zero panic counterexample!)",
        s.refuted_bugs
    );
    let _ = writeln!(
        out,
        "    - CAPTURED UNPROVEN      : {}  (needs manual Lean spec/invariant)",
        s.captured_unproven
    );
    let _ = writeln!(
        out,
        "    - EXCLUDED (OUT OF SCOPE): {}",
        s.excluded_total
    );

    let _ = writeln!(out);
    let _ = writeln!(out, "Per-Crate Breakdown:");
    let _ = writeln!(
        out,
        "  {:<26} {:>5} {:>5} {:>6} {:>7} {:>5} {:>6} {:>6}",
        "Crate", "Total", "Isol", "Strict", "OvfRisk", "Bugs", "Unprv", "Cov%"
    );
    let _ = writeln!(
        out,
        "  {:-<26} {:->5} {:->5} {:->6} {:->7} {:->5} {:->6} {:->6}",
        "", "", "", "", "", "", "", ""
    );
    for row in &report.per_crate {
        let _ = writeln!(
            out,
            "  {:<26} {:>5} {:>5} {:>6} {:>7} {:>5} {:>6} {:>5.1}%",
            truncate_label(&row.crate_name, 26),
            row.total_functions,
            row.isolated_functions,
            row.verified_strict,
            row.verified_ub_free_overflow_risk,
            row.refuted_bugs,
            row.captured_unproven,
            row.lean_coverage_pct
        );
    }

    if !report.refuted_bugs.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(out, "REFUTED BUGS (Reproducible Overflow / Div-by-Zero / Panic Counterexamples):");
        for bug in &report.refuted_bugs {
            let _ = writeln!(
                out,
                "  [BUG] {}:{} `{}` [{}]",
                bug.rel_path,
                bug.line,
                bug.qual_name,
                bug.isolation_tier.as_str()
            );
            if !bug.mir_overflow_asserts.is_empty() {
                let _ = writeln!(
                    out,
                    "        MIR Asserts : {}",
                    bug.mir_overflow_asserts.join(", ")
                );
            }
            if let Some(cex) = &bug.counterexample {
                let _ = writeln!(out, "        Input       : ({})", cex.args);
                let _ = writeln!(out, "        Panic       : {}", cex.panic_message);
            }
        }
    }

    if !report.overflow_risks.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "UB-FREE WITH UNPROVEN OVERFLOW ASSERTS (Lean proved wrapping UB-free; check preconditions):"
        );
        let limit = if verbose { report.overflow_risks.len() } else { 15 };
        for r in report.overflow_risks.iter().take(limit) {
            let _ = writeln!(
                out,
                "  [RISK] {}:{} `{}` [{}] -> {}",
                r.rel_path,
                r.line,
                r.qual_name,
                r.isolation_tier.as_str(),
                r.mir_overflow_asserts.join(", ")
            );
        }
        if report.overflow_risks.len() > limit {
            let _ = writeln!(
                out,
                "  ... and {} more (pass -v or --report-out to inspect all)",
                report.overflow_risks.len() - limit
            );
        }
    }

    if verbose && !report.verified_functions.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(out, "STRICTLY VERIFIED FUNCTIONS (Lean 4 + con-ron, 0 overflow asserts):");
        for v in &report.verified_functions {
            let _ = writeln!(
                out,
                "  [OK] {}:{} `{}` [{}]",
                v.rel_path,
                v.line,
                v.qual_name,
                v.isolation_tier.as_str()
            );
        }
    }

    if verbose && !report.unproven_functions.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(out, "CAPTURED UNPROVEN FUNCTIONS (needs manual Lean spec/invariant):");
        for u in &report.unproven_functions {
            let _ = writeln!(
                out,
                "  [UNPROVEN] {}:{} `{}` [{}] -> {}",
                u.rel_path,
                u.line,
                u.qual_name,
                u.isolation_tier.as_str(),
                u.diagnostic.as_deref().unwrap_or("unproven")
            );
        }
    }

    if report.state_machine_invariants.obligations_checked > 0 {
        let sm = &report.state_machine_invariants;
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "STATE-MACHINE INVARIANT INDUCTIVE VERIFICATION (Lean 4 bv_decide over constructors & &mut self):"
        );
        let _ = writeln!(
            out,
            "  Checked {} obligation(s) across {} struct(s): {} inductively proven, {} violated, {} inconclusive",
            sm.obligations_checked, sm.structs_checked, sm.proven_inductive, sm.violated, sm.inconclusive
        );
        for res in &sm.results {
            if res.verdict == StateInvariantVerdict::Violated {
                let _ = writeln!(
                    out,
                    "  [INV-BUG] {}:{} `{}` violates `{}` on `{}`",
                    res.rel_path, res.line, res.method_qual_name, res.invariant, res.struct_name
                );
                if let Some(cex) = &res.counterexample {
                    let _ = writeln!(out, "            Witness : ({})", cex.args);
                }
            } else if verbose && res.verdict == StateInvariantVerdict::ProvenInductive {
                let kind = if res.is_constructor { "base" } else { "step" };
                let _ = writeln!(
                    out,
                    "  [INV-OK]  {}:{} `{}` ({kind}) preserves `{}`",
                    res.rel_path, res.line, res.method_qual_name, res.invariant
                );
            }
        }
    }

    if !report.v2_auto_proofs.verified.is_empty() || report.v2_auto_proofs.unsafe_ops_checked > 0 {
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "PROFILE V2 & UNSAFE/FFI MEMORY-SAFETY PROOFS (SpecsV2 + Lean 4 bv_decide):"
        );
        for v2 in &report.v2_auto_proofs.verified {
            let decls = v2
                .replayed_declarations
                .map(|d| format!("{d} con-ron decls"))
                .unwrap_or_else(|| "replayed".to_owned());
            let _ = writeln!(
                out,
                "  [V2-OK] {}:{} `{}` ({:?}, {decls})",
                v2.rel_path, v2.line, v2.qual_name, v2.pattern
            );
        }
        if report.v2_auto_proofs.unsafe_ops_checked > 0 {
            let _ = writeln!(
                out,
                "  Checked {} unsafe/FFI op(s): {} PROVED SAFE, {} UB RISK REFUTED",
                report.v2_auto_proofs.unsafe_ops_checked,
                report.v2_auto_proofs.unsafe_ops_proved,
                report.v2_auto_proofs.unsafe_ops_refuted
            );
            for u in &report.v2_auto_proofs.unsafe_checks {
                match u.verdict {
                    UnsafeMemoryVerdict::UbRiskRefuted => {
                        let ce = u
                            .counterexample
                            .as_ref()
                            .map(|c| format!(" [witness: ({})]", c.args))
                            .unwrap_or_default();
                        let _ = writeln!(
                            out,
                            "  [UNSAFE-UB] {}:{} `{}` — {}{ce}",
                            u.rel_path, u.line, u.qual_name, u.obligation
                        );
                    }
                    UnsafeMemoryVerdict::ProvedSafe if verbose => {
                        let _ = writeln!(
                            out,
                            "  [UNSAFE-OK] {}:{} `{}` — {}",
                            u.rel_path, u.line, u.qual_name, u.obligation
                        );
                    }
                    _ => {}
                }
            }
        }
    }

    if report.caller_obligations.call_sites_checked > 0 {
        let co = &report.caller_obligations;
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "CALLER-SIDE @anneal:requires OBLIGATION PROOFS (Lean 4 bv_decide):"
        );
        let _ = writeln!(
            out,
            "  Checked {} call site(s) across {} contracted callee(s): {} PROVED, {} VIOLATED, {} inconclusive",
            co.call_sites_checked,
            co.callees_with_requires,
            co.proven,
            co.violated,
            co.inconclusive
        );
        for r in &co.results {
            match r.verdict {
                CallerObligationVerdict::Violated => {
                    let ce = r
                        .counterexample
                        .as_ref()
                        .map(|c| format!(" [witness: ({})]", c.args))
                        .unwrap_or_default();
                    let _ = writeln!(
                        out,
                        "  [CALLER-VIOLATION] {}:{} `{}` -> `{}` requires `{}` (arg-subst: `{}`){ce}",
                        r.rel_path,
                        r.line,
                        r.caller_qual_name,
                        r.callee_qual_name,
                        r.callee_requires,
                        r.substituted_expr
                    );
                }
                CallerObligationVerdict::Proven if verbose => {
                    let _ = writeln!(
                        out,
                        "  [CALLER-OK] {}:{} `{}` -> `{}` satisfies `{}`",
                        r.rel_path,
                        r.line,
                        r.caller_qual_name,
                        r.callee_qual_name,
                        r.callee_requires
                    );
                }
                _ => {}
            }
        }
    }

    if report.loop_invariants.loops_checked > 0 {
        let li = &report.loop_invariants;
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "UNBOUNDED LOOP-INVARIANT INDUCTION PROOFS (Lean 4 bv_decide Base+Step+Exit):"
        );
        let _ = writeln!(
            out,
            "  Checked {} loop(s): {} PROVED INDUCTIVE ({} auto-synthesized), {} REFUTED, {} inconclusive",
            li.loops_checked,
            li.proven_inductive,
            li.synthesized_proven,
            li.refuted,
            li.inconclusive
        );
        for r in &li.results {
            match r.verdict {
                LoopInvariantVerdict::Refuted => {
                    let stage = r.failure_stage.as_deref().unwrap_or("induction");
                    let ce = r
                        .counterexample
                        .as_ref()
                        .map(|c| format!(" [witness: ({})]", c.args))
                        .unwrap_or_default();
                    let _ = writeln!(
                        out,
                        "  [LOOP-REFUTED] {}:{} `{}` ({stage}) inv `{}`{ce}",
                        r.rel_path, r.line, r.qual_name, r.invariant
                    );
                }
                LoopInvariantVerdict::ProvenInductive => {
                    let synth = if r.synthesized { " [auto-synthesized]" } else { "" };
                    let post = if r.postcond_proved { " + @anneal:ensures" } else { "" };
                    let _ = writeln!(
                        out,
                        "  [LOOP-PROVED] {}:{} `{}` inv `{}` (arbitrary N, overflow-free{post}){synth}",
                        r.rel_path, r.line, r.qual_name, r.invariant
                    );
                }
                LoopInvariantVerdict::Inconclusive if verbose => {
                    let _ = writeln!(
                        out,
                        "  [LOOP-INCONCLUSIVE] {}:{} `{}` inv `{}`",
                        r.rel_path, r.line, r.qual_name, r.invariant
                    );
                }
                _ => {}
            }
        }
    }

    let cp = &report.concurrency_protocol;
    if cp.total_violations() > 0 || cp.transitions_checked > 0 {
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "CONCURRENCY & STATE-TRANSITION PROTOCOL AUDIT:"
        );
        let _ = writeln!(
            out,
            "  Async fns scanned: {} | Lock edges: {} | Sync-locks-across-await: {} | Lock-order cycles: {} | Transitions: {}/{} proved ({} illegal)",
            cp.async_fns_scanned,
            cp.lock_edges_observed,
            cp.sync_locks_across_await.len(),
            cp.lock_order_cycles.len(),
            cp.transitions_proved,
            cp.transitions_checked,
            cp.illegal_transitions.len()
        );
        for sa in &cp.sync_locks_across_await {
            let _ = writeln!(
                out,
                "  [SYNC-LOCK-AWAIT] {}:{} `{}` holds sync lock `{}` (guard `{}`) across `.await` at line {}",
                sa.rel_path, sa.line, sa.qual_name, sa.lock_name, sa.guard_var, sa.await_line
            );
        }
        for cyc in &cp.lock_order_cycles {
            let chain = cyc.locks.join(" -> ");
            let locs: Vec<String> = cyc
                .edges
                .iter()
                .map(|e| format!("{}:{} `{}`", e.rel_path, e.line, e.qual_name))
                .collect();
            let _ = writeln!(
                out,
                "  [LOCK-DEADLOCK-CYCLE] {} -> {} (via {})",
                chain,
                cyc.locks.first().map(String::as_str).unwrap_or(""),
                locs.join(" ; ")
            );
        }
        for tr in &cp.illegal_transitions {
            let _ = writeln!(
                out,
                "  [ILLEGAL-TRANSITION] {}:{} `{}` sets `self.{} = {}::{}` from disallowed state(s): [{}]",
                tr.rel_path,
                tr.line,
                tr.method_qual_name,
                tr.field_name,
                tr.enum_name,
                tr.to_state,
                tr.illegal_from_states.join(", ")
            );
        }
        for wa in &cp.weak_atomic_orderings {
            let _ = writeln!(
                out,
                "  [ARM64-ATOMIC] {}:{} `{}` — {}",
                wa.rel_path, wa.line, wa.qual_name, wa.detail
            );
        }
        for ch in &cp.channel_liveness_risks {
            let _ = writeln!(
                out,
                "  [CHANNEL-LIVENESS] {}:{} `{}` — {}",
                ch.rel_path, ch.line, ch.qual_name, ch.detail
            );
        }
    }

    if report.loop_invariants.alloc_bounds_checked > 0 {
        let li = &report.loop_invariants;
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "ALLOCATION / CAPACITY DOS BOUNDS (Lean 4 bv_decide):"
        );
        let _ = writeln!(
            out,
            "  Checked {} allocation site(s): {} PROVED BOUNDED, {} UNBOUNDED RISK",
            li.alloc_bounds_checked, li.alloc_bounds_proved, li.alloc_bounds_refuted
        );
        for a in &li.alloc_checks {
            if !a.bounded_proved {
                let ce = a
                    .counterexample
                    .as_ref()
                    .map(|c| format!(" [witness: ({})]", c.args))
                    .unwrap_or_default();
                let _ = writeln!(
                    out,
                    "  [UNBOUNDED-ALLOC] {}:{} `{}` `{}`{ce}",
                    a.rel_path, a.line, a.qual_name, a.alloc_expr
                );
            }
        }
    }

    if report.relational.properties_checked > 0 {
        let rel = &report.relational;
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "RELATIONAL & HYPERPROPERTY PROOFS (Lean 4 bv_decide equiv/idempotent/roundtrip/monotonic):"
        );
        let _ = writeln!(
            out,
            "  Checked {} propert(ies): {} PROVED, {} REFUTED, {} inconclusive",
            rel.properties_checked, rel.proved, rel.refuted, rel.inconclusive
        );
        for r in &rel.results {
            match r.verdict {
                RelationalVerdict::Proved => {
                    let _ = writeln!(
                        out,
                        "  [REL-PROVED] {}:{} `{}` ({:?}): {}",
                        r.rel_path, r.line, r.qual_name, r.kind, r.property_desc
                    );
                }
                RelationalVerdict::Refuted => {
                    let ce = r
                        .counterexample
                        .as_ref()
                        .map(|c| format!(" [witness: ({})]", c.args))
                        .unwrap_or_default();
                    let _ = writeln!(
                        out,
                        "  [REL-REFUTED] {}:{} `{}` ({:?}): {}{ce}",
                        r.rel_path, r.line, r.qual_name, r.kind, r.property_desc
                    );
                }
                RelationalVerdict::Inconclusive if verbose => {
                    let _ = writeln!(
                        out,
                        "  [REL-INCONCLUSIVE] {}:{} `{}` ({:?})",
                        r.rel_path, r.line, r.qual_name, r.kind
                    );
                }
                _ => {}
            }
        }
    }

    if !report.security_flow.findings.is_empty() || report.security_flow.authz_contracts_checked > 0 {
        let sf = &report.security_flow;
        let _ = writeln!(out);
        let _ = writeln!(out, "SECURITY INFORMATION-FLOW & AUTHZ AUDIT:");
        let _ = writeln!(
            out,
            "  Secrets tracked: {} | Taint sources: {} | AuthZ contracts: {}/{} proved | Findings: {}",
            sf.secret_sources_tracked,
            sf.taint_sources_tracked,
            sf.authz_contracts_proved,
            sf.authz_contracts_checked,
            sf.findings.len()
        );
        for f in &sf.findings {
            let tag = match f.kind {
                SecurityFindingKind::SecretLeak => "SECRET-LEAK",
                SecurityFindingKind::TimingSideChannel => "TIMING-SIDE-CHANNEL",
                SecurityFindingKind::TaintUnsanitized => "TAINT-UNSANITIZED",
                SecurityFindingKind::MissingAuthzGuard => "MISSING-AUTHZ",
                SecurityFindingKind::NonInterferenceViolation => "NONINTERFERENCE-LEAK",
            };
            let _ = writeln!(
                out,
                "  [{tag}] {}:{} `{}` — {}",
                f.rel_path, f.line, f.qual_name, f.detail
            );
        }
    }

    if report.float_audit.interval_proofs_checked > 0 {
        let fa = &report.float_audit;
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "FORMAL IEEE-754 INTERVAL ARITHMETIC PROOFS (sound outward-rounded enclosures):"
        );
        let _ = writeln!(
            out,
            "  Checked {} interval propert(ies): {} PROVED, {} FAILED",
            fa.interval_proofs_checked, fa.interval_proofs_proved, fa.interval_proofs_failed
        );
        for ip in &fa.interval_proofs {
            let tag = if ip.proved { "FP-INTERVAL-PROVED" } else { "FP-INTERVAL-FAILED" };
            let _ = writeln!(
                out,
                "  [{tag}] {}:{} `{}` {} -> {} ({})",
                ip.rel_path, ip.line, ip.qual_name, ip.property, ip.output_interval, ip.detail
            );
        }
    }

    if report.gpu_ffi.abi_layouts_checked > 0
        || report.gpu_ffi.gpu_dispatches_checked > 0
        || !report.gpu_ffi.kernel_results.is_empty()
        || !report.gpu_ffi.barrier_divergences.is_empty()
    {
        let gf = &report.gpu_ffi;
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "RUST <-> METAL/CUDA/C FFI ABI, GPU DISPATCH & KERNEL LEAN 4 VERIFICATION:"
        );
        let _ = writeln!(
            out,
            "  Foreign files: {} ({} structs, {} kernels) | Rust #[repr(C)]: {} | ABI layouts: {}/{} PROVED ({} mismatch) | Dispatches: {}/{} PROVED ({} refuted) | Kernel writes: {} bounds + {} race-free PROVED ({} violations, {} barrier divergences)",
            gf.foreign_files_scanned,
            gf.foreign_structs_parsed,
            gf.gpu_kernels_analyzed,
            gf.rust_repr_c_structs,
            gf.abi_layouts_proved,
            gf.abi_layouts_checked,
            gf.abi_mismatches,
            gf.gpu_dispatches_proved,
            gf.gpu_dispatches_checked,
            gf.gpu_dispatches_refuted,
            gf.kernel_bounds_proved,
            gf.kernel_race_free_proved,
            gf.kernel_violations,
            gf.barrier_divergences.len()
        );
        for ab in &gf.abi_results {
            if !ab.proved_equal {
                let detail = ab.mismatch_detail.as_deref().unwrap_or("layout mismatch");
                let _ = writeln!(
                    out,
                    "  [ABI-MISMATCH] {}:{} `{}` vs {}: `{}` — {detail}",
                    ab.rust_rel_path, ab.rust_line, ab.rust_struct, ab.foreign_rel_path, ab.foreign_struct
                );
            } else if verbose {
                let _ = writeln!(
                    out,
                    "  [ABI-PROVED] {}:{} `{}` == {}: `{}` ({} bytes, align {}, {} fields)",
                    ab.rust_rel_path, ab.rust_line, ab.rust_struct, ab.foreign_rel_path, ab.foreign_struct, ab.rust_size, ab.rust_align, ab.field_count
                );
            }
        }
        for dp in &gf.dispatch_results {
            if !dp.proved_safe {
                let ce = dp
                    .counterexample
                    .as_ref()
                    .map(|c| format!(" [witness: ({})]", c.args))
                    .unwrap_or_default();
                let _ = writeln!(
                    out,
                    "  [GPU-DISPATCH-UB] {}:{} `{}` threadgroup `{}`{ce}",
                    dp.rel_path, dp.line, dp.qual_name, dp.threadgroup_expr
                );
            }
        }
        for kr in &gf.kernel_results {
            if !kr.bounds_proved || !kr.race_free_proved {
                let _ = writeln!(
                    out,
                    "  [GPU-KERNEL-BUG] {} `{}` write `{}[{}]` — {}",
                    kr.rel_path, kr.kernel_name, kr.buffer_name, kr.index_expr, kr.detail
                );
            } else if verbose {
                let _ = writeln!(
                    out,
                    "  [GPU-KERNEL-PROVED] {} `{}` write `{}[{}]` — {}",
                    kr.rel_path, kr.kernel_name, kr.buffer_name, kr.index_expr, kr.detail
                );
            }
        }
        for bd in &gf.barrier_divergences {
            let _ = writeln!(
                out,
                "  [GPU-BARRIER-DIVERGENCE] {}:{} `{}` `{}` inside thread-dependent `if ({})`",
                bd.rel_path, bd.line, bd.kernel_name, bd.barrier_call, bd.diverging_cond
            );
        }
    }

    if report.state_machine_invariants.liveness_enums_checked > 0 {
        let sm = &report.state_machine_invariants;
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "STATE-MACHINE DEADLOCK-FREEDOM & REACHABILITY (Lean 4 Kernel Model Check):"
        );
        let _ = writeln!(
            out,
            "  Checked {} enum(s): {} DEADLOCK-FREE, {} DEADLOCKED",
            sm.liveness_enums_checked, sm.liveness_deadlock_free, sm.liveness_deadlocked
        );
        for lv in &sm.liveness_results {
            if lv.deadlock_free {
                let _ = writeln!(
                    out,
                    "  [LIVENESS-PROVED] `{}` ({} non-terminal states reach [{}])",
                    lv.enum_name,
                    lv.reachable_states_proved,
                    lv.terminals.join(", ")
                );
            } else {
                let _ = writeln!(
                    out,
                    "  [STATE-DEADLOCK] `{}` trapped state(s) [{}] cannot reach terminal(s) [{}]",
                    lv.enum_name,
                    lv.deadlocked_states.join(", "),
                    lv.terminals.join(", ")
                );
            }
        }
    }

    if report.algebraic_proofs.theorems_checked > 0 {
        let ap = &report.algebraic_proofs;
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "LEAN 4 ALGEBRAIC PROOFS (Unbounded Nat omega/grind):"
        );
        let _ = writeln!(
            out,
            "  Checked {} theorem(s): {} PROVED, {} FAILED",
            ap.theorems_checked, ap.proved, ap.failed
        );
        for r in &ap.results {
            let tag = if r.proved { "ALG-PROVED" } else { "ALG-FAILED" };
            let _ = writeln!(
                out,
                "  [{tag}] {}:{} `{}` `{}` ({})",
                r.rel_path, r.line, r.qual_name, r.property, r.solver
            );
        }
    }

    if report.collection_proofs.properties_checked > 0 {
        let cp = &report.collection_proofs;
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "UNBOUNDED COLLECTION & DATA-STRUCTURE PROOFS (Lean 4 List/Nat):"
        );
        let _ = writeln!(
            out,
            "  Checked {} propert(ies): {} PROVED, {} FAILED",
            cp.properties_checked, cp.proved, cp.failed
        );
        for r in &cp.results {
            let tag = if r.proved { "COL-PROVED" } else { "COL-FAILED" };
            let _ = writeln!(
                out,
                "  [{tag}] {}:{} `{}` ({:?}): {} — {}",
                r.rel_path, r.line, r.qual_name, r.kind, r.property, r.detail
            );
        }
    }

    if report.float_audit.float_functions_audited > 0 {
        let fa = &report.float_audit;
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "IEEE-754 FLOAT ADVERSARIAL AUDIT (dynamic probing, separate from Lean 4 integer proofs):"
        );
        let _ = writeln!(
            out,
            "  Audited {} of {} float function(s): {} clean, {} panic(s), {} NaN-from-finite, {} Inf-from-finite",
            fa.float_functions_audited,
            fa.float_functions_discovered,
            fa.clean_functions,
            fa.panic_findings,
            fa.nan_findings,
            fa.inf_findings
        );
        let limit = if verbose { fa.findings.len() } else { 10 };
        for f in fa.findings.iter().take(limit) {
            let tag = match f.kind {
                FloatFindingKind::Panic => "FLOAT-PANIC",
                FloatFindingKind::NanFromFinite => "FLOAT-NAN",
                FloatFindingKind::InfFromFinite => "FLOAT-INF",
            };
            let _ = writeln!(
                out,
                "  [{tag}] {}:{} `{}` on ({}) -> {}",
                f.rel_path, f.line, f.qual_name, f.sample_args, f.detail
            );
        }
        if fa.findings.len() > limit {
            let _ = writeln!(
                out,
                "  ... and {} more float finding(s) (pass -v or --report-out)",
                fa.findings.len() - limit
            );
        }
    }

    if report.ai_prove.enabled && !report.ai_prove.results.is_empty() {
        let ai = &report.ai_prove;
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "ZERO-TRUST AI PROOF & CONTRACT SYNTHESIS (all results verified by Lean 4 / con-ron):"
        );
        let _ = writeln!(
            out,
            "  Attempted {} target(s) ({} total iter(s)): {} Receipt v3 proven ({} cached), {} bv_decide-certified contract(s), {} exhausted",
            ai.targets_attempted,
            ai.total_iterations,
            ai.receipt_v3_proven,
            ai.cached_proof_hits,
            ai.certified_contracts,
            ai.exhausted
        );
        for r in &ai.results {
            let tag = match r.outcome {
                AiProofOutcome::ProvenReceiptV3 => "AI-RECEIPT-V3",
                AiProofOutcome::CertifiedContractSuggestion => "AI-CONTRACT-CERTIFIED",
                AiProofOutcome::Exhausted => "AI-EXHAUSTED",
            };
            let extra_str = match (&r.suggested_contract, &r.replayed_declarations) {
                (Some(c), _) => format!(" -> suggest `{c}`"),
                (_, Some(d)) => format!(" ({d} con-ron replayed decls)"),
                _ => String::new(),
            };
            let _ = writeln!(
                out,
                "  [{tag}] {}:{} `{}` (iters={}){extra_str}",
                r.rel_path, r.line, r.qual_name, r.iterations_used
            );
        }
    }

    if !report.exclusion_breakdown.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(out, "Uncovered Functions Breakdown (External Deps & Out-of-Profile Features):");
        let mut items: Vec<(&String, &usize)> = report.exclusion_breakdown.iter().collect();
        items.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
        for (reason, count) in items {
            let pct = if s.total_functions == 0 {
                0.0
            } else {
                (*count as f64) * 100.0 / (s.total_functions as f64)
            };
            let _ = writeln!(
                out,
                "  - {:<30} {:>4} ({:>4.1}%)  {}",
                reason,
                count,
                pct,
                explain_exclusion_reason(reason)
            );
        }
        // Surface top preflight compile-failure causes so `isolation_compile_failed` is never opaque.
        let mut fail_causes: BTreeMap<String, usize> = BTreeMap::new();
        for ex in &report.excluded_functions {
            if ex.reason == ExclusionReason::IsolationCompileFailed {
                *fail_causes.entry(ex.detail.clone()).or_insert(0) += 1;
            }
        }
        if !fail_causes.is_empty() {
            let mut top: Vec<(String, usize)> = fail_causes.into_iter().collect();
            top.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            let _ = writeln!(out, "  Top isolation_compile_failed diagnostics:");
            for (msg, cnt) in top.into_iter().take(5) {
                let _ = writeln!(out, "    [{cnt}x] {}", truncate_label(&msg, 120));
            }
        }
    }

    let _ = writeln!(out, "======================================================================");
    out
}

fn truncate_label(s: &str, max_len: usize) -> String {
    if s.len() <= max_len {
        s.to_owned()
    } else {
        format!("{}...", &s[..max_len.saturating_sub(3)])
    }
}

fn explain_exclusion_reason(reason: &str) -> &'static str {
    if reason == ExclusionReason::AsyncFn.as_str() {
        "async state machine / runtime executor"
    } else if reason == ExclusionReason::UnsafeCode.as_str() {
        "unsafe fn or unsafe block (needs manual Profile v2/v3 safety proof)"
    } else if reason == ExclusionReason::GenericItem.as_str() {
        "polymorphic generic (needs concrete --instantiate)"
    } else if reason == ExclusionReason::FloatArithmetic.as_str() {
        "IEEE-754 float ops (outside integer MIR semantics)"
    } else if reason == ExclusionReason::NonScalarSignature.as_str() {
        "heap/slice/ref/composite types in signature or body"
    } else if reason == ExclusionReason::ExternalFieldOrMethod.as_str() {
        "accesses non-scalar struct field or external self method"
    } else if reason == ExclusionReason::ExternalDepCall.as_str() {
        "calls external crate, std IO/alloc, or FFI"
    } else if reason == ExclusionReason::UnsupportedControlOrMacro.as_str() {
        "loop, closure, or non-trivial macro"
    } else {
        "isolated slice failed rustc metadata preflight"
    }
}
