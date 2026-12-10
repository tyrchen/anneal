// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! SARIF 2.1.0 report formatter for `cargo anneal scan` (`--format sarif` /
//! `--sarif-out`).
//!
//! Emits a GitHub Code Scanning & IDE compatible SARIF 2.1.0 log with exact
//! `file:line` physical locations, categorized rules (refuted overflow,
//! div-by-zero, bounds, postcondition, state-machine invariant violation,
//! overflow risk, and IEEE-754 float anomalies), and reproducible counterexamples.

use serde_json::{Value, json};

use super::{
    caller_obligations::CallerObligationVerdict,
    float_audit::FloatFindingKind,
    loop_invariants::LoopInvariantVerdict,
    report::RepoScanReport,
    state_machine::StateInvariantVerdict,
    v2_prove::UnsafeMemoryVerdict,
};

const SARIF_SCHEMA: &str =
    "https://json.schemastore.org/sarif-2.1.0.json";

/// Render a [`RepoScanReport`] into a pretty-printed SARIF 2.1.0 JSON document.
pub fn render_sarif_report(report: &RepoScanReport) -> Result<String, String> {
    let doc = build_sarif_value(report);
    serde_json::to_string_pretty(&doc).map_err(|e| format!("serialize SARIF JSON: {e}"))
}

/// Build the structured SARIF 2.1.0 JSON value for [`RepoScanReport`].
pub fn build_sarif_value(report: &RepoScanReport) -> Value {
    let rules = vec![
        sarif_rule(
            "anneal/refuted-overflow",
            "Refuted integer arithmetic overflow/underflow",
            "error",
            "An unchecked integer arithmetic operation has a concrete triggering counterexample (boundary prober or Lean 4 bv_decide SAT witness).",
        ),
        sarif_rule(
            "anneal/refuted-div-by-zero",
            "Refuted integer division or remainder by zero",
            "error",
            "An integer division/modulo operation can divide by zero with a concrete counterexample.",
        ),
        sarif_rule(
            "anneal/refuted-bounds",
            "Refuted slice/index or chunk/clamp bounds panic",
            "error",
            "A slice index, clamp bound, or iterator chunk/window/step_by size can panic with a concrete counterexample.",
        ),
        sarif_rule(
            "anneal/refuted-unwrap",
            "Refuted unguarded unwrap()/expect()/map-index panic",
            "error",
            "An unguarded Option/Result unwrap(), expect(), checked_*().unwrap(), or HashMap/BTreeMap index panics with a concrete counterexample.",
        ),
        sarif_rule(
            "anneal/refuted-postcondition",
            "Refuted @anneal:ensures postcondition",
            "error",
            "A declared @anneal:ensures postcondition failed with a concrete counterexample.",
        ),
        sarif_rule(
            "anneal/refuted-invariant",
            "Refuted struct state-machine invariant",
            "error",
            "Lean 4 bv_decide found a concrete pre-state and argument tuple where a struct invariant holds before a &mut self method but is violated afterwards.",
        ),
        sarif_rule(
            "anneal/overflow-risk",
            "Unproven MIR overflow/bounds assert (wrapping UB-free)",
            "warning",
            "Lean 4 proved wrapping UB-freedom, but MIR under -C overflow-checks=yes retains an unchecked arithmetic or bounds assertion whose absence of panic was not yet proven.",
        ),
        sarif_rule(
            "anneal/float-panic",
            "IEEE-754 floating-point panic",
            "error",
            "Adversarial IEEE-754 probing triggered a runtime panic (e.g. f32/f64::clamp with min > max or NaN).",
        ),
        sarif_rule(
            "anneal/float-nan",
            "IEEE-754 NaN produced from finite inputs",
            "warning",
            "Adversarial IEEE-754 probing produced NaN from strictly finite non-NaN inputs.",
        ),
        sarif_rule(
            "anneal/float-inf",
            "IEEE-754 Infinity produced from finite inputs",
            "warning",
            "Adversarial IEEE-754 probing produced +/-Infinity from strictly finite inputs.",
        ),
        sarif_rule(
            "anneal/caller-precondition-violation",
            "Caller violates callee @anneal:requires precondition",
            "error",
            "Lean 4 bv_decide found a concrete caller input where a function invokes a contracted callee without establishing its @anneal:requires precondition.",
        ),
        sarif_rule(
            "anneal/refuted-loop-invariant",
            "Refuted unbounded loop invariant or loop-body overflow",
            "error",
            "Lean 4 bv_decide refuted an @anneal:loop_invariant induction obligation (base case, inductive step, loop-body overflow, or exit postcondition).",
        ),
        sarif_rule(
            "anneal/sync-lock-across-await",
            "Synchronous lock guard held across .await",
            "error",
            "A synchronous Mutex/RwLock guard remains live across an .await point inside an async fn, risking executor thread starvation or deadlock.",
        ),
        sarif_rule(
            "anneal/lock-order-deadlock",
            "Static lock-order inversion cycle (potential deadlock)",
            "error",
            "The repository lock-acquisition graph contains a directed cycle where two or more locks are acquired in conflicting orders.",
        ),
        sarif_rule(
            "anneal/illegal-state-transition",
            "Illegal enum state-machine transition",
            "error",
            "A &mut self method can assign a target enum state from a source state disallowed by @anneal:transitions.",
        ),
        sarif_rule(
            "anneal/unsafe-ub-risk",
            "Refuted unsafe/FFI memory-safety obligation",
            "error",
            "Lean 4 bv_decide found a concrete counterexample violating an unsafe memory-safety precondition (null pointer, len * size_of::<T>() > isize::MAX, or get_unchecked out-of-bounds).",
        ),
    ];

    let mut results: Vec<Value> = Vec::new();

    // 1. Refuted integer / contract / bounds bugs (severity = error).
    for bug in &report.refuted_bugs {
        let (rule_id, detail) = classify_refuted_bug(
            &bug.mir_overflow_asserts,
            bug.counterexample
                .as_ref()
                .map(|c| c.panic_message.as_str())
                .unwrap_or(""),
        );
        let cex_str = bug
            .counterexample
            .as_ref()
            .map(|c| format!(" Input: `({})`. Panic: `{}`.", c.args, c.panic_message))
            .unwrap_or_default();
        let msg = format!(
            "`{}` ({}) refuted during Anneal scan ({detail}).{cex_str}",
            bug.qual_name,
            bug.isolation_tier.as_str()
        );
        results.push(sarif_result(
            rule_id,
            "error",
            &bug.rel_path,
            bug.line,
            &msg,
            json!({
                "crate": bug.crate_name,
                "function": bug.qual_name,
                "isolationTier": bug.isolation_tier.as_str(),
                "mirAsserts": bug.mir_overflow_asserts,
                "counterexample": bug.counterexample,
            }),
        ));
    }

    // 2. State-machine invariant violations (severity = error).
    for inv in &report.state_machine_invariants.results {
        if inv.verdict != StateInvariantVerdict::Violated {
            continue;
        }
        let cex_str = inv
            .counterexample
            .as_ref()
            .map(|c| format!(" Witness: `({})` ({}).", c.args, c.panic_message))
            .unwrap_or_default();
        let msg = format!(
            "State-machine invariant `{}` on `{}` is violated by `{}`.{cex_str}",
            inv.invariant, inv.struct_name, inv.method_qual_name
        );
        results.push(sarif_result(
            "anneal/refuted-invariant",
            "error",
            &inv.rel_path,
            inv.line,
            &msg,
            json!({
                "struct": inv.struct_name,
                "method": inv.method_qual_name,
                "invariant": inv.invariant,
                "counterexample": inv.counterexample,
            }),
        ));
    }

    // 3. Unproven MIR overflow risks (severity = warning).
    for risk in &report.overflow_risks {
        let asserts = risk.mir_overflow_asserts.join(", ");
        let msg = format!(
            "`{}` ({}) is Lean-verified wrapping UB-free, but retains unproven MIR overflow/bounds assert(s): {asserts}.",
            risk.qual_name,
            risk.isolation_tier.as_str()
        );
        results.push(sarif_result(
            "anneal/overflow-risk",
            "warning",
            &risk.rel_path,
            risk.line,
            &msg,
            json!({
                "crate": risk.crate_name,
                "function": risk.qual_name,
                "mirAsserts": risk.mir_overflow_asserts,
            }),
        ));
    }

    // 4. IEEE-754 float adversarial audit findings.
    for ff in &report.float_audit.findings {
        let (rule_id, level) = match ff.kind {
            FloatFindingKind::Panic => ("anneal/float-panic", "error"),
            FloatFindingKind::NanFromFinite => ("anneal/float-nan", "warning"),
            FloatFindingKind::InfFromFinite => ("anneal/float-inf", "warning"),
        };
        let msg = format!(
            "IEEE-754 float audit on `{}` triggered on `({})`: {}.",
            ff.qual_name, ff.sample_args, ff.detail
        );
        results.push(sarif_result(
            rule_id,
            level,
            &ff.rel_path,
            ff.line,
            &msg,
            json!({
                "crate": ff.crate_name,
                "function": ff.qual_name,
                "sampleArgs": ff.sample_args,
            }),
        ));
    }

    // 5. Caller-side `@anneal:requires` violations.
    for co in &report.caller_obligations.results {
        if co.verdict != CallerObligationVerdict::Violated {
            continue;
        }
        let cex = co
            .counterexample
            .as_ref()
            .map(|c| format!(" Witness: `({})`.", c.args))
            .unwrap_or_default();
        let msg = format!(
            "Caller `{}` can invoke `{}` without satisfying `@anneal:requires {}` (substituted: `{}`).{cex}",
            co.caller_qual_name, co.callee_qual_name, co.callee_requires, co.substituted_expr
        );
        results.push(sarif_result(
            "anneal/caller-precondition-violation",
            "error",
            &co.rel_path,
            co.line,
            &msg,
            json!({
                "crate": co.crate_name,
                "caller": co.caller_qual_name,
                "callee": co.callee_qual_name,
                "requires": co.callee_requires,
            }),
        ));
    }

    // 6. Refuted unbounded loop invariants / loop-body overflows.
    for li in &report.loop_invariants.results {
        if li.verdict != LoopInvariantVerdict::Refuted {
            continue;
        }
        let stage = li.failure_stage.as_deref().unwrap_or("induction");
        let cex = li
            .counterexample
            .as_ref()
            .map(|c| format!(" Witness: `({})`. {}", c.args, c.panic_message))
            .unwrap_or_default();
        let msg = format!(
            "Loop invariant `{}` in `{}` failed at `{stage}`.{cex}",
            li.invariant, li.qual_name
        );
        results.push(sarif_result(
            "anneal/refuted-loop-invariant",
            "error",
            &li.rel_path,
            li.line,
            &msg,
            json!({
                "crate": li.crate_name,
                "function": li.qual_name,
                "invariant": li.invariant,
                "stage": stage,
            }),
        ));
    }

    // 7. Concurrency & state-transition protocol violations.
    for sa in &report.concurrency_protocol.sync_locks_across_await {
        let msg = format!(
            "Async function `{}` holds synchronous lock `{}` (guard `{}`) across `.await` at line {}.",
            sa.qual_name, sa.lock_name, sa.guard_var, sa.await_line
        );
        results.push(sarif_result(
            "anneal/sync-lock-across-await",
            "error",
            &sa.rel_path,
            sa.line,
            &msg,
            json!({
                "crate": sa.crate_name,
                "function": sa.qual_name,
                "lock": sa.lock_name,
                "awaitLine": sa.await_line,
            }),
        ));
    }
    for cyc in &report.concurrency_protocol.lock_order_cycles {
        if let Some(first) = cyc.edges.first() {
            let msg = format!(
                "Potential deadlock cycle detected in lock acquisition order: {} -> {}.",
                cyc.locks.join(" -> "),
                cyc.locks.first().map(String::as_str).unwrap_or("")
            );
            results.push(sarif_result(
                "anneal/lock-order-deadlock",
                "error",
                &first.rel_path,
                first.line,
                &msg,
                json!({
                    "locks": cyc.locks,
                    "edges": cyc.edges,
                }),
            ));
        }
    }
    for tr in &report.concurrency_protocol.illegal_transitions {
        let msg = format!(
            "Method `{}` assigns `self.{} = {}::{}` from disallowed source state(s) [{}].",
            tr.method_qual_name,
            tr.field_name,
            tr.enum_name,
            tr.to_state,
            tr.illegal_from_states.join(", ")
        );
        results.push(sarif_result(
            "anneal/illegal-state-transition",
            "error",
            &tr.rel_path,
            tr.line,
            &msg,
            json!({
                "crate": tr.crate_name,
                "struct": tr.struct_name,
                "enum": tr.enum_name,
                "illegalFrom": tr.illegal_from_states,
                "toState": tr.to_state,
            }),
        ));
    }

    // 8. Refuted unsafe/FFI memory-safety checks.
    for u in &report.v2_auto_proofs.unsafe_checks {
        if u.verdict != UnsafeMemoryVerdict::UbRiskRefuted {
            continue;
        }
        let cex = u
            .counterexample
            .as_ref()
            .map(|c| format!(" Witness: `({})`.", c.args))
            .unwrap_or_default();
        let msg = format!(
            "Unsafe/FFI memory-safety check in `{}` refuted: {}.{cex}",
            u.qual_name, u.obligation
        );
        results.push(sarif_result(
            "anneal/unsafe-ub-risk",
            "error",
            &u.rel_path,
            u.line,
            &msg,
            json!({
                "crate": u.crate_name,
                "function": u.qual_name,
                "opKind": u.op_kind,
                "obligation": u.obligation,
            }),
        ));
    }

    json!({
        "$schema": SARIF_SCHEMA,
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "cargo-anneal scan",
                        "version": env!("CARGO_PKG_VERSION"),
                        "informationUri": "https://anneal.rs",
                        "rules": rules
                    }
                },
                "results": results,
                "properties": {
                    "summary": report.summary
                }
            }
        ]
    })
}

fn sarif_rule(id: &str, short_desc: &str, default_level: &str, full_desc: &str) -> Value {
    json!({
        "id": id,
        "shortDescription": { "text": short_desc },
        "fullDescription": { "text": full_desc },
        "defaultConfiguration": { "level": default_level }
    })
}

fn sarif_result(
    rule_id: &str,
    level: &str,
    rel_path: &str,
    line: usize,
    message: &str,
    properties: Value,
) -> Value {
    json!({
        "ruleId": rule_id,
        "level": level,
        "message": { "text": message },
        "locations": [
            {
                "physicalLocation": {
                    "artifactLocation": {
                        "uri": rel_path
                    },
                    "region": {
                        "startLine": line.max(1)
                    }
                }
            }
        ],
        "properties": properties
    })
}

fn classify_refuted_bug(asserts: &[String], panic_msg: &str) -> (&'static str, &'static str) {
    let lower = panic_msg.to_ascii_lowercase();
    if lower.contains("postcondition") || lower.contains("@anneal:ensures") {
        return ("anneal/refuted-postcondition", "postcondition violated");
    }
    if lower.contains("divide by zero")
        || lower.contains("remainder of zero")
        || asserts.iter().any(|a| a.contains("div_by_zero") || a.contains("rem_by_zero"))
    {
        return ("anneal/refuted-div-by-zero", "division by zero");
    }
    if lower.contains("unwrap()")
        || lower.contains("none value")
        || lower.contains("no entry found")
        || lower.contains("expect(")
    {
        return ("anneal/refuted-unwrap", "unguarded unwrap/expect/map-index panic");
    }
    if lower.contains("out of bounds")
        || lower.contains("zero chunk")
        || lower.contains("clamp")
        || asserts.iter().any(|a| a.contains("bounds_check"))
    {
        return ("anneal/refuted-bounds", "bounds/clamp/chunk panic");
    }
    ("anneal/refuted-overflow", "integer overflow/underflow")
}
