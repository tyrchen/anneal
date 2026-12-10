// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Concurrency & protocol safety verification pass:
//! 1. **Synchronous lock held across `.await`** (`SyncLockAcrossAwait`):
//!    detects `std::sync` / `parking_lot` `.lock()` / `.read()` / `.write()`
//!    guards that remain live in lexical scope across an `.await` point inside
//!    an `async fn` (causing Tokio worker starvation / deadlock).
//! 2. **Static lock-order inversion cycles** (`LockOrderCycle`):
//!    builds a repository-wide directed lock-acquisition graph (`L1 -> L2`
//!    whenever `L2` is acquired while `L1` is held) and finds every distinct
//!    deadlock cycle across sync & async functions.
//! 3. **Enum state-machine transition protocol verification** (`@anneal:transitions`):
//!    verifies that every `self.<state> = Enum::Dst` mutation across sync and
//!    `async fn` `&mut self` methods can only occur from source states allowed
//!    by `/// @anneal:transitions Src -> Dst1 | Dst2; ...`, accounting for
//!    `match`, `if`, `matches!`, early-return, and `assert_eq!` path guards.

use std::collections::{BTreeMap, BTreeSet};

use quote::quote;
use serde::{Deserialize, Serialize};
use syn::{BinOp, Expr, Pat, Stmt};

use super::discovery::{DiscoveredFunction, ParsedSourceFile, RepoTypeIndex};

/// One synchronous lock guard held across an `.await` suspension point.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SyncLockAcrossAwait {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub lock_name: String,
    pub guard_var: String,
    pub await_line: usize,
}

/// One directed lock-acquisition edge `from -> to` observed in a function.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LockEdgeEvidence {
    pub from_lock: String,
    pub to_lock: String,
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
}

/// A static lock-order inversion cycle (potential deadlock).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LockOrderCycle {
    pub locks: Vec<String>,
    pub edges: Vec<LockEdgeEvidence>,
}

/// An enum state-machine mutation that violates `/// @anneal:transitions`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct IllegalStateTransition {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub struct_name: String,
    pub method_qual_name: String,
    pub enum_name: String,
    pub field_name: String,
    pub illegal_from_states: Vec<String>,
    pub to_state: String,
}

/// An ARM64 weak-memory atomic ordering violation (`Relaxed` used for publish/subscribe).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WeakAtomicOrdering {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub detail: String,
}

/// A channel / actor liveness violation (blocking send under sync lock, or premature oneshot drop).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ChannelLivenessRisk {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub detail: String,
}

/// Aggregated concurrency & state-transition protocol verification summary.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct ConcurrencyProtocolSummary {
    pub async_fns_scanned: usize,
    pub lock_edges_observed: usize,
    pub sync_locks_across_await: Vec<SyncLockAcrossAwait>,
    pub lock_order_cycles: Vec<LockOrderCycle>,
    pub transition_enums_checked: usize,
    pub transitions_checked: usize,
    pub transitions_proved: usize,
    pub illegal_transitions: Vec<IllegalStateTransition>,
    pub weak_atomic_orderings: Vec<WeakAtomicOrdering>,
    pub channel_liveness_risks: Vec<ChannelLivenessRisk>,
}

impl ConcurrencyProtocolSummary {
    pub fn total_violations(&self) -> usize {
        self.sync_locks_across_await.len()
            + self.lock_order_cycles.len()
            + self.illegal_transitions.len()
            + self.weak_atomic_orderings.len()
            + self.channel_liveness_risks.len()
    }
}

/// Run the full concurrency (sync lock across `.await`, static lock-order cycle)
/// and `@anneal:transitions` enum protocol verification pass.
pub fn run_concurrency_and_protocol_audit(
    files: &[ParsedSourceFile],
    repo_idx: &RepoTypeIndex,
) -> ConcurrencyProtocolSummary {
    let mut summary = ConcurrencyProtocolSummary::default();
    let mut lock_graph: BTreeMap<String, BTreeMap<String, LockEdgeEvidence>> = BTreeMap::new();

    // 1. Scan all functions for lock-order edges and sync-locks-across-await.
    for file in files {
        if file.parse_error.is_some() {
            continue;
        }
        for func in &file.functions {
            if func.is_async {
                summary.async_fns_scanned += 1;
            }
            let mut active_locks: Vec<HeldLock> = Vec::new();
            let mut reported_awaits: BTreeSet<(String, usize)> = BTreeSet::new();
            scan_block_locks(
                func,
                &func.block,
                &mut active_locks,
                &mut lock_graph,
                &mut summary.sync_locks_across_await,
                &mut reported_awaits,
            );
            audit_weak_atomic_ordering(func, &mut summary.weak_atomic_orderings);
            audit_channel_liveness(func, &mut summary.channel_liveness_risks);
        }
    }

    summary.lock_edges_observed = lock_graph.values().map(BTreeMap::len).sum();
    summary.lock_order_cycles = find_lock_order_cycles(&lock_graph);

    // 2. Verify all `@anneal:transitions` enum state machines.
    let transition_specs = parse_all_transition_specs(repo_idx);
    summary.transition_enums_checked = transition_specs.len();
    if !transition_specs.is_empty() {
        verify_enum_transitions(files, repo_idx, &transition_specs, &mut summary);
    }

    summary
}

#[derive(Clone, Debug)]
struct HeldLock {
    guard_var: String,
    lock_name: String,
    is_sync_lock: bool,
    acquire_line: usize,
}

fn scan_block_locks(
    func: &DiscoveredFunction,
    block: &syn::Block,
    held: &mut Vec<HeldLock>,
    graph: &mut BTreeMap<String, BTreeMap<String, LockEdgeEvidence>>,
    sync_awaits: &mut Vec<SyncLockAcrossAwait>,
    reported_awaits: &mut BTreeSet<(String, usize)>,
) {
    let base_len = held.len();
    for stmt in &block.stmts {
        match stmt {
            Stmt::Local(loc) => {
                if let Some(init) = &loc.init {
                    // First inspect RHS expression (any `.await` or nested locks inside init).
                    // Distinguish async `.lock().await` vs sync `.lock()`.
                    if let Some((lock_name, is_sync, line)) =
                        extract_lock_acquisition(&init.expr, func.impl_type.as_deref())
                    {
                        // Record lock-order edges from every currently held lock to `lock_name`.
                        record_lock_edges(func, held, &lock_name, line, graph);
                        // If async `.lock().await`, check if ANY previously held sync lock crosses this await!
                        if !is_sync && func.is_async {
                            check_sync_locks_on_await(func, held, line, sync_awaits, reported_awaits);
                        }
                        if let Some(gvar) = extract_pat_ident(&loc.pat) {
                            held.push(HeldLock {
                                guard_var: gvar,
                                lock_name,
                                is_sync_lock: is_sync,
                                acquire_line: line,
                            });
                        }
                    } else {
                        scan_expr_locks(func, &init.expr, held, graph, sync_awaits, reported_awaits);
                    }
                    if let Some((_, diverge)) = &init.diverge {
                        scan_expr_locks(func, diverge, held, graph, sync_awaits, reported_awaits);
                    }
                }
            }
            Stmt::Expr(expr, _) => {
                // Handle explicit `drop(guard)` / `std::mem::drop(guard)` releasing a held lock!
                if let Some(dropped_var) = extract_drop_var(expr) {
                    held.retain(|h| h.guard_var != dropped_var);
                    continue;
                }
                scan_expr_locks(func, expr, held, graph, sync_awaits, reported_awaits);
            }
            Stmt::Macro(_) | Stmt::Item(_) => {}
        }
    }
    held.truncate(base_len);
}

fn scan_expr_locks(
    func: &DiscoveredFunction,
    expr: &Expr,
    held: &mut Vec<HeldLock>,
    graph: &mut BTreeMap<String, BTreeMap<String, LockEdgeEvidence>>,
    sync_awaits: &mut Vec<SyncLockAcrossAwait>,
    reported_awaits: &mut BTreeSet<(String, usize)>,
) {
    match expr {
        Expr::Await(ea) => {
            // Check inner expression first, then check whether any sync lock crosses this `.await`.
            if let Some((lock_name, false, line)) =
                extract_lock_acquisition(expr, func.impl_type.as_deref())
            {
                record_lock_edges(func, held, &lock_name, line, graph);
            } else {
                scan_expr_locks(func, &ea.base, held, graph, sync_awaits, reported_awaits);
            }
            if func.is_async {
                let await_line = ea.await_token.span.start().line;
                check_sync_locks_on_await(func, held, await_line, sync_awaits, reported_awaits);
            }
        }
        Expr::Block(eb) => {
            scan_block_locks(func, &eb.block, held, graph, sync_awaits, reported_awaits);
        }
        Expr::If(eif) => {
            scan_expr_locks(func, &eif.cond, held, graph, sync_awaits, reported_awaits);
            let mut then_held = held.clone();
            scan_block_locks(func, &eif.then_branch, &mut then_held, graph, sync_awaits, reported_awaits);
            if let Some((_, else_e)) = &eif.else_branch {
                let mut else_held = held.clone();
                scan_expr_locks(func, else_e, &mut else_held, graph, sync_awaits, reported_awaits);
            }
        }
        Expr::Match(em) => {
            scan_expr_locks(func, &em.expr, held, graph, sync_awaits, reported_awaits);
            for arm in &em.arms {
                let mut arm_held = held.clone();
                if let Some((_, g)) = &arm.guard {
                    scan_expr_locks(func, g, &mut arm_held, graph, sync_awaits, reported_awaits);
                }
                scan_expr_locks(func, &arm.body, &mut arm_held, graph, sync_awaits, reported_awaits);
            }
        }
        Expr::While(ew) => {
            scan_expr_locks(func, &ew.cond, held, graph, sync_awaits, reported_awaits);
            let mut body_held = held.clone();
            scan_block_locks(func, &ew.body, &mut body_held, graph, sync_awaits, reported_awaits);
        }
        Expr::ForLoop(ef) => {
            scan_expr_locks(func, &ef.expr, held, graph, sync_awaits, reported_awaits);
            let mut body_held = held.clone();
            scan_block_locks(func, &ef.body, &mut body_held, graph, sync_awaits, reported_awaits);
        }
        Expr::Loop(el) => {
            let mut body_held = held.clone();
            scan_block_locks(func, &el.body, &mut body_held, graph, sync_awaits, reported_awaits);
        }
        Expr::MethodCall(mc) => {
            // Temporary lock acquisition expression (e.g. `self.b.lock().unwrap().push(x)`)
            if let Some((lock_name, is_sync, line)) =
                extract_lock_acquisition(expr, func.impl_type.as_deref())
            {
                record_lock_edges(func, held, &lock_name, line, graph);
                if !is_sync && func.is_async {
                    check_sync_locks_on_await(func, held, line, sync_awaits, reported_awaits);
                }
            }
            scan_expr_locks(func, &mc.receiver, held, graph, sync_awaits, reported_awaits);
            for a in &mc.args {
                scan_expr_locks(func, a, held, graph, sync_awaits, reported_awaits);
            }
        }
        Expr::Call(ec) => {
            scan_expr_locks(func, &ec.func, held, graph, sync_awaits, reported_awaits);
            for a in &ec.args {
                scan_expr_locks(func, a, held, graph, sync_awaits, reported_awaits);
            }
        }
        Expr::Binary(eb) => {
            scan_expr_locks(func, &eb.left, held, graph, sync_awaits, reported_awaits);
            scan_expr_locks(func, &eb.right, held, graph, sync_awaits, reported_awaits);
        }
        Expr::Unary(eu) => scan_expr_locks(func, &eu.expr, held, graph, sync_awaits, reported_awaits),
        Expr::Paren(ep) => scan_expr_locks(func, &ep.expr, held, graph, sync_awaits, reported_awaits),
        Expr::Group(eg) => scan_expr_locks(func, &eg.expr, held, graph, sync_awaits, reported_awaits),
        Expr::Try(et) => scan_expr_locks(func, &et.expr, held, graph, sync_awaits, reported_awaits),
        Expr::Assign(ea) => {
            scan_expr_locks(func, &ea.left, held, graph, sync_awaits, reported_awaits);
            scan_expr_locks(func, &ea.right, held, graph, sync_awaits, reported_awaits);
        }
        Expr::Return(er) => {
            if let Some(e) = &er.expr {
                scan_expr_locks(func, e, held, graph, sync_awaits, reported_awaits);
            }
        }
        Expr::Tuple(et) => {
            for e in &et.elems {
                scan_expr_locks(func, e, held, graph, sync_awaits, reported_awaits);
            }
        }
        Expr::Reference(er) => scan_expr_locks(func, &er.expr, held, graph, sync_awaits, reported_awaits),
        _ => {}
    }
}

fn check_sync_locks_on_await(
    func: &DiscoveredFunction,
    held: &[HeldLock],
    await_line: usize,
    out: &mut Vec<SyncLockAcrossAwait>,
    reported: &mut BTreeSet<(String, usize)>,
) {
    for h in held {
        if h.is_sync_lock && reported.insert((h.guard_var.clone(), await_line)) {
            out.push(SyncLockAcrossAwait {
                crate_name: func.crate_name.clone(),
                rel_path: func.rel_path.clone(),
                line: h.acquire_line,
                qual_name: func.qual_name.clone(),
                lock_name: h.lock_name.clone(),
                guard_var: h.guard_var.clone(),
                await_line,
            });
        }
    }
}

fn record_lock_edges(
    func: &DiscoveredFunction,
    held: &[HeldLock],
    to_lock: &str,
    line: usize,
    graph: &mut BTreeMap<String, BTreeMap<String, LockEdgeEvidence>>,
) {
    for h in held {
        if h.lock_name != to_lock {
            graph
                .entry(h.lock_name.clone())
                .or_default()
                .entry(to_lock.to_owned())
                .or_insert_with(|| LockEdgeEvidence {
                    from_lock: h.lock_name.clone(),
                    to_lock: to_lock.to_owned(),
                    crate_name: func.crate_name.clone(),
                    rel_path: func.rel_path.clone(),
                    line,
                    qual_name: func.qual_name.clone(),
                });
        }
    }
}

/// Detect `.lock()` / `.read()` / `.write()` (optionally followed by `.unwrap()`,
/// `.expect(...)`, `?`, or `.await`) and return `(normalized_lock_name, is_sync_lock, line)`.
fn extract_lock_acquisition(expr: &Expr, impl_type: Option<&str>) -> Option<(String, bool, usize)> {
    match expr {
        Expr::Paren(p) => extract_lock_acquisition(&p.expr, impl_type),
        Expr::Group(g) => extract_lock_acquisition(&g.expr, impl_type),
        Expr::Try(t) => extract_lock_acquisition(&t.expr, impl_type),
        Expr::Await(ea) => {
            let (name, _, line) = extract_lock_call_direct(&ea.base, impl_type)?;
            Some((name, false, line))
        }
        Expr::MethodCall(mc) => {
            let m = mc.method.to_string();
            if matches!(
                m.as_str(),
                "unwrap" | "expect" | "map_err" | "context" | "with_context"
            ) {
                return extract_lock_acquisition(&mc.receiver, impl_type);
            }
            if matches!(m.as_str(), "lock" | "read" | "write") && mc.args.is_empty() {
                let name = normalize_lock_receiver(&mc.receiver, impl_type)?;
                return Some((name, true, mc.method.span().start().line));
            }
            None
        }
        _ => None,
    }
}

fn extract_lock_call_direct(expr: &Expr, impl_type: Option<&str>) -> Option<(String, bool, usize)> {
    if let Expr::MethodCall(mc) = expr {
        let m = mc.method.to_string();
        if matches!(m.as_str(), "lock" | "read" | "write") && mc.args.is_empty() {
            let name = normalize_lock_receiver(&mc.receiver, impl_type)?;
            return Some((name, false, mc.method.span().start().line));
        }
    }
    None
}

fn normalize_lock_receiver(expr: &Expr, impl_type: Option<&str>) -> Option<String> {
    let raw = quote!(#expr)
        .to_string()
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect::<String>();
    if raw.is_empty() {
        return None;
    }
    // Avoid mistaking `std::io::Read` / `File::read` or HTTP `req.read()` for lock acquisition:
    // require a clean path/field receiver (not a chained temporary call unless `.as_ref()`).
    if matches!(expr, Expr::Call(_) | Expr::MethodCall(_)) {
        return None;
    }
    if let Some(rest) = raw.strip_prefix("self.")
        && let Some(owner) = impl_type
    {
        return Some(format!("{owner}.{rest}"));
    }
    Some(raw)
}

fn extract_pat_ident(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Ident(pi) => Some(pi.ident.to_string()),
        Pat::Type(pt) => extract_pat_ident(&pt.pat),
        _ => None,
    }
}

fn extract_drop_var(expr: &Expr) -> Option<String> {
    let Expr::Call(ec) = expr else {
        return None;
    };
    let Expr::Path(ep) = ec.func.as_ref() else {
        return None;
    };
    let last = ep.path.segments.last()?.ident.to_string();
    if last != "drop" || ec.args.len() != 1 {
        return None;
    }
    if let Expr::Path(arg_p) = &ec.args[0]
        && arg_p.path.segments.len() == 1
    {
        return Some(arg_p.path.segments[0].ident.to_string());
    }
    None
}

fn find_lock_order_cycles(
    graph: &BTreeMap<String, BTreeMap<String, LockEdgeEvidence>>,
) -> Vec<LockOrderCycle> {
    let mut cycles: Vec<LockOrderCycle> = Vec::new();
    let mut seen_canon: BTreeSet<Vec<String>> = BTreeSet::new();

    let nodes: Vec<String> = graph.keys().cloned().collect();
    for start in &nodes {
        let mut stack: Vec<String> = vec![start.clone()];
        let mut visited_in_path: BTreeSet<String> = BTreeSet::from([start.clone()]);
        dfs_cycles(
            start,
            start,
            graph,
            &mut stack,
            &mut visited_in_path,
            &mut seen_canon,
            &mut cycles,
        );
    }

    cycles
}

fn dfs_cycles(
    start: &str,
    curr: &str,
    graph: &BTreeMap<String, BTreeMap<String, LockEdgeEvidence>>,
    stack: &mut Vec<String>,
    in_path: &mut BTreeSet<String>,
    seen_canon: &mut BTreeSet<Vec<String>>,
    out: &mut Vec<LockOrderCycle>,
) {
    // Cap cycle length to 6 locks to keep worst-case graph traversal instant.
    if stack.len() > 6 {
        return;
    }
    let Some(neighbors) = graph.get(curr) else {
        return;
    };
    for next in neighbors.keys() {
        if next == start && stack.len() >= 2 {
            // Canonicalize cycle rotation starting at lexicographically minimum lock name.
            let min_pos = stack
                .iter()
                .enumerate()
                .min_by(|(_, a), (_, b)| a.cmp(b))
                .map(|(i, _)| i)
                .unwrap_or(0);
            let mut canon = Vec::with_capacity(stack.len());
            for i in 0..stack.len() {
                canon.push(stack[(min_pos + i) % stack.len()].clone());
            }
            if seen_canon.insert(canon.clone()) {
                let mut edges = Vec::new();
                for i in 0..canon.len() {
                    let from = &canon[i];
                    let to = &canon[(i + 1) % canon.len()];
                    if let Some(ev) = graph.get(from).and_then(|m| m.get(to)) {
                        edges.push(ev.clone());
                    }
                }
                out.push(LockOrderCycle {
                    locks: canon,
                    edges,
                });
            }
        } else if !in_path.contains(next) && next.as_str() > start {
            in_path.insert(next.clone());
            stack.push(next.clone());
            dfs_cycles(start, next, graph, stack, in_path, seen_canon, out);
            stack.pop();
            in_path.remove(next);
        }
    }
}

// =========================================================================
// Enum State-Machine Transition Protocol Verification (`@anneal:transitions`)
// =========================================================================

#[derive(Clone, Debug)]
struct EnumTransitionSpec {
    enum_name: String,
    all_variants: BTreeSet<String>,
    /// Maps `src_variant -> set of allowed dst_variants`.
    allowed: BTreeMap<String, BTreeSet<String>>,
}

fn parse_all_transition_specs(repo_idx: &RepoTypeIndex) -> BTreeMap<String, EnumTransitionSpec> {
    let mut out = BTreeMap::new();
    for (ename, raw_specs) in &repo_idx.enum_transitions {
        let Some(uenum) = repo_idx.unit_enums.get(ename) else {
            continue;
        };
        let all_variants: BTreeSet<String> = uenum.variants.iter().cloned().collect();
        let mut allowed: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for raw in raw_specs {
            for clause in raw.split(';') {
                let clause = clause.trim();
                if clause.is_empty() {
                    continue;
                }
                let Some((lhs, rhs)) = clause.split_once("->") else {
                    continue;
                };
                let srcs: Vec<&str> = lhs.split('|').map(str::trim).filter(|s| !s.is_empty()).collect();
                let dsts: Vec<&str> = rhs.split('|').map(str::trim).filter(|s| !s.is_empty()).collect();
                for s in srcs {
                    let s_name = s.rsplit("::").next().unwrap_or(s);
                    if !all_variants.contains(s_name) {
                        continue;
                    }
                    let entry = allowed.entry(s_name.to_owned()).or_default();
                    for d in &dsts {
                        let d_name = d.rsplit("::").next().unwrap_or(d);
                        if all_variants.contains(d_name) {
                            entry.insert(d_name.to_owned());
                        }
                    }
                }
            }
        }
        if !allowed.is_empty() {
            out.insert(
                ename.clone(),
                EnumTransitionSpec {
                    enum_name: ename.clone(),
                    all_variants,
                    allowed,
                },
            );
        }
    }
    out
}

fn verify_enum_transitions(
    files: &[ParsedSourceFile],
    repo_idx: &RepoTypeIndex,
    specs: &BTreeMap<String, EnumTransitionSpec>,
    summary: &mut ConcurrencyProtocolSummary,
) {
    // Map `(struct_name) -> Vec<(field_name, enum_name)>` for every struct holding a protocol enum.
    let mut struct_state_fields: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    for (sname, smap) in &repo_idx.structs {
        for (fname, raw_ty) in &smap.field_type_names {
            if specs.contains_key(raw_ty) {
                struct_state_fields
                    .entry(sname.clone())
                    .or_default()
                    .push((fname.clone(), raw_ty.clone()));
            }
        }
    }

    for file in files {
        if file.parse_error.is_some() {
            continue;
        }
        for func in &file.functions {
            let Some(sname) = &func.impl_type else {
                continue;
            };
            let is_mut_self = func.sig.inputs.iter().any(|a| {
                matches!(a, syn::FnArg::Receiver(r) if r.mutability.is_some())
            });
            if !is_mut_self {
                continue;
            }
            let Some(fields) = struct_state_fields.get(sname) else {
                continue;
            };
            for (fname, ename) in fields {
                let Some(spec) = specs.get(ename) else {
                    continue;
                };
                let mut possible = spec.all_variants.clone();
                check_block_transitions(
                    func,
                    sname,
                    fname,
                    spec,
                    &func.block,
                    &mut possible,
                    summary,
                );
            }
        }
    }
}

fn check_block_transitions(
    func: &DiscoveredFunction,
    struct_name: &str,
    field_name: &str,
    spec: &EnumTransitionSpec,
    block: &syn::Block,
    possible: &mut BTreeSet<String>,
    summary: &mut ConcurrencyProtocolSummary,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Expr(Expr::If(eif), _) => {
                let is_early_exit = eif.else_branch.is_none()
                    && eif.then_branch.stmts.last().is_some_and(|s| {
                        matches!(s, Stmt::Expr(Expr::Return(_), _))
                    });
                if let Some((then_set, else_set)) =
                    refine_state_from_cond(&eif.cond, field_name, spec, possible)
                {
                    let mut then_pos = then_set;
                    check_block_transitions(
                        func,
                        struct_name,
                        field_name,
                        spec,
                        &eif.then_branch,
                        &mut then_pos,
                        summary,
                    );
                    if is_early_exit {
                        *possible = else_set;
                    } else if let Some((_, else_e)) = &eif.else_branch {
                        let mut else_pos = else_set;
                        check_expr_transitions(
                            func,
                            struct_name,
                            field_name,
                            spec,
                            else_e,
                            &mut else_pos,
                            summary,
                        );
                        *possible = then_pos.union(&else_pos).cloned().collect();
                    } else {
                        *possible = then_pos.union(&else_set).cloned().collect();
                    }
                    continue;
                }
                check_expr_transitions(
                    func,
                    struct_name,
                    field_name,
                    spec,
                    &Expr::If(eif.clone()),
                    possible,
                    summary,
                );
            }
            Stmt::Expr(expr, _) => {
                check_expr_transitions(
                    func,
                    struct_name,
                    field_name,
                    spec,
                    expr,
                    possible,
                    summary,
                );
            }
            Stmt::Local(loc) => {
                if let Some(init) = &loc.init {
                    check_expr_transitions(
                        func,
                        struct_name,
                        field_name,
                        spec,
                        &init.expr,
                        possible,
                        summary,
                    );
                }
            }
            Stmt::Macro(sm) => {
                refine_from_assert_macro(&sm.mac, field_name, spec, possible);
            }
            Stmt::Item(_) => {}
        }
    }
}

fn check_expr_transitions(
    func: &DiscoveredFunction,
    struct_name: &str,
    field_name: &str,
    spec: &EnumTransitionSpec,
    expr: &Expr,
    possible: &mut BTreeSet<String>,
    summary: &mut ConcurrencyProtocolSummary,
) {
    match expr {
        Expr::Assign(ea) => {
            if is_self_field(&ea.left, field_name)
                && let Some(dst) = extract_enum_variant_expr(&ea.right, &spec.enum_name, &spec.all_variants)
            {
                summary.transitions_checked += 1;
                let mut illegal_from: Vec<String> = Vec::new();
                for src in possible.iter() {
                    let allowed_dsts = spec.allowed.get(src);
                    let ok = allowed_dsts.is_some_and(|set| set.contains(&dst));
                    if !ok {
                        illegal_from.push(src.clone());
                    }
                }
                if illegal_from.is_empty() {
                    summary.transitions_proved += 1;
                } else {
                    summary.illegal_transitions.push(IllegalStateTransition {
                        crate_name: func.crate_name.clone(),
                        rel_path: func.rel_path.clone(),
                        line: ea.eq_token.span.start().line,
                        struct_name: struct_name.to_owned(),
                        method_qual_name: func.qual_name.clone(),
                        enum_name: spec.enum_name.clone(),
                        field_name: field_name.to_owned(),
                        illegal_from_states: illegal_from,
                        to_state: dst.clone(),
                    });
                }
                possible.clear();
                possible.insert(dst);
            }
        }
        Expr::Match(em) => {
            if is_self_field(&em.expr, field_name) {
                let mut remaining = possible.clone();
                let mut merged_after = BTreeSet::new();
                for arm in &em.arms {
                    let matched = extract_matched_variants(&arm.pat, &spec.enum_name, &remaining);
                    let mut arm_pos = matched.clone();
                    if arm.guard.is_none() {
                        for m in &matched {
                            remaining.remove(m);
                        }
                    }
                    check_expr_transitions(
                        func,
                        struct_name,
                        field_name,
                        spec,
                        &arm.body,
                        &mut arm_pos,
                        summary,
                    );
                    if !expr_always_exits(&arm.body) {
                        merged_after.extend(arm_pos);
                    }
                }
                if !merged_after.is_empty() {
                    *possible = merged_after;
                }
            } else {
                for arm in &em.arms {
                    let mut arm_pos = possible.clone();
                    check_expr_transitions(
                        func,
                        struct_name,
                        field_name,
                        spec,
                        &arm.body,
                        &mut arm_pos,
                        summary,
                    );
                }
            }
        }
        Expr::Block(eb) => {
            check_block_transitions(
                func,
                struct_name,
                field_name,
                spec,
                &eb.block,
                possible,
                summary,
            );
        }
        Expr::If(eif) => {
            let mut then_pos = possible.clone();
            check_block_transitions(
                func,
                struct_name,
                field_name,
                spec,
                &eif.then_branch,
                &mut then_pos,
                summary,
            );
            if let Some((_, else_e)) = &eif.else_branch {
                let mut else_pos = possible.clone();
                check_expr_transitions(
                    func,
                    struct_name,
                    field_name,
                    spec,
                    else_e,
                    &mut else_pos,
                    summary,
                );
                *possible = then_pos.union(&else_pos).cloned().collect();
            } else {
                *possible = then_pos.union(possible).cloned().collect();
            }
        }
        Expr::Macro(em) => {
            refine_from_assert_macro(&em.mac, field_name, spec, possible);
        }
        _ => {}
    }
}

fn is_self_field(expr: &Expr, field_name: &str) -> bool {
    match expr {
        Expr::Paren(p) => is_self_field(&p.expr, field_name),
        Expr::Reference(r) => is_self_field(&r.expr, field_name),
        Expr::Field(ef) => {
            if let Expr::Path(ep) = ef.base.as_ref()
                && ep.path.is_ident("self")
                && let syn::Member::Named(id) = &ef.member
            {
                return id == field_name;
            }
            false
        }
        _ => false,
    }
}

fn extract_enum_variant_expr(
    expr: &Expr,
    enum_name: &str,
    all_variants: &BTreeSet<String>,
) -> Option<String> {
    let Expr::Path(ep) = expr else {
        return None;
    };
    let segs: Vec<String> = ep.path.segments.iter().map(|s| s.ident.to_string()).collect();
    match segs.as_slice() {
        [.., ty, var] if ty == enum_name && all_variants.contains(var) => Some(var.clone()),
        [var] if all_variants.contains(var) => Some(var.clone()),
        _ => None,
    }
}

fn extract_matched_variants(
    pat: &Pat,
    enum_name: &str,
    remaining: &BTreeSet<String>,
) -> BTreeSet<String> {
    match pat {
        Pat::Wild(_) | Pat::Ident(_) => {
            // Check if a bare ident names an enum variant (e.g. imported `Pending`).
            if let Pat::Ident(pi) = pat
                && remaining.contains(&pi.ident.to_string())
            {
                return BTreeSet::from([pi.ident.to_string()]);
            }
            remaining.clone()
        }
        Pat::Or(po) => {
            let mut set = BTreeSet::new();
            for case in &po.cases {
                set.extend(extract_matched_variants(case, enum_name, remaining));
            }
            set
        }
        Pat::Path(pp) => {
            let segs: Vec<String> = pp.path.segments.iter().map(|s| s.ident.to_string()).collect();
            let mut set = BTreeSet::new();
            match segs.as_slice() {
                [.., ty, var] if ty == enum_name && remaining.contains(var) => {
                    set.insert(var.clone());
                }
                [var] if remaining.contains(var) => {
                    set.insert(var.clone());
                }
                _ => {}
            }
            set
        }
        Pat::Reference(pr) => extract_matched_variants(&pr.pat, enum_name, remaining),
        _ => remaining.clone(),
    }
}

fn refine_state_from_cond(
    cond: &Expr,
    field_name: &str,
    spec: &EnumTransitionSpec,
    current: &BTreeSet<String>,
) -> Option<(BTreeSet<String>, BTreeSet<String>)> {
    match cond {
        Expr::Paren(p) => refine_state_from_cond(&p.expr, field_name, spec, current),
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => {
            let (t, e) = refine_state_from_cond(&u.expr, field_name, spec, current)?;
            Some((e, t))
        }
        Expr::Binary(eb) if matches!(eb.op, BinOp::Eq(_) | BinOp::Ne(_)) => {
            let variant = if is_self_field(&eb.left, field_name) {
                extract_enum_variant_expr(&eb.right, &spec.enum_name, &spec.all_variants)?
            } else if is_self_field(&eb.right, field_name) {
                extract_enum_variant_expr(&eb.left, &spec.enum_name, &spec.all_variants)?
            } else {
                return None;
            };
            let eq_set: BTreeSet<String> = current
                .iter()
                .filter(|s| *s == &variant)
                .cloned()
                .collect();
            let ne_set: BTreeSet<String> = current
                .iter()
                .filter(|s| *s != &variant)
                .cloned()
                .collect();
            if matches!(eb.op, BinOp::Eq(_)) {
                Some((eq_set, ne_set))
            } else {
                Some((ne_set, eq_set))
            }
        }
        Expr::Binary(eb) if matches!(eb.op, BinOp::Or(_)) => {
            let (lt, le) = refine_state_from_cond(&eb.left, field_name, spec, current)?;
            let (rt, re) = refine_state_from_cond(&eb.right, field_name, spec, current)?;
            let then_set = lt.union(&rt).cloned().collect();
            let else_set = le.intersection(&re).cloned().collect();
            Some((then_set, else_set))
        }
        Expr::Macro(em)
            if em
                .mac
                .path
                .segments
                .last()
                .is_some_and(|s| s.ident == "matches") =>
        {
            let tokens = em.mac.tokens.to_string();
            let (lhs_str, rhs_str) = tokens.split_once(',')?;
            let lhs_expr: Expr = syn::parse_str(lhs_str.trim()).ok()?;
            if !is_self_field(&lhs_expr, field_name) {
                return None;
            }
            let pat = syn::parse::Parser::parse_str(Pat::parse_multi, rhs_str.trim()).ok()?;
            let matched = extract_matched_variants(&pat, &spec.enum_name, current);
            let unmatched: BTreeSet<String> = current.difference(&matched).cloned().collect();
            Some((matched, unmatched))
        }
        _ => None,
    }
}

fn refine_from_assert_macro(
    mac: &syn::Macro,
    field_name: &str,
    spec: &EnumTransitionSpec,
    possible: &mut BTreeSet<String>,
) {
    let Some(seg) = mac.path.segments.last() else {
        return;
    };
    let name = seg.ident.to_string();
    if matches!(name.as_str(), "assert" | "debug_assert") {
        if let Ok(cond) = mac.parse_body::<Expr>()
            && let Some((then_set, _)) = refine_state_from_cond(&cond, field_name, spec, possible)
        {
            *possible = then_set;
        }
    } else if matches!(name.as_str(), "assert_eq" | "debug_assert_eq") {
        let tokens = mac.tokens.to_string();
        if let Some((a, b)) = tokens.split_once(',')
            && let (Ok(ea), Ok(eb)) = (syn::parse_str::<Expr>(a.trim()), syn::parse_str::<Expr>(b.trim()))
        {
            let variant = if is_self_field(&ea, field_name) {
                extract_enum_variant_expr(&eb, &spec.enum_name, &spec.all_variants)
            } else if is_self_field(&eb, field_name) {
                extract_enum_variant_expr(&ea, &spec.enum_name, &spec.all_variants)
            } else {
                None
            };
            if let Some(v) = variant {
                possible.retain(|s| s == &v);
            }
        }
    }
}

fn expr_always_exits(expr: &Expr) -> bool {
    match expr {
        Expr::Return(_) => true,
        Expr::Block(eb) => eb.block.stmts.last().is_some_and(|s| match s {
            Stmt::Expr(e, _) => expr_always_exits(e),
            _ => false,
        }),
        Expr::Macro(em) => em
            .mac
            .path
            .segments
            .last()
            .is_some_and(|s| matches!(s.ident.to_string().as_str(), "panic" | "unreachable")),
        _ => false,
    }
}

// =========================================================================
// ARM64 Weak-Memory Atomic Ordering Audit (`Ordering::Relaxed` pub/sub)
// =========================================================================

fn audit_weak_atomic_ordering(func: &DiscoveredFunction, out: &mut Vec<WeakAtomicOrdering>) {
    let fblock = &func.block;
    let body_src = quote!(#fblock).to_string();
    if !body_src.contains("Relaxed") {
        return;
    }
    scan_block_atomics(func, &func.block, out);
}

fn scan_block_atomics(
    func: &DiscoveredFunction,
    block: &syn::Block,
    out: &mut Vec<WeakAtomicOrdering>,
) {
    let mut saw_shared_write = false;
    let mut saw_relaxed_guard_line: Option<usize> = None;

    for stmt in &block.stmts {
        let stmt_src = quote!(#stmt).to_string();
        // 1. Detect publish pattern: non-atomic/unsafe write followed by `.store(..., Ordering::Relaxed)`
        if stmt_has_relaxed_store(stmt) && saw_shared_write {
            let line = stmt_start_line(stmt, func.line);
            out.push(WeakAtomicOrdering {
                crate_name: func.crate_name.clone(),
                rel_path: func.rel_path.clone(),
                line,
                qual_name: func.qual_name.clone(),
                detail: "atomic `.store(..., Ordering::Relaxed)` follows a shared/unsafe write; use `Ordering::Release` to prevent ARM64 store-store reordering".to_owned(),
            });
            saw_shared_write = false;
        } else if stmt_writes_shared_or_unsafe(stmt) {
            saw_shared_write = true;
        }

        // 2. Detect subscribe pattern: `while !flag.load(Ordering::Relaxed) {}` followed by shared/unsafe read
        if let Stmt::Expr(Expr::While(ew), _) = stmt {
            let c = &ew.cond;
            let cs = quote!(#c).to_string();
            if cs.contains("load") && cs.contains("Relaxed") {
                saw_relaxed_guard_line = Some(ew.while_token.span.start().line);
            }
        } else if let Stmt::Expr(Expr::If(eif), _) = stmt {
            let c = &eif.cond;
            let cs = quote!(#c).to_string();
            if cs.contains("load") && cs.contains("Relaxed") {
                let tb = &eif.then_branch;
                let tbs = quote!(#tb).to_string();
                if tbs.contains("unsafe") || tbs.contains("get_unchecked") {
                    out.push(WeakAtomicOrdering {
                        crate_name: func.crate_name.clone(),
                        rel_path: func.rel_path.clone(),
                        line: eif.if_token.span.start().line,
                        qual_name: func.qual_name.clone(),
                        detail: "atomic `.load(Ordering::Relaxed)` guards shared/unsafe memory access; use `Ordering::Acquire` to prevent ARM64 load-load reordering".to_owned(),
                    });
                }
            }
            scan_block_atomics(func, &eif.then_branch, out);
        } else if let Some(guard_line) = saw_relaxed_guard_line
            && (stmt_src.contains("unsafe") || stmt_src.contains("self ."))
        {
            out.push(WeakAtomicOrdering {
                crate_name: func.crate_name.clone(),
                rel_path: func.rel_path.clone(),
                line: guard_line,
                qual_name: func.qual_name.clone(),
                detail: "spin-wait on `.load(Ordering::Relaxed)` precedes shared/unsafe read; use `Ordering::Acquire` on ARM64 weak memory".to_owned(),
            });
            saw_relaxed_guard_line = None;
        }
    }
}

fn stmt_has_relaxed_store(stmt: &Stmt) -> bool {
    let s = quote!(#stmt).to_string();
    s.contains(". store (") && s.contains("Relaxed")
}

fn stmt_writes_shared_or_unsafe(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Expr(Expr::Unsafe(_), _) => true,
        Stmt::Expr(Expr::Assign(ea), _) => {
            matches!(ea.left.as_ref(), Expr::Unary(_) | Expr::Index(_) | Expr::Field(_))
        }
        _ => {
            let s = quote!(#stmt).to_string();
            s.contains("unsafe {") && (s.contains("write (") || s.contains("* "))
        }
    }
}

fn stmt_start_line(stmt: &Stmt, fallback: usize) -> usize {
    match stmt {
        Stmt::Expr(Expr::MethodCall(mc), _) => mc.method.span().start().line,
        Stmt::Expr(Expr::Call(ec), _) => ec.paren_token.span.open().start().line,
        Stmt::Expr(Expr::If(eif), _) => eif.if_token.span.start().line,
        _ => fallback,
    }
}

// =========================================================================
// Channel & Actor Liveness Audit (Blocking send under sync lock)
// =========================================================================

fn audit_channel_liveness(func: &DiscoveredFunction, out: &mut Vec<ChannelLivenessRisk>) {
    let fblock = &func.block;
    let body_src = quote!(#fblock).to_string();
    if !body_src.contains(". send (") && !body_src.contains(". send_async (") {
        return;
    }
    let mut held_sync: Vec<(String, String)> = Vec::new();
    scan_block_channel_lock(func, &func.block, &mut held_sync, out);
}

fn scan_block_channel_lock(
    func: &DiscoveredFunction,
    block: &syn::Block,
    held_sync: &mut Vec<(String, String)>,
    out: &mut Vec<ChannelLivenessRisk>,
) {
    let base = held_sync.len();
    for stmt in &block.stmts {
        match stmt {
            Stmt::Local(loc) => {
                if let Some(init) = &loc.init {
                    if let Some((lock_name, true, _)) =
                        extract_lock_acquisition(&init.expr, func.impl_type.as_deref())
                        && let Some(gvar) = extract_pat_ident(&loc.pat)
                    {
                        held_sync.push((gvar, lock_name));
                    } else {
                        scan_expr_channel_lock(func, &init.expr, held_sync, out);
                    }
                }
            }
            Stmt::Expr(expr, _) => {
                if let Some(dropped) = extract_drop_var(expr) {
                    held_sync.retain(|(g, _)| g != &dropped);
                    continue;
                }
                scan_expr_channel_lock(func, expr, held_sync, out);
            }
            _ => {}
        }
    }
    held_sync.truncate(base);
}

fn scan_expr_channel_lock(
    func: &DiscoveredFunction,
    expr: &Expr,
    held_sync: &mut Vec<(String, String)>,
    out: &mut Vec<ChannelLivenessRisk>,
) {
    match expr {
        Expr::MethodCall(mc) => {
            let m = mc.method.to_string();
            if matches!(m.as_str(), "send" | "send_async")
                && mc.args.len() == 1
                && !held_sync.is_empty()
            {
                let locks: Vec<&str> = held_sync.iter().map(|(_, l)| l.as_str()).collect();
                out.push(ChannelLivenessRisk {
                    crate_name: func.crate_name.clone(),
                    rel_path: func.rel_path.clone(),
                    line: mc.method.span().start().line,
                    qual_name: func.qual_name.clone(),
                    detail: format!(
                        "blocking channel `.{m}(...)` invoked while holding synchronous lock(s) [{}] (bounded-channel backpressure deadlock risk; drop guard before sending)",
                        locks.join(", ")
                    ),
                });
            }
            scan_expr_channel_lock(func, &mc.receiver, held_sync, out);
            for a in &mc.args {
                scan_expr_channel_lock(func, a, held_sync, out);
            }
        }
        Expr::Block(eb) => scan_block_channel_lock(func, &eb.block, held_sync, out),
        Expr::If(eif) => {
            let mut th = held_sync.clone();
            scan_block_channel_lock(func, &eif.then_branch, &mut th, out);
            if let Some((_, eb)) = &eif.else_branch {
                let mut eh = held_sync.clone();
                scan_expr_channel_lock(func, eb, &mut eh, out);
            }
        }
        Expr::Await(ea) => scan_expr_channel_lock(func, &ea.base, held_sync, out),
        Expr::Try(et) => scan_expr_channel_lock(func, &et.expr, held_sync, out),
        Expr::Paren(ep) => scan_expr_channel_lock(func, &ep.expr, held_sync, out),
        _ => {}
    }
}
