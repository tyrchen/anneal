// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Security information-flow & boundary sanitization verification:
//! 1. **Secret Non-Interference (`anneal/secret-leak`)** and **Constant-Time
//!    Comparison (`anneal/timing-side-channel`)**: tracks `SecretString`,
//!    `SecretBox`, `Zeroizing`, `/// @anneal:secret <var>`, and credential-named
//!    string parameters so secrets cannot flow into logs or non-constant-time `==`.
//! 2. **Boundary Taint Sanitization (`anneal/taint-unsanitized`)**: tracks
//!    `/// @anneal:tainted <var>` and web extractor inputs (`Query`, `Path`,
//!    `Json`, `Form`) to high-risk sinks (shell `sh -c`, SQL `format!`,
//!    unvalidated `fs`/`Path::join`), verifying sanitization along all paths.
//! 3. **AuthZ / Tenant Guard Completeness (`anneal/missing-authz-guard`)**:
//!    for functions declaring `/// @anneal:requires_authz <guard_fn>`, verifies
//!    that every non-error exit path invokes `<guard_fn>` before returning.

use std::collections::BTreeSet;

use quote::quote;
use serde::{Deserialize, Serialize};
use syn::{BinOp, Expr, Pat, Stmt};

use super::discovery::{DiscoveredFunction, ParsedSourceFile};

/// Category of security information-flow finding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SecurityFindingKind {
    SecretLeak,
    TimingSideChannel,
    TaintUnsanitized,
    MissingAuthzGuard,
}

/// One detected security information-flow violation.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SecurityFlowFinding {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub kind: SecurityFindingKind,
    pub detail: String,
}

/// Aggregated security information-flow & authz verification summary.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct SecurityFlowSummary {
    pub functions_audited: usize,
    pub secret_sources_tracked: usize,
    pub taint_sources_tracked: usize,
    pub authz_contracts_checked: usize,
    pub authz_contracts_proved: usize,
    pub findings: Vec<SecurityFlowFinding>,
}

/// Run security information-flow, secret non-interference, taint sanitization,
/// and authz guard completeness verification across `files`.
pub fn run_security_flow_audit(files: &[ParsedSourceFile]) -> SecurityFlowSummary {
    let mut summary = SecurityFlowSummary::default();

    // Collect custom `@anneal:sanitizer` function names across the workspace.
    let mut sanitizers: BTreeSet<String> = [
        "validate",
        "sanitize",
        "canonicalize",
        "is_allowed",
        "check_path",
        "validate_path",
        "escape",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();

    for f in files {
        if f.parse_error.is_some() {
            continue;
        }
        for func in &f.functions {
            if func.doc_extra.is_sanitizer {
                sanitizers.insert(func.bare_name.clone());
            }
        }
    }

    for f in files {
        if f.parse_error.is_some() {
            continue;
        }
        for func in &f.functions {
            summary.functions_audited += 1;
            audit_function_security(func, &sanitizers, &mut summary);
        }
    }

    summary
}

fn audit_function_security(
    func: &DiscoveredFunction,
    sanitizers: &BTreeSet<String>,
    summary: &mut SecurityFlowSummary,
) {
    let mut secrets: BTreeSet<String> = func.doc_extra.secrets.iter().cloned().collect();
    let mut tainted: BTreeSet<String> = func.doc_extra.tainted.iter().cloned().collect();

    for arg in &func.sig.inputs {
        let syn::FnArg::Typed(pt) = arg else {
            continue;
        };
        let pty = &pt.ty;
        let ty_s = quote!(#pty).to_string();

        // Extract bound ident (including `Query(q)`, `Path(p)`, `Json(j)`, `Form(f)`).
        let (pname, is_web_extractor) = match pt.pat.as_ref() {
            Pat::Ident(pi) => (pi.ident.to_string(), false),
            Pat::TupleStruct(pts) if pts.elems.len() == 1 => {
                let outer = pts
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                let is_web = matches!(outer.as_str(), "Query" | "Path" | "Json" | "Form");
                if let Pat::Ident(pi) = &pts.elems[0] {
                    (pi.ident.to_string(), is_web)
                } else {
                    continue;
                }
            }
            _ => continue,
        };

        if is_secret_type(&ty_s) || (is_string_like_type(&ty_s) && is_secret_param_name(&pname)) {
            secrets.insert(pname.clone());
        }
        if is_web_extractor || is_web_extractor_type(&ty_s) {
            tainted.insert(pname);
        }
    }

    summary.secret_sources_tracked += secrets.len();
    summary.taint_sources_tracked += tainted.len();

    if !secrets.is_empty() || !tainted.is_empty() {
        let mut cur_secrets = secrets;
        let mut cur_tainted = tainted;
        walk_block_flow(
            func,
            &func.block,
            &mut cur_secrets,
            &mut cur_tainted,
            sanitizers,
            &mut summary.findings,
        );
    }

    // Check `@anneal:requires_authz <guard_fn>` path completeness.
    for guard_fn in &func.doc_extra.requires_authz {
        summary.authz_contracts_checked += 1;
        if block_enforces_authz_on_all_ok_paths(&func.block, guard_fn, false) {
            summary.authz_contracts_proved += 1;
        } else {
            summary.findings.push(SecurityFlowFinding {
                crate_name: func.crate_name.clone(),
                rel_path: func.rel_path.clone(),
                line: func.line,
                qual_name: func.qual_name.clone(),
                kind: SecurityFindingKind::MissingAuthzGuard,
                detail: format!(
                    "function `{}` has a non-error exit path that does not invoke required authz guard `{guard_fn}`",
                    func.qual_name
                ),
            });
        }
    }
}

fn is_secret_type(ty_s: &str) -> bool {
    ty_s.split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|tok| matches!(tok, "SecretString" | "SecretBox" | "SecretSlice" | "Secret" | "Zeroizing"))
}

fn is_string_like_type(ty_s: &str) -> bool {
    ty_s.split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|tok| matches!(tok, "str" | "String" | "u8"))
}

fn is_secret_param_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "password"
            | "passwd"
            | "secret_key"
            | "private_key"
            | "api_secret"
            | "client_secret"
            | "signing_key"
            | "master_key"
    )
}

fn is_web_extractor_type(ty_s: &str) -> bool {
    let trimmed = ty_s.trim();
    ["Query <", "Path <", "Json <", "Form <"]
        .iter()
        .any(|p| trimmed.starts_with(p) || trimmed.contains(&format!(":: {p}")))
}

fn walk_block_flow(
    func: &DiscoveredFunction,
    block: &syn::Block,
    secrets: &mut BTreeSet<String>,
    tainted: &mut BTreeSet<String>,
    sanitizers: &BTreeSet<String>,
    findings: &mut Vec<SecurityFlowFinding>,
) {
    let saved_s = secrets.clone();
    let saved_t = tainted.clone();
    for stmt in &block.stmts {
        match stmt {
            Stmt::Local(loc) => {
                if let Some(init) = &loc.init {
                    check_expr_flow(func, &init.expr, secrets, tainted, sanitizers, findings);
                    if let Some(var) = pat_ident(&loc.pat) {
                        let rhs_expr = &init.expr;
                        let rhs_str = quote!(#rhs_expr).to_string();
                        if expr_references_any(&rhs_str, secrets) && !is_safe_len_query(&init.expr) {
                            secrets.insert(var.clone());
                        }
                        if expr_is_sanitizer_call(&init.expr, sanitizers) {
                            tainted.remove(&var);
                        } else if expr_references_any(&rhs_str, tainted)
                            && !is_safe_len_query(&init.expr)
                        {
                            tainted.insert(var);
                        }
                    }
                }
            }
            Stmt::Expr(Expr::If(eif), _) => {
                check_expr_flow(func, &eif.cond, secrets, tainted, sanitizers, findings);
                let is_early_exit = eif.else_branch.is_none()
                    && eif
                        .then_branch
                        .stmts
                        .last()
                        .is_some_and(|s| matches!(s, Stmt::Expr(Expr::Return(_), _)));
                let mut then_s = secrets.clone();
                let mut then_t = tainted.clone();
                walk_block_flow(func, &eif.then_branch, &mut then_s, &mut then_t, sanitizers, findings);
                if let Some((_, else_e)) = &eif.else_branch {
                    let mut else_s = secrets.clone();
                    let mut else_t = tainted.clone();
                    check_expr_flow(func, else_e, &mut else_s, &mut else_t, sanitizers, findings);
                } else if is_early_exit {
                    // If `if !validate(&x) { return Err(...); }` or `if x.contains("..") { return Err(...); }`,
                    // clear taint on the validated variable(s) for subsequent statements!
                    clear_sanitized_vars_from_guard(&eif.cond, sanitizers, tainted);
                }
            }
            Stmt::Expr(expr, _) => {
                check_expr_flow(func, expr, secrets, tainted, sanitizers, findings);
            }
            Stmt::Macro(sm) => {
                check_macro_flow(func, &sm.mac, secrets, tainted, findings);
            }
            Stmt::Item(_) => {}
        }
    }
    *secrets = saved_s;
    *tainted = saved_t;
}

fn check_expr_flow(
    func: &DiscoveredFunction,
    expr: &Expr,
    secrets: &mut BTreeSet<String>,
    tainted: &mut BTreeSet<String>,
    sanitizers: &BTreeSet<String>,
    findings: &mut Vec<SecurityFlowFinding>,
) {
    match expr {
        Expr::Macro(em) => check_macro_flow(func, &em.mac, secrets, tainted, findings),
        Expr::Binary(eb) => {
            check_expr_flow(func, &eb.left, secrets, tainted, sanitizers, findings);
            check_expr_flow(func, &eb.right, secrets, tainted, sanitizers, findings);
            if matches!(eb.op, BinOp::Eq(_) | BinOp::Ne(_)) {
                let l = &eb.left;
                let r = &eb.right;
                let ls = quote!(#l).to_string();
                let rs = quote!(#r).to_string();
                let l_sec = expr_references_any(&ls, secrets) && !is_safe_len_query(&eb.left);
                let r_sec = expr_references_any(&rs, secrets) && !is_safe_len_query(&eb.right);
                if l_sec || r_sec {
                    let line = match eb.op {
                        BinOp::Eq(t) => t.spans[0].start().line,
                        BinOp::Ne(t) => t.spans[0].start().line,
                        _ => func.line,
                    };
                    findings.push(SecurityFlowFinding {
                        crate_name: func.crate_name.clone(),
                        rel_path: func.rel_path.clone(),
                        line,
                        qual_name: func.qual_name.clone(),
                        kind: SecurityFindingKind::TimingSideChannel,
                        detail: format!(
                            "non-constant-time comparison `{ls} ==/!= {rs}` on secret value (use `subtle::ConstantTimeEq::ct_eq`)"
                        ),
                    });
                }
            }
        }
        Expr::Call(ec) => {
            for a in &ec.args {
                check_expr_flow(func, a, secrets, tainted, sanitizers, findings);
            }
            if let Expr::Path(ep) = ec.func.as_ref() {
                let path_s = quote!(#ep).to_string().replace(' ', "");
                let last = ep
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                let line = ec.paren_token.span.open().start().line;
                // File-system path traversal sink: `fs::read(tainted)` / `File::open(tainted)`.
                if matches!(
                    path_s.as_str(),
                    "fs::read"
                        | "fs::read_to_string"
                        | "fs::write"
                        | "fs::remove_file"
                        | "std::fs::read"
                        | "std::fs::read_to_string"
                        | "std::fs::write"
                        | "File::open"
                        | "File::create"
                ) && let Some(first_arg) = ec.args.first()
                {
                    let arg_s = quote!(#first_arg).to_string();
                    if expr_references_any(&arg_s, tainted) {
                        findings.push(SecurityFlowFinding {
                            crate_name: func.crate_name.clone(),
                            rel_path: func.rel_path.clone(),
                            line,
                            qual_name: func.qual_name.clone(),
                            kind: SecurityFindingKind::TaintUnsanitized,
                            detail: format!(
                                "unsanitized tainted input `{arg_s}` flows into filesystem sink `{path_s}` (path traversal risk)"
                            ),
                        });
                    }
                }
                // Explicit sanitizer call statement `validate(&x)?;`
                if sanitizers.contains(&last) {
                    for a in &ec.args {
                        let s = quote!(#a).to_string();
                        for tok in s.split(|c: char| !c.is_alphanumeric() && c != '_') {
                            tainted.remove(tok);
                        }
                    }
                }
            }
        }
        Expr::MethodCall(mc) => {
            check_expr_flow(func, &mc.receiver, secrets, tainted, sanitizers, findings);
            for a in &mc.args {
                check_expr_flow(func, a, secrets, tainted, sanitizers, findings);
            }
            let m = mc.method.to_string();
            let line = mc.method.span().start().line;
            // `Command::new("sh").arg("-c").arg(tainted)`
            if m == "arg" && mc.args.len() == 1 {
                let r = &mc.receiver;
                let rs = quote!(#r).to_string();
                let a0 = &mc.args[0];
                let a0s = quote!(#a0).to_string();
                if (rs.contains("\"sh\"") || rs.contains("\"bash\"") || rs.contains("\"-c\""))
                    && expr_references_any(&a0s, tainted)
                {
                    findings.push(SecurityFlowFinding {
                        crate_name: func.crate_name.clone(),
                        rel_path: func.rel_path.clone(),
                        line,
                        qual_name: func.qual_name.clone(),
                        kind: SecurityFindingKind::TaintUnsanitized,
                        detail: format!(
                            "unsanitized tainted input `{a0s}` flows into shell command execution (`sh -c`)"
                        ),
                    });
                }
            }
            // `path.join(tainted)` without prior validation
            if m == "join" && mc.args.len() == 1 {
                let a0 = &mc.args[0];
                let a0s = quote!(#a0).to_string();
                if expr_references_any(&a0s, tainted) {
                    findings.push(SecurityFlowFinding {
                        crate_name: func.crate_name.clone(),
                        rel_path: func.rel_path.clone(),
                        line,
                        qual_name: func.qual_name.clone(),
                        kind: SecurityFindingKind::TaintUnsanitized,
                        detail: format!(
                            "unsanitized tainted input `{a0s}` passed to `.join(...)` without path validation"
                        ),
                    });
                }
            }
            if sanitizers.contains(&m) {
                let r = &mc.receiver;
                let rs = quote!(#r).to_string();
                for tok in rs.split(|c: char| !c.is_alphanumeric() && c != '_') {
                    tainted.remove(tok);
                }
            }
        }
        Expr::Block(eb) => walk_block_flow(func, &eb.block, secrets, tainted, sanitizers, findings),
        Expr::If(eif) => {
            check_expr_flow(func, &eif.cond, secrets, tainted, sanitizers, findings);
            let mut ts = secrets.clone();
            let mut tt = tainted.clone();
            walk_block_flow(func, &eif.then_branch, &mut ts, &mut tt, sanitizers, findings);
            if let Some((_, else_e)) = &eif.else_branch {
                let mut es = secrets.clone();
                let mut et = tainted.clone();
                check_expr_flow(func, else_e, &mut es, &mut et, sanitizers, findings);
            }
        }
        Expr::Match(em) => {
            check_expr_flow(func, &em.expr, secrets, tainted, sanitizers, findings);
            for arm in &em.arms {
                let mut as_ = secrets.clone();
                let mut at = tainted.clone();
                check_expr_flow(func, &arm.body, &mut as_, &mut at, sanitizers, findings);
            }
        }
        Expr::Try(et) => check_expr_flow(func, &et.expr, secrets, tainted, sanitizers, findings),
        Expr::Await(ea) => check_expr_flow(func, &ea.base, secrets, tainted, sanitizers, findings),
        Expr::Paren(ep) => check_expr_flow(func, &ep.expr, secrets, tainted, sanitizers, findings),
        Expr::Unary(eu) => check_expr_flow(func, &eu.expr, secrets, tainted, sanitizers, findings),
        Expr::Return(er) => {
            if let Some(e) = &er.expr {
                check_expr_flow(func, e, secrets, tainted, sanitizers, findings);
            }
        }
        _ => {}
    }
}

fn check_macro_flow(
    func: &DiscoveredFunction,
    mac: &syn::Macro,
    secrets: &BTreeSet<String>,
    tainted: &BTreeSet<String>,
    findings: &mut Vec<SecurityFlowFinding>,
) {
    let Some(seg) = mac.path.segments.last() else {
        return;
    };
    let mname = seg.ident.to_string();
    let line = mac.bang_token.span.start().line;
    let body = mac.tokens.to_string();

    // 1. Secret logged to tracing/stdout/stderr/dbg!
    if matches!(
        mname.as_str(),
        "info" | "warn" | "error" | "debug" | "trace" | "println" | "eprintln" | "print" | "dbg"
    ) && !secrets.is_empty()
    {
        for sec in secrets {
            let safe_len = format!("{sec} . len ()");
            let stripped = body.replace(&safe_len, "");
            if expr_references_ident(&stripped, sec) {
                findings.push(SecurityFlowFinding {
                    crate_name: func.crate_name.clone(),
                    rel_path: func.rel_path.clone(),
                    line,
                    qual_name: func.qual_name.clone(),
                    kind: SecurityFindingKind::SecretLeak,
                    detail: format!(
                        "secret value `{sec}` flows into logging macro `{mname}!` (credential exposure)"
                    ),
                });
            }
        }
    }

    // 2. SQL string interpolation via `format!("SELECT ... {}", tainted)`
    if mname == "format" && !tainted.is_empty() {
        let upper = body.to_ascii_uppercase();
        let looks_like_sql = (upper.contains("SELECT ") && upper.contains(" FROM "))
            || upper.contains("INSERT INTO ")
            || upper.contains("DELETE FROM ")
            || (upper.contains("UPDATE ") && upper.contains(" SET "));
        if looks_like_sql {
            for t in tainted {
                if expr_references_ident(&body, t) {
                    findings.push(SecurityFlowFinding {
                        crate_name: func.crate_name.clone(),
                        rel_path: func.rel_path.clone(),
                        line,
                        qual_name: func.qual_name.clone(),
                        kind: SecurityFindingKind::TaintUnsanitized,
                        detail: format!(
                            "unsanitized tainted input `{t}` interpolated into SQL via `format!` (SQL injection risk; use parameterized queries)"
                        ),
                    });
                }
            }
        }
    }
}

fn block_enforces_authz_on_all_ok_paths(
    block: &syn::Block,
    guard_fn: &str,
    mut checked: bool,
) -> bool {
    for (idx, stmt) in block.stmts.iter().enumerate() {
        let is_last = idx + 1 == block.stmts.len();
        match stmt {
            Stmt::Local(loc) => {
                if let Some(init) = &loc.init
                    && expr_calls_fn(&init.expr, guard_fn)
                {
                    checked = true;
                }
            }
            Stmt::Expr(Expr::Return(er), _) => {
                let is_err_return = er
                    .expr
                    .as_deref()
                    .is_some_and(|e| quote!(#e).to_string().trim_start().starts_with("Err"));
                if !is_err_return && !checked {
                    return false;
                }
                return true;
            }
            Stmt::Expr(Expr::If(eif), _) => {
                let cond_has = expr_calls_fn(&eif.cond, guard_fn);
                let branch_checked = checked || cond_has;
                if eif.else_branch.is_some() && is_last {
                    let then_ok =
                        block_enforces_authz_on_all_ok_paths(&eif.then_branch, guard_fn, branch_checked);
                    let else_ok = match &eif.else_branch {
                        Some((_, e)) => expr_enforces_authz(e, guard_fn, branch_checked),
                        None => branch_checked,
                    };
                    return then_ok && else_ok;
                } else {
                    if !block_enforces_authz_on_all_ok_paths(&eif.then_branch, guard_fn, branch_checked)
                    {
                        return false;
                    }
                    if let Some((_, e)) = &eif.else_branch
                        && !expr_enforces_authz(e, guard_fn, branch_checked)
                    {
                        return false;
                    }
                    if cond_has {
                        checked = true;
                    }
                }
            }
            Stmt::Expr(expr, _) => {
                if expr_calls_fn(expr, guard_fn) {
                    checked = true;
                }
                if is_last {
                    let is_err = quote!(#expr).to_string().trim_start().starts_with("Err");
                    return is_err || checked;
                }
            }
            _ => {}
        }
    }
    checked
}

fn expr_enforces_authz(expr: &Expr, guard_fn: &str, checked: bool) -> bool {
    match expr {
        Expr::Block(eb) => block_enforces_authz_on_all_ok_paths(&eb.block, guard_fn, checked),
        Expr::If(eif) => {
            let c = checked || expr_calls_fn(&eif.cond, guard_fn);
            let t = block_enforces_authz_on_all_ok_paths(&eif.then_branch, guard_fn, c);
            let e = match &eif.else_branch {
                Some((_, eb)) => expr_enforces_authz(eb, guard_fn, c),
                None => c,
            };
            t && e
        }
        other => {
            let is_err = quote!(#other).to_string().trim_start().starts_with("Err");
            is_err || checked || expr_calls_fn(other, guard_fn)
        }
    }
}

fn expr_calls_fn(expr: &Expr, guard_fn: &str) -> bool {
    let s = quote!(#expr).to_string();
    s.split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|tok| tok == guard_fn)
}

fn clear_sanitized_vars_from_guard(
    cond: &Expr,
    sanitizers: &BTreeSet<String>,
    tainted: &mut BTreeSet<String>,
) {
    let s = quote!(#cond).to_string();
    let is_guard = s.contains("\"..\"")
        || s.contains("starts_with")
        || sanitizers
            .iter()
            .any(|san| expr_references_ident(&s, san));
    if is_guard {
        let to_remove: Vec<String> = tainted
            .iter()
            .filter(|t| expr_references_ident(&s, t))
            .cloned()
            .collect();
        for r in to_remove {
            tainted.remove(&r);
        }
    }
}

fn expr_is_sanitizer_call(expr: &Expr, sanitizers: &BTreeSet<String>) -> bool {
    let s = quote!(#expr).to_string();
    sanitizers.iter().any(|san| expr_references_ident(&s, san))
}

fn is_safe_len_query(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::MethodCall(mc) if matches!(mc.method.to_string().as_str(), "len" | "is_empty")
    )
}

fn pat_ident(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Ident(pi) => Some(pi.ident.to_string()),
        Pat::Type(pt) => pat_ident(&pt.pat),
        _ => None,
    }
}

fn expr_references_any(src: &str, set: &BTreeSet<String>) -> bool {
    set.iter().any(|id| expr_references_ident(src, id))
}

fn expr_references_ident(src: &str, ident: &str) -> bool {
    src.split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|tok| tok == ident)
}
