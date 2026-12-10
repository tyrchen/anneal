// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Content-addressed incremental verification cache and `--diff <BASE_REF>`
//! git change detector for `cargo anneal scan`.
//!
//! Each isolated function is keyed by a SHA-256 digest of its normalized
//! isolated sources (`fn_source` + `probe_fn_source`), supporting declarations,
//! contracts, parameter descriptors, and the active toolchain fingerprint.
//! Unchanged functions hit the cache in sub-millisecond time while any edit to
//! code, contracts, or the Anneal toolchain automatically invalidates only
//! affected entries.

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    process::Command,
    time::UNIX_EPOCH,
};

use serde::{Deserialize, Serialize};

use crate::core::digest::sha256_bytes;

use super::{
    isolate::IsolatedFunction,
    probe::Counterexample,
    prove::{FunctionVerdict, ScanToolchain, VerifiedFunctionReport},
};

const CACHE_SCHEMA_VERSION: &str = "anneal-scan-cache-v6";

/// Serializable per-function verification result cached by content SHA-256.
#[derive(Clone, Debug, Serialize, Deserialize)]
struct CachedOutcome {
    schema: String,
    verdict: FunctionVerdict,
    lean_replayed: bool,
    replay_declarations: Option<u64>,
    sandbox: Option<String>,
    mir_overflow_asserts: Vec<String>,
    #[serde(default)]
    smt_overflow_proven: bool,
    #[serde(default)]
    smt_postcond_proven: bool,
    counterexample: Option<Counterexample>,
    diagnostic: Option<String>,
}

/// Content-addressed disk cache for `cargo anneal scan` per-function verdicts.
#[derive(Clone, Debug)]
pub struct ScanCache {
    dir: Option<PathBuf>,
    enabled: bool,
}

impl ScanCache {
    /// Open (or disable) the incremental verification cache.
    pub fn open(override_dir: Option<&Path>, enabled: bool) -> Self {
        if !enabled {
            return Self {
                dir: None,
                enabled: false,
            };
        }
        let dir = override_dir
            .map(Path::to_path_buf)
            .or_else(default_cache_dir);
        Self { dir, enabled }
    }

    /// Return whether caching is active and backed by a directory.
    pub fn is_enabled(&self) -> bool {
        self.enabled && self.dir.is_some()
    }

    /// Compute a stable SHA-256 cache key for one isolated function under the
    /// active toolchain and verification settings.
    pub fn compute_key(&self, func: &IsolatedFunction, tool_fingerprint: &str) -> String {
        let mut buf = String::with_capacity(
            func.fn_source.len() + func.probe_fn_source.len() + tool_fingerprint.len() + 256,
        );
        buf.push_str(CACHE_SCHEMA_VERSION);
        buf.push('\0');
        buf.push_str(tool_fingerprint);
        buf.push('\0');
        buf.push_str(func.ret_ty.rust_str());
        buf.push('\0');
        for p in &func.params {
            buf.push_str(&p.name);
            buf.push(':');
            buf.push_str(&p.ty);
            if let Some(n) = p.enum_variant_count {
                buf.push(':');
                buf.push_str(&n.to_string());
            }
            buf.push(',');
        }
        buf.push('\0');
        for d in &func.support_decls {
            buf.push_str(d);
            buf.push('\n');
        }
        buf.push('\0');
        buf.push_str(&func.fn_source);
        buf.push('\0');
        buf.push_str(&func.probe_fn_source);
        buf.push('\0');
        for r in &func.contracts.preconditions {
            buf.push_str("req:");
            buf.push_str(r);
            buf.push('\n');
        }
        for e in &func.contracts.postconditions {
            buf.push_str("ens:");
            buf.push_str(e);
            buf.push('\n');
        }
        sha256_bytes(buf.as_bytes())
    }

    /// Look up a cached verification outcome for `func` under `key`.
    pub fn get(&self, key: &str, func: &IsolatedFunction) -> Option<VerifiedFunctionReport> {
        let path = self.entry_path(key)?;
        let raw = fs::read(&path).ok()?;
        let cached: CachedOutcome = serde_json::from_slice(&raw).ok()?;
        if cached.schema != CACHE_SCHEMA_VERSION {
            return None;
        }
        Some(VerifiedFunctionReport {
            crate_name: func.crate_name.clone(),
            rel_path: func.rel_path.clone(),
            line: func.line,
            qual_name: func.orig_qual_name.clone(),
            isolated_name: func.isolated_name.clone(),
            isolation_tier: func.tier,
            isolation_notes: func.notes.clone(),
            contracts_applied: func.contracts.notes.clone(),
            verdict: cached.verdict,
            lean_replayed: cached.lean_replayed,
            replay_declarations: cached.replay_declarations,
            sandbox: cached.sandbox,
            receipt_path: None,
            receipt_sha256: None,
            mir_receipt_unified: cached.lean_replayed
                && (cached.mir_overflow_asserts.is_empty() || cached.smt_overflow_proven),
            mir_overflow_asserts: cached.mir_overflow_asserts,
            smt_overflow_proven: cached.smt_overflow_proven,
            smt_postcond_proven: cached.smt_postcond_proven,
            from_cache: true,
            counterexample: cached.counterexample,
            diagnostic: cached.diagnostic,
        })
    }

    /// Atomically persist one verified function report into the content cache.
    pub fn put(&self, key: &str, report: &VerifiedFunctionReport) {
        let Some(path) = self.entry_path(key) else {
            return;
        };
        let Some(parent) = path.parent() else {
            return;
        };
        if fs::create_dir_all(parent).is_err() {
            return;
        }
        let outcome = CachedOutcome {
            schema: CACHE_SCHEMA_VERSION.to_owned(),
            verdict: report.verdict,
            lean_replayed: report.lean_replayed,
            replay_declarations: report.replay_declarations,
            sandbox: report.sandbox.clone(),
            mir_overflow_asserts: report.mir_overflow_asserts.clone(),
            smt_overflow_proven: report.smt_overflow_proven,
            smt_postcond_proven: report.smt_postcond_proven,
            counterexample: report.counterexample.clone(),
            diagnostic: report.diagnostic.clone(),
        };
        let Ok(bytes) = serde_json::to_vec(&outcome) else {
            return;
        };
        let pid = std::process::id();
        let tid = format!("{:?}", std::thread::current().id())
            .chars()
            .filter(char::is_ascii_alphanumeric)
            .collect::<String>();
        let tmp = parent.join(format!(".{key}.tmp.{pid}.{tid}"));
        if fs::write(&tmp, bytes).is_ok() {
            let _ = fs::rename(&tmp, &path);
        } else {
            let _ = fs::remove_file(&tmp);
        }
    }

    fn entry_path(&self, key: &str) -> Option<PathBuf> {
        if !self.enabled || key.len() < 4 {
            return None;
        }
        let base = self.dir.as_ref()?;
        Some(base.join(&key[..2]).join(format!("{key}.json")))
    }
}

/// Compute a fingerprint of the active `cargo-anneal` / capture / Lean
/// toolchain and scan flags so upgrades invalidate stale cache entries.
pub fn compute_tool_fingerprint(tc: &ScanToolchain) -> String {
    let mut parts = String::new();
    parts.push_str(env!("CARGO_PKG_VERSION"));
    parts.push('|');
    parts.push_str(&tc.target_triple);
    parts.push('|');
    parts.push_str(if tc.enable_prober { "probe=1" } else { "probe=0" });
    parts.push('|');
    parts.push_str(if tc.enable_smt { "smt=1" } else { "smt=0" });
    parts.push('|');
    append_file_stat(&mut parts, &tc.cargo_anneal_bin);
    if let Some(p) = &tc.capture_bin {
        parts.push('|');
        append_file_stat(&mut parts, p);
    }
    if let Some(p) = &tc.lean_bin {
        parts.push('|');
        append_file_stat(&mut parts, p);
    }
    sha256_bytes(parts.as_bytes())
}

fn append_file_stat(out: &mut String, path: &Path) {
    out.push_str(&path.to_string_lossy());
    if let Ok(meta) = fs::metadata(path) {
        let len = meta.len();
        let secs = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map_or(0, |d| d.as_secs());
        out.push(':');
        out.push_str(&len.to_string());
        out.push(':');
        out.push_str(&secs.to_string());
    }
}

fn default_cache_dir() -> Option<PathBuf> {
    if let Ok(xdg) = std::env::var("XDG_CACHE_HOME")
        && !xdg.is_empty()
    {
        return Some(PathBuf::from(xdg).join("anneal").join("scan-cache"));
    }
    if let Ok(home) = std::env::var("HOME")
        && !home.is_empty()
    {
        return Some(
            PathBuf::from(home)
                .join(".cache")
                .join("anneal")
                .join("scan-cache"),
        );
    }
    None
}

/// Collect repository-relative `.rs` file paths changed relative to `base_ref`
/// (including staged, unstaged, and untracked working-tree Rust files).
pub fn compute_git_diff_files(repo_root: &Path, base_ref: &str) -> Result<BTreeSet<String>, String> {
    let mut changed = BTreeSet::new();

    let diff_out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .arg("diff")
        .arg("--name-only")
        .arg(base_ref)
        .output()
        .map_err(|e| format!("failed to run `git diff --name-only {base_ref}`: {e}"))?;
    if !diff_out.status.success() {
        let stderr = String::from_utf8_lossy(&diff_out.stderr);
        return Err(format!(
            "`git diff --name-only {base_ref}` failed: {}",
            stderr.trim()
        ));
    }
    for line in String::from_utf8_lossy(&diff_out.stdout).lines() {
        let norm = normalize_rel_path(line.trim());
        if norm.ends_with(".rs") {
            changed.insert(norm);
        }
    }

    // Also include untracked / staged / unstaged working-tree edits so local
    // WIP changes are always covered in `--diff` mode.
    if let Ok(status_out) = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .arg("status")
        .arg("--porcelain")
        .output()
        && status_out.status.success()
    {
        for line in String::from_utf8_lossy(&status_out.stdout).lines() {
            if line.len() < 4 {
                continue;
            }
            let raw_path = line[3..].trim();
            let path_part = raw_path
                .rsplit_once(" -> ")
                .map_or(raw_path, |(_, dst)| dst)
                .trim_matches('"');
            let norm = normalize_rel_path(path_part);
            if norm.ends_with(".rs") {
                changed.insert(norm);
            }
        }
    }

    Ok(changed)
}

fn normalize_rel_path(p: &str) -> String {
    p.replace('\\', "/").trim_start_matches("./").to_owned()
}
