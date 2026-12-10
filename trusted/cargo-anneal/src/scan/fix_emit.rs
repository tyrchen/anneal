// Copyright 2026 Anneal Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Deterministic unified-diff patch generator (`--emit-fixes <PATH>`) for
//! machine-refuted, high-confidence defects verified by `cargo anneal scan`:
//! - Unbounded `Vec::with_capacity(n)` OOM DoS -> `.min(1_048_576)` cap
//! - ARM64 `Ordering::Relaxed` synchronization flags -> `Ordering::Release`/`Acquire`
//! - GPU dispatch zero-dimension UB (`witness: (var=0#32)`) -> early-return guard

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use super::report::RepoScanReport;

#[derive(Clone, Debug)]
struct LinePatch {
    /// 1-based line number in the target file.
    line: usize,
    /// Optional replacement lines (replaces the single original line at `line`).
    replacement_lines: Vec<String>,
    /// Human-readable reason emitted in diff header comment.
    reason: String,
}

/// Generate a standard unified diff (`git apply` compatible) for high-confidence
/// machine-refuted findings in `report`. Returns `(diff_text, patch_count)`.
pub fn render_deterministic_fixes(repo_root: &Path, report: &RepoScanReport) -> (String, usize) {
    let mut per_file: BTreeMap<String, Vec<LinePatch>> = BTreeMap::new();

    // 1. Unbounded `Vec::with_capacity(expr)` OOM DoS fixes.
    for alloc in &report.loop_invariants.alloc_checks {
        if alloc.bounded_proved {
            continue;
        }
        let abs = repo_root.join(&alloc.rel_path);
        let Ok(content) = fs::read_to_string(&abs) else {
            continue;
        };
        let lines: Vec<&str> = content.lines().collect();
        let Some(orig) = lines.get(alloc.line.saturating_sub(1)) else {
            continue;
        };
        if let Some(pos) = orig.find("Vec::with_capacity(") {
            let open = pos + "Vec::with_capacity(".len();
            if let Some(close_rel) = find_matching_paren(&orig[open..]) {
                let inner = orig[open..open + close_rel].trim();
                if !inner.contains(".min(") {
                    let mut patched = String::new();
                    patched.push_str(&orig[..open]);
                    patched.push_str(&format!("({inner}).min(1_048_576)"));
                    patched.push_str(&orig[open + close_rel..]);
                    per_file.entry(alloc.rel_path.clone()).or_default().push(LinePatch {
                        line: alloc.line,
                        replacement_lines: vec![patched],
                        reason: format!("cap unbounded Vec::with_capacity({inner}) against OOM DoS"),
                    });
                }
            }
        }
    }

    // 2. ARM64 `Ordering::Relaxed` synchronization upgrades.
    for weak in &report.concurrency_protocol.weak_atomic_orderings {
        let abs = repo_root.join(&weak.rel_path);
        let Ok(content) = fs::read_to_string(&abs) else {
            continue;
        };
        let lines: Vec<&str> = content.lines().collect();
        let Some(orig) = lines.get(weak.line.saturating_sub(1)) else {
            continue;
        };
        if orig.contains("Ordering::Relaxed") {
            let stronger = if orig.contains(".store(") {
                "Ordering::Release"
            } else if orig.contains(".load(") {
                "Ordering::Acquire"
            } else {
                "Ordering::AcqRel"
            };
            let patched = orig.replacen("Ordering::Relaxed", stronger, 1);
            per_file.entry(weak.rel_path.clone()).or_default().push(LinePatch {
                line: weak.line,
                replacement_lines: vec![patched],
                reason: format!("upgrade ARM64 weak atomic Ordering::Relaxed to {stronger}"),
            });
        }
    }

    // 3. GPU dispatch zero-dimension UB guards (`witness: (param=0#32)`).
    for disp in &report.gpu_ffi.dispatch_results {
        if disp.proved_safe {
            continue;
        }
        let Some(wit) = disp.counterexample.as_ref().map(|c| c.args.as_str()) else {
            continue;
        };
        // Extract first zero-valued witness variable such as `params.d=0#32` or `d=0#32`.
        let zero_var = wit
            .trim_matches(|c| c == '(' || c == ')')
            .split(',')
            .find_map(|part| {
                let (lhs, rhs) = part.trim().split_once('=')?;
                if rhs.starts_with("0#") {
                    Some(lhs.trim().to_owned())
                } else {
                    None
                }
            });
        let Some(var) = zero_var else {
            continue;
        };
        let abs = repo_root.join(&disp.rel_path);
        let Ok(content) = fs::read_to_string(&abs) else {
            continue;
        };
        let lines: Vec<&str> = content.lines().collect();
        let Some(orig) = lines.get(disp.line.saturating_sub(1)) else {
            continue;
        };
        let indent: String = orig.chars().take_while(|c| c.is_whitespace()).collect();
        // Inspect enclosing fn signature to decide `return;` vs `return Ok(());`.
        let returns_result = enclosing_fn_returns_result(&lines, disp.line.saturating_sub(1));
        let ret_stmt = if returns_result { "return Ok(());" } else { "return;" };
        let guard_line = format!("{indent}if {var} == 0 {{ {ret_stmt} }}");
        per_file.entry(disp.rel_path.clone()).or_default().push(LinePatch {
            line: disp.line,
            replacement_lines: vec![guard_line, (*orig).to_owned()],
            reason: format!("guard GPU dispatch against zero dimension `{var} == 0`"),
        });
    }

    let mut diff_out = String::new();
    let mut total_patches = 0usize;

    for (rel_path, mut patches) in per_file {
        patches.sort_by_key(|p| p.line);
        patches.dedup_by_key(|p| p.line);
        let abs = repo_root.join(&rel_path);
        let Ok(content) = fs::read_to_string(&abs) else {
            continue;
        };
        let lines: Vec<&str> = content.lines().collect();
        if patches.is_empty() || lines.is_empty() {
            continue;
        }

        diff_out.push_str(&format!("--- a/{rel_path}\n+++ b/{rel_path}\n"));
        for p in patches {
            let idx = p.line.saturating_sub(1);
            if idx >= lines.len() {
                continue;
            }
            let ctx_start = idx.saturating_sub(2);
            let ctx_end = (idx + 3).min(lines.len());
            let old_count = ctx_end - ctx_start;
            let new_count = old_count - 1 + p.replacement_lines.len();
            diff_out.push_str(&format!(
                "@@ -{},{} +{},{} @@ // anneal-fix: {}\n",
                ctx_start + 1,
                old_count,
                ctx_start + 1,
                new_count,
                p.reason
            ));
            for (li, line_text) in lines.iter().enumerate().take(ctx_end).skip(ctx_start) {
                if li == idx {
                    diff_out.push_str(&format!("-{line_text}\n"));
                    for rep in &p.replacement_lines {
                        diff_out.push_str(&format!("+{rep}\n"));
                    }
                } else {
                    diff_out.push_str(&format!(" {line_text}\n"));
                }
            }
            total_patches += 1;
        }
    }

    (diff_out, total_patches)
}

pub fn write_deterministic_fixes(
    repo_root: &Path,
    report: &RepoScanReport,
    out_path: &Path,
) -> Result<usize, String> {
    let (diff, count) = render_deterministic_fixes(repo_root, report);
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
    }
    fs::write(out_path, diff)
        .map_err(|e| format!("failed to write {}: {e}", out_path.display()))?;
    Ok(count)
}

fn find_matching_paren(s: &str) -> Option<usize> {
    let mut depth = 1usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn enclosing_fn_returns_result(lines: &[&str], idx: usize) -> bool {
    let start = idx.saturating_sub(120);
    for i in (start..=idx).rev() {
        let t = lines[i].trim();
        if t.contains("fn ") {
            let sig_window: String = lines[i..=idx].join(" ");
            let header = sig_window.split('{').next().unwrap_or(&sig_window);
            if header.contains("Result<") || header.contains("Result ") || header.contains("anyhow::Result") {
                return true;
            }
            // Fallback: if the function body uses `?`, it returns Result/Option.
            return sig_window.contains(")?;");
        }
    }
    false
}
