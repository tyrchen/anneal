// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Whole-repository dependency-isolated Lean 4 formal verification and
//! coverage scanner (`cargo anneal scan`).

pub mod contracts;
pub mod discovery;
pub mod isolate;
pub mod probe;
pub mod prove;
pub mod report;
mod slice_l4;

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
    sync::Mutex,
    time::Instant,
};

use clap::{Args, ValueEnum};

use self::{
    contracts::ContractBook,
    discovery::discover_repo,
    isolate::{IsolatedFunction, isolate_repo},
    prove::{BatchRunOutput, ScanToolchain, emit_profile_v2_scaffolds, run_batch},
    report::{build_report, render_human_report},
};

/// Output format for `cargo anneal scan`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum)]
pub enum ScanFormat {
    /// Human-readable coverage tables and diagnostic cards.
    #[default]
    Human,
    /// Structured JSON report on stdout.
    Json,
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

    /// Primary stdout output format (`human` or `json`).
    #[arg(long, value_enum, default_value_t = ScanFormat::Human)]
    pub format: ScanFormat,

    /// Write the full structured JSON coverage & diagnostic report to PATH.
    #[arg(long, value_name = "PATH")]
    pub report_out: Option<PathBuf>,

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

    if !quiet {
        eprintln!(
            "[scan 2/4] Isolating dependencies across {} crate(s), {} file(s), {} function(s) (contracts={}, inferred_invariants={}) ...",
            census.crates.len(),
            census.files.len(),
            raw_fn_count,
            contract_book.explicit_contract_count,
            contract_book.inferred_invariant_count()
        );
    }
    let isolation = isolate_repo(
        &census.files,
        &census.type_index,
        &contract_book,
        &toolchain.rustc_bin,
        &toolchain.target_triple,
    );

    // Group isolated functions by crate and slice into verification batches.
    let mut by_crate: BTreeMap<String, Vec<IsolatedFunction>> = BTreeMap::new();
    for f in isolation.isolated {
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
            "[scan 3/4] Running Lean 4 AutoProve + con-ron replay & overflow prober ({} function(s) in {} batch(es), jobs={}) ...",
            total_isolated_queued, total_batches, args.jobs
        );
    }

    let queue = Mutex::new(work_batches.into_iter());
    let results_acc = Mutex::new(Vec::<BatchRunOutput>::new());
    let completed = Mutex::new(0usize);
    let worker_count = args.jobs.min(total_batches.max(1));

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

    let batch_outputs = results_acc.into_inner().unwrap_or_else(|e| e.into_inner());
    let mut all_verified = Vec::new();
    let mut total_receipts = 0usize;
    let mut total_decls = 0u64;
    let mut sandbox_used = None;
    for bo in batch_outputs {
        all_verified.extend(bo.reports);
        total_receipts += bo.receipt_count;
        total_decls += bo.total_replayed_decls;
        if sandbox_used.is_none() && bo.sandbox_used.is_some() {
            sandbox_used = bo.sandbox_used;
        }
    }

    if !quiet {
        eprintln!("[scan 4/4] Aggregating coverage and diagnostic report ...");
    }

    let v2_scaffolds_emitted = if args.emit_v2_scaffolds
        && let Some(rdir) = &toolchain.receipts_dir
    {
        emit_profile_v2_scaffolds(&isolation.excluded, rdir)
    } else {
        0
    };

    let report = build_report(
        census.repo_root.to_string_lossy().into_owned(),
        &crate_names,
        census.external_dep_count,
        all_verified,
        isolation.excluded,
        total_receipts,
        total_decls,
        contract_book.explicit_contract_count,
        contract_book.inferred_invariant_count(),
        v2_scaffolds_emitted,
        sandbox_used,
        started.elapsed().as_millis(),
    );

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

    match args.format {
        ScanFormat::Human => {
            print!("{}", render_human_report(&report, verbose));
        }
        ScanFormat::Json => {
            let json = serde_json::to_string_pretty(&report)
                .map_err(|e| format!("serialize report JSON: {e}"))?;
            println!("{json}");
        }
    }

    Ok(report.summary.refuted_bugs > 0)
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
        let iso = isolate_repo(&census.files, &census.type_index, &contracts, &rustc, host_triple);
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
        let iso = isolate_repo(&census.files, &census.type_index, &contracts, &rustc, host_triple);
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
        let iso = isolate_repo(&census.files, &census.type_index, &contracts, &rustc, host_triple);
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
}
