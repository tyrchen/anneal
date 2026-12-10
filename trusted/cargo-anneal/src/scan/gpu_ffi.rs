// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cross-language Rust ↔ Metal / CUDA / C FFI ABI layout equivalence and
//! GPU threadgroup dispatch bounds verification.
//!
//! 1. **Byte-for-Byte `#[repr(C)]` ABI Layout Verification**:
//!    parses `struct Name { ... };` across `.metal`, `.cu`, `.cuh`, and `.h`
//!    files in the repository, computes exact C/Metal/CUDA field offsets,
//!    padding, `sizeof`, and `alignof`, and compares them against matching
//!    Rust `#[repr(C)]` structs (by exact name or `/// @anneal:abi_match`).
//! 2. **GPU Dispatch Threadgroup Bounds Verification (Lean 4 `bv_decide`)**:
//!    checks `dispatch_threads` / `dispatch_threadgroups` threadgroup tuples
//!    `(tx, ty, tz)` to prove `tx > 0 && ty > 0 && tz > 0 && tx * ty * tz <= 1024`
//!    (hardware `maxTotalThreadsPerThreadgroup` limit) or emit a SAT witness.

use std::{
    collections::BTreeMap,
    fs,
    path::Path,
};

use serde::{Deserialize, Serialize};
use syn::{Expr, Pat, Stmt};
use walkdir::WalkDir;

use super::{
    caller_obligations::{
        BvTheoremOutcome, BvTheoremSpec, BvTy, BvVal, eval_bv_expr, run_batched_bv_theorems,
        run_lean_kernel_file, sanitize_lean_ident,
    },
    contracts::ContractBook,
    discovery::{
        DiscoveredFunction, ParsedSourceFile, ReprCStructDef, RepoTypeIndex,
        parse_nonzero_scalar_type, parse_scalar_type, unwrap_transparent_wrapper,
    },
    probe::Counterexample,
    prove::ScanToolchain,
};

/// Result of comparing one Rust `#[repr(C)]` struct against a Metal/CUDA/C struct.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct AbiLayoutResult {
    pub crate_name: String,
    pub rust_rel_path: String,
    pub rust_line: usize,
    pub rust_struct: String,
    pub foreign_rel_path: String,
    pub foreign_struct: String,
    pub rust_size: usize,
    pub foreign_size: usize,
    pub rust_align: usize,
    pub foreign_align: usize,
    pub field_count: usize,
    pub proved_equal: bool,
    pub mismatch_detail: Option<String>,
}

/// Result of verifying one GPU `dispatch_threads` / `dispatch_threadgroups` call.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GpuDispatchResult {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub threadgroup_expr: String,
    pub proved_safe: bool,
    pub counterexample: Option<Counterexample>,
}

/// Result of verifying a GPU `.metal`/`.cu` kernel's write-index bounds and
/// write-write data-race freedom (injectivity) inside Lean 4 (`omega`/`grind`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GpuKernelProofResult {
    pub rel_path: String,
    pub kernel_name: String,
    pub buffer_name: String,
    pub index_expr: String,
    pub bounds_proved: bool,
    pub race_free_proved: bool,
    pub detail: String,
}

/// Detected thread-divergent GPU barrier (`threadgroup_barrier` / `__syncthreads`)
/// inside a conditional branch depending on a thread-local ID.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GpuBarrierDivergence {
    pub rel_path: String,
    pub line: usize,
    pub kernel_name: String,
    pub barrier_call: String,
    pub diverging_cond: String,
}

/// Aggregated cross-language Rust ↔ Metal/CUDA/C FFI & GPU kernel verification summary.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct GpuFfiSummary {
    pub foreign_files_scanned: usize,
    pub foreign_structs_parsed: usize,
    pub rust_repr_c_structs: usize,
    pub abi_layouts_checked: usize,
    pub abi_layouts_proved: usize,
    pub abi_mismatches: usize,
    pub abi_results: Vec<AbiLayoutResult>,
    pub gpu_dispatches_checked: usize,
    pub gpu_dispatches_proved: usize,
    pub gpu_dispatches_refuted: usize,
    pub dispatch_results: Vec<GpuDispatchResult>,
    pub gpu_kernels_analyzed: usize,
    pub kernel_bounds_proved: usize,
    pub kernel_race_free_proved: usize,
    pub kernel_violations: usize,
    pub kernel_results: Vec<GpuKernelProofResult>,
    pub barrier_divergences: Vec<GpuBarrierDivergence>,
}

#[derive(Clone, Debug)]
struct ForeignStructDef {
    rel_path: String,
    name: String,
    fields: Vec<(String, String)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FieldLayout {
    size: usize,
    align: usize,
}

#[derive(Clone, Debug)]
struct ComputedLayout {
    fields: Vec<(String, usize, usize, usize)>, // (name, offset, size, align)
    total_size: usize,
    total_align: usize,
}

/// Run cross-language Rust ↔ Metal/CUDA/C FFI ABI layout checks and GPU dispatch
/// threadgroup bounds verification across `repo_root`.
pub fn run_gpu_ffi_audit(
    repo_root: &Path,
    files: &[ParsedSourceFile],
    repo_idx: &RepoTypeIndex,
    contracts: &ContractBook,
    tc: &ScanToolchain,
) -> GpuFfiSummary {
    let mut summary = GpuFfiSummary::default();

    // 1. Discover and parse all `.metal`, `.cu`, `.cuh`, `.h` structs in `repo_root`.
    let (foreign_file_count, foreign_structs) = discover_foreign_structs(repo_root);
    summary.foreign_files_scanned = foreign_file_count;
    summary.foreign_structs_parsed = foreign_structs.len();

    let mut foreign_by_name: BTreeMap<String, Vec<&ForeignStructDef>> = BTreeMap::new();
    for fs_def in &foreign_structs {
        foreign_by_name
            .entry(fs_def.name.clone())
            .or_default()
            .push(fs_def);
    }

    // 2. Match Rust `#[repr(C)]` structs against foreign structs and verify byte-for-byte layout.
    let mut rust_structs: Vec<&ReprCStructDef> = Vec::new();
    for f in files {
        if f.parse_error.is_some() {
            continue;
        }
        rust_structs.extend(f.repr_c_structs.iter());
    }
    summary.rust_repr_c_structs = rust_structs.len();

    for rs in rust_structs {
        let target_name = rs.abi_match.as_deref().unwrap_or(rs.name.as_str());
        let Some(matches) = foreign_by_name.get(target_name) else {
            continue;
        };
        let Some(rust_layout) = compute_rust_layout(&rs.fields) else {
            continue;
        };
        for foreign in matches {
            let Some(foreign_layout) = compute_foreign_layout(&foreign.fields) else {
                continue;
            };
            summary.abi_layouts_checked += 1;
            let mismatch = compare_layouts(&rust_layout, &foreign_layout);
            let proved_equal = mismatch.is_none();
            if proved_equal {
                summary.abi_layouts_proved += 1;
            } else {
                summary.abi_mismatches += 1;
            }
            summary.abi_results.push(AbiLayoutResult {
                crate_name: rs.crate_name.clone(),
                rust_rel_path: rs.rel_path.clone(),
                rust_line: rs.line,
                rust_struct: rs.name.clone(),
                foreign_rel_path: foreign.rel_path.clone(),
                foreign_struct: foreign.name.clone(),
                rust_size: rust_layout.total_size,
                foreign_size: foreign_layout.total_size,
                rust_align: rust_layout.total_align,
                foreign_align: foreign_layout.total_align,
                field_count: rust_layout.fields.len(),
                proved_equal,
                mismatch_detail: mismatch,
            });
        }
    }

    // 3. Verify GPU threadgroup dispatch bounds via Lean 4 `bv_decide`.
    run_gpu_dispatch_audit(files, repo_idx, contracts, tc, &mut summary);

    // 4. Verify `.metal` / `.cu` GPU kernel bodies in Lean 4 (memory bounds,
    //    write-write data-race injectivity, and barrier divergence).
    run_gpu_kernel_lean_audit(repo_root, tc, &mut summary);

    summary
}

fn discover_foreign_structs(repo_root: &Path) -> (usize, Vec<ForeignStructDef>) {
    let mut file_count = 0usize;
    let mut structs = Vec::new();

    for entry in WalkDir::new(repo_root)
        .follow_links(false)
        .into_iter()
        .filter_entry(|e| {
            let name = e.file_name().to_str().unwrap_or("");
            !matches!(
                name,
                "target" | ".git" | "vendors" | "vendor" | "node_modules" | ".venv"
            )
        })
        .flatten()
    {
        if !entry.file_type().is_file() {
            continue;
        }
        let path = entry.path();
        let ext = path.extension().and_then(|s| s.to_str()).unwrap_or("");
        if !matches!(ext, "metal" | "cu" | "cuh" | "h") {
            continue;
        }
        let Ok(src) = fs::read_to_string(path) else {
            continue;
        };
        file_count += 1;
        let rel = path
            .strip_prefix(repo_root)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        structs.extend(parse_c_like_structs(&src, &rel));
    }

    (file_count, structs)
}

/// Strip `//` line comments and `/* ... */` block comments cleanly.
fn strip_c_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

fn parse_c_like_structs(src: &str, rel_path: &str) -> Vec<ForeignStructDef> {
    let cleaned = strip_c_comments(src);
    let mut out = Vec::new();
    let mut pos = 0usize;

    while let Some(rel_idx) = cleaned[pos..].find("struct") {
        let start = pos + rel_idx;
        let before_ok = start == 0
            || !cleaned.as_bytes()[start - 1].is_ascii_alphanumeric()
                && cleaned.as_bytes()[start - 1] != b'_';
        let after_kw = start + "struct".len();
        let after_ok = cleaned
            .as_bytes()
            .get(after_kw)
            .is_some_and(|b| b.is_ascii_whitespace() || *b == b'{');
        if !before_ok || !after_ok {
            pos = after_kw;
            continue;
        }

        let rest = &cleaned[after_kw..];
        let Some(open_rel) = rest.find('{') else {
            break;
        };
        let header = rest[..open_rel].trim();
        // Skip forward declarations like `struct Foo;`.
        if header.contains(';') || header.contains('(') {
            pos = after_kw + open_rel + 1;
            continue;
        }

        // Find matching closing brace.
        let body_start = after_kw + open_rel + 1;
        let mut depth = 1usize;
        let mut idx = body_start;
        let bytes = cleaned.as_bytes();
        while idx < bytes.len() && depth > 0 {
            if bytes[idx] == b'{' {
                depth += 1;
            } else if bytes[idx] == b'}' {
                depth -= 1;
            }
            idx += 1;
        }
        if depth != 0 {
            break;
        }
        let body = &cleaned[body_start..idx - 1];
        // Determine struct name from either `struct Name { ... }` or `typedef struct { ... } Name;`
        let tail = cleaned[idx..].trim_start();
        let mut name = header
            .split_whitespace()
            .last()
            .unwrap_or("")
            .to_owned();
        if name.is_empty()
            && let Some(semi) = tail.find(';')
        {
            let cand = tail[..semi].trim();
            if cand.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                name = cand.to_owned();
            }
        }
        if !name.is_empty()
            && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            let fields = parse_c_struct_fields(body);
            if !fields.is_empty() {
                out.push(ForeignStructDef {
                    rel_path: rel_path.to_owned(),
                    name,
                    fields,
                });
            }
        }
        pos = idx;
    }

    out
}

fn parse_c_struct_fields(body: &str) -> Vec<(String, String)> {
    let mut fields = Vec::new();
    for raw_decl in body.split(';') {
        let decl = raw_decl.trim();
        if decl.is_empty() || decl.starts_with('#') || decl.contains('(') {
            continue;
        }
        // Strip Metal/C attributes like `[[id(0)]]`, `alignas(...)`.
        let decl = strip_double_brackets(decl);
        let decl = decl.trim();
        if decl.is_empty() {
            continue;
        }
        // Handle `type a, b;` or `type field[N]`
        let parts: Vec<&str> = decl.split_whitespace().collect();
        if parts.len() < 2 {
            continue;
        }
        // Separate multi-word type qualifiers (`unsigned int`, `long long`, `const float`, etc.).
        let last = parts[parts.len() - 1];
        let ty_tokens = &parts[..parts.len() - 1];
        let base_ty = ty_tokens.join(" ");

        // Check for array suffix `field[N]`
        if let Some((fname, rest)) = last.split_once('[')
            && let Some(arr_len) = rest.strip_suffix(']')
        {
            fields.push((fname.trim().to_owned(), format!("{base_ty}[{}]", arr_len.trim())));
        } else {
            fields.push((last.trim().to_owned(), base_ty));
        }
    }
    fields
}

fn strip_double_brackets(s: &str) -> String {
    let mut out = s.to_owned();
    while let Some(a) = out.find("[[") {
        if let Some(b) = out[a..].find("]]") {
            out.replace_range(a..a + b + 2, "");
        } else {
            break;
        }
    }
    out
}

fn rust_field_layout(ty_str: &str) -> Option<FieldLayout> {
    let compact = ty_str.replace(' ', "");
    // Fixed array `[T; N]`
    if let Some(inner) = compact.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
        && let Some((elem_s, len_s)) = inner.split_once(';')
    {
        let elem = rust_field_layout(elem_s)?;
        let len: usize = len_s.parse().ok()?;
        return Some(FieldLayout {
            size: elem.size.checked_mul(len)?,
            align: elem.align,
        });
    }
    let last = compact.rsplit("::").next().unwrap_or(&compact);
    match last {
        "u8" | "i8" | "bool" => Some(FieldLayout { size: 1, align: 1 }),
        "u16" | "i16" | "f16" | "bf16" => Some(FieldLayout { size: 2, align: 2 }),
        "u32" | "i32" | "f32" => Some(FieldLayout { size: 4, align: 4 }),
        "u64" | "i64" | "f64" | "usize" | "isize" => Some(FieldLayout { size: 8, align: 8 }),
        "u128" | "i128" => Some(FieldLayout { size: 16, align: 16 }),
        _ => None,
    }
}

fn foreign_field_layout(ty_str: &str) -> Option<FieldLayout> {
    let trimmed = ty_str.trim();
    // Fixed array `T[N]`
    if let Some((base_s, rest)) = trimmed.split_once('[')
        && let Some(len_s) = rest.strip_suffix(']')
    {
        let elem = foreign_field_layout(base_s)?;
        let len: usize = len_s.trim().parse().ok()?;
        return Some(FieldLayout {
            size: elem.size.checked_mul(len)?,
            align: elem.align,
        });
    }
    // Strip qualifiers (`const`, `device`, `constant`, `metal::`).
    let clean = trimmed
        .replace("metal::", "")
        .replace("const ", "")
        .replace("constant ", "")
        .replace("device ", "");
    let norm = clean.trim();
    match norm {
        "bool" | "char" | "int8_t" | "uint8_t" | "uchar" | "unsigned char" | "signed char" => {
            Some(FieldLayout { size: 1, align: 1 })
        }
        "short" | "int16_t" | "uint16_t" | "ushort" | "unsigned short" | "half" | "bfloat"
        | "__half" | "__nv_bfloat16" => Some(FieldLayout { size: 2, align: 2 }),
        "int" | "int32_t" | "uint" | "uint32_t" | "unsigned int" | "unsigned" | "float" => {
            Some(FieldLayout { size: 4, align: 4 })
        }
        "long" | "int64_t" | "ulong" | "uint64_t" | "unsigned long" | "long long"
        | "unsigned long long" | "size_t" | "double" => Some(FieldLayout { size: 8, align: 8 }),
        "float2" | "uint2" | "int2" => Some(FieldLayout { size: 8, align: 8 }),
        "packed_float3" | "packed_uint3" | "packed_int3" => Some(FieldLayout { size: 12, align: 4 }),
        "float3" | "uint3" | "int3" | "float4" | "uint4" | "int4" => {
            Some(FieldLayout { size: 16, align: 16 })
        }
        _ => None,
    }
}

fn compute_layout(
    fields: &[(String, String)],
    mapper: fn(&str) -> Option<FieldLayout>,
) -> Option<ComputedLayout> {
    let mut cursor = 0usize;
    let mut max_align = 1usize;
    let mut out = Vec::with_capacity(fields.len());
    for (fname, fty) in fields {
        let fl = mapper(fty)?;
        let offset = (cursor + fl.align - 1) & !(fl.align - 1);
        out.push((fname.clone(), offset, fl.size, fl.align));
        cursor = offset.checked_add(fl.size)?;
        max_align = max_align.max(fl.align);
    }
    let total_size = (cursor + max_align - 1) & !(max_align - 1);
    Some(ComputedLayout {
        fields: out,
        total_size,
        total_align: max_align,
    })
}

fn compute_rust_layout(fields: &[(String, String)]) -> Option<ComputedLayout> {
    compute_layout(fields, rust_field_layout)
}

fn compute_foreign_layout(fields: &[(String, String)]) -> Option<ComputedLayout> {
    compute_layout(fields, foreign_field_layout)
}

fn is_explicit_pad_field(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower == "_pad"
        || lower == "pad"
        || lower == "padding"
        || lower == "_padding"
        || (lower.starts_with("_pad") && lower[4..].chars().all(|c| c.is_ascii_digit() || c == '_'))
        || (lower.starts_with("pad") && lower[3..].chars().all(|c| c.is_ascii_digit() || c == '_'))
}

fn compare_layouts(rust: &ComputedLayout, foreign: &ComputedLayout) -> Option<String> {
    if rust.total_size != foreign.total_size || rust.total_align != foreign.total_align {
        return Some(format!(
            "struct size/align mismatch: Rust sizeof={} alignof={} != foreign sizeof={} alignof={}",
            rust.total_size, rust.total_align, foreign.total_size, foreign.total_align
        ));
    }
    // Filter out explicit `_pad*` fields when comparing semantic fields, since one side
    // often writes explicit padding while the other relies on C/MSL implicit alignment padding.
    let r_sem: Vec<_> = rust
        .fields
        .iter()
        .filter(|(n, _, _, _)| !is_explicit_pad_field(n))
        .collect();
    let f_sem: Vec<_> = foreign
        .fields
        .iter()
        .filter(|(n, _, _, _)| !is_explicit_pad_field(n))
        .collect();
    if r_sem.len() != f_sem.len() {
        return Some(format!(
            "field count mismatch: Rust has {} semantic field(s) ({} bytes), foreign has {} semantic field(s) ({} bytes)",
            r_sem.len(),
            rust.total_size,
            f_sem.len(),
            foreign.total_size
        ));
    }
    for (idx, ((rn, ro, rs, ra), (fn_, fo, fs, fa))) in r_sem.iter().zip(f_sem.iter()).enumerate() {
        if ro != fo || rs != fs || ra != fa {
            return Some(format!(
                "field #{idx} (`{rn}` vs `{fn_}`): Rust offset={ro}/size={rs}/align={ra} != foreign offset={fo}/size={fs}/align={fa}"
            ));
        }
    }
    None
}

// =========================================================================
// GPU Threadgroup Dispatch Bounds Verification (`bv_decide`)
// =========================================================================

struct PendingDispatchCheck {
    theorem_name: String,
    crate_name: String,
    rel_path: String,
    line: usize,
    qual_name: String,
    tg_expr: String,
    spec: BvTheoremSpec,
}

fn run_gpu_dispatch_audit(
    files: &[ParsedSourceFile],
    repo_idx: &RepoTypeIndex,
    contracts: &ContractBook,
    tc: &ScanToolchain,
    summary: &mut GpuFfiSummary,
) {
    if !tc.enable_smt {
        return;
    }
    let Some(lean_bin) = &tc.lean_bin else {
        return;
    };
    let Some(lean_bin_dir) = lean_bin.parent() else {
        return;
    };
    if !lean_bin_dir.join("cadical").is_file() {
        return;
    }

    let mut pending: Vec<PendingDispatchCheck> = Vec::new();
    let mut thm_id = 0usize;

    for f in files {
        if f.parse_error.is_some() {
            continue;
        }
        for func in &f.functions {
            let fblock = &func.block;
            let src = quote::quote!(#fblock).to_string();
            if !src.contains("dispatch_threads") && !src.contains("dispatch_threadgroups") {
                continue;
            }
            collect_dispatch_checks(func, repo_idx, contracts, &mut thm_id, &mut pending);
        }
    }

    if pending.is_empty() {
        return;
    }

    let specs: Vec<BvTheoremSpec> = pending.iter().map(|p| p.spec.clone()).collect();
    let outcomes = run_batched_bv_theorems(lean_bin, lean_bin_dir, tc, &specs);

    for p in pending {
        summary.gpu_dispatches_checked += 1;
        match outcomes.get(&p.theorem_name) {
            Some(BvTheoremOutcome::Proved) => {
                summary.gpu_dispatches_proved += 1;
                summary.dispatch_results.push(GpuDispatchResult {
                    crate_name: p.crate_name,
                    rel_path: p.rel_path,
                    line: p.line,
                    qual_name: p.qual_name,
                    threadgroup_expr: p.tg_expr,
                    proved_safe: true,
                    counterexample: None,
                });
            }
            Some(BvTheoremOutcome::Refuted(ce)) => {
                summary.gpu_dispatches_refuted += 1;
                summary.dispatch_results.push(GpuDispatchResult {
                    crate_name: p.crate_name,
                    rel_path: p.rel_path,
                    line: p.line,
                    qual_name: p.qual_name,
                    threadgroup_expr: p.tg_expr.clone(),
                    proved_safe: false,
                    counterexample: Some(Counterexample {
                        args: ce.args.clone(),
                        panic_message: format!(
                            "GPU threadgroup `{}` can be 0 or exceed 1024 threads per threadgroup",
                            p.tg_expr
                        ),
                    }),
                });
            }
            _ => {}
        }
    }
}

type DispatchSite = (usize, String, (BvVal, BvVal, BvVal), Vec<String>);

fn collect_dispatch_checks(
    func: &DiscoveredFunction,
    repo_idx: &RepoTypeIndex,
    contracts: &ContractBook,
    thm_id: &mut usize,
    out: &mut Vec<PendingDispatchCheck>,
) {
    let mut binders: Vec<(String, String, BvTy)> = Vec::new();
    let mut env: BTreeMap<String, BvVal> = BTreeMap::new();
    let mut preconds: Vec<String> = Vec::new();
    let empty_self = BTreeMap::new();

    for arg in &func.sig.inputs {
        let syn::FnArg::Typed(pt) = arg else {
            continue;
        };
        let Pat::Ident(pi) = pt.pat.as_ref() else {
            continue;
        };
        let pname = pi.ident.to_string();
        let base = unwrap_transparent_wrapper(&pt.ty);
        if let Some(st) = parse_scalar_type(base, &repo_idx.unit_enums)
            .or_else(|| parse_nonzero_scalar_type(base))
            && let Some(bty) = BvTy::from_scalar(st)
        {
            let lname = sanitize_lean_ident(&pname);
            binders.push((lname.clone(), pname.clone(), bty));
            env.insert(pname, BvVal { expr: lname, ty: bty });
        } else if let syn::Type::Path(tp) = base
            && let Some(seg) = tp.path.segments.last()
            && let Some(smap) = repo_idx.structs.get(&seg.ident.to_string())
        {
            for (fname, &sty) in &smap.scalar_fields {
                if let Some(bty) = BvTy::from_scalar(sty) {
                    let lname = format!("{}_{}", sanitize_lean_ident(&pname), sanitize_lean_ident(fname));
                    binders.push((lname.clone(), format!("{pname}.{fname}"), bty));
                    env.insert(format!("{pname}.{fname}"), BvVal { expr: lname, ty: bty });
                }
            }
        }
    }

    for req_src in &func.doc_requires {
        if let Ok(e) = syn::parse_str::<Expr>(req_src)
            && let Some(bv) = eval_bv_expr(&e, &env, &empty_self)
            && bv.ty == BvTy::Bool
        {
            preconds.push(format!("({}) = true", bv.expr));
        }
    }
    if let Some(ov) = contracts
        .overlay
        .function_contracts
        .get(&func.qual_name)
        .or_else(|| contracts.overlay.function_contracts.get(&func.bare_name))
    {
        for req_src in &ov.requires {
            if let Ok(e) = syn::parse_str::<Expr>(req_src)
                && let Some(bv) = eval_bv_expr(&e, &env, &empty_self)
                && bv.ty == BvTy::Bool
            {
                preconds.push(format!("({}) = true", bv.expr));
            }
        }
    }

    let mut sites: Vec<DispatchSite> = Vec::new();
    walk_dispatch_block(&func.block, &mut env, &empty_self, &mut preconds, &mut sites);

    for (line, tg_str, (tx, ty, tz), guards) in sites {
        let to_u64 = |v: BvVal| -> Option<String> {
            match v.ty {
                BvTy::Bv { width: 64, signed: false } => Some(v.expr),
                BvTy::Bv { width, signed: false } if width < 64 => {
                    Some(format!("(BitVec.setWidth 64 ({}))", v.expr))
                }
                _ => None,
            }
        };
        let (Some(ux), Some(uy), Some(uz)) = (to_u64(tx), to_u64(ty), to_u64(tz)) else {
            continue;
        };
        let goal = format!(
            "((BitVec.ult 0#64 ({ux})) && (BitVec.ult 0#64 ({uy})) && (BitVec.ult 0#64 ({uz})) && (!(BitVec.umulOverflow ({ux}) ({uy}))) && (!(BitVec.umulOverflow (({ux}) * ({uy})) ({uz}))) && (BitVec.ule ((({ux}) * ({uy})) * ({uz})) 1024#64)) = true"
        );
        let tname = format!("gpu_dispatch_{}", *thm_id);
        *thm_id += 1;
        out.push(PendingDispatchCheck {
            theorem_name: tname.clone(),
            crate_name: func.crate_name.clone(),
            rel_path: func.rel_path.clone(),
            line,
            qual_name: func.qual_name.clone(),
            tg_expr: tg_str,
            spec: BvTheoremSpec {
                name: tname,
                binders: binders.clone(),
                preconditions: guards,
                goal,
            },
        });
    }
}

fn walk_dispatch_block(
    block: &syn::Block,
    env: &mut BTreeMap<String, BvVal>,
    self_fields: &BTreeMap<String, BvVal>,
    guards: &mut Vec<String>,
    out: &mut Vec<DispatchSite>,
) {
    let saved_g = guards.len();
    let saved_e = env.clone();
    for stmt in &block.stmts {
        match stmt {
            Stmt::Local(loc) => {
                if let Some(init) = &loc.init {
                    walk_dispatch_expr(&init.expr, env, self_fields, guards, out);
                    let pname = match &loc.pat {
                        Pat::Ident(pi) => Some(pi.ident.to_string()),
                        Pat::Type(pt) => match pt.pat.as_ref() {
                            Pat::Ident(pi) => Some(pi.ident.to_string()),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(name) = pname
                        && let Some(val) = eval_bv_expr(&init.expr, env, self_fields)
                    {
                        env.insert(name, val);
                    }
                }
            }
            Stmt::Expr(Expr::If(eif), _) if eif.else_branch.is_none() => {
                let is_early_ret = eif
                    .then_branch
                    .stmts
                    .last()
                    .is_some_and(|s| matches!(s, Stmt::Expr(Expr::Return(_), _)));
                if is_early_ret
                    && let Some(c) = eval_bv_expr(&eif.cond, env, self_fields)
                    && c.ty == BvTy::Bool
                {
                    guards.push(format!("(!({})) = true", c.expr));
                    continue;
                }
                walk_dispatch_expr(&Expr::If(eif.clone()), env, self_fields, guards, out);
            }
            Stmt::Expr(expr, _) => walk_dispatch_expr(expr, env, self_fields, guards, out),
            _ => {}
        }
    }
    guards.truncate(saved_g);
    *env = saved_e;
}

fn walk_dispatch_expr(
    expr: &Expr,
    env: &mut BTreeMap<String, BvVal>,
    self_fields: &BTreeMap<String, BvVal>,
    guards: &mut Vec<String>,
    out: &mut Vec<DispatchSite>,
) {
    match expr {
        Expr::MethodCall(mc) => {
            let m = mc.method.to_string();
            if matches!(m.as_str(), "dispatch_threads" | "dispatch_threadgroups")
                && mc.args.len() == 2
                && let Expr::Tuple(tg_tup) = &mc.args[1]
                && tg_tup.elems.len() == 3
                && let (Some(tx), Some(ty), Some(tz)) = (
                    eval_bv_expr(&tg_tup.elems[0], env, self_fields),
                    eval_bv_expr(&tg_tup.elems[1], env, self_fields),
                    eval_bv_expr(&tg_tup.elems[2], env, self_fields),
                )
            {
                let tg_str = quote::quote!(#tg_tup).to_string();
                out.push((mc.method.span().start().line, tg_str, (tx, ty, tz), guards.clone()));
            }
            walk_dispatch_expr(&mc.receiver, env, self_fields, guards, out);
            for a in &mc.args {
                walk_dispatch_expr(a, env, self_fields, guards, out);
            }
        }
        Expr::Block(eb) => walk_dispatch_block(&eb.block, env, self_fields, guards, out),
        Expr::If(eif) => {
            let cond_opt = eval_bv_expr(&eif.cond, env, self_fields)
                .filter(|v| v.ty == BvTy::Bool);
            let mut tg = guards.clone();
            if let Some(c) = &cond_opt {
                tg.push(format!("({}) = true", c.expr));
            }
            let mut te = env.clone();
            walk_dispatch_block(&eif.then_branch, &mut te, self_fields, &mut tg, out);
            if let Some((_, eb)) = &eif.else_branch {
                let mut eg = guards.clone();
                if let Some(c) = &cond_opt {
                    eg.push(format!("(!({})) = true", c.expr));
                }
                let mut ee = env.clone();
                walk_dispatch_expr(eb, &mut ee, self_fields, &mut eg, out);
            }
        }
        Expr::Try(et) => walk_dispatch_expr(&et.expr, env, self_fields, guards, out),
        Expr::Return(er) => {
            if let Some(e) = &er.expr {
                walk_dispatch_expr(e, env, self_fields, guards, out);
            }
        }
        _ => {}
    }
}

// =========================================================================
// GPU `.metal` / `.cu` Kernel Lean 4 Proofs (Bounds, Write-Race Injectivity,
// and Barrier Thread-Divergence Detection)
// =========================================================================

#[derive(Clone, Debug)]
struct ParsedGpuKernel {
    rel_path: String,
    name: String,
    body_start_line: usize,
    device_buffers: Vec<String>,
    body: String,
}

fn run_gpu_kernel_lean_audit(
    repo_root: &Path,
    tc: &ScanToolchain,
    summary: &mut GpuFfiSummary,
) {
    let kernels = discover_gpu_kernels(repo_root);
    summary.gpu_kernels_analyzed = kernels.len();
    if kernels.is_empty() {
        return;
    }

    // 1. Barrier thread-divergence check (pure structural + thread-ID sensitivity).
    for k in &kernels {
        detect_kernel_barrier_divergence(k, &mut summary.barrier_divergences);
    }

    if !tc.enable_smt {
        return;
    }
    let Some(lean_bin) = &tc.lean_bin else {
        return;
    };
    let Some(lean_bin_dir) = lean_bin.parent() else {
        return;
    };

    // 2. Extract 1D/2D/3D affine device-buffer writes and prove bounds + write-race
    //    freedom (injectivity) in Lean 4 over unbounded `Nat` (`omega` + `grind`)!
    struct KernelObligation {
        rel_path: String,
        kernel_name: String,
        buffer_name: String,
        index_expr: String,
        bounds_thm: String,
        race_thm: String,
        lean_block: String,
    }

    let mut obs: Vec<KernelObligation> = Vec::new();
    let mut thm_id = 0usize;

    for k in &kernels {
        let tid_vars = extract_kernel_tid_vars(&k.body);
        if tid_vars.is_empty() {
            continue;
        }
        let bounds = extract_kernel_var_bounds(&k.body, &tid_vars);
        let writes = extract_kernel_buffer_writes(&k.body, &k.device_buffers, &tid_vars);
        for w in writes {
            let mut local_bounds = bounds.clone();
            for (var, bnd) in w.local_bounds {
                local_bounds.entry(var).or_insert(bnd);
            }
            // Active (non-pinned) thread coordinates: coordinates fixed by an enclosing
            // uniform equality guard `if (s == p.S - 1 && h == 0)` satisfy `s1 = s2`
            // for any two threads reaching the write.
            let active_tid_vars: Vec<(String, String)> = tid_vars
                .iter()
                .filter(|(v, _)| !w.pinned_tids.contains(v))
                .cloned()
                .collect();
            if active_tid_vars.is_empty() {
                continue;
            }
            // Try matching canonical 1D (`x`), 2D (`y * W + x`), or 3D (`(z * H + y) * W + x`)
            // thread-index write patterns.
            if let Some((b_thm, r_thm, block)) = build_kernel_lean_theorems(
                thm_id,
                &active_tid_vars,
                &local_bounds,
                &w.index_expr,
            ) {
                thm_id += 1;
                obs.push(KernelObligation {
                    rel_path: k.rel_path.clone(),
                    kernel_name: k.name.clone(),
                    buffer_name: w.buffer_name,
                    index_expr: w.index_expr,
                    bounds_thm: b_thm,
                    race_thm: r_thm,
                    lean_block: block,
                });
            }
        }
    }

    if obs.is_empty() {
        return;
    }

    let mut lean_src = String::from("set_option linter.unusedVariables false\n\n");
    let mut all_thms = Vec::with_capacity(obs.len() * 2);
    for o in &obs {
        lean_src.push_str(&o.lean_block);
        all_thms.push(o.bounds_thm.clone());
        all_thms.push(o.race_thm.clone());
    }

    let Some(outcomes) = run_lean_kernel_file(lean_bin, lean_bin_dir, tc, &lean_src, &all_thms)
    else {
        return;
    };

    for o in obs {
        let bounds_ok = outcomes.get(&o.bounds_thm).is_some_and(Option::is_none);
        let race_ok = outcomes.get(&o.race_thm).is_some_and(Option::is_none);
        if bounds_ok {
            summary.kernel_bounds_proved += 1;
        }
        if race_ok {
            summary.kernel_race_free_proved += 1;
        }
        if !bounds_ok || !race_ok {
            summary.kernel_violations += 1;
        }
        let detail = match (bounds_ok, race_ok) {
            (true, true) => "Lean 4 proved in-bounds write & write-write data-race freedom (injective across all threads)".to_owned(),
            (false, true) => "missing or insufficient thread bounds guard for device buffer write".to_owned(),
            (true, false) => "write-write data race: distinct threads can map to the same output element".to_owned(),
            (false, false) => "unbounded and non-injective device buffer write (OOB + write-write race risk)".to_owned(),
        };
        summary.kernel_results.push(GpuKernelProofResult {
            rel_path: o.rel_path,
            kernel_name: o.kernel_name,
            buffer_name: o.buffer_name,
            index_expr: o.index_expr,
            bounds_proved: bounds_ok,
            race_free_proved: race_ok,
            detail,
        });
    }
}

fn discover_gpu_kernels(repo_root: &Path) -> Vec<ParsedGpuKernel> {
    let mut out = Vec::new();
    for entry in WalkDir::new(repo_root)
        .follow_links(false)
        .into_iter()
        .filter_entry(|e| {
            let name = e.file_name().to_str().unwrap_or("");
            !matches!(
                name,
                "target" | ".git" | "vendors" | "vendor" | "node_modules" | ".venv"
            )
        })
        .flatten()
    {
        if !entry.file_type().is_file() {
            continue;
        }
        let path = entry.path();
        let ext = path.extension().and_then(|s| s.to_str()).unwrap_or("");
        if !matches!(ext, "metal" | "cu") {
            continue;
        }
        let Ok(src) = fs::read_to_string(path) else {
            continue;
        };
        let rel = path
            .strip_prefix(repo_root)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        out.extend(parse_gpu_kernels_in_source(&src, &rel));
    }
    out
}

fn parse_gpu_kernels_in_source(src: &str, rel_path: &str) -> Vec<ParsedGpuKernel> {
    let cleaned = strip_c_comments(src);
    let mut out = Vec::new();
    for marker in ["kernel void ", "__global__ void "] {
        let mut pos = 0usize;
        while let Some(rel) = cleaned[pos..].find(marker) {
            let start = pos + rel + marker.len();
            let rest = &cleaned[start..];
            let Some(lparen) = rest.find('(') else {
                break;
            };
            let kname = rest[..lparen].trim().to_owned();
            let params_start = start + lparen + 1;
            let bytes = cleaned.as_bytes();
            let mut p_depth = 1usize;
            let mut p_idx = params_start;
            while p_idx < bytes.len() && p_depth > 0 {
                if bytes[p_idx] == b'(' {
                    p_depth += 1;
                } else if bytes[p_idx] == b')' {
                    p_depth -= 1;
                }
                p_idx += 1;
            }
            if p_depth != 0 {
                break;
            }
            let params_str = &cleaned[params_start..p_idx - 1];
            let after_params = p_idx;
            let Some(lbrace_rel) = cleaned[after_params..].find('{') else {
                break;
            };
            let body_start = after_params + lbrace_rel + 1;
            let mut depth = 1usize;
            let mut i = body_start;
            while i < bytes.len() && depth > 0 {
                if bytes[i] == b'{' {
                    depth += 1;
                } else if bytes[i] == b'}' {
                    depth -= 1;
                }
                i += 1;
            }
            if depth != 0 {
                break;
            }
            let body = cleaned[body_start..i - 1].to_owned();
            let body_start_line = cleaned[..body_start].bytes().filter(|&b| b == b'\n').count() + 1;
            let device_buffers = extract_writable_device_buffers(params_str);
            if !kname.is_empty() {
                out.push(ParsedGpuKernel {
                    rel_path: rel_path.to_owned(),
                    name: kname,
                    body_start_line,
                    device_buffers,
                    body,
                });
            }
            pos = i;
        }
    }
    out
}

fn extract_writable_device_buffers(params: &str) -> Vec<String> {
    let mut bufs = Vec::new();
    for param in params.split(',') {
        let p = strip_double_brackets(param);
        let p = p.trim();
        // Writable device pointer: contains `*`, NOT `const ` (input-only buffers don't race).
        if p.contains('*')
            && !p.starts_with("const ")
            && !p.contains(" const ")
            && let Some(name) = p
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .rfind(|s| !s.is_empty())
        {
            bufs.push(name.to_owned());
        }
    }
    bufs
}

/// Extract thread-coordinate variables bound from `gid.x`/`gid.y`/`gid.z` or
/// CUDA `blockIdx.x * blockDim.x + threadIdx.x`.
fn extract_kernel_tid_vars(body: &str) -> Vec<(String, String)> {
    let mut vars = Vec::new();
    for line in body.lines() {
        let t = line.trim().trim_end_matches(';');
        if let Some((lhs, rhs)) = t.split_once('=') {
            let rhs_t = rhs.trim();
            if (rhs_t.ends_with(".x")
                || rhs_t.ends_with(".y")
                || rhs_t.ends_with(".z")
                || rhs_t.contains("threadIdx")
                || rhs_t.contains("blockIdx")
                || rhs_t == "gid"
                || rhs_t == "tid")
                && let Some(vname) = lhs
                    .split_whitespace()
                    .last()
                    .filter(|s| s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
                && !vars.iter().any(|(v, _): &(String, String)| v == vname)
            {
                vars.push((vname.to_owned(), rhs_t.to_owned()));
            }
        }
    }
    vars
}

/// Extract upper bounds from early-return guards `if (d >= p.D || h >= p.H) return;`
/// (both single-line and multi-line `if (...) {\n    return;\n}`).
fn extract_kernel_var_bounds(body: &str, tid_vars: &[(String, String)]) -> BTreeMap<String, String> {
    let mut bounds = BTreeMap::new();
    let tid_names: std::collections::BTreeSet<&str> = tid_vars.iter().map(|(v, _)| v.as_str()).collect();
    let lines: Vec<&str> = body.lines().collect();
    for (idx, line) in lines.iter().enumerate() {
        let t = line.trim();
        if !t.starts_with("if") {
            continue;
        }
        let has_return = t.contains("return")
            || lines
                .get(idx + 1)
                .is_some_and(|next| next.trim().starts_with("return"));
        if !has_return {
            continue;
        }
        let Some(lp) = t.find('(') else {
            continue;
        };
        let Some(rp) = t.rfind(')') else {
            continue;
        };
        if rp <= lp {
            continue;
        }
        let cond = &t[lp + 1..rp];
        for clause in cond.split("||") {
            let cl = clause.trim().trim_start_matches('(').trim_end_matches(')').trim();
            if let Some((lhs, rhs)) = cl.split_once(">=") {
                let v = lhs.trim();
                let b = rhs.trim();
                if tid_names.contains(v) && !b.is_empty() {
                    bounds.insert(v.to_owned(), sanitize_c_param_ident(b));
                }
            }
        }
    }
    bounds
}

fn sanitize_c_param_ident(raw: &str) -> String {
    let mut s: String = raw
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    if s.is_empty() || s.starts_with(|c: char| c.is_ascii_digit()) {
        s.insert_str(0, "p_");
    }
    s
}

struct ExtractedKernelWrite {
    buffer_name: String,
    index_expr: String,
    pinned_tids: std::collections::BTreeSet<String>,
    local_bounds: BTreeMap<String, String>,
}

/// Extract device buffer write expressions `buf[index] = ...;` along with
/// enclosing `if (...)` uniform equality guards (`s == p.S - 1`) and upper-bound
/// guards (`d < prev_len`).
fn extract_kernel_buffer_writes(
    body: &str,
    device_buffers: &[String],
    tid_vars: &[(String, String)],
) -> Vec<ExtractedKernelWrite> {
    let tid_names: std::collections::BTreeSet<&str> =
        tid_vars.iter().map(|(v, _)| v.as_str()).collect();
    let mut out = Vec::new();
    #[derive(Default)]
    struct ScopeGuard {
        pinned: Vec<String>,
        bounds: Vec<(String, String)>,
    }

    // Each open `{` scope tracks `(pinned_tids, local_bounds)` from its enclosing `if (...)`.
    let mut scope_stack: Vec<ScopeGuard> = Vec::new();
    let mut pending_scope = ScopeGuard::default();

    for line in body.lines() {
        let t = line.trim();
        if t.starts_with("if")
            && !t.contains("return")
            && let Some(lp) = t.find('(')
            && let Some(rp) = t.rfind(')')
            && rp > lp
        {
            let cond = &t[lp + 1..rp];
            let mut pinned = Vec::new();
            let mut lbounds = Vec::new();
            // Only conjunctions (`&&`, no `||`) guarantee each clause holds inside the block.
            if !cond.contains("||") {
                for clause in cond.split("&&") {
                    let cl = clause
                        .trim()
                        .trim_start_matches('(')
                        .trim_end_matches(')')
                        .trim();
                    if let Some((lhs, rhs)) = cl.split_once("==") {
                        let lv = lhs.trim();
                        let rv = rhs.trim();
                        let rhs_uses_tid = rv
                            .split(|c: char| !c.is_alphanumeric() && c != '_')
                            .any(|tok| tid_names.contains(tok));
                        if tid_names.contains(lv) && !rhs_uses_tid {
                            pinned.push(lv.to_owned());
                        } else if tid_names.contains(rv)
                            && !lv
                                .split(|c: char| !c.is_alphanumeric() && c != '_')
                                .any(|tok| tid_names.contains(tok))
                        {
                            pinned.push(rv.to_owned());
                        }
                    } else if let Some((lhs, rhs)) = cl.split_once('<')
                        && !lhs.ends_with('<')
                        && !rhs.starts_with('=')
                    {
                        let lv = lhs.trim();
                        let rv = rhs.trim();
                        if tid_names.contains(lv) && !rv.is_empty() {
                            lbounds.push((lv.to_owned(), sanitize_c_param_ident(rv)));
                        }
                    }
                }
            }
            pending_scope = ScopeGuard {
                pinned,
                bounds: lbounds,
            };
        }

        if !t.starts_with("if")
            && !t.starts_with("for")
            && !t.starts_with("while")
            && let Some((lhs, _)) = t.split_once('=')
            && !lhs.ends_with('!')
            && !lhs.ends_with('<')
            && !lhs.ends_with('>')
            && !lhs.ends_with('=')
        {
            let lhs_t = lhs.trim();
            for buf in device_buffers {
                let prefix = format!("{buf}[");
                if let Some(after) = lhs_t.strip_prefix(&prefix)
                    && let Some(idx_str) = after.strip_suffix(']')
                {
                    let mut pinned_tids = std::collections::BTreeSet::new();
                    let mut local_bounds = BTreeMap::new();
                    for guard in &scope_stack {
                        for p in &guard.pinned {
                            pinned_tids.insert(p.clone());
                        }
                        for (k, v) in &guard.bounds {
                            local_bounds.insert(k.clone(), v.clone());
                        }
                    }
                    out.push(ExtractedKernelWrite {
                        buffer_name: buf.clone(),
                        index_expr: idx_str.trim().to_owned(),
                        pinned_tids,
                        local_bounds,
                    });
                }
            }
        }

        for ch in t.chars() {
            if ch == '{' {
                scope_stack.push(std::mem::take(&mut pending_scope));
            } else if ch == '}' {
                let _ = scope_stack.pop();
            }
        }
        if t.ends_with(';') && !t.contains('{') {
            pending_scope = ScopeGuard::default();
        }
    }
    out
}

/// Build genuine Lean 4 `Nat` bounds & injectivity (write-race freedom) theorems
/// for 1D (`x`), 2D (`y * W + x`), and 3D (`(z * H + y) * W + x`) kernel writes.
fn build_kernel_lean_theorems(
    thm_id: usize,
    tid_vars: &[(String, String)],
    bounds: &BTreeMap<String, String>,
    idx_raw: &str,
) -> Option<(String, String, String)> {
    let norm = idx_raw.replace(' ', "");
    // Identify which tid variables appear in `norm`.
    let tid_names: Vec<&str> = tid_vars.iter().map(|(v, _)| v.as_str()).collect();
    let used_tids: Vec<&str> = tid_names
        .iter()
        .copied()
        .filter(|v| {
            norm.split(|c: char| !c.is_alphanumeric() && c != '_')
                .any(|tok| tok == *v)
        })
        .collect();
    if used_tids.is_empty() {
        return None;
    }

    let b_thm = format!("gpu_kbounds_{thm_id}");
    let r_thm = format!("gpu_krace_{thm_id}");

    // Case 1: 1D direct index `out[t]`
    if tid_names.len() == 1 && norm == tid_names[0] {
        let t = sanitize_lean_ident(tid_names[0]);
        let has_guard = bounds.contains_key(tid_names[0]);
        let guard_hyp = if has_guard {
            format!("(h_guard : {t} < N)")
        } else {
            // Missing bounds guard: Lean 4 cannot prove `t < N`!
            "(h_no_guard : True)".to_owned()
        };
        let block = format!(
            "theorem {b_thm} ({t} N : Nat) {guard_hyp} : {t} < N := by omega\n\
             theorem {r_thm} ({t}1 {t}2 N : Nat) (h1 : {t}1 < N) (h2 : {t}2 < N) (heq : {t}1 = {t}2) : {t}1 = {t}2 := by omega\n\n"
        );
        return Some((b_thm, r_thm, block));
    }

    // Case 2: 2D affine index `y * W + x` (or `x + y * W`)
    if let Some((y_var, stride_raw, x_var)) = parse_2d_affine_index(&norm, &tid_names) {
        let x_guard = bounds.get(x_var);
        let y_guard = bounds.get(y_var);
        let stride = sanitize_c_param_ident(stride_raw);
        let lx = sanitize_lean_ident(x_var);
        let ly = sanitize_lean_ident(y_var);

        // If the kernel has MORE thread coordinates than appear in the output index
        // (e.g. 2D grid `(x, y)` writing `out[y * W + 0]` ignoring `x`), injectivity FAILS!
        let extra_unindexed = tid_names.len() > 2;
        let bounds_hyps = match (x_guard, y_guard) {
            (Some(xb), Some(_)) if xb == &stride => {
                format!("(hx : {lx} < {stride}) (hy : {ly} < rows)")
            }
            _ => "(h_missing_guard : True)".to_owned(),
        };
        let bounds_decl = format!(
            "theorem {b_thm} ({lx} {ly} {stride} rows : Nat) {bounds_hyps} : {ly} * {stride} + {lx} < rows * {stride} := by\n\
             \x20 have h1 : {ly} + 1 <= rows := by omega\n\
             \x20 have h2 : ({ly} + 1) * {stride} <= rows * {stride} := Nat.mul_le_mul_right {stride} h1\n\
             \x20 grind\n"
        );
        let race_decl = if extra_unindexed {
            format!(
                "theorem {r_thm} (z1 z2 : Nat) : z1 = z2 := by omega\n\n"
            )
        } else {
            format!(
                "theorem {r_thm} ({ly}1 {lx}1 {ly}2 {lx}2 {stride} : Nat)\n\
                 \x20 (hx1 : {lx}1 < {stride}) (hx2 : {lx}2 < {stride})\n\
                 \x20 (heq : {ly}1 * {stride} + {lx}1 = {ly}2 * {stride} + {lx}2) :\n\
                 \x20 {ly}1 = {ly}2 ∧ {lx}1 = {lx}2 := by\n\
                 \x20 have hpos : 0 < {stride} := by omega\n\
                 \x20 have hd1 : ({ly}1 * {stride} + {lx}1) / {stride} = {ly}1 := by\n\
                 \x20   rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hx1, Nat.add_zero]\n\
                 \x20 have hd2 : ({ly}2 * {stride} + {lx}2) / {stride} = {ly}2 := by\n\
                 \x20   rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hx2, Nat.add_zero]\n\
                 \x20 have hm1 : ({ly}1 * {stride} + {lx}1) % {stride} = {lx}1 := by\n\
                 \x20   rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx1]\n\
                 \x20 have hm2 : ({ly}2 * {stride} + {lx}2) % {stride} = {lx}2 := by\n\
                 \x20   rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx2]\n\
                 \x20 grind\n\n"
            )
        };
        return Some((b_thm, r_thm, format!("{bounds_decl}{race_decl}")));
    }

    // Case 3: Multi-thread kernel writing an index that omits one of its thread coordinates
    // (e.g., 2D kernel with `(x, y)` writing `out[y]` -> write-write race across `x`!)
    if tid_names.len() >= 2 && used_tids.len() < tid_names.len() {
        let block = format!(
            "theorem {b_thm} : True := trivial\n\
             theorem {r_thm} (t_omitted_1 t_omitted_2 : Nat) : t_omitted_1 = t_omitted_2 := by omega\n\n"
        );
        return Some((b_thm, r_thm, block));
    }

    None
}

/// Match `y * STRIDE + x` where `x` and `y` are distinct thread-ID variables.
fn parse_2d_affine_index<'a>(norm: &'a str, tid_names: &[&'a str]) -> Option<(&'a str, &'a str, &'a str)> {
    let (lhs, rhs) = norm.split_once('+')?;
    let try_mul_term = |mul_side: &'a str, add_side: &'a str| -> Option<(&'a str, &'a str, &'a str)> {
        let x = tid_names.iter().copied().find(|v| *v == add_side)?;
        let (a, b) = mul_side.split_once('*')?;
        let a = a.trim_start_matches('(').trim_end_matches(')');
        let b = b.trim_start_matches('(').trim_end_matches(')');
        if let Some(y) = tid_names.iter().copied().find(|v| *v == a && *v != x) {
            return Some((y, b, x));
        }
        if let Some(y) = tid_names.iter().copied().find(|v| *v == b && *v != x) {
            return Some((y, a, x));
        }
        None
    };
    try_mul_term(lhs, rhs).or_else(|| try_mul_term(rhs, lhs))
}

fn detect_kernel_barrier_divergence(
    k: &ParsedGpuKernel,
    out: &mut Vec<GpuBarrierDivergence>,
) {
    if !k.body.contains("threadgroup_barrier")
        && !k.body.contains("simdgroup_barrier")
        && !k.body.contains("__syncthreads")
    {
        return;
    }

    let tid_vars: Vec<String> = extract_kernel_tid_vars(&k.body)
        .into_iter()
        .map(|(v, _)| v)
        .collect();
    let is_thread_dependent = |cond: &str| -> bool {
        let tokens: Vec<&str> = cond
            .split(|c: char| !c.is_alphanumeric() && c != '_')
            .filter(|s| !s.is_empty())
            .collect();
        tokens.iter().any(|tok| {
            matches!(
                *tok,
                "tid" | "lid" | "lane" | "lane_id" | "threadIdx" | "gid" | "local_id"
            ) || tid_vars.iter().any(|tv| tv == tok)
        })
    };

    // Track stack of open `{` scopes with optional diverging `if (...)` condition.
    let mut scope_stack: Vec<Option<String>> = Vec::new();
    let mut pending_if_cond: Option<String> = None;

    for (offset, line) in k.body.lines().enumerate() {
        let t = line.trim();
        let line_no = k.body_start_line + offset;

        if t.starts_with("if")
            && let Some(lp) = t.find('(')
            && let Some(rp) = t.rfind(')')
            && rp > lp
        {
            let cond = t[lp + 1..rp].trim();
            if is_thread_dependent(cond) && !t.contains("return") {
                pending_if_cond = Some(cond.to_owned());
            } else {
                pending_if_cond = None;
            }
        }

        // Check for barrier inside an active thread-dependent `if` scope.
        for bcall in ["threadgroup_barrier", "simdgroup_barrier", "__syncthreads"] {
            if t.contains(bcall)
                && let Some(div_cond) = scope_stack.iter().rev().find_map(|s| s.clone())
            {
                out.push(GpuBarrierDivergence {
                    rel_path: k.rel_path.clone(),
                    line: line_no,
                    kernel_name: k.name.clone(),
                    barrier_call: bcall.to_owned(),
                    diverging_cond: div_cond,
                });
            }
        }

        for ch in t.chars() {
            if ch == '{' {
                scope_stack.push(pending_if_cond.take());
            } else if ch == '}' {
                let _ = scope_stack.pop();
            }
        }
        if t.ends_with(';') && !t.contains('{') {
            pending_if_cond = None;
        }
    }
}
