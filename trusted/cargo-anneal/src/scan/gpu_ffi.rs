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
        sanitize_lean_ident,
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

/// Aggregated cross-language Rust ↔ Metal/CUDA/C FFI verification summary.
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
