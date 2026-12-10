// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Workspace discovery and AST-level production function census for
//! `cargo anneal scan`.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use serde::{Deserialize, Serialize};
use walkdir::WalkDir;

/// One discovered user crate in the target Rust repository.
#[derive(Clone, Debug)]
pub struct DiscoveredCrate {
    pub name: String,
    pub manifest_dir: PathBuf,
    pub source_files: Vec<PathBuf>,
}

/// Pure scalar type recognized by Anneal's Profile v1 automatic prover.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScalarTy {
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
    Bool,
    Unit,
}

impl ScalarTy {
    /// Parse a simple Rust scalar type name into [`ScalarTy`].
    pub fn from_ident(name: &str) -> Option<Self> {
        match name {
            "u8" => Some(Self::U8),
            "u16" => Some(Self::U16),
            "u32" => Some(Self::U32),
            "u64" => Some(Self::U64),
            "u128" => Some(Self::U128),
            "usize" => Some(Self::Usize),
            "i8" => Some(Self::I8),
            "i16" => Some(Self::I16),
            "i32" => Some(Self::I32),
            "i64" => Some(Self::I64),
            "i128" => Some(Self::I128),
            "isize" => Some(Self::Isize),
            "bool" => Some(Self::Bool),
            _ => None,
        }
    }

    /// Return the Rust spelling of this scalar type.
    pub fn rust_str(self) -> &'static str {
        match self {
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::U128 => "u128",
            Self::Usize => "usize",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::I128 => "i128",
            Self::Isize => "isize",
            Self::Bool => "bool",
            Self::Unit => "()",
        }
    }

    /// Return a deterministic zero/default literal for sentinel returns.
    pub fn zero_literal(self) -> &'static str {
        match self {
            Self::U8 => "0u8",
            Self::U16 => "0u16",
            Self::U32 => "0u32",
            Self::U64 => "0u64",
            Self::U128 => "0u128",
            Self::Usize => "0usize",
            Self::I8 => "0i8",
            Self::I16 => "0i16",
            Self::I32 => "0i32",
            Self::I64 => "0i64",
            Self::I128 => "0i128",
            Self::Isize => "0isize",
            Self::Bool => "false",
            Self::Unit => "()",
        }
    }

    /// Return the 64-bit target byte size of this scalar type (used for
    /// `size_of::<T>()` / `align_of::<T>()` generic monomorphization).
    pub fn byte_size(self) -> usize {
        match self {
            Self::Unit => 0,
            Self::U8 | Self::I8 | Self::Bool => 1,
            Self::U16 | Self::I16 => 2,
            Self::U32 | Self::I32 => 4,
            Self::U64 | Self::I64 | Self::Usize | Self::Isize => 8,
            Self::U128 | Self::I128 => 16,
        }
    }
}

/// Pure file-local constant definition (`const NAME: ScalarTy = expr;`).
#[derive(Clone, Debug)]
pub struct PureConst {
    pub name: String,
    pub ty: ScalarTy,
    pub expr_src: String,
}

/// File-local unit-only enum (`enum E { A, B, ... }`), projected to `u32`
/// constants in isolated slices so Profile v1 `AutoProve` handles them cleanly.
#[derive(Clone, Debug)]
pub struct PureUnitEnum {
    pub name: String,
    pub variants: Vec<String>,
}

/// One variant of a data-carrying enum ADT with optional scalar payload fields.
#[derive(Clone, Debug)]
pub struct AdtVariantInfo {
    pub name: String,
    /// Positional scalar payload fields (e.g. `Single(u32)` -> `[(0, U32)]`).
    pub tuple_fields: Vec<(usize, ScalarTy)>,
    /// Named scalar payload fields (e.g. `Range { start: usize, end: usize }`).
    pub named_fields: BTreeMap<String, ScalarTy>,
}

/// Data-carrying enum ADT (`enum E { Empty, Single(u32), Range { start: usize, end: usize } }`)
/// projected to a discriminant `u32` tag (`0..variants.len()`) plus scalar payload parameters.
#[derive(Clone, Debug)]
pub struct AdtEnumInfo {
    pub name: String,
    pub variants: Vec<AdtVariantInfo>,
}

/// High-level risk classification of a discovered Rust function for computing
/// risk-weighted core-logic coverage separately from pure IO/serialization glue.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RiskClass {
    /// Contains arithmetic, indexing/slicing, unsafe code, floating-point ops,
    /// bounds-sensitive APIs, or mutable state transitions.
    CriticalLogic,
    /// Pure IO/routing/serialization/constructor glue with no arithmetic,
    /// indexing, unsafe, floating-point, or state-mutating operations.
    PureGlueIo,
}

/// Unwrapped return type of a workspace function/method (after stripping
/// `Result<T, E>` / `Option<T>`) used for `.await` and external-call projection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnwrappedRetTy {
    Scalar(ScalarTy),
    Struct(String),
    Str,
}

/// Pure scalar fields collected from a local `struct` definition.
#[derive(Clone, Debug, Default)]
pub struct StructFieldMap {
    /// Maps `field_name -> ScalarTy` for every pure-scalar field on the struct.
    pub scalar_fields: BTreeMap<String, ScalarTy>,
    /// Maps `field_name -> ScalarTy` for `Option<ScalarTy>` fields (e.g. `Option<usize>`).
    pub option_scalar_fields: BTreeMap<String, ScalarTy>,
    /// Maps `field_name -> ScalarTy` for `Atomic*` fields (e.g. `AtomicUsize` -> `Usize`).
    pub atomic_fields: BTreeMap<String, ScalarTy>,
    /// Maps `field_name -> ScalarTy` for `NonZero*` fields (automatically `!= 0`).
    pub nonzero_fields: BTreeMap<String, ScalarTy>,
    /// Maps `field_name -> ScalarTy` for `Vec<Scalar>` / `&[Scalar]` / `[Scalar; N]` fields.
    pub slice_elem_fields: BTreeMap<String, ScalarTy>,
    /// Maps `field_name -> StructName` for `Vec<Struct>` / `&[Struct]` / `[Struct; N]` fields.
    pub slice_struct_fields: BTreeMap<String, String>,
    /// String / `&str` fields tracked for UTF-8 slice length & bounds checking.
    pub str_fields: BTreeSet<String>,
    /// `std::time::Duration` fields projected to `(secs: u64, nanos: u32)`.
    pub duration_fields: BTreeSet<String>,
    /// `Range<Scalar>` / `RangeInclusive<Scalar>` fields projected to `(start, end)`.
    pub range_fields: BTreeMap<String, ScalarTy>,
    /// `HashMap` / `BTreeMap` fields tracked for indexing & `contains_key` guards.
    pub map_fields: BTreeSet<String>,
    /// Maps `field_name -> raw type ident` (e.g. `buf -> MetalBuffer`, `mode -> StorageMode`)
    /// for cross-file field/method resolution.
    pub field_type_names: BTreeMap<String, String>,
    /// All known field names (including non-scalar fields) for diagnostics.
    pub all_fields: BTreeSet<String>,
    /// Associated pure constants defined on `impl StructName`.
    pub assoc_consts: Vec<PureConst>,
    /// Explicit `/// @anneal:invariant <expr>` doc-comment invariants on this struct.
    pub doc_invariants: Vec<String>,
}

/// File-local pure declarations available during dependency isolation.
#[derive(Clone, Debug, Default)]
pub struct FileContext {
    pub consts: Vec<PureConst>,
    pub unit_enums: BTreeMap<String, PureUnitEnum>,
    pub adt_enums: BTreeMap<String, AdtEnumInfo>,
    pub structs: BTreeMap<String, StructFieldMap>,
    /// Inherent scalar-returning methods `(TypeName, method_name) -> ScalarTy`.
    pub method_returns: BTreeMap<(String, String), ScalarTy>,
    /// File-local scalar type aliases (`type Timestamp = i64;`).
    pub type_aliases: BTreeMap<String, ScalarTy>,
    /// Single-field scalar tuple newtypes (`struct UserId(u64);`).
    pub newtype_scalars: BTreeMap<String, ScalarTy>,
    /// Newtypes wrapping `NonZero*` types (automatically `!= 0`).
    pub newtype_nonzeros: BTreeSet<String>,
    /// Enum state-machine transition specs (`/// @anneal:transitions A -> B | C`).
    pub enum_transitions: BTreeMap<String, Vec<String>>,
    /// Enum state-machine terminal states (`/// @anneal:terminal Done | Cancelled`).
    pub enum_terminals: BTreeMap<String, Vec<String>>,
}

/// Workspace-wide resolved type & constant index across all user crates so
/// cross-file/cross-crate unit enums, data-carrying enum ADTs, struct scalar
/// fields, type aliases, scalar newtypes, and inherent scalar methods resolve
/// seamlessly during dependency isolation.
#[derive(Clone, Debug, Default)]
pub struct RepoTypeIndex {
    pub unit_enums: BTreeMap<String, PureUnitEnum>,
    pub adt_enums: BTreeMap<String, AdtEnumInfo>,
    pub structs: BTreeMap<String, StructFieldMap>,
    pub method_returns: BTreeMap<(String, String), ScalarTy>,
    /// Workspace-wide unwrapped return types keyed by `(Option<TypeName>, bare_name)`
    /// for projecting `.await` / `.await?` bindings cleanly.
    pub unwrapped_returns: BTreeMap<(Option<String>, String), UnwrappedRetTy>,
    pub crate_consts: BTreeMap<String, Vec<PureConst>>,
    /// Workspace-wide scalar type aliases across all crates.
    pub type_aliases: BTreeMap<String, ScalarTy>,
    /// Workspace-wide single-field scalar newtypes across all crates.
    pub newtype_scalars: BTreeMap<String, ScalarTy>,
    /// Workspace-wide `NonZero*` newtypes (automatically `!= 0`).
    pub newtype_nonzeros: BTreeSet<String>,
    /// Workspace-wide enum transition specs (`/// @anneal:transitions ...`).
    pub enum_transitions: BTreeMap<String, Vec<String>>,
    /// Workspace-wide enum terminal states (`/// @anneal:terminal ...`).
    pub enum_terminals: BTreeMap<String, Vec<String>>,
}

/// Parsed `#[repr(C)]` Rust struct layout for cross-language Metal/CUDA/C ABI checks.
#[derive(Clone, Debug)]
pub struct ReprCStructDef {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub name: String,
    pub abi_match: Option<String>,
    pub fields: Vec<(String, String)>,
}

/// A single production function or inherent method discovered in a user crate.
#[derive(Clone, Debug)]
pub struct DiscoveredFunction {
    pub crate_name: String,
    pub file_path: PathBuf,
    pub rel_path: String,
    pub line: usize,
    /// Qualified display name (e.g. `align_up` or `ScratchArena::checkpoint`).
    pub qual_name: String,
    /// Bare function identifier (e.g. `align_up` or `checkpoint`).
    pub bare_name: String,
    /// Enclosing `impl` type name if this is an inherent or trait method/assoc fn.
    pub impl_type: Option<String>,
    pub is_trait_impl: bool,
    pub is_const: bool,
    pub is_async: bool,
    pub is_unsafe: bool,
    pub has_generics: bool,
    /// Risk classification distinguishing core logic from pure IO/glue.
    pub risk_class: RiskClass,
    /// Explicit `/// @anneal:requires <expr>` doc-comment preconditions.
    pub doc_requires: Vec<String>,
    /// Explicit `/// @anneal:ensures <expr>` doc-comment postconditions.
    pub doc_ensures: Vec<String>,
    /// Explicit `/// @anneal:loop_invariant <expr>` or inline `// @anneal:loop_invariant <expr>`
    /// loop invariants attached to this function.
    pub doc_loop_invariants: Vec<String>,
    /// Explicit `/// @anneal:decreases <expr>` or inline `// @anneal:decreases <expr>`
    /// termination ranking measures attached to this function.
    pub doc_decreases: Vec<String>,
    /// Relational, security, and formal float directives extracted from doc comments.
    pub doc_extra: DocContracts,
    pub sig: syn::Signature,
    pub block: syn::Block,
}

/// Parsed file census: its context declarations and all production functions.
#[derive(Clone, Debug)]
pub struct ParsedSourceFile {
    pub crate_name: String,
    pub file_path: PathBuf,
    pub rel_path: String,
    pub context: FileContext,
    pub functions: Vec<DiscoveredFunction>,
    pub repr_c_structs: Vec<ReprCStructDef>,
    pub parse_error: Option<String>,
}

/// Complete repository discovery output.
#[derive(Clone, Debug)]
pub struct RepoCensus {
    pub repo_root: PathBuf,
    pub crates: Vec<DiscoveredCrate>,
    pub files: Vec<ParsedSourceFile>,
    pub type_index: RepoTypeIndex,
    pub external_dep_count: usize,
}

#[derive(Deserialize)]
struct CargoMetadata {
    packages: Vec<CargoPackage>,
    workspace_members: Vec<String>,
}

#[derive(Deserialize)]
struct CargoPackage {
    id: String,
    name: String,
    manifest_path: PathBuf,
    targets: Vec<CargoTarget>,
    #[serde(default)]
    dependencies: Vec<CargoDependency>,
}

#[derive(Deserialize)]
struct CargoTarget {
    kind: Vec<String>,
    src_path: PathBuf,
}

#[derive(Deserialize)]
struct CargoDependency {
    name: String,
    kind: Option<String>,
}

/// Discover all user crates and parse every production `.rs` file in `repo_root`.
pub fn discover_repo(
    repo_root: &Path,
    crate_filter: &[String],
) -> Result<RepoCensus, String> {
    let canonical_root = fs::canonicalize(repo_root)
        .map_err(|e| format!("cannot resolve repository path {}: {e}", repo_root.display()))?;
    let (crates, external_dep_count) =
        discover_crates(&canonical_root, crate_filter)?;

    let mut files = Vec::new();
    for krate in &crates {
        for path in &krate.source_files {
            let rel_path = path
                .strip_prefix(&canonical_root)
                .unwrap_or(path)
                .to_string_lossy()
                .replace('\\', "/");
            files.push(parse_source_file(&krate.name, path, &rel_path));
        }
    }

    let type_index = build_repo_type_index(&mut files);

    Ok(RepoCensus {
        repo_root: canonical_root,
        crates,
        files,
        type_index,
        external_dep_count,
    })
}

fn build_repo_type_index(files: &mut [ParsedSourceFile]) -> RepoTypeIndex {
    let mut index = RepoTypeIndex::default();

    // Pass 1: collect all unit enums, data-carrying enum ADTs, scalar type
    // aliases, scalar newtypes, and enum transition specs across ALL crates.
    for f in files.iter() {
        for (k, v) in &f.context.unit_enums {
            index.unit_enums.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &f.context.adt_enums {
            index.adt_enums.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &f.context.type_aliases {
            index.type_aliases.entry(k.clone()).or_insert(*v);
        }
        for (k, v) in &f.context.newtype_scalars {
            index.newtype_scalars.entry(k.clone()).or_insert(*v);
        }
        index
            .newtype_nonzeros
            .extend(f.context.newtype_nonzeros.iter().cloned());
        for (k, specs) in &f.context.enum_transitions {
            let entry = index.enum_transitions.entry(k.clone()).or_default();
            for sp in specs {
                if !entry.contains(sp) {
                    entry.push(sp.clone());
                }
            }
        }
        for (k, terms) in &f.context.enum_terminals {
            let entry = index.enum_terminals.entry(k.clone()).or_default();
            for tm in terms {
                if !entry.contains(tm) {
                    entry.push(tm.clone());
                }
            }
        }
        let crate_c = index.crate_consts.entry(f.crate_name.clone()).or_default();
        crate_c.extend(f.context.consts.iter().cloned());
    }

    // Pass 2: upgrade struct scalar fields referencing cross-file/cross-crate
    // unit enums, type aliases, scalar newtypes, and eco scalar types; collect
    // all structs; and record inherent scalar-returning methods.
    for f in files.iter_mut() {
        for s in f.context.structs.values_mut() {
            for (fname, raw_ty) in &s.field_type_names {
                if s.scalar_fields.contains_key(fname) {
                    continue;
                }
                if index.unit_enums.contains_key(raw_ty) {
                    s.scalar_fields.insert(fname.clone(), ScalarTy::U32);
                } else if let Some(&st) = index.type_aliases.get(raw_ty) {
                    s.scalar_fields.insert(fname.clone(), st);
                } else if let Some(&st) = index.newtype_scalars.get(raw_ty) {
                    s.scalar_fields.insert(fname.clone(), st);
                    if index.newtype_nonzeros.contains(raw_ty) {
                        s.nonzero_fields.insert(fname.clone(), st);
                    }
                } else if let Some(st) = eco_scalar_ident(raw_ty) {
                    s.scalar_fields.insert(fname.clone(), st);
                }
            }
        }
        for (sname, smap) in &f.context.structs {
            let entry = index.structs.entry(sname.clone()).or_default();
            for (k, v) in &smap.scalar_fields {
                entry.scalar_fields.entry(k.clone()).or_insert(*v);
            }
            for (k, v) in &smap.option_scalar_fields {
                entry.option_scalar_fields.entry(k.clone()).or_insert(*v);
            }
            for (k, v) in &smap.atomic_fields {
                entry.atomic_fields.entry(k.clone()).or_insert(*v);
            }
            for (k, v) in &smap.nonzero_fields {
                entry.nonzero_fields.entry(k.clone()).or_insert(*v);
            }
            for (k, v) in &smap.slice_elem_fields {
                entry.slice_elem_fields.entry(k.clone()).or_insert(*v);
            }
            for (k, v) in &smap.slice_struct_fields {
                entry.slice_struct_fields.entry(k.clone()).or_insert_with(|| v.clone());
            }
            entry.str_fields.extend(smap.str_fields.iter().cloned());
            entry.duration_fields.extend(smap.duration_fields.iter().cloned());
            for (k, v) in &smap.range_fields {
                entry.range_fields.entry(k.clone()).or_insert(*v);
            }
            entry.map_fields.extend(smap.map_fields.iter().cloned());
            for inv in &smap.doc_invariants {
                if !entry.doc_invariants.contains(inv) {
                    entry.doc_invariants.push(inv.clone());
                }
            }
            for (k, v) in &smap.field_type_names {
                entry.field_type_names.entry(k.clone()).or_insert_with(|| v.clone());
            }
            entry.all_fields.extend(smap.all_fields.iter().cloned());
            for ac in &smap.assoc_consts {
                if !entry.assoc_consts.iter().any(|x| x.name == ac.name) {
                    entry.assoc_consts.push(ac.clone());
                }
            }
        }
        for func in &f.functions {
            if let Some(ty_name) = &func.impl_type
                && !func.is_trait_impl
                && func.sig.inputs.iter().any(|a| matches!(a, syn::FnArg::Receiver(_)))
                && let syn::ReturnType::Type(_, ret_ty) = &func.sig.output
                && let Some(st) = parse_scalar_type(ret_ty, &index.unit_enums)
            {
                f.context
                    .method_returns
                    .entry((ty_name.clone(), func.bare_name.clone()))
                    .or_insert(st);
                index
                    .method_returns
                    .entry((ty_name.clone(), func.bare_name.clone()))
                    .or_insert(st);
            }
            if let syn::ReturnType::Type(_, ret_ty) = &func.sig.output
                && let Some(unwrapped) = classify_unwrapped_return(ret_ty, &index)
            {
                index
                    .unwrapped_returns
                    .entry((func.impl_type.clone(), func.bare_name.clone()))
                    .or_insert(unwrapped);
            }
        }
    }

    index
}

fn classify_unwrapped_return(ty: &syn::Type, index: &RepoTypeIndex) -> Option<UnwrappedRetTy> {
    let inner = unwrap_result_or_option_type(ty);
    if let Some(st) = parse_scalar_type(inner, &index.unit_enums)
        .or_else(|| parse_nonzero_scalar_type(inner))
    {
        return Some(UnwrappedRetTy::Scalar(st));
    }
    if is_str_type(inner) {
        return Some(UnwrappedRetTy::Str);
    }
    if let Some(ident) = extract_base_type_ident(inner)
        && index.structs.contains_key(&ident)
    {
        return Some(UnwrappedRetTy::Struct(ident));
    }
    None
}

fn unwrap_result_or_option_type(ty: &syn::Type) -> &syn::Type {
    if let syn::Type::Path(tp) = ty
        && tp.qself.is_none()
        && let Some(seg) = tp.path.segments.last()
        && matches!(seg.ident.to_string().as_str(), "Result" | "Option")
        && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
        && let Some(syn::GenericArgument::Type(inner)) = ab.args.first()
    {
        return unwrap_result_or_option_type(inner);
    }
    ty
}

/// Returns true if `ty` represents `std::time::Duration` / `core::time::Duration`.
pub(super) fn is_duration_type(ty: &syn::Type) -> bool {
    match ty {
        syn::Type::Reference(r) => is_duration_type(&r.elem),
        syn::Type::Path(tp) if tp.qself.is_none() => tp
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "Duration"),
        _ => false,
    }
}

/// Returns true if `ty` represents a map container (`HashMap`, `BTreeMap`, `IndexMap`).
pub(super) fn is_map_type(ty: &syn::Type) -> bool {
    match ty {
        syn::Type::Reference(r) => is_map_type(&r.elem),
        syn::Type::Path(tp) if tp.qself.is_none() => tp.path.segments.last().is_some_and(|s| {
            matches!(
                s.ident.to_string().as_str(),
                "HashMap" | "BTreeMap" | "IndexMap" | "DashMap"
            )
        }),
        _ => false,
    }
}

/// Parse `Range<Scalar>` or `RangeInclusive<Scalar>` (or reference to one).
pub(super) fn parse_range_scalar_type(
    ty: &syn::Type,
    unit_enums: &BTreeMap<String, PureUnitEnum>,
) -> Option<ScalarTy> {
    match ty {
        syn::Type::Reference(r) => parse_range_scalar_type(&r.elem, unit_enums),
        syn::Type::Path(tp) if tp.qself.is_none() => {
            let seg = tp.path.segments.last()?;
            if matches!(seg.ident.to_string().as_str(), "Range" | "RangeInclusive")
                && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
                && let Some(syn::GenericArgument::Type(inner)) = ab.args.first()
            {
                return parse_scalar_type(inner, unit_enums);
            }
            None
        }
        _ => None,
    }
}

/// Returns true if `ty` represents a UTF-8 string slice or owned string
/// (`&str`, `&mut str`, `String`, `&String`, `Box<str>`, `Cow<..., str>`).
pub(super) fn is_str_type(ty: &syn::Type) -> bool {
    match ty {
        syn::Type::Reference(r) => is_str_type(&r.elem),
        syn::Type::Path(tp) if tp.qself.is_none() => {
            let Some(seg) = tp.path.segments.last() else {
                return false;
            };
            let name = seg.ident.to_string();
            if matches!(name.as_str(), "str" | "String") {
                return true;
            }
            if matches!(name.as_str(), "Box" | "Cow" | "Arc" | "Rc")
                && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
            {
                return ab.args.iter().any(|a| {
                    matches!(a, syn::GenericArgument::Type(inner) if is_str_type(inner))
                });
            }
            false
        }
        _ => false,
    }
}

fn discover_crates(
    repo_root: &Path,
    crate_filter: &[String],
) -> Result<(Vec<DiscoveredCrate>, usize), String> {
    let root_manifest = repo_root.join("Cargo.toml");
    if root_manifest.is_file()
        && let Some(found) = discover_crates_from_manifest(&root_manifest, repo_root, crate_filter)
    {
        return Ok(found);
    }

    // Multi-workspace monorepo support: when the repository root has no top-level
    // `Cargo.toml`, scan up to depth 3 for independent Cargo workspaces/packages
    // (skipping nested manifests already covered by an outer workspace).
    let mut sub_manifests: Vec<PathBuf> = WalkDir::new(repo_root)
        .max_depth(3)
        .follow_links(false)
        .into_iter()
        .filter_entry(|e| {
            let name = e.file_name().to_string_lossy();
            if e.depth() == 0 {
                return true;
            }
            if e.file_type().is_dir() {
                !matches!(
                    name.as_ref(),
                    "target"
                        | ".git"
                        | "node_modules"
                        | "vendors"
                        | "vendor"
                        | ".cargo"
                        | ".venv"
                        | "dist"
                        | "build"
                ) && !name.starts_with('.')
            } else {
                name == "Cargo.toml"
            }
        })
        .flatten()
        .filter(|e| e.file_type().is_file() && e.file_name() == "Cargo.toml")
        .map(|e| e.into_path())
        .collect();
    sub_manifests.sort_by_key(|p| (p.components().count(), p.clone()));

    if !sub_manifests.is_empty() {
        let mut covered_dirs: Vec<PathBuf> = Vec::new();
        let mut all_crates: Vec<DiscoveredCrate> = Vec::new();
        let mut seen_names: BTreeMap<String, usize> = BTreeMap::new();
        let mut total_ext_deps = 0usize;

        for manifest in &sub_manifests {
            let Some(mdir) = manifest.parent() else {
                continue;
            };
            if covered_dirs.iter().any(|root| mdir.starts_with(root)) {
                continue;
            }
            if let Some((crates, ext_cnt)) =
                discover_crates_from_manifest(manifest, repo_root, crate_filter)
            {
                covered_dirs.push(mdir.to_path_buf());
                total_ext_deps += ext_cnt;
                for mut c in crates {
                    let count = seen_names.entry(c.name.clone()).or_insert(0);
                    *count += 1;
                    if *count > 1 {
                        let rel = c
                            .manifest_dir
                            .strip_prefix(repo_root)
                            .unwrap_or(&c.manifest_dir)
                            .to_string_lossy()
                            .replace('/', "_");
                        c.name = format!("{}_{rel}", c.name);
                    }
                    all_crates.push(c);
                }
            }
        }

        if !all_crates.is_empty() {
            all_crates.sort_by(|a, b| a.name.cmp(&b.name));
            return Ok((all_crates, total_ext_deps));
        }
    }

    // Fallback: scan directory directly for `.rs` files (standalone source tree).
    let mut source_files = BTreeSet::new();
    collect_rs_files(repo_root, &mut source_files);
    if source_files.is_empty() {
        return Err(format!(
            "no Rust source files found under {}",
            repo_root.display()
        ));
    }
    let name = repo_root
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("root")
        .to_owned();
    Ok((
        vec![DiscoveredCrate {
            name,
            manifest_dir: repo_root.to_path_buf(),
            source_files: source_files.into_iter().collect(),
        }],
        0,
    ))
}

fn discover_crates_from_manifest(
    manifest_path: &Path,
    repo_root: &Path,
    crate_filter: &[String],
) -> Option<(Vec<DiscoveredCrate>, usize)> {
    let output = Command::new("cargo")
        .arg("metadata")
        .arg("--no-deps")
        .arg("--format-version")
        .arg("1")
        .arg("--manifest-path")
        .arg(manifest_path)
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    let meta = serde_json::from_slice::<CargoMetadata>(&output.stdout).ok()?;
    let member_ids: BTreeSet<&str> = meta.workspace_members.iter().map(String::as_str).collect();
    let member_names: BTreeSet<String> = meta
        .packages
        .iter()
        .filter(|p| member_ids.contains(p.id.as_str()))
        .map(|p| p.name.clone())
        .collect();

    let mut external_deps = BTreeSet::new();
    let mut crates = Vec::new();
    for pkg in meta.packages {
        if !member_ids.contains(pkg.id.as_str()) {
            continue;
        }
        if !crate_filter.is_empty() && !crate_filter.iter().any(|f| f == &pkg.name) {
            continue;
        }
        for dep in &pkg.dependencies {
            if dep.kind.as_deref() != Some("dev") && !member_names.contains(dep.name.as_str()) {
                external_deps.insert(dep.name.clone());
            }
        }
        let manifest_dir = pkg
            .manifest_path
            .parent()
            .unwrap_or(repo_root)
            .to_path_buf();
        let mut src_roots = BTreeSet::new();
        for target in &pkg.targets {
            let is_prod = target.kind.iter().any(|k| {
                matches!(
                    k.as_str(),
                    "lib" | "rlib" | "cdylib" | "dylib" | "staticlib" | "bin"
                )
            });
            if is_prod && let Some(dir) = target.src_path.parent() {
                src_roots.insert(dir.to_path_buf());
            }
        }
        let mut source_files = BTreeSet::new();
        for src_root in src_roots {
            collect_rs_files(&src_root, &mut source_files);
        }
        crates.push(DiscoveredCrate {
            name: pkg.name,
            manifest_dir,
            source_files: source_files.into_iter().collect(),
        });
    }
    crates.sort_by(|a, b| a.name.cmp(&b.name));
    Some((crates, external_deps.len()))
}

fn collect_rs_files(root: &Path, out: &mut BTreeSet<PathBuf>) {
    for entry in WalkDir::new(root)
        .follow_links(false)
        .into_iter()
        .filter_entry(|e| {
            let name = e.file_name().to_str().unwrap_or("");
            !matches!(
                name,
                "target" | ".git" | "vendors" | "vendor" | "node_modules" | "tests" | "benches" | "examples"
            )
        })
        .flatten()
    {
        let p = entry.path();
        if entry.file_type().is_file() && p.extension().and_then(|s| s.to_str()) == Some("rs") {
            let fname = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if fname == "build.rs" {
                continue;
            }
            out.insert(p.to_path_buf());
        }
    }
}

fn has_cfg_test_attr(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        if attr.path().is_ident("test") {
            return true;
        }
        if !attr.path().is_ident("cfg") {
            return false;
        }
        let tokens = quote::quote!(#attr).to_string();
        tokens.contains("test")
    })
}

/// Extract a `NonZero*` scalar type (e.g. `NonZeroU32` -> `ScalarTy::U32`).
pub fn parse_nonzero_scalar_type(ty: &syn::Type) -> Option<ScalarTy> {
    let syn::Type::Path(tp) = ty else {
        return None;
    };
    if tp.qself.is_some() {
        return None;
    }
    let ident = tp.path.segments.last()?.ident.to_string();
    match ident.as_str() {
        "NonZeroU8" => Some(ScalarTy::U8),
        "NonZeroU16" => Some(ScalarTy::U16),
        "NonZeroU32" => Some(ScalarTy::U32),
        "NonZeroU64" => Some(ScalarTy::U64),
        "NonZeroU128" => Some(ScalarTy::U128),
        "NonZeroUsize" => Some(ScalarTy::Usize),
        "NonZeroI8" => Some(ScalarTy::I8),
        "NonZeroI16" => Some(ScalarTy::I16),
        "NonZeroI32" => Some(ScalarTy::I32),
        "NonZeroI64" => Some(ScalarTy::I64),
        "NonZeroI128" => Some(ScalarTy::I128),
        "NonZeroIsize" => Some(ScalarTy::Isize),
        _ => None,
    }
}

/// Unwrap transparent smart-pointer, guard, reference, and web-extractor
/// wrappers (`&T`, `&mut T`, `Arc<T>`, `Box<T>`, `Rc<T>`, `Cow<'_, T>`,
/// `State<T>`, `Json<T>`, `Path<T>`, `Query<T>`, `Extension<T>`, `Form<T>`,
/// `MutexGuard<'_, T>`, `RwLockReadGuard<'_, T>`, `RwLockWriteGuard<'_, T>`,
/// `Cell<T>`, `RefCell<T>`, `Pin<T>`, `ManuallyDrop<T>`).
pub fn unwrap_transparent_wrapper(ty: &syn::Type) -> &syn::Type {
    match ty {
        syn::Type::Reference(r) => unwrap_transparent_wrapper(&r.elem),
        syn::Type::Group(g) => unwrap_transparent_wrapper(&g.elem),
        syn::Type::Paren(p) => unwrap_transparent_wrapper(&p.elem),
        syn::Type::Path(tp) if tp.qself.is_none() => {
            if let Some(seg) = tp.path.segments.last()
                && matches!(
                    seg.ident.to_string().as_str(),
                    "Arc"
                        | "Rc"
                        | "Box"
                        | "Cow"
                        | "Pin"
                        | "ManuallyDrop"
                        | "Cell"
                        | "RefCell"
                        | "MutexGuard"
                        | "RwLockReadGuard"
                        | "RwLockWriteGuard"
                        | "OwnedMutexGuard"
                        | "State"
                        | "Json"
                        | "Path"
                        | "Query"
                        | "Extension"
                        | "Form"
                )
                && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
                && let Some(inner) = ab.args.iter().find_map(|arg| match arg {
                    syn::GenericArgument::Type(t) => Some(t),
                    _ => None,
                })
            {
                return unwrap_transparent_wrapper(inner);
            }
            ty
        }
        _ => ty,
    }
}

/// Map well-known ecosystem value types to their underlying scalar domain.
pub fn eco_scalar_ident(ident: &str) -> Option<ScalarTy> {
    match ident {
        "DateTime" | "NaiveDateTime" | "NaiveDate" => Some(ScalarTy::I64),
        "SystemTime" | "Instant" => Some(ScalarTy::U64),
        "Decimal" => Some(ScalarTy::I128),
        "Uuid" => Some(ScalarTy::U128),
        _ => None,
    }
}

/// Parse well-known ecosystem value types (`chrono::DateTime<...>`,
/// `std::time::SystemTime`, `Instant`, `rust_decimal::Decimal`, `uuid::Uuid`)
/// into their scalar projection.
pub fn parse_eco_scalar_type(ty: &syn::Type) -> Option<ScalarTy> {
    let base = unwrap_transparent_wrapper(ty);
    let syn::Type::Path(tp) = base else {
        return None;
    };
    if tp.qself.is_some() {
        return None;
    }
    let ident = tp.path.segments.last()?.ident.to_string();
    eco_scalar_ident(&ident)
}

/// Extract the scalar element type of `&[T]`, `&mut [T]`, `Vec<T>`, `VecDeque<T>`,
/// `SmallVec<[T; N]>`, `Arc<[T]>`, `Box<[T]>`, `[T; N]`, or `bytes::Bytes`/`BytesMut` (`u8`).
pub fn parse_slice_elem_scalar_type(
    ty: &syn::Type,
    unit_enums: &BTreeMap<String, PureUnitEnum>,
) -> Option<ScalarTy> {
    let base = unwrap_transparent_wrapper(ty);
    match base {
        syn::Type::Reference(r) => parse_slice_elem_scalar_type(&r.elem, unit_enums),
        syn::Type::Slice(s) => parse_scalar_type(&s.elem, unit_enums),
        syn::Type::Array(a) => parse_scalar_type(&a.elem, unit_enums),
        syn::Type::Path(tp) if tp.qself.is_none() => {
            let seg = tp.path.segments.last()?;
            let ident = seg.ident.to_string();
            if matches!(ident.as_str(), "Bytes" | "BytesMut") {
                return Some(ScalarTy::U8);
            }
            if matches!(ident.as_str(), "Vec" | "VecDeque")
                && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
                && let Some(syn::GenericArgument::Type(inner)) = ab.args.first()
            {
                return parse_scalar_type(inner, unit_enums);
            }
            if ident == "SmallVec"
                && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
                && let Some(syn::GenericArgument::Type(syn::Type::Array(arr))) = ab.args.first()
            {
                return parse_scalar_type(&arr.elem, unit_enums);
            }
            None
        }
        _ => None,
    }
}

/// Extract the element struct/type name of `&[Struct]`, `&mut [Struct]`,
/// `Vec<Struct>`, or `[Struct; N]` (for struct-slice iteration in L4).
pub fn parse_slice_struct_type(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Reference(r) => parse_slice_struct_type(&r.elem),
        syn::Type::Slice(s) => extract_base_type_ident(&s.elem),
        syn::Type::Array(a) => extract_base_type_ident(&a.elem),
        syn::Type::Path(tp) if tp.qself.is_none() => {
            let seg = tp.path.segments.last()?;
            if matches!(seg.ident.to_string().as_str(), "Vec" | "VecDeque")
                && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
                && let Some(syn::GenericArgument::Type(inner)) = ab.args.first()
            {
                return extract_base_type_ident(inner);
            }
            None
        }
        _ => None,
    }
}

/// Parsed `@anneal:*` doc-comment directives from a Rust item.
#[derive(Clone, Debug, Default)]
pub struct DocContracts {
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub invariants: Vec<String>,
    pub loop_invariants: Vec<String>,
    pub transitions: Vec<String>,
    pub decreases: Vec<String>,
    pub equiv: Vec<String>,
    pub roundtrip: Vec<String>,
    pub idempotent: bool,
    pub monotonic: bool,
    pub secrets: Vec<String>,
    pub tainted: Vec<String>,
    pub is_sanitizer: bool,
    pub requires_authz: Vec<String>,
    pub float_domains: Vec<String>,
    pub float_ensures: Vec<String>,
    pub float_approx: Vec<String>,
    pub abi_match: Option<String>,
    pub noninterference: Vec<String>,
    pub terminals: Vec<String>,
    pub preserves_len: bool,
    pub sorted: bool,
    pub binary_search: bool,
    pub collection_invs: Vec<String>,
    pub algebraic: Vec<String>,
    pub patterns: Vec<String>,
}

/// Extract `@anneal:*` directives from `/// @anneal:...` doc comments.
pub fn extract_doc_contracts(attrs: &[syn::Attribute]) -> DocContracts {
    let mut out = DocContracts::default();
    let strip_directive = |line: &str, key: &str| -> Option<String> {
        let rest = line.strip_prefix(key)?;
        // Require whitespace, `:`, or end-of-line after the directive keyword to
        // avoid prefix collisions like `@anneal:requires_authz` vs `@anneal:requires`.
        if let Some(first) = rest.chars().next()
            && !first.is_whitespace()
            && first != ':'
        {
            return None;
        }
        Some(rest.trim().trim_start_matches(':').trim().to_owned())
    };
    for attr in attrs {
        if !attr.path().is_ident("doc") {
            continue;
        }
        let syn::Meta::NameValue(nv) = &attr.meta else {
            continue;
        };
        let syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Str(ls),
            ..
        }) = &nv.value
        else {
            continue;
        };
        for line in ls.value().lines() {
            let t = line.trim();
            if let Some(expr) = strip_directive(t, "@anneal:requires_authz") {
                if !expr.is_empty() {
                    out.requires_authz.push(expr);
                }
            } else if let Some(expr) = strip_directive(t, "@anneal:requires") {
                if !expr.is_empty() {
                    out.requires.push(expr);
                }
            } else if let Some(expr) = strip_directive(t, "@anneal:ensures") {
                if !expr.is_empty() {
                    out.ensures.push(expr);
                }
            } else if let Some(expr) = strip_directive(t, "@anneal:invariant") {
                if !expr.is_empty() {
                    out.invariants.push(expr);
                }
            } else if let Some(expr) = strip_directive(t, "@anneal:loop_invariant") {
                if !expr.is_empty() {
                    out.loop_invariants.push(expr);
                }
            } else if let Some(expr) = strip_directive(t, "@anneal:transitions") {
                if !expr.is_empty() {
                    out.transitions.push(expr);
                }
            } else if let Some(expr) = strip_directive(t, "@anneal:decreases") {
                if !expr.is_empty() {
                    out.decreases.push(expr);
                }
            } else if let Some(expr) = strip_directive(t, "@anneal:equiv") {
                if !expr.is_empty() {
                    out.equiv.push(expr);
                }
            } else if let Some(expr) = strip_directive(t, "@anneal:roundtrip") {
                if !expr.is_empty() {
                    out.roundtrip.push(expr);
                }
            } else if strip_directive(t, "@anneal:idempotent").is_some() {
                out.idempotent = true;
            } else if strip_directive(t, "@anneal:monotonic").is_some() {
                out.monotonic = true;
            } else if let Some(expr) = strip_directive(t, "@anneal:secret") {
                if !expr.is_empty() {
                    out.secrets.push(expr);
                }
            } else if let Some(expr) = strip_directive(t, "@anneal:tainted") {
                if !expr.is_empty() {
                    out.tainted.push(expr);
                }
            } else if strip_directive(t, "@anneal:sanitizer").is_some() {
                out.is_sanitizer = true;
            } else if let Some(expr) = strip_directive(t, "@anneal:float_domain") {
                if !expr.is_empty() {
                    out.float_domains.push(expr);
                }
            } else if let Some(expr) = strip_directive(t, "@anneal:float_ensures") {
                if !expr.is_empty() {
                    out.float_ensures.push(expr);
                }
            } else if let Some(expr) = strip_directive(t, "@anneal:float_approx") {
                if !expr.is_empty() {
                    out.float_approx.push(expr);
                }
            } else if let Some(expr) = strip_directive(t, "@anneal:abi_match")
                && !expr.is_empty()
            {
                out.abi_match = Some(expr);
            } else if let Some(expr) = strip_directive(t, "@anneal:noninterference")
                && !expr.is_empty()
            {
                out.noninterference.push(expr);
            } else if let Some(expr) = strip_directive(t, "@anneal:terminal")
                && !expr.is_empty()
            {
                out.terminals.push(expr);
            } else if strip_directive(t, "@anneal:preserves_len").is_some() {
                out.preserves_len = true;
            } else if strip_directive(t, "@anneal:sorted").is_some() {
                out.sorted = true;
            } else if strip_directive(t, "@anneal:binary_search").is_some() {
                out.binary_search = true;
            } else if let Some(expr) = strip_directive(t, "@anneal:collection_inv")
                && !expr.is_empty()
            {
                out.collection_invs.push(expr);
            } else if let Some(expr) = strip_directive(t, "@anneal:algebraic")
                && !expr.is_empty()
            {
                out.algebraic.push(expr);
            } else if let Some(expr) = strip_directive(t, "@anneal:pattern")
                && !expr.is_empty()
            {
                out.patterns.push(expr);
            }
        }
    }
    out
}

type InlineLoopAnnotations = (Vec<(usize, String)>, Vec<(usize, String)>);

/// Scan raw source lines for inline `// @anneal:loop_invariant <expr>` and
/// `// @anneal:decreases <expr>` comments.
fn collect_inline_loop_annotations(source: &str) -> InlineLoopAnnotations {
    let mut invs = Vec::new();
    let mut decs = Vec::new();
    for (idx, line) in source.lines().enumerate() {
        let trimmed = line.trim();
        if let Some(comment) = trimmed.strip_prefix("//") {
            // Skip `///` doc comments (already collected by `extract_doc_contracts`).
            if comment.starts_with('/') {
                continue;
            }
            let body = comment.trim();
            if let Some(rest) = body.strip_prefix("@anneal:loop_invariant") {
                let expr = rest.trim().trim_start_matches(':').trim();
                if !expr.is_empty() {
                    invs.push((idx + 1, expr.to_owned()));
                }
            } else if let Some(rest) = body.strip_prefix("@anneal:decreases") {
                let expr = rest.trim().trim_start_matches(':').trim();
                if !expr.is_empty() {
                    decs.push((idx + 1, expr.to_owned()));
                }
            }
        }
    }
    (invs, decs)
}

/// Extract a simple scalar type from a `syn::Type`, resolving unit enums to `u32`.
pub fn parse_scalar_type(
    ty: &syn::Type,
    unit_enums: &BTreeMap<String, PureUnitEnum>,
) -> Option<ScalarTy> {
    match ty {
        syn::Type::Tuple(t) if t.elems.is_empty() => Some(ScalarTy::Unit),
        syn::Type::Path(tp) if tp.qself.is_none() => {
            let seg = tp.path.segments.last()?;
            if !matches!(seg.arguments, syn::PathArguments::None) {
                return None;
            }
            let ident = seg.ident.to_string();
            if let Some(s) = ScalarTy::from_ident(&ident) {
                return Some(s);
            }
            if unit_enums.contains_key(&ident) {
                return Some(ScalarTy::U32);
            }
            None
        }
        _ => None,
    }
}

fn parse_source_file(crate_name: &str, path: &Path, rel_path: &str) -> ParsedSourceFile {
    let source = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            return ParsedSourceFile {
                crate_name: crate_name.to_owned(),
                file_path: path.to_path_buf(),
                rel_path: rel_path.to_owned(),
                context: FileContext::default(),
                functions: Vec::new(),
                repr_c_structs: Vec::new(),
                parse_error: Some(format!("read error: {e}")),
            };
        }
    };
    let file = match syn::parse_file(&source) {
        Ok(f) => f,
        Err(e) => {
            return ParsedSourceFile {
                crate_name: crate_name.to_owned(),
                file_path: path.to_path_buf(),
                rel_path: rel_path.to_owned(),
                context: FileContext::default(),
                functions: Vec::new(),
                repr_c_structs: Vec::new(),
                parse_error: Some(format!("syn parse error: {e}")),
            };
        }
    };

    let (inline_loop_invs, inline_decs) = collect_inline_loop_annotations(&source);
    let mut context = FileContext::default();
    let mut functions = Vec::new();
    let mut repr_c_structs = Vec::new();
    // Pass 1: collect enums, structs, type aliases, and constants so Pass 2 knows all pure types.
    collect_context_items(&file.items, &mut context);
    // Collect all `#[repr(C)]` structs (both top-level and function-local) for FFI/GPU ABI verification.
    collect_repr_c_structs(crate_name, rel_path, &file.items, &mut repr_c_structs);
    // Pass 2: collect all production functions and inherent methods.
    collect_functions(
        crate_name,
        path,
        rel_path,
        &file.items,
        "",
        &inline_loop_invs,
        &inline_decs,
        &mut functions,
    );

    ParsedSourceFile {
        crate_name: crate_name.to_owned(),
        file_path: path.to_path_buf(),
        rel_path: rel_path.to_owned(),
        context,
        functions,
        repr_c_structs,
        parse_error: None,
    }
}

fn collect_context_items(items: &[syn::Item], ctx: &mut FileContext) {
    // First gather unit enums so struct fields/consts can recognize them.
    for item in items {
        match item {
            syn::Item::Enum(e) if !has_cfg_test_attr(&e.attrs) && e.generics.params.is_empty() => {
                let dc = extract_doc_contracts(&e.attrs);
                let name = e.ident.to_string();
                if !dc.transitions.is_empty() {
                    ctx.enum_transitions
                        .entry(name.clone())
                        .or_default()
                        .extend(dc.transitions);
                }
                if !dc.terminals.is_empty() {
                    ctx.enum_terminals
                        .entry(name.clone())
                        .or_default()
                        .extend(dc.terminals);
                }
                if !e.variants.is_empty()
                    && e.variants
                        .iter()
                        .all(|v| matches!(v.fields, syn::Fields::Unit))
                {
                    let variants = e.variants.iter().map(|v| v.ident.to_string()).collect();
                    ctx.unit_enums
                        .insert(name.clone(), PureUnitEnum { name, variants });
                }
            }
            syn::Item::Type(t) if !has_cfg_test_attr(&t.attrs) && t.generics.params.is_empty() => {
                if let Some(st) = parse_scalar_type(&t.ty, &ctx.unit_enums)
                    .or_else(|| parse_nonzero_scalar_type(&t.ty))
                    .or_else(|| parse_eco_scalar_type(&t.ty))
                {
                    ctx.type_aliases.insert(t.ident.to_string(), st);
                }
            }
            syn::Item::Mod(m) if !has_cfg_test_attr(&m.attrs) => {
                if let Some((_, sub_items)) = &m.content {
                    collect_context_items(sub_items, ctx);
                }
            }
            _ => {}
        }
    }

    // Second pass over enums: collect data-carrying ADTs with scalar payloads.
    for item in items {
        if let syn::Item::Enum(e) = item
            && !has_cfg_test_attr(&e.attrs)
            && e.generics.params.is_empty()
            && !e.variants.is_empty()
            && !ctx.unit_enums.contains_key(&e.ident.to_string())
        {
            let mut variants = Vec::new();
            let mut has_any_scalar_payload = false;
            for v in &e.variants {
                let mut tuple_fields = Vec::new();
                let mut named_fields = BTreeMap::new();
                match &v.fields {
                    syn::Fields::Unit => {}
                    syn::Fields::Unnamed(un) => {
                        for (idx, field) in un.unnamed.iter().enumerate() {
                            if let Some(st) = parse_scalar_type(&field.ty, &ctx.unit_enums)
                                .or_else(|| parse_nonzero_scalar_type(&field.ty))
                            {
                                tuple_fields.push((idx, st));
                                has_any_scalar_payload = true;
                            }
                        }
                    }
                    syn::Fields::Named(nm) => {
                        for field in &nm.named {
                            if let Some(ident) = &field.ident
                                && let Some(st) = parse_scalar_type(&field.ty, &ctx.unit_enums)
                                    .or_else(|| parse_nonzero_scalar_type(&field.ty))
                            {
                                named_fields.insert(ident.to_string(), st);
                                has_any_scalar_payload = true;
                            }
                        }
                    }
                }
                variants.push(AdtVariantInfo {
                    name: v.ident.to_string(),
                    tuple_fields,
                    named_fields,
                });
            }
            if has_any_scalar_payload {
                let name = e.ident.to_string();
                ctx.adt_enums
                    .insert(name.clone(), AdtEnumInfo { name, variants });
            }
        }
    }

    for item in items {
        match item {
            syn::Item::Const(c) if !has_cfg_test_attr(&c.attrs) => {
                let cname = c.ident.to_string();
                if cname != "_"
                    && let Some(ty) = parse_scalar_type(&c.ty, &ctx.unit_enums)
                    && is_pure_const_scalar_expr(&c.expr)
                {
                    let expr = &c.expr;
                    ctx.consts.push(PureConst {
                        name: cname,
                        ty,
                        expr_src: quote::quote!(#expr).to_string(),
                    });
                }
            }
            syn::Item::Struct(s) if !has_cfg_test_attr(&s.attrs) => {
                let mut fields = StructFieldMap::default();
                let dc = extract_doc_contracts(&s.attrs);
                fields.doc_invariants = dc.invariants;
                // Recognize single-field scalar tuple newtypes (`pub struct UserId(pub u64);`).
                if s.generics.params.is_empty()
                    && let syn::Fields::Unnamed(un) = &s.fields
                    && un.unnamed.len() == 1
                {
                    let fty = &un.unnamed[0].ty;
                    if let Some(nz_ty) = parse_nonzero_scalar_type(fty) {
                        ctx.newtype_scalars.insert(s.ident.to_string(), nz_ty);
                        ctx.newtype_nonzeros.insert(s.ident.to_string());
                    } else if let Some(st) = parse_scalar_type(fty, &ctx.unit_enums)
                        .or_else(|| parse_eco_scalar_type(fty))
                    {
                        ctx.newtype_scalars.insert(s.ident.to_string(), st);
                    }
                }
                if let syn::Fields::Named(named) = &s.fields {
                    for f in &named.named {
                        if let Some(ident) = &f.ident {
                            let fname = ident.to_string();
                            fields.all_fields.insert(fname.clone());
                            if let Some(raw_ty) = extract_base_type_ident(&f.ty) {
                                fields.field_type_names.insert(fname.clone(), raw_ty);
                            }
                            if let Some(ty) = parse_scalar_type(&f.ty, &ctx.unit_enums) {
                                fields.scalar_fields.insert(fname, ty);
                            } else if let Some(nz_ty) = parse_nonzero_scalar_type(&f.ty) {
                                fields.scalar_fields.insert(fname.clone(), nz_ty);
                                fields.nonzero_fields.insert(fname, nz_ty);
                            } else if let Some(eco_ty) = parse_eco_scalar_type(&f.ty) {
                                fields.scalar_fields.insert(fname, eco_ty);
                            } else if let Some(inner_ty) = parse_option_scalar_type(&f.ty, &ctx.unit_enums) {
                                fields.option_scalar_fields.insert(fname, inner_ty);
                            } else if let Some(atomic_ty) = parse_atomic_scalar_type(&f.ty) {
                                fields.atomic_fields.insert(fname, atomic_ty);
                            } else if let Some(elem_ty) = parse_slice_elem_scalar_type(&f.ty, &ctx.unit_enums) {
                                fields.slice_elem_fields.insert(fname, elem_ty);
                            } else if let Some(elem_struct) = parse_slice_struct_type(&f.ty) {
                                fields.slice_struct_fields.insert(fname, elem_struct);
                            } else if is_str_type(&f.ty) {
                                fields.str_fields.insert(fname);
                            } else if is_duration_type(&f.ty) {
                                fields.duration_fields.insert(fname);
                            } else if let Some(rty) = parse_range_scalar_type(&f.ty, &ctx.unit_enums) {
                                fields.range_fields.insert(fname, rty);
                            } else if is_map_type(&f.ty) {
                                fields.map_fields.insert(fname);
                            }
                        }
                    }
                }
                ctx.structs.insert(s.ident.to_string(), fields);
            }
            syn::Item::Impl(imp) if !has_cfg_test_attr(&imp.attrs) && imp.trait_.is_none() => {
                if let Some(type_name) = impl_self_type_name(&imp.self_ty) {
                    let entry = ctx.structs.entry(type_name).or_default();
                    for impl_item in &imp.items {
                        if let syn::ImplItem::Const(c) = impl_item
                            && c.ident != "_"
                            && let Some(ty) = parse_scalar_type(&c.ty, &ctx.unit_enums)
                            && is_pure_const_scalar_expr(&c.expr)
                        {
                            let expr = &c.expr;
                            entry.assoc_consts.push(PureConst {
                                name: c.ident.to_string(),
                                ty,
                                expr_src: quote::quote!(#expr).to_string(),
                            });
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn is_pure_const_scalar_expr(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Lit(l) => matches!(l.lit, syn::Lit::Int(_) | syn::Lit::Bool(_)),
        syn::Expr::Paren(p) => is_pure_const_scalar_expr(&p.expr),
        syn::Expr::Group(g) => is_pure_const_scalar_expr(&g.expr),
        syn::Expr::Unary(u) => is_pure_const_scalar_expr(&u.expr),
        syn::Expr::Binary(b) => {
            is_pure_const_scalar_expr(&b.left) && is_pure_const_scalar_expr(&b.right)
        }
        syn::Expr::Cast(c) => is_pure_const_scalar_expr(&c.expr),
        // Allow scalar primitive associated constants like `usize::MAX`, `u32::BITS`.
        syn::Expr::Path(ep) if ep.qself.is_none() && ep.path.segments.len() == 2 => {
            matches!(
                ep.path.segments[0].ident.to_string().as_str(),
                "u8" | "u16"
                    | "u32"
                    | "u64"
                    | "u128"
                    | "usize"
                    | "i8"
                    | "i16"
                    | "i32"
                    | "i64"
                    | "i128"
                    | "isize"
            )
        }
        _ => false,
    }
}

fn parse_option_scalar_type(
    ty: &syn::Type,
    unit_enums: &BTreeMap<String, PureUnitEnum>,
) -> Option<ScalarTy> {
    let syn::Type::Path(tp) = ty else {
        return None;
    };
    if tp.qself.is_none()
        && let Some(seg) = tp.path.segments.last()
        && seg.ident == "Option"
        && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
        && let Some(syn::GenericArgument::Type(inner)) = ab.args.first()
    {
        return parse_scalar_type(inner, unit_enums);
    }
    None
}

fn parse_atomic_scalar_type(ty: &syn::Type) -> Option<ScalarTy> {
    let syn::Type::Path(tp) = ty else {
        return None;
    };
    if tp.qself.is_some() {
        return None;
    }
    let ident = tp.path.segments.last()?.ident.to_string();
    match ident.as_str() {
        "AtomicU8" => Some(ScalarTy::U8),
        "AtomicU16" => Some(ScalarTy::U16),
        "AtomicU32" => Some(ScalarTy::U32),
        "AtomicU64" => Some(ScalarTy::U64),
        "AtomicUsize" => Some(ScalarTy::Usize),
        "AtomicI8" => Some(ScalarTy::I8),
        "AtomicI16" => Some(ScalarTy::I16),
        "AtomicI32" => Some(ScalarTy::I32),
        "AtomicI64" => Some(ScalarTy::I64),
        "AtomicIsize" => Some(ScalarTy::Isize),
        "AtomicBool" => Some(ScalarTy::Bool),
        _ => None,
    }
}

fn extract_base_type_ident(ty: &syn::Type) -> Option<String> {
    let base = unwrap_transparent_wrapper(ty);
    match base {
        syn::Type::Path(tp) if tp.qself.is_none() => {
            tp.path.segments.last().map(|s| s.ident.to_string())
        }
        syn::Type::Reference(r) => extract_base_type_ident(&r.elem),
        _ => None,
    }
}

fn impl_self_type_name(ty: &syn::Type) -> Option<String> {
    if let syn::Type::Path(tp) = ty
        && tp.qself.is_none()
        && let Some(seg) = tp.path.segments.last()
    {
        return Some(seg.ident.to_string());
    }
    None
}

fn has_non_lifetime_generics(generics: &syn::Generics) -> bool {
    generics
        .params
        .iter()
        .any(|p| !matches!(p, syn::GenericParam::Lifetime(_)))
}

fn has_repr_c_attr(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        if !attr.path().is_ident("repr") {
            return false;
        }
        let tokens = quote::quote!(#attr).to_string();
        tokens
            .split(|c: char| !c.is_alphanumeric() && c != '_')
            .any(|tok| tok == "C")
    })
}

fn collect_repr_c_from_block(
    crate_name: &str,
    rel_path: &str,
    block: &syn::Block,
    out: &mut Vec<ReprCStructDef>,
) {
    for stmt in &block.stmts {
        if let syn::Stmt::Item(item) = stmt {
            collect_repr_c_structs(crate_name, rel_path, std::slice::from_ref(item), out);
        }
    }
}

fn collect_repr_c_structs(
    crate_name: &str,
    rel_path: &str,
    items: &[syn::Item],
    out: &mut Vec<ReprCStructDef>,
) {
    for item in items {
        match item {
            syn::Item::Struct(s)
                if !has_cfg_test_attr(&s.attrs)
                    && s.generics.params.is_empty()
                    && has_repr_c_attr(&s.attrs) =>
            {
                if let syn::Fields::Named(named) = &s.fields {
                    let dc = extract_doc_contracts(&s.attrs);
                    let mut fields = Vec::new();
                    for f in &named.named {
                        if let Some(id) = &f.ident {
                            let fty = &f.ty;
                            fields.push((id.to_string(), quote::quote!(#fty).to_string()));
                        }
                    }
                    out.push(ReprCStructDef {
                        crate_name: crate_name.to_owned(),
                        rel_path: rel_path.to_owned(),
                        line: s.ident.span().start().line,
                        name: s.ident.to_string(),
                        abi_match: dc.abi_match,
                        fields,
                    });
                }
            }
            syn::Item::Fn(f) if !has_cfg_test_attr(&f.attrs) => {
                collect_repr_c_from_block(crate_name, rel_path, &f.block, out);
            }
            syn::Item::Impl(imp) if !has_cfg_test_attr(&imp.attrs) => {
                for ii in &imp.items {
                    if let syn::ImplItem::Fn(m) = ii
                        && !has_cfg_test_attr(&m.attrs)
                    {
                        collect_repr_c_from_block(crate_name, rel_path, &m.block, out);
                    }
                }
            }
            syn::Item::Mod(m) if !has_cfg_test_attr(&m.attrs) => {
                if let Some((_, sub_items)) = &m.content {
                    collect_repr_c_structs(crate_name, rel_path, sub_items, out);
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_functions(
    crate_name: &str,
    path: &Path,
    rel_path: &str,
    items: &[syn::Item],
    mod_prefix: &str,
    inline_loop_invs: &[(usize, String)],
    inline_decs: &[(usize, String)],
    out: &mut Vec<DiscoveredFunction>,
) {
    let gather_inline = |src: &[(usize, String)], block: &syn::Block, start_line: usize| -> Vec<String> {
        let end_line = block.brace_token.span.close().end().line;
        src.iter()
            .filter(|(ln, _)| *ln >= start_line && *ln <= end_line)
            .map(|(_, expr)| expr.clone())
            .collect()
    };

    for item in items {
        match item {
            syn::Item::Fn(f) if !has_cfg_test_attr(&f.attrs) => {
                let bare = f.sig.ident.to_string();
                let qual = if mod_prefix.is_empty() {
                    bare.clone()
                } else {
                    format!("{mod_prefix}::{bare}")
                };
                let start_line = f.sig.ident.span().start().line;
                let mut dc = extract_doc_contracts(&f.attrs);
                dc.loop_invariants
                    .extend(gather_inline(inline_loop_invs, &f.block, start_line));
                dc.decreases
                    .extend(gather_inline(inline_decs, &f.block, start_line));
                let risk_class = classify_function_risk(&f.sig, &f.block, f.sig.unsafety.is_some());
                out.push(DiscoveredFunction {
                    crate_name: crate_name.to_owned(),
                    file_path: path.to_path_buf(),
                    rel_path: rel_path.to_owned(),
                    line: start_line,
                    qual_name: qual,
                    bare_name: bare,
                    impl_type: None,
                    is_trait_impl: false,
                    is_const: f.sig.constness.is_some(),
                    is_async: f.sig.asyncness.is_some(),
                    is_unsafe: f.sig.unsafety.is_some(),
                    has_generics: has_non_lifetime_generics(&f.sig.generics),
                    risk_class,
                    doc_requires: dc.requires.clone(),
                    doc_ensures: dc.ensures.clone(),
                    doc_loop_invariants: dc.loop_invariants.clone(),
                    doc_decreases: dc.decreases.clone(),
                    doc_extra: dc,
                    sig: f.sig.clone(),
                    block: (*f.block).clone(),
                });
            }
            syn::Item::Impl(imp) if !has_cfg_test_attr(&imp.attrs) => {
                let type_name = impl_self_type_name(&imp.self_ty);
                let trait_prefix = imp.trait_.as_ref().and_then(|(_, p, _)| {
                    p.segments.last().map(|s| s.ident.to_string())
                });
                let impl_has_generics = has_non_lifetime_generics(&imp.generics);
                for impl_item in &imp.items {
                    if let syn::ImplItem::Fn(m) = impl_item
                        && !has_cfg_test_attr(&m.attrs)
                    {
                        let bare = m.sig.ident.to_string();
                        let owner = match (&type_name, &trait_prefix) {
                            (Some(t), Some(tr)) => format!("<{t} as {tr}>"),
                            (Some(t), None) => t.clone(),
                            (None, Some(tr)) => tr.clone(),
                            (None, None) => "impl".to_owned(),
                        };
                        let qual = if mod_prefix.is_empty() {
                            format!("{owner}::{bare}")
                        } else {
                            format!("{mod_prefix}::{owner}::{bare}")
                        };
                        let start_line = m.sig.ident.span().start().line;
                        let mut dc = extract_doc_contracts(&m.attrs);
                        dc.loop_invariants
                            .extend(gather_inline(inline_loop_invs, &m.block, start_line));
                        dc.decreases
                            .extend(gather_inline(inline_decs, &m.block, start_line));
                        let risk_class = classify_function_risk(&m.sig, &m.block, m.sig.unsafety.is_some());
                        out.push(DiscoveredFunction {
                            crate_name: crate_name.to_owned(),
                            file_path: path.to_path_buf(),
                            rel_path: rel_path.to_owned(),
                            line: start_line,
                            qual_name: qual,
                            bare_name: bare,
                            impl_type: type_name.clone(),
                            is_trait_impl: trait_prefix.is_some(),
                            is_const: m.sig.constness.is_some(),
                            is_async: m.sig.asyncness.is_some(),
                            is_unsafe: m.sig.unsafety.is_some(),
                            has_generics: impl_has_generics
                                || has_non_lifetime_generics(&m.sig.generics),
                            risk_class,
                            doc_requires: dc.requires.clone(),
                            doc_ensures: dc.ensures.clone(),
                            doc_loop_invariants: dc.loop_invariants.clone(),
                            doc_decreases: dc.decreases.clone(),
                            doc_extra: dc,
                            sig: m.sig.clone(),
                            block: m.block.clone(),
                        });
                    }
                }
            }
            syn::Item::Mod(m) if !has_cfg_test_attr(&m.attrs) => {
                if let Some((_, sub_items)) = &m.content {
                    let next_prefix = if mod_prefix.is_empty() {
                        m.ident.to_string()
                    } else {
                        format!("{mod_prefix}::{}", m.ident)
                    };
                    collect_functions(
                        crate_name,
                        path,
                        rel_path,
                        sub_items,
                        &next_prefix,
                        inline_loop_invs,
                        inline_decs,
                        out,
                    );
                }
            }
            _ => {}
        }
    }
}

fn classify_function_risk(sig: &syn::Signature, block: &syn::Block, is_unsafe: bool) -> RiskClass {
    use syn::visit::Visit;
    if is_unsafe {
        return RiskClass::CriticalLogic;
    }
    let sig_str = quote::quote!(#sig).to_string();
    if sig_str
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|t| matches!(t, "f32" | "f64" | "f16" | "f128"))
    {
        return RiskClass::CriticalLogic;
    }

    struct RiskVisitor {
        critical: bool,
    }
    impl<'ast> Visit<'ast> for RiskVisitor {
        fn visit_expr_binary(&mut self, node: &'ast syn::ExprBinary) {
            if matches!(
                node.op,
                syn::BinOp::Add(_)
                    | syn::BinOp::Sub(_)
                    | syn::BinOp::Mul(_)
                    | syn::BinOp::Div(_)
                    | syn::BinOp::Rem(_)
                    | syn::BinOp::Shl(_)
                    | syn::BinOp::Shr(_)
                    | syn::BinOp::AddAssign(_)
                    | syn::BinOp::SubAssign(_)
                    | syn::BinOp::MulAssign(_)
                    | syn::BinOp::DivAssign(_)
                    | syn::BinOp::RemAssign(_)
                    | syn::BinOp::ShlAssign(_)
                    | syn::BinOp::ShrAssign(_)
            ) {
                self.critical = true;
                return;
            }
            syn::visit::visit_expr_binary(self, node);
        }

        fn visit_expr_index(&mut self, _: &'ast syn::ExprIndex) {
            self.critical = true;
        }

        fn visit_expr_unsafe(&mut self, _: &'ast syn::ExprUnsafe) {
            self.critical = true;
        }

        fn visit_expr_assign(&mut self, node: &'ast syn::ExprAssign) {
            if matches!(node.left.as_ref(), syn::Expr::Field(_)) {
                self.critical = true;
                return;
            }
            syn::visit::visit_expr_assign(self, node);
        }

        fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
            let m = node.method.to_string();
            if matches!(
                m.as_str(),
                "checked_add"
                    | "checked_sub"
                    | "checked_mul"
                    | "checked_div"
                    | "checked_rem"
                    | "saturating_add"
                    | "saturating_sub"
                    | "saturating_mul"
                    | "wrapping_add"
                    | "wrapping_sub"
                    | "wrapping_mul"
                    | "div_ceil"
                    | "next_multiple_of"
                    | "is_multiple_of"
                    | "abs_diff"
                    | "clamp"
                    | "split_at"
                    | "split_at_mut"
                    | "chunks"
                    | "chunks_exact"
                    | "windows"
                    | "step_by"
                    | "get_unchecked"
                    | "get_unchecked_mut"
                    | "from_raw_parts"
                    | "from_raw_parts_mut"
                    | "add"
                    | "sub"
                    | "offset"
                    | "unwrap"
                    | "expect"
                    | "remove"
                    | "swap_remove"
                    | "insert"
                    | "split_off"
                    | "drain"
                    | "partial_cmp"
            ) {
                self.critical = true;
                return;
            }
            syn::visit::visit_expr_method_call(self, node);
        }
    }

    let mut v = RiskVisitor { critical: false };
    v.visit_block(block);
    if v.critical {
        RiskClass::CriticalLogic
    } else {
        RiskClass::PureGlueIo
    }
}
