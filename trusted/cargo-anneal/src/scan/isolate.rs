// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Four-tier AST dependency isolation engine (`L0 exact_pure`,
//! `L1 field_projected`, `L2 error_stripped`, `L3 boundary_projected`),
//! dual-source Lean/prober emission, pure helper inlining, and batched
//! `rustc` metadata pre-flight checking.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::Command,
};

use quote::quote;
use serde::{Deserialize, Serialize};
use syn::{
    Expr, Pat, ReturnType, Stmt,
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
};

use super::{
    callgraph::{WorkspaceCallGraph, inline_pure_method_calls},
    contracts::{ContractBook, ResolvedFunctionContracts},
    discovery::{
        AdtEnumInfo, DiscoveredFunction, FileContext, ParsedSourceFile, PureConst, PureUnitEnum,
        RepoTypeIndex, ScalarTy, StructFieldMap, parse_eco_scalar_type, parse_nonzero_scalar_type,
        parse_scalar_type, parse_slice_elem_scalar_type, unwrap_transparent_wrapper,
    },
    summaries::FunctionSummaryBook,
};

/// Degree of AST dependency isolation applied to produce a standalone slice.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IsolationTier {
    /// Exact pure scalar function copied verbatim (zero structural rewrites).
    L0ExactPure,
    /// `&self`/`self`/`&mut self` method whose accessed fields are all pure
    /// scalars (including nested scalar fields and unit enums).
    L1FieldProjected,
    /// Function returning `Option<PureT>` or `Result<PureT, ExternalErr>` with
    /// external error construction stripped while preserving all pure logic.
    L2ErrorStripped,
    /// Function isolated across external-dependency boundaries via scalar-query
    /// projection (`len`/`is_empty`/workspace scalar methods), struct/slice
    /// parameter projection, or composite/tuple return digesting.
    L3BoundaryProjected,
    /// Statement-level scalar computation & guard slice extracted from a
    /// side-effecting or async function (side effects stripped; scalar math,
    /// bounds guards, and dispatch/size arguments preserved).
    L4EffectStripped,
}

impl IsolationTier {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::L0ExactPure => "L0:exact_pure",
            Self::L1FieldProjected => "L1:field_projected",
            Self::L2ErrorStripped => "L2:error_stripped",
            Self::L3BoundaryProjected => "L3:boundary_projected",
            Self::L4EffectStripped => "L4:effect_stripped",
        }
    }
}

/// Reason a production function could not be isolated into the Lean 4 scalar
/// verification slice.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ExclusionReason {
    AsyncFn,
    UnsafeCode,
    GenericItem,
    FloatArithmetic,
    NonScalarSignature,
    ExternalFieldOrMethod,
    ExternalDepCall,
    UnsupportedControlOrMacro,
    IsolationCompileFailed,
}

impl ExclusionReason {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::AsyncFn => "async_fn",
            Self::UnsafeCode => "unsafe_code",
            Self::GenericItem => "generic_item",
            Self::FloatArithmetic => "float_arithmetic",
            Self::NonScalarSignature => "non_scalar_signature",
            Self::ExternalFieldOrMethod => "external_field_or_method",
            Self::ExternalDepCall => "external_dep_call",
            Self::UnsupportedControlOrMacro => "unsupported_control_or_macro",
            Self::IsolationCompileFailed => "isolation_compile_failed",
        }
    }
}

/// Formal parameter metadata for a generated isolated function (used by the
/// boundary counterexample prober).
#[derive(Clone, Debug, Serialize)]
pub struct IsolatedParam {
    pub name: String,
    pub display_name: String,
    pub ty: String,
    /// When this parameter represents a projected unit enum, the number of
    /// valid variants (`0..N`) so the prober samples only valid discriminants.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub enum_variant_count: Option<usize>,
}

/// An isolated standalone Rust function ready to compile into a `#![no_std]`
/// verification unit for Anneal and a `-C overflow-checks=yes` prober.
#[derive(Clone, Debug)]
pub struct IsolatedFunction {
    pub id: usize,
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub orig_qual_name: String,
    /// Unique Rust function name in the isolated verification crate.
    pub isolated_name: String,
    pub tier: IsolationTier,
    pub notes: Vec<String>,
    pub params: Vec<IsolatedParam>,
    pub ret_ty: ScalarTy,
    /// Supporting pure consts/enum constants needed by this function.
    pub support_decls: Vec<String>,
    /// Standalone Rust function source tuned for Lean 4 Profile v1 `AutoProve`
    /// (zero external `Call` terminators; `wrapping_*`/`max`/`min`/`clamp`
    /// lowered to semantically identical wrapping scalar ops).
    pub fn_source: String,
    /// Standalone Rust function source preserving original `wrapping_*`,
    /// `checked_*`, `clamp`, and slice `bounds_check` assertions for
    /// `-C overflow-checks=yes` MIR audit and concrete counterexample probing.
    pub probe_fn_source: String,
    /// Resolved preconditions, postconditions, and transparent contract notes.
    pub contracts: ResolvedFunctionContracts,
}

/// A function that was excluded during dependency isolation, with exact cause.
#[derive(Clone, Debug, Serialize)]
pub struct ExcludedFunction {
    pub crate_name: String,
    pub rel_path: String,
    pub line: usize,
    pub qual_name: String,
    pub reason: ExclusionReason,
    pub detail: String,
}

/// Isolation outcome for the entire repository.
#[derive(Clone, Debug)]
pub struct IsolationOutcome {
    pub isolated: Vec<IsolatedFunction>,
    pub excluded: Vec<ExcludedFunction>,
}

/// Classification of the function's return type for L0/L1/L2/L3 handling.
#[derive(Clone, Debug)]
enum RetShape {
    /// Direct pure scalar (including `()`).
    Scalar(ScalarTy),
    /// `Option<ScalarTy>` (projected to `ScalarTy`, or `bool` when `Option<()>`).
    OptionOf(ScalarTy),
    /// `Result<ScalarTy, _>` (projected to `ScalarTy`, or `bool` when `Result<()>`).
    ResultOf(ScalarTy),
    /// Direct pure scalar tuple `(S1, S2, ...)` folded to `u64`.
    TupleOf,
    /// `Option<(S1, ...)>` or `Result<(S1, ...), E>` folded to `u64`.
    WrappedTupleOf,
    /// Direct local struct / `Self` return whose scalar field expressions are
    /// folded to `u64`.
    CompositeStruct(String),
    /// `Option<Struct>` or `Result<Struct, E>` whose scalar field expressions
    /// are folded to `u64`.
    WrappedCompositeStruct(String),
}

impl RetShape {
    fn projected_ret(&self) -> ScalarTy {
        match self {
            Self::Scalar(t) => *t,
            Self::OptionOf(ScalarTy::Unit) | Self::ResultOf(ScalarTy::Unit) => ScalarTy::Bool,
            Self::OptionOf(t) | Self::ResultOf(t) => *t,
            Self::TupleOf
            | Self::WrappedTupleOf
            | Self::CompositeStruct(_)
            | Self::WrappedCompositeStruct(_) => ScalarTy::U64,
        }
    }

    fn is_wrapped(&self) -> bool {
        matches!(
            self,
            Self::OptionOf(_)
                | Self::ResultOf(_)
                | Self::WrappedTupleOf
                | Self::WrappedCompositeStruct(_)
        )
    }

    fn is_composite(&self) -> bool {
        matches!(
            self,
            Self::TupleOf
                | Self::WrappedTupleOf
                | Self::CompositeStruct(_)
                | Self::WrappedCompositeStruct(_)
        )
    }

    fn sentinel_expr(&self) -> Expr {
        let lit = self.projected_ret().zero_literal();
        syn::parse_str::<Expr>(lit).unwrap_or_else(|_| syn::parse_quote!(0u64))
    }
}

/// Pure scalar methods supported natively in Lean/probe slices.
const ALLOWED_SCALAR_METHODS: &[&str] = &[
    "max",
    "min",
    "clamp",
    "abs",
    "unsigned_abs",
    "abs_diff",
    "wrapping_add",
    "wrapping_sub",
    "wrapping_mul",
    "wrapping_div",
    "wrapping_rem",
    "wrapping_neg",
    "wrapping_shl",
    "wrapping_shr",
    "saturating_add",
    "saturating_sub",
    "saturating_mul",
    "saturating_div",
    "saturating_neg",
    "checked_add",
    "checked_sub",
    "checked_mul",
    "checked_div",
    "checked_rem",
    "checked_shl",
    "checked_shr",
    "leading_zeros",
    "trailing_zeros",
    "leading_ones",
    "trailing_ones",
    "count_ones",
    "count_zeros",
    "swap_bytes",
    "reverse_bits",
    "rotate_left",
    "rotate_right",
    "is_power_of_two",
    "next_power_of_two",
    "div_ceil",
    "next_multiple_of",
    "isqrt",
    "ilog2",
    "to_le",
    "to_be",
    "from_le",
    "from_be",
    "unwrap_or",
    "is_multiple_of",
    "get",
];

/// Standard Rust zero-arg (or simple) query methods on non-scalar containers /
/// options / handles that return a well-known scalar type and can be projected
/// at L3 isolation boundaries.
pub(super) fn standard_external_query_return(method: &str, arg_count: usize) -> Option<ScalarTy> {
    match (method, arg_count) {
        (
            "len"
            | "capacity"
            | "len_bytes"
            | "byte_len"
            | "allocated_bytes"
            | "used_bytes"
            | "count"
            | "num_elements"
            | "size"
            | "remaining"
            | "bytes_len",
            0,
        ) => Some(ScalarTy::Usize),
        (
            "is_empty"
            | "is_some"
            | "is_none"
            | "is_ok"
            | "is_err"
            | "is_valid"
            | "is_enabled"
            | "is_finite"
            | "is_nan"
            | "is_infinite"
            | "is_ascii"
            | "exists"
            | "is_dir"
            | "is_file",
            0,
        ) => Some(ScalarTy::Bool),
        ("contains" | "contains_key" | "starts_with" | "ends_with", 1) => Some(ScalarTy::Bool),
        _ => None,
    }
}

/// Merged view of file-local + workspace-wide type definitions.
pub(super) struct ResolvedContext<'a> {
    file_ctx: &'a FileContext,
    pub(super) repo_idx: &'a RepoTypeIndex,
    crate_name: &'a str,
}

impl<'a> ResolvedContext<'a> {
    pub(super) fn unit_enum(&self, name: &str) -> Option<&'a PureUnitEnum> {
        self.file_ctx
            .unit_enums
            .get(name)
            .or_else(|| self.repo_idx.unit_enums.get(name))
    }

    pub(super) fn is_unit_enum(&self, name: &str) -> bool {
        self.unit_enum(name).is_some()
    }

    pub(super) fn struct_map(&self, name: &str) -> Option<&'a StructFieldMap> {
        self.file_ctx
            .structs
            .get(name)
            .or_else(|| self.repo_idx.structs.get(name))
    }

    pub(super) fn adt_enum(&self, name: &str) -> Option<&'a AdtEnumInfo> {
        self.file_ctx
            .adt_enums
            .get(name)
            .or_else(|| self.repo_idx.adt_enums.get(name))
    }

    pub(super) fn parse_scalar(&self, ty: &syn::Type) -> Option<ScalarTy> {
        let base = unwrap_transparent_wrapper(ty);
        if let Some(s) = parse_scalar_type(base, &self.file_ctx.unit_enums)
            .or_else(|| parse_scalar_type(base, &self.repo_idx.unit_enums))
        {
            return Some(s);
        }
        if let syn::Type::Path(tp) = base
            && tp.qself.is_none()
            && let Some(seg) = tp.path.segments.last()
            && matches!(seg.arguments, syn::PathArguments::None)
        {
            let ident = seg.ident.to_string();
            if let Some(&s) = self
                .file_ctx
                .type_aliases
                .get(&ident)
                .or_else(|| self.repo_idx.type_aliases.get(&ident))
                .or_else(|| self.file_ctx.newtype_scalars.get(&ident))
                .or_else(|| self.repo_idx.newtype_scalars.get(&ident))
            {
                return Some(s);
            }
        }
        parse_eco_scalar_type(base)
    }

    pub(super) fn is_nonzero_newtype(&self, ty: &syn::Type) -> bool {
        let base = unwrap_transparent_wrapper(ty);
        if let syn::Type::Path(tp) = base
            && tp.qself.is_none()
            && let Some(seg) = tp.path.segments.last()
            && matches!(seg.arguments, syn::PathArguments::None)
        {
            let ident = seg.ident.to_string();
            return self.file_ctx.newtype_nonzeros.contains(&ident)
                || self.repo_idx.newtype_nonzeros.contains(&ident);
        }
        false
    }

    pub(super) fn parse_scalar_or_ref(&self, ty: &syn::Type) -> Option<(ScalarTy, bool, bool)> {
        let ref_mut = matches!(ty, syn::Type::Reference(r) if r.mutability.is_some());
        let base = unwrap_transparent_wrapper(ty);
        if let Some(nz) = parse_nonzero_scalar_type(base) {
            return Some((nz, ref_mut, true));
        }
        if let Some(s) = self.parse_scalar(base) {
            return Some((s, ref_mut, self.is_nonzero_newtype(base)));
        }
        None
    }

    pub(super) fn parse_slice_elem(&self, ty: &syn::Type) -> Option<ScalarTy> {
        parse_slice_elem_scalar_type(ty, &self.file_ctx.unit_enums)
            .or_else(|| parse_slice_elem_scalar_type(ty, &self.repo_idx.unit_enums))
    }

    /// Return the variant count if `ty` (or `&ty`) names a known unit enum.
    pub(super) fn unit_enum_variant_count(&self, ty: &syn::Type) -> Option<usize> {
        let base = match ty {
            syn::Type::Reference(r) => &*r.elem,
            other => other,
        };
        let syn::Type::Path(tp) = base else {
            return None;
        };
        if tp.qself.is_some() {
            return None;
        }
        let name = tp.path.segments.last()?.ident.to_string();
        self.unit_enum(&name).map(|e| e.variants.len())
    }

    /// Return the unit-enum variant count of a resolved field chain, if the leaf field is a unit enum.
    pub(super) fn field_chain_enum_count(&self, root_type: &str, fields: &[String]) -> Option<usize> {
        let mut cur_ty = root_type;
        for (idx, fname) in fields.iter().enumerate() {
            let smap = self.struct_map(cur_ty)?;
            let raw = smap.field_type_names.get(fname)?;
            if idx + 1 == fields.len() {
                return self.unit_enum(raw).map(|e| e.variants.len());
            }
            cur_ty = raw.as_str();
        }
        None
    }

    /// Check whether a resolved field chain ends at a `NonZero*` field.
    pub(super) fn field_chain_is_nonzero(&self, root_type: &str, fields: &[String]) -> bool {
        let mut cur_ty = root_type;
        for (idx, fname) in fields.iter().enumerate() {
            let Some(smap) = self.struct_map(cur_ty) else {
                return false;
            };
            if idx + 1 == fields.len() {
                return smap.nonzero_fields.contains_key(fname);
            }
            let Some(next) = smap.field_type_names.get(fname) else {
                return false;
            };
            cur_ty = next.as_str();
        }
        false
    }

    pub(super) fn method_return(&self, ty_name: &str, method: &str) -> Option<ScalarTy> {
        let key = (ty_name.to_owned(), method.to_owned());
        self.file_ctx
            .method_returns
            .get(&key)
            .or_else(|| self.repo_idx.method_returns.get(&key))
            .copied()
    }

    pub(super) fn unwrapped_return(
        &self,
        ty_name: Option<&str>,
        fn_name: &str,
    ) -> Option<&'a super::discovery::UnwrappedRetTy> {
        let key = (ty_name.map(str::to_owned), fn_name.to_owned());
        self.repo_idx
            .unwrapped_returns
            .get(&key)
            .or_else(|| self.repo_idx.unwrapped_returns.get(&(None, fn_name.to_owned())))
    }

    pub(super) fn all_consts(&self) -> Vec<&'a PureConst> {
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for c in &self.file_ctx.consts {
            if seen.insert(c.name.as_str()) {
                out.push(c);
            }
        }
        if let Some(crate_consts) = self.repo_idx.crate_consts.get(self.crate_name) {
            for c in crate_consts {
                if seen.insert(c.name.as_str()) {
                    out.push(c);
                }
            }
        }
        out
    }

    /// Resolve a field access chain like `["self", "lm_head", "out_dim"]` or
    /// `["cfg", "hidden_size"]` given the root variable's type name.
    pub(super) fn resolve_field_chain(&self, root_type: &str, fields: &[String]) -> Option<ScalarTy> {
        let mut cur_ty = root_type;
        for (idx, fname) in fields.iter().enumerate() {
            let smap = self.struct_map(cur_ty)?;
            if idx + 1 == fields.len() {
                if let Some(st) = smap.scalar_fields.get(fname).copied() {
                    return Some(st);
                }
                if let Some(raw) = smap.field_type_names.get(fname)
                    && self.is_unit_enum(raw)
                {
                    return Some(ScalarTy::U32);
                }
                return None;
            }
            cur_ty = smap.field_type_names.get(fname)?.as_str();
        }
        None
    }

    /// Resolve the struct type name of a receiver chain like `["self", "buf"]`
    /// -> `"MetalBuffer"`.
    pub(super) fn resolve_chain_type_name(&self, root_type: &str, fields: &[String]) -> Option<&'a str> {
        let mut cur_ty: Option<&'a str> = None;
        let mut current = root_type;
        for fname in fields {
            let smap = self.struct_map(current)?;
            let next = smap.field_type_names.get(fname)?.as_str();
            cur_ty = Some(next);
            current = next;
        }
        cur_ty
    }
}

/// Extract a dotted field chain from an expression: `self.a.b` -> `("self", ["a", "b"])`.
pub(super) fn extract_field_chain(expr: &Expr) -> Option<(String, Vec<String>)> {
    match expr {
        Expr::Path(ep) if ep.qself.is_none() && ep.path.segments.len() == 1 => {
            Some((ep.path.segments[0].ident.to_string(), Vec::new()))
        }
        Expr::Field(ef) => {
            let syn::Member::Named(ident) = &ef.member else {
                return None;
            };
            let (root, mut chain) = extract_field_chain(&ef.base)?;
            chain.push(ident.to_string());
            Some((root, chain))
        }
        _ => None,
    }
}

/// Extract base type ident from a parameter type (`&TextConfig`, `Arc<AppState>`,
/// `State<AppConfig>`, `Json<CreateReq>` -> `Some("TextConfig")` / `Some("AppState")`).
pub(super) fn param_struct_ident(ty: &syn::Type) -> Option<String> {
    let base = unwrap_transparent_wrapper(ty);
    match base {
        syn::Type::Path(tp) if tp.qself.is_none() => {
            let seg = tp.path.segments.last()?;
            Some(seg.ident.to_string())
        }
        syn::Type::Reference(r) => param_struct_ident(&r.elem),
        _ => None,
    }
}

fn is_container_or_ref_param(ty: &syn::Type) -> bool {
    match ty {
        syn::Type::Reference(_) | syn::Type::Slice(_) => true,
        syn::Type::Path(tp) if tp.qself.is_none() => tp.path.segments.last().is_some_and(|s| {
            matches!(
                s.ident.to_string().as_str(),
                "String" | "Vec" | "Option" | "HashMap" | "BTreeMap" | "HashSet" | "BTreeSet" | "VecDeque" | "PathBuf"
            )
        }),
        _ => false,
    }
}

fn contains_float_type(ty: &syn::Type) -> bool {
    let s = quote!(#ty).to_string();
    s.split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|tok| matches!(tok, "f16" | "f32" | "f64" | "f128"))
}

fn classify_return_type(
    ret: &ReturnType,
    impl_type: Option<&str>,
    rctx: &ResolvedContext<'_>,
) -> Result<RetShape, ExclusionReason> {
    let ty = match ret {
        ReturnType::Default => return Ok(RetShape::Scalar(ScalarTy::Unit)),
        ReturnType::Type(_, ty) => ty.as_ref(),
    };
    if contains_float_type(ty) {
        return Err(ExclusionReason::FloatArithmetic);
    }
    if let Some(s) = rctx.parse_scalar(ty) {
        return Ok(RetShape::Scalar(s));
    }
    if let syn::Type::Tuple(tup) = ty
        && !tup.elems.is_empty()
        && tup.elems.iter().all(|e| rctx.parse_scalar(e).is_some())
    {
        return Ok(RetShape::TupleOf);
    }
    if let syn::Type::Path(tp) = ty
        && tp.qself.is_none()
        && let Some(seg) = tp.path.segments.last()
    {
        let name = seg.ident.to_string();
        if (name == "Option" || name == "Result")
            && let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
            && let Some(syn::GenericArgument::Type(inner_ty)) = ab.args.first()
        {
            if contains_float_type(inner_ty) {
                return Err(ExclusionReason::FloatArithmetic);
            }
            if let Some(inner) = rctx.parse_scalar(inner_ty) {
                return Ok(if name == "Option" {
                    RetShape::OptionOf(inner)
                } else {
                    RetShape::ResultOf(inner)
                });
            }
            if let syn::Type::Tuple(tup) = inner_ty
                && !tup.elems.is_empty()
                && tup.elems.iter().all(|e| rctx.parse_scalar(e).is_some())
            {
                return Ok(RetShape::WrappedTupleOf);
            }
            if let Some(sname) = resolve_struct_ret_name(inner_ty, impl_type, rctx) {
                return Ok(RetShape::WrappedCompositeStruct(sname));
            }
        }
        if let Some(sname) = resolve_struct_ret_name(ty, impl_type, rctx) {
            return Ok(RetShape::CompositeStruct(sname));
        }
    }
    Err(ExclusionReason::NonScalarSignature)
}

fn resolve_struct_ret_name(
    ty: &syn::Type,
    impl_type: Option<&str>,
    rctx: &ResolvedContext<'_>,
) -> Option<String> {
    let syn::Type::Path(tp) = ty else {
        return None;
    };
    if tp.qself.is_some() {
        return None;
    }
    let seg = tp.path.segments.last()?;
    let ident = seg.ident.to_string();
    let resolved = if ident == "Self" {
        impl_type?.to_owned()
    } else {
        ident
    };
    let smap = rctx.struct_map(&resolved)?;
    if smap.scalar_fields.is_empty() {
        return None;
    }
    Some(resolved)
}

/// Pure same-file helper function eligible for AST inlining (eliminates `Call`
/// terminators so Lean 4 `AutoProve` discharges callers automatically).
#[derive(Clone, Debug)]
pub(super) struct InlinableHelper {
    pub(super) params: Vec<String>,
    pub(super) block: syn::Block,
    pub(super) used_consts: Vec<String>,
}

/// Pure scalar explicit parameter retained directly in the isolated signature.
#[derive(Clone, Debug)]
struct ScalarParamSpec {
    name: String,
    ty: ScalarTy,
    is_mut: bool,
    is_nonzero: bool,
    enum_variant_count: Option<usize>,
}

/// One projected external scalar expression (e.g. `self.buf.len_bytes()` -> `__ext_0: usize`).
#[derive(Clone, Debug)]
pub(super) struct ExternalQueryProjection {
    pub(super) param_name: String,
    pub(super) display_name: String,
    pub(super) ty: ScalarTy,
}

/// Recognize `a.checked_add(b)` / `a.checked_sub(b)` wrapped in `?`, `.ok_or(...)`,
/// `.ok_or_else(...)`, `.is_none_or(|v| ...)`, or `.is_some_and(|v| ...)`.
pub(super) enum CheckedPattern<'a> {
    TryChecked {
        op: &'static str,
        lhs: &'a Expr,
        rhs: &'a Expr,
    },
    PredChecked {
        op: &'static str,
        lhs: &'a Expr,
        rhs: &'a Expr,
        pred_kind: &'static str, // "is_none_or" | "is_some_and"
        binding: String,
        body: &'a Expr,
    },
}

pub(super) fn match_checked_try(expr: &Expr) -> Option<CheckedPattern<'_>> {
    let Expr::Try(t) = expr else {
        return None;
    };
    let inner = t.expr.as_ref();
    // Case A: `lhs.checked_add(rhs)?`
    if let Expr::MethodCall(mc) = inner {
        let m = mc.method.to_string();
        if matches!(m.as_str(), "checked_add" | "checked_sub" | "checked_mul" | "checked_div")
            && mc.args.len() == 1
        {
            let op = match m.as_str() {
                "checked_add" => "checked_add",
                "checked_sub" => "checked_sub",
                "checked_mul" => "checked_mul",
                _ => "checked_div",
            };
            return Some(CheckedPattern::TryChecked {
                op,
                lhs: &mc.receiver,
                rhs: &mc.args[0],
            });
        }
        // Case B: `lhs.checked_{add,sub,mul,div}(rhs).ok_or(...)?` or `.ok_or_else(|| ...)?`
        if (m == "ok_or" || m == "ok_or_else")
            && let Expr::MethodCall(inner_mc) = mc.receiver.as_ref()
        {
            let im = inner_mc.method.to_string();
            if matches!(
                im.as_str(),
                "checked_add" | "checked_sub" | "checked_mul" | "checked_div"
            ) && inner_mc.args.len() == 1
            {
                let op = match im.as_str() {
                    "checked_add" => "checked_add",
                    "checked_sub" => "checked_sub",
                    "checked_mul" => "checked_mul",
                    _ => "checked_div",
                };
                return Some(CheckedPattern::TryChecked {
                    op,
                    lhs: &inner_mc.receiver,
                    rhs: &inner_mc.args[0],
                });
            }
        }
    }
    None
}

pub(super) fn match_checked_pred(expr: &Expr) -> Option<CheckedPattern<'_>> {
    let Expr::MethodCall(mc) = expr else {
        return None;
    };
    let m = mc.method.to_string();
    let pred_kind = match m.as_str() {
        "is_none_or" => "is_none_or",
        "is_some_and" => "is_some_and",
        _ => return None,
    };
    if mc.args.len() != 1 {
        return None;
    }
    let Expr::Closure(cl) = &mc.args[0] else {
        return None;
    };
    if cl.inputs.len() != 1 {
        return None;
    }
    let binding = match &cl.inputs[0] {
        Pat::Ident(pi) => pi.ident.to_string(),
        _ => return None,
    };
    let Expr::MethodCall(inner_mc) = mc.receiver.as_ref() else {
        return None;
    };
    let im = inner_mc.method.to_string();
    if matches!(
        im.as_str(),
        "checked_add" | "checked_sub" | "checked_mul" | "checked_div"
    ) && inner_mc.args.len() == 1
    {
        let op = match im.as_str() {
            "checked_add" => "checked_add",
            "checked_sub" => "checked_sub",
            "checked_mul" => "checked_mul",
            _ => "checked_div",
        };
        return Some(CheckedPattern::PredChecked {
            op,
            lhs: &inner_mc.receiver,
            rhs: &inner_mc.args[0],
            pred_kind,
            binding,
            body: &cl.body,
        });
    }
    None
}

/// Parse `matches!(expr, pat)` macro tokens into `(expr, pat)`.
pub(super) fn parse_matches_macro(mac: &syn::Macro) -> Option<(Expr, Pat)> {
    struct MatchesInput {
        expr: Expr,
        pat: Pat,
    }
    impl syn::parse::Parse for MatchesInput {
        fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
            let expr: Expr = input.parse()?;
            let _comma: syn::Token![,] = input.parse()?;
            let pat: Pat = Pat::parse_multi_with_leading_vert(input)?;
            if !input.is_empty() {
                return Err(input.error("matches! guard not supported"));
            }
            Ok(Self { expr, pat })
        }
    }
    let parsed: MatchesInput = syn::parse2(mac.tokens.clone()).ok()?;
    Some((parsed.expr, parsed.pat))
}

struct BodyInspector<'a> {
    rctx: &'a ResolvedContext<'a>,
    impl_type: Option<&'a str>,
    ret_shape: &'a RetShape,
    inlinable_helpers: &'a BTreeMap<String, InlinableHelper>,
    struct_params: &'a BTreeMap<String, String>,
    opaque_params: &'a BTreeSet<String>,
    /// Projected field chains `(root, chain) -> ScalarTy` (for `self.*` and struct params).
    projected_fields: BTreeMap<(String, Vec<String>), ScalarTy>,
    /// Projected external scalar queries `canonical_key -> ExternalQueryProjection`.
    ext_queries: BTreeMap<String, ExternalQueryProjection>,
    used_helpers: BTreeSet<String>,
    used_l3: bool,
    saw_meaningful_scalar_work: bool,
    rejection: Option<(ExclusionReason, String)>,
}

impl<'a> BodyInspector<'a> {
    fn reject(&mut self, reason: ExclusionReason, detail: impl Into<String>) {
        if self.rejection.is_none() {
            self.rejection = Some((reason, detail.into()));
        }
    }

    fn record_ext_query(&mut self, expr: &Expr, ty: ScalarTy) {
        let key = canonical_expr_key(expr);
        self.used_l3 = true;
        if !self.ext_queries.contains_key(&key) {
            let idx = self.ext_queries.len();
            self.ext_queries.insert(
                key.clone(),
                ExternalQueryProjection {
                    param_name: format!("__ext_{idx}"),
                    display_name: humanize_expr_key(expr),
                    ty,
                },
            );
        }
    }

    /// Try to interpret `mc` as an L3 external scalar query (e.g. `self.buf.len_bytes()`,
    /// `self.items.is_empty()`, `s.len()`, `self.mtp.is_some()`).
    fn try_project_ext_method(&mut self, mc: &syn::ExprMethodCall) -> Option<ScalarTy> {
        let mname = mc.method.to_string();
        // Do NOT project methods called directly on pure scalar values (like `val.max(16)`).
        if ALLOWED_SCALAR_METHODS.contains(&mname.as_str()) {
            return None;
        }
        // Check if receiver is a field chain rooted at `self`, a struct param, or an opaque param.
        if let Some((root, chain)) = extract_field_chain(&mc.receiver) {
            let is_known_root = root == "self"
                || self.struct_params.contains_key(&root)
                || self.opaque_params.contains(&root);
            if !is_known_root {
                return None;
            }
            // If `chain` already resolves to a pure scalar field, do not treat as external query.
            if let Some(root_ty) = self.root_type_name(&root) {
                if !chain.is_empty() && self.rctx.resolve_field_chain(root_ty, &chain).is_some() {
                    return None;
                }
                // Check workspace-wide inherent scalar method return type first!
                if let Some(recv_ty) = if chain.is_empty() {
                    Some(root_ty)
                } else {
                    self.rctx.resolve_chain_type_name(root_ty, &chain)
                } && let Some(ret_ty) = self.rctx.method_return(recv_ty, &mname)
                {
                    return Some(ret_ty);
                }
            }
            // Fall back to standard Rust scalar query methods (`len`, `is_empty`, `is_some`, ...).
            if let Some(ret_ty) = standard_external_query_return(&mname, mc.args.len()) {
                return Some(ret_ty);
            }
        }
        None
    }

    fn root_type_name(&self, root: &str) -> Option<&str> {
        if root == "self" {
            self.impl_type
        } else {
            self.struct_params.get(root).map(String::as_str)
        }
    }

    fn inspect_composite_return_expr(&mut self, expr: &Expr) -> bool {
        match expr {
            Expr::Call(call) => {
                if let Expr::Path(ep) = call.func.as_ref()
                    && let Some(last) = ep.path.segments.last()
                {
                    let name = last.ident.to_string();
                    if self.ret_shape.is_wrapped() && name == "Err" {
                        return true;
                    }
                    if self.ret_shape.is_wrapped()
                        && (name == "Ok" || name == "Some")
                        && call.args.len() == 1
                    {
                        return self.inspect_composite_return_expr(&call.args[0]);
                    }
                }
                false
            }
            Expr::Path(ep) if self.ret_shape.is_wrapped() && ep.path.is_ident("None") => true,
            Expr::Tuple(tup)
                if matches!(self.ret_shape, RetShape::TupleOf | RetShape::WrappedTupleOf) =>
            {
                for elem in &tup.elems {
                    self.visit_expr(elem);
                }
                self.saw_meaningful_scalar_work = true;
                true
            }
            Expr::Struct(es)
                if matches!(
                    self.ret_shape,
                    RetShape::CompositeStruct(_) | RetShape::WrappedCompositeStruct(_)
                ) =>
            {
                let target_struct = match self.ret_shape {
                    RetShape::CompositeStruct(s) | RetShape::WrappedCompositeStruct(s) => {
                        s.as_str()
                    }
                    _ => "",
                };
                let smap = self.rctx.struct_map(target_struct);
                let mut kept_any = false;
                for field in &es.fields {
                    let syn::Member::Named(fname) = &field.member else {
                        continue;
                    };
                    let fstr = fname.to_string();
                    let is_scalar_field = smap.is_some_and(|m| {
                        m.scalar_fields.contains_key(&fstr)
                            || m.field_type_names
                                .get(&fstr)
                                .is_some_and(|t| self.rctx.is_unit_enum(t))
                    });
                    if is_scalar_field {
                        self.visit_expr(&field.expr);
                        kept_any = true;
                        self.saw_meaningful_scalar_work = true;
                    }
                    // Non-scalar fields (e.g. `raw: self.raw.clone()`) are cleanly
                    // projected out at the L3 return boundary!
                }
                kept_any
            }
            Expr::If(eif) => {
                self.visit_expr(&eif.cond);
                self.saw_meaningful_scalar_work = true;
                self.inspect_composite_block(&eif.then_branch)
                    && eif
                        .else_branch
                        .as_ref()
                        .is_some_and(|(_, e)| self.inspect_composite_return_expr(e))
            }
            Expr::Block(eb) => self.inspect_composite_block(&eb.block),
            Expr::Match(em) => {
                self.visit_expr(&em.expr);
                self.saw_meaningful_scalar_work = true;
                em.arms
                    .iter()
                    .all(|arm| self.inspect_composite_return_expr(&arm.body))
            }
            _ => false,
        }
    }

    fn inspect_composite_block(&mut self, block: &syn::Block) -> bool {
        let len = block.stmts.len();
        for (idx, stmt) in block.stmts.iter().enumerate() {
            if idx + 1 == len
                && let Stmt::Expr(expr, None) = stmt
            {
                return self.inspect_composite_return_expr(expr);
            }
            self.visit_stmt(stmt);
            if self.rejection.is_some() {
                return false;
            }
        }
        false
    }
}

impl<'ast> Visit<'ast> for BodyInspector<'_> {
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if self.rejection.is_some() {
            return;
        }
        match expr {
            Expr::Unsafe(_) => {
                self.reject(ExclusionReason::UnsafeCode, "body contains unsafe block");
                return;
            }
            Expr::Async(_) | Expr::Await(_) => {
                self.reject(ExclusionReason::AsyncFn, "body contains async/await");
                return;
            }
            Expr::Binary(_) | Expr::If(_) | Expr::Match(_) => {
                self.saw_meaningful_scalar_work = true;
            }
            Expr::Lit(l) => {
                if matches!(l.lit, syn::Lit::Float(_)) {
                    self.reject(
                        ExclusionReason::FloatArithmetic,
                        "body uses floating-point literal",
                    );
                    return;
                }
                if matches!(
                    l.lit,
                    syn::Lit::Str(_) | syn::Lit::ByteStr(_) | syn::Lit::CStr(_)
                ) {
                    self.reject(
                        ExclusionReason::ExternalDepCall,
                        "body uses string/byte-slice literal outside stripped error branch",
                    );
                    return;
                }
            }
            Expr::Cast(c) => {
                if contains_float_type(&c.ty) {
                    self.reject(ExclusionReason::FloatArithmetic, "body casts to/from float");
                    return;
                }
                if self.rctx.parse_scalar(&c.ty).is_none() {
                    let cast_ty = &c.ty;
                    self.reject(
                        ExclusionReason::NonScalarSignature,
                        format!("non-scalar cast target `{}`", quote!(#cast_ty)),
                    );
                    return;
                }
            }
            Expr::Closure(_) => {
                self.reject(
                    ExclusionReason::UnsupportedControlOrMacro,
                    "body contains closure",
                );
                return;
            }
            Expr::Loop(_) | Expr::While(_) | Expr::ForLoop(_) => {
                self.reject(
                    ExclusionReason::UnsupportedControlOrMacro,
                    "body contains loop (requires manual loop invariant)",
                );
                return;
            }
            Expr::Macro(m) => {
                let mname = m
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                if mname == "matches"
                    && let Some((target_expr, _pat)) = parse_matches_macro(&m.mac)
                {
                    self.visit_expr(&target_expr);
                    self.saw_meaningful_scalar_work = true;
                    return;
                }
                self.reject(
                    ExclusionReason::UnsupportedControlOrMacro,
                    format!("body invokes macro `{mname}!`"),
                );
                return;
            }
            Expr::Return(eret) => {
                if self.ret_shape.is_composite() {
                    if let Some(val) = &eret.expr {
                        if !self.inspect_composite_return_expr(val) {
                            self.reject(
                                ExclusionReason::NonScalarSignature,
                                "return expression is not a projectable composite/error value",
                            );
                        }
                    } else {
                        self.reject(
                            ExclusionReason::NonScalarSignature,
                            "bare return in composite-return function",
                        );
                    }
                    return;
                }
            }
            Expr::Field(_) => {
                if let Some((root, chain)) = extract_field_chain(expr)
                    && !chain.is_empty()
                    && let Some(root_ty) = self.root_type_name(&root)
                {
                    if let Some(st) = self.rctx.resolve_field_chain(root_ty, &chain) {
                        if root != "self" || chain.len() > 1 {
                            self.used_l3 = true;
                        }
                        self.projected_fields.insert((root, chain), st);
                        return;
                    }
                    self.reject(
                        ExclusionReason::ExternalFieldOrMethod,
                        format!(
                            "{root}.{} is not a pure scalar field on {root_ty}",
                            chain.join(".")
                        ),
                    );
                    return;
                }
                self.reject(
                    ExclusionReason::ExternalFieldOrMethod,
                    format!("non-scalar field access `{}`", quote!(#expr)),
                );
                return;
            }
            Expr::Path(ep) => {
                if ep.path.is_ident("self") {
                    let is_unit_enum = self
                        .impl_type
                        .is_some_and(|t| self.rctx.is_unit_enum(t));
                    if !is_unit_enum {
                        self.reject(
                            ExclusionReason::ExternalFieldOrMethod,
                            "uses bare `self` value (cannot project to pure fields)",
                        );
                        return;
                    }
                } else if ep.qself.is_none()
                    && ep.path.segments.len() == 1
                {
                    let ident = ep.path.segments[0].ident.to_string();
                    if self.struct_params.contains_key(&ident)
                        || self.opaque_params.contains(&ident)
                    {
                        self.reject(
                            ExclusionReason::NonScalarSignature,
                            format!("uses non-scalar parameter `{ident}` as a whole value"),
                        );
                        return;
                    }
                }
            }
            Expr::Call(call) => {
                if let Expr::Path(ep) = call.func.as_ref() {
                    let segs: Vec<String> = ep
                        .path
                        .segments
                        .iter()
                        .map(|s| s.ident.to_string())
                        .collect();
                    let last = segs.last().map(String::as_str).unwrap_or("");
                    if self.ret_shape.is_wrapped() && last == "Err" {
                        return;
                    }
                    if self.ret_shape.is_wrapped() && (last == "Ok" || last == "Some") {
                        for arg in &call.args {
                            self.visit_expr(arg);
                        }
                        return;
                    }
                    // Same-file or cross-file pure helper inlining (`align_up(...)`, `Self::foo(...)`, `mod::helper(...)`).
                    let helper_key = resolve_helper_key(&segs, self.impl_type, self.inlinable_helpers);
                    if let Some(hk) = helper_key {
                        self.used_helpers.insert(hk);
                        self.saw_meaningful_scalar_work = true;
                        for arg in &call.args {
                            self.visit_expr(arg);
                        }
                        return;
                    }
                    self.reject(
                        ExclusionReason::ExternalDepCall,
                        format!("calls external/non-pure function `{}`", segs.join("::")),
                    );
                    return;
                }
                self.reject(ExclusionReason::ExternalDepCall, "indirect function call");
                return;
            }
            Expr::Try(_) => {
                if !self.ret_shape.is_wrapped() {
                    self.reject(
                        ExclusionReason::UnsupportedControlOrMacro,
                        "uses `?` in non-Option/Result function",
                    );
                    return;
                }
                if let Some(CheckedPattern::TryChecked { lhs, rhs, .. }) = match_checked_try(expr) {
                    self.saw_meaningful_scalar_work = true;
                    self.visit_expr(lhs);
                    self.visit_expr(rhs);
                    return;
                }
                self.reject(
                    ExclusionReason::ExternalDepCall,
                    "uses `?` on non-checked-scalar expression",
                );
                return;
            }
            Expr::MethodCall(mc) => {
                // 1. Checked arithmetic predicate combinator: `a.checked_add(b).is_none_or(|v| cond)`
                if let Some(CheckedPattern::PredChecked { lhs, rhs, body, .. }) =
                    match_checked_pred(expr)
                {
                    self.saw_meaningful_scalar_work = true;
                    self.visit_expr(lhs);
                    self.visit_expr(rhs);
                    self.visit_expr(body);
                    return;
                }
                // 2. L3 external scalar query projection (`self.buf.len_bytes()`, `s.is_empty()`, ...)
                if let Some(proj_ty) = self.try_project_ext_method(mc) {
                    self.record_ext_query(expr, proj_ty);
                    return;
                }
                let mname = mc.method.to_string();
                if let Expr::Path(ep) = mc.receiver.as_ref()
                    && ep.path.is_ident("self")
                {
                    self.reject(
                        ExclusionReason::ExternalFieldOrMethod,
                        format!("calls method `self.{mname}(...)`"),
                    );
                    return;
                }
                if !ALLOWED_SCALAR_METHODS.contains(&mname.as_str()) {
                    self.reject(
                        ExclusionReason::ExternalDepCall,
                        format!("calls non-scalar method `.{mname}(...)`"),
                    );
                    return;
                }
                self.saw_meaningful_scalar_work = true;
            }
            Expr::Struct(_)
            | Expr::Array(_)
            | Expr::Repeat(_)
            | Expr::Index(_)
            | Expr::Reference(_) => {
                self.reject(
                    ExclusionReason::NonScalarSignature,
                    "uses aggregate/reference/indexing expression",
                );
                return;
            }
            _ => {}
        }
        visit::visit_expr(self, expr);
    }
}

pub(super) fn canonical_expr_key(expr: &Expr) -> String {
    quote!(#expr)
        .to_string()
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect()
}

pub(super) fn humanize_expr_key(expr: &Expr) -> String {
    quote!(#expr)
        .to_string()
        .replace(" . ", ".")
        .replace(" ( ", "(")
        .replace(" )", ")")
        .replace("( ", "(")
}

/// Exact Rust identifier-boundary match (never matches substrings like `_` or `a`
/// inside `__anneal_1_foo` or `align_up`).
pub(super) fn source_contains_ident(src: &str, ident: &str) -> bool {
    if ident.is_empty() || ident == "_" {
        return false;
    }
    src.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|tok| tok == ident)
}

/// Strip a Rust `r#` raw-identifier prefix and replace any non-identifier
/// character so the result is always safe inside a compound synthetic name.
pub(super) fn sanitize_ident_part(s: &str) -> String {
    let stripped = s.strip_prefix("r#").unwrap_or(s);
    let mut out = String::with_capacity(stripped.len());
    for c in stripped.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            out.push(c);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        out.push('_');
    }
    out
}

/// Construct a `syn::Ident` without ever panicking on Rust raw identifiers
/// (`r#type`, `r#continue`, `r#match`) or unexpected characters.
pub(super) fn safe_syn_ident(name: &str) -> syn::Ident {
    let span = proc_macro2::Span::call_site();
    if let Some(raw) = name.strip_prefix("r#") {
        let clean = sanitize_ident_part(raw);
        if !matches!(clean.as_str(), "crate" | "self" | "super" | "Self" | "_")
            && !clean.starts_with(|c: char| c.is_ascii_digit())
        {
            return syn::Ident::new_raw(&clean, span);
        }
    }
    let clean = sanitize_ident_part(name);
    if clean.starts_with(|c: char| c.is_ascii_digit()) || clean == "_" {
        return syn::Ident::new(&format!("_v_{clean}"), span);
    }
    syn::Ident::new(&clean, span)
}

pub(super) fn projected_field_ident(root: &str, chain: &[String]) -> String {
    let parts: Vec<String> = chain.iter().map(|c| sanitize_ident_part(c)).collect();
    if root == "self" {
        format!("__self_{}", parts.join("_"))
    } else {
        format!("__p_{}_{}", sanitize_ident_part(root), parts.join("_"))
    }
}

/// AST rewriter that emits either Lean 4 Profile v1 (`lean_mode = true`) or
/// `-C overflow-checks=yes` prober (`lean_mode = false`) slices.
struct SliceRewriter<'a> {
    rctx: &'a ResolvedContext<'a>,
    impl_type: Option<&'a str>,
    ret_shape: &'a RetShape,
    inlinable_helpers: &'a BTreeMap<String, InlinableHelper>,
    ext_queries: &'a BTreeMap<String, ExternalQueryProjection>,
    lean_mode: bool,
    used_unit_enums: BTreeSet<String>,
    used_assoc_consts: BTreeSet<String>,
    used_inlined_helpers: BTreeSet<String>,
}

impl SliceRewriter<'_> {
    fn enum_const_ident(enum_name: &str, variant: &str) -> syn::Ident {
        safe_syn_ident(&format!(
            "__ANNEAL_ENUM_{}_{}",
            sanitize_ident_part(enum_name),
            sanitize_ident_part(variant)
        ))
    }

    fn assoc_const_ident(ty_name: &str, const_name: &str) -> syn::Ident {
        safe_syn_ident(&format!(
            "__ANNEAL_ASSOC_{}_{}",
            sanitize_ident_part(ty_name),
            sanitize_ident_part(const_name)
        ))
    }

    fn fold_scalar_exprs_to_u64(exprs: Vec<Expr>) -> Expr {
        let mut iter = exprs.into_iter();
        let Some(first) = iter.next() else {
            return syn::parse_quote!(0u64);
        };
        let mut acc: Expr = syn::parse_quote!(((#first) as u64));
        for e in iter {
            acc = syn::parse_quote!((#acc ^ ((#e) as u64)));
        }
        acc
    }

    fn rewrite_composite_value_expr(&mut self, expr: &mut Expr) {
        match expr {
            Expr::Call(call) => {
                if let Expr::Path(ep) = call.func.as_ref()
                    && let Some(last) = ep.path.segments.last()
                {
                    let name = last.ident.to_string();
                    if self.ret_shape.is_wrapped() && name == "Err" {
                        *expr = self.ret_shape.sentinel_expr();
                        return;
                    }
                    if self.ret_shape.is_wrapped()
                        && (name == "Ok" || name == "Some")
                        && let Some(inner) = call.args.first()
                    {
                        let mut cloned = inner.clone();
                        self.rewrite_composite_value_expr(&mut cloned);
                        *expr = cloned;
                    }
                }
            }
            Expr::Path(ep) if self.ret_shape.is_wrapped() && ep.path.is_ident("None") => {
                *expr = self.ret_shape.sentinel_expr();
            }
            Expr::Tuple(tup) => {
                let mut elems = Vec::new();
                for e in &tup.elems {
                    let mut c = e.clone();
                    self.visit_expr_mut(&mut c);
                    elems.push(c);
                }
                *expr = Self::fold_scalar_exprs_to_u64(elems);
            }
            Expr::Struct(es) => {
                let target_struct = match self.ret_shape {
                    RetShape::CompositeStruct(s) | RetShape::WrappedCompositeStruct(s) => {
                        s.as_str()
                    }
                    _ => "",
                };
                let smap = self.rctx.struct_map(target_struct);
                let mut kept = Vec::new();
                for field in &es.fields {
                    let syn::Member::Named(fname) = &field.member else {
                        continue;
                    };
                    let fstr = fname.to_string();
                    let is_scalar = smap.is_some_and(|m| {
                        m.scalar_fields.contains_key(&fstr)
                            || m.field_type_names
                                .get(&fstr)
                                .is_some_and(|t| self.rctx.is_unit_enum(t))
                    });
                    if is_scalar {
                        let mut c = field.expr.clone();
                        self.visit_expr_mut(&mut c);
                        kept.push(c);
                    }
                }
                *expr = Self::fold_scalar_exprs_to_u64(kept);
            }
            Expr::If(eif) => {
                self.visit_expr_mut(&mut eif.cond);
                self.rewrite_tail_block(&mut eif.then_branch);
                if let Some((_, else_expr)) = &mut eif.else_branch {
                    self.rewrite_composite_value_expr(else_expr);
                }
            }
            Expr::Match(em) => {
                self.visit_expr_mut(&mut em.expr);
                for arm in &mut em.arms {
                    self.rewrite_composite_value_expr(&mut arm.body);
                }
            }
            Expr::Block(eb) => {
                self.rewrite_tail_block(&mut eb.block);
            }
            _ => {}
        }
    }

    fn rewrite_wrapped_value_expr(&mut self, expr: &mut Expr) {
        if self.ret_shape.is_composite() {
            self.rewrite_composite_value_expr(expr);
            return;
        }
        if !self.ret_shape.is_wrapped() {
            return;
        }
        match expr {
            Expr::Call(call) => {
                if let Expr::Path(ep) = call.func.as_ref()
                    && let Some(last) = ep.path.segments.last()
                {
                    let name = last.ident.to_string();
                    if name == "Err" {
                        *expr = self.ret_shape.sentinel_expr();
                        return;
                    }
                    if name == "Ok" || name == "Some" {
                        if matches!(
                            self.ret_shape,
                            RetShape::OptionOf(ScalarTy::Unit) | RetShape::ResultOf(ScalarTy::Unit)
                        ) {
                            *expr = syn::parse_quote!(true);
                        } else if let Some(inner) = call.args.first() {
                            let mut inner_clone = inner.clone();
                            self.visit_expr_mut(&mut inner_clone);
                            *expr = inner_clone;
                        }
                    }
                }
            }
            Expr::Path(ep) if ep.path.is_ident("None") => {
                *expr = self.ret_shape.sentinel_expr();
            }
            Expr::If(eif) => {
                self.rewrite_tail_block(&mut eif.then_branch);
                if let Some((_, else_expr)) = &mut eif.else_branch {
                    self.rewrite_wrapped_value_expr(else_expr);
                }
            }
            Expr::Match(em) => {
                for arm in &mut em.arms {
                    self.rewrite_wrapped_value_expr(&mut arm.body);
                }
            }
            Expr::Block(eb) => {
                self.rewrite_tail_block(&mut eb.block);
            }
            _ => {}
        }
    }

    fn rewrite_tail_block(&mut self, block: &mut syn::Block) {
        if let Some(Stmt::Expr(expr, None)) = block.stmts.last_mut() {
            self.rewrite_wrapped_value_expr(expr);
        }
    }
}

fn pat_uses_anneal_enum(pat: &Pat) -> bool {
    quote!(#pat).to_string().contains("__ANNEAL_ENUM_")
}

fn pat_is_wildcard(pat: &Pat) -> bool {
    match pat {
        Pat::Wild(_) => true,
        Pat::Ident(pi) if pi.subpat.is_none() => {
            let s = pi.ident.to_string();
            !s.starts_with("__ANNEAL_ENUM_") && s.chars().next().is_some_and(char::is_lowercase)
        }
        Pat::Or(po) => po.cases.iter().any(pat_is_wildcard),
        _ => false,
    }
}

impl VisitMut for SliceRewriter<'_> {
    fn visit_block_mut(&mut self, block: &mut syn::Block) {
        if self.lean_mode {
            let mut new_stmts = Vec::with_capacity(block.stmts.len());
            for mut stmt in std::mem::take(&mut block.stmts) {
                if let syn::Stmt::Local(loc) = &stmt
                    && let Some(init) = &loc.init
                    && let Some((_, diverge)) = &init.diverge
                    && let syn::Pat::TupleStruct(pts) = &loc.pat
                    && pts.elems.len() == 1
                    && let syn::Pat::Ident(bind_pi) = &pts.elems[0]
                    && let Some(seg) = pts.path.segments.last()
                    && matches!(seg.ident.to_string().as_str(), "Some" | "Ok")
                {
                    // Unwrap `.ok_or(...)` / `.ok_or_else(...)` if present on `let Ok(x) = ...`
                    let mut inner_expr = init.expr.as_ref();
                    if let Expr::MethodCall(mc) = inner_expr
                        && matches!(mc.method.to_string().as_str(), "ok_or" | "ok_or_else")
                    {
                        inner_expr = &mc.receiver;
                    }
                    if let Expr::MethodCall(mc) = inner_expr
                        && mc.args.len() == 1
                        && matches!(
                            mc.method.to_string().as_str(),
                            "checked_add" | "checked_sub" | "checked_mul" | "checked_div"
                        )
                    {
                        let op = mc.method.to_string();
                        let mut lhs = (*mc.receiver).clone();
                        let mut rhs = mc.args[0].clone();
                        let mut div_expr = (**diverge).clone();
                        self.visit_expr_mut(&mut lhs);
                        self.visit_expr_mut(&mut rhs);
                        self.visit_expr_mut(&mut div_expr);
                        let bind_id = &bind_pi.ident;
                        new_stmts.push(syn::parse_quote!(let __le_a = #lhs;));
                        new_stmts.push(syn::parse_quote!(let __le_b = #rhs;));
                        match op.as_str() {
                            "checked_add" => {
                                new_stmts.push(syn::parse_quote!(let #bind_id = __le_a + __le_b;));
                                new_stmts.push(syn::parse_quote!(if #bind_id < __le_a { #div_expr; }));
                            }
                            "checked_sub" => {
                                new_stmts.push(syn::parse_quote!(if __le_a < __le_b { #div_expr; }));
                                new_stmts.push(syn::parse_quote!(let #bind_id = __le_a - __le_b;));
                            }
                            "checked_mul" => {
                                new_stmts.push(syn::parse_quote!(let #bind_id = __le_a * __le_b;));
                                new_stmts.push(syn::parse_quote!(
                                    if __le_b != 0 && (#bind_id / __le_b) != __le_a { #div_expr; }
                                ));
                            }
                            _ => {
                                new_stmts.push(syn::parse_quote!(if __le_b == 0 { #div_expr; }));
                                new_stmts.push(syn::parse_quote!(let #bind_id = __le_a / __le_b;));
                            }
                        }
                        continue;
                    }
                }
                self.visit_stmt_mut(&mut stmt);
                new_stmts.push(stmt);
            }
            block.stmts = new_stmts;
            return;
        }
        visit_mut::visit_block_mut(self, block);
    }

    fn visit_pat_mut(&mut self, pat: &mut Pat) {
        if let Pat::Path(pp) = pat
            && pp.qself.is_none()
            && pp.path.segments.len() == 2
        {
            let first = pp.path.segments[0].ident.to_string();
            let second = pp.path.segments[1].ident.to_string();
            let resolved_enum = if first == "Self" {
                self.impl_type.filter(|t| self.rctx.is_unit_enum(t))
            } else if self.rctx.is_unit_enum(&first) {
                Some(first.as_str())
            } else {
                None
            };
            if let Some(ename) = resolved_enum {
                self.used_unit_enums.insert(ename.to_owned());
                let ident = Self::enum_const_ident(ename, &second);
                *pat = syn::parse_quote!(#ident);
                return;
            }
        }
        visit_mut::visit_pat_mut(self, pat);
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        // 0. L3 external scalar query substitution (`self.buf.len_bytes()` -> `__ext_0`)
        let key = canonical_expr_key(expr);
        if let Some(proj) = self.ext_queries.get(&key) {
            let ident = safe_syn_ident(&proj.param_name);
            *expr = syn::parse_quote!(#ident);
            return;
        }

        // 0b. `matches!(e, pat)` -> `match e { pat => true, _ => false }`
        if let Expr::Macro(m) = expr
            && m.mac
                .path
                .segments
                .last()
                .is_some_and(|s| s.ident == "matches")
            && let Some((mut target, mut pat)) = parse_matches_macro(&m.mac)
        {
            self.visit_expr_mut(&mut target);
            self.visit_pat_mut(&mut pat);
            *expr = syn::parse_quote! {
                match #target {
                    #pat => true,
                    _ => false,
                }
            };
            return;
        }

        // 0c. Deref of scalar ref parameter (`*x` -> `x`) and `NonZero::get()` (`nz.get()` -> `nz`)
        if let Expr::Unary(u) = expr
            && matches!(u.op, syn::UnOp::Deref(_))
            && matches!(u.expr.as_ref(), Expr::Path(_))
        {
            *expr = (*u.expr).clone();
            self.visit_expr_mut(expr);
            return;
        }
        if let Expr::MethodCall(mc) = expr
            && mc.method == "get"
            && mc.args.is_empty()
        {
            let mut recv = (*mc.receiver).clone();
            self.visit_expr_mut(&mut recv);
            *expr = recv;
            return;
        }

        // 1. Field chain projection (`self.a.b` -> `__self_a_b`, `cfg.x` -> `__p_cfg_x`)
        if let Expr::Field(_) = expr
            && let Some((root, chain)) = extract_field_chain(expr)
            && !chain.is_empty()
        {
            let proj = safe_syn_ident(&projected_field_ident(&root, &chain));
            *expr = syn::parse_quote!(#proj);
            return;
        }
        if let Expr::Path(ep) = expr
            && ep.path.is_ident("self")
            && self.impl_type.is_some_and(|t| self.rctx.is_unit_enum(t))
        {
            *expr = syn::parse_quote!(__self_enum);
            return;
        }

        // 2. `return ...` in wrapped or composite functions
        if (self.ret_shape.is_wrapped() || self.ret_shape.is_composite())
            && let Expr::Return(eret) = expr
            && let Some(val) = &mut eret.expr
        {
            self.rewrite_wrapped_value_expr(val);
            self.visit_expr_mut(val);
            return;
        }

        // 3. `a.checked_{add,sub}(b)[.ok_or[_else](...)]?`
        if self.ret_shape.is_wrapped()
            && let Some(CheckedPattern::TryChecked { op, lhs, rhs }) = match_checked_try(expr)
        {
            let mut l = lhs.clone();
            let mut r = rhs.clone();
            self.visit_expr_mut(&mut l);
            self.visit_expr_mut(&mut r);
            let sentinel = self.ret_shape.sentinel_expr();
            if self.lean_mode {
                *expr = match op {
                    "checked_add" => syn::parse_quote! {{
                        let __ca = #l;
                        let __cb = #r;
                        let __cr = __ca + __cb;
                        if __cr < __ca { return #sentinel; }
                        __cr
                    }},
                    "checked_sub" => syn::parse_quote! {{
                        let __ca = #l;
                        let __cb = #r;
                        if __ca < __cb { return #sentinel; }
                        __ca - __cb
                    }},
                    "checked_mul" => syn::parse_quote! {{
                        let __ca = #l;
                        let __cb = #r;
                        let __cr = __ca * __cb;
                        if __cb != 0 && (__cr / __cb) != __ca { return #sentinel; }
                        __cr
                    }},
                    _ => syn::parse_quote! {{
                        let __ca = #l;
                        let __cb = #r;
                        if __cb == 0 { return #sentinel; }
                        __ca / __cb
                    }},
                };
            } else {
                let op_ident = syn::Ident::new(op, proc_macro2::Span::call_site());
                *expr = syn::parse_quote! {
                    match (#l).#op_ident(#r) {
                        ::core::option::Option::Some(__v) => __v,
                        ::core::option::Option::None => return #sentinel,
                    }
                };
            }
            return;
        }

        // 3b. `a.checked_{add,sub}(b).is_none_or(|v| cond)` / `is_some_and(|v| cond)`
        if let Some(CheckedPattern::PredChecked {
            op,
            lhs,
            rhs,
            pred_kind,
            binding,
            body,
        }) = match_checked_pred(expr)
        {
            let mut l = lhs.clone();
            let mut r = rhs.clone();
            let mut b = body.clone();
            self.visit_expr_mut(&mut l);
            self.visit_expr_mut(&mut r);
            self.visit_expr_mut(&mut b);
            let bind_ident = safe_syn_ident(&binding);
            if self.lean_mode {
                let none_val: Expr = if pred_kind == "is_none_or" {
                    syn::parse_quote!(true)
                } else {
                    syn::parse_quote!(false)
                };
                *expr = match op {
                    "checked_add" => syn::parse_quote! {{
                        let __ca = #l;
                        let __cb = #r;
                        let #bind_ident = __ca + __cb;
                        if #bind_ident < __ca { #none_val } else { #b }
                    }},
                    "checked_sub" => syn::parse_quote! {{
                        let __ca = #l;
                        let __cb = #r;
                        if __ca < __cb {
                            #none_val
                        } else {
                            let #bind_ident = __ca - __cb;
                            #b
                        }
                    }},
                    "checked_mul" => syn::parse_quote! {{
                        let __ca = #l;
                        let __cb = #r;
                        let #bind_ident = __ca * __cb;
                        if __cb != 0 && (#bind_ident / __cb) != __ca { #none_val } else { #b }
                    }},
                    _ => syn::parse_quote! {{
                        let __ca = #l;
                        let __cb = #r;
                        if __cb == 0 {
                            #none_val
                        } else {
                            let #bind_ident = __ca / __cb;
                            #b
                        }
                    }},
                };
            } else {
                let op_ident = syn::Ident::new(op, proc_macro2::Span::call_site());
                let pred_ident = syn::Ident::new(pred_kind, proc_macro2::Span::call_site());
                *expr = syn::parse_quote!((#l).#op_ident(#r).#pred_ident(|#bind_ident| #b));
            }
            return;
        }

        // 4. Lean Profile v1 scalar method lowering (zero `Call` terminators!)
        if self.lean_mode
            && let Expr::MethodCall(mc) = expr
        {
            let mname = mc.method.to_string();
            match (mname.as_str(), mc.args.len()) {
                ("wrapping_add", 1) => {
                    let mut l = (*mc.receiver).clone();
                    let mut r = mc.args[0].clone();
                    self.visit_expr_mut(&mut l);
                    self.visit_expr_mut(&mut r);
                    *expr = syn::parse_quote!(((#l) + (#r)));
                    return;
                }
                ("wrapping_sub", 1) => {
                    let mut l = (*mc.receiver).clone();
                    let mut r = mc.args[0].clone();
                    self.visit_expr_mut(&mut l);
                    self.visit_expr_mut(&mut r);
                    *expr = syn::parse_quote!(((#l) - (#r)));
                    return;
                }
                ("wrapping_mul", 1) => {
                    let mut l = (*mc.receiver).clone();
                    let mut r = mc.args[0].clone();
                    self.visit_expr_mut(&mut l);
                    self.visit_expr_mut(&mut r);
                    *expr = syn::parse_quote!(((#l) * (#r)));
                    return;
                }
                ("max", 1) => {
                    let mut l = (*mc.receiver).clone();
                    let mut r = mc.args[0].clone();
                    self.visit_expr_mut(&mut l);
                    self.visit_expr_mut(&mut r);
                    *expr = syn::parse_quote!({
                        let __a = #l;
                        let __b = #r;
                        if __a > __b { __a } else { __b }
                    });
                    return;
                }
                ("min", 1) => {
                    let mut l = (*mc.receiver).clone();
                    let mut r = mc.args[0].clone();
                    self.visit_expr_mut(&mut l);
                    self.visit_expr_mut(&mut r);
                    *expr = syn::parse_quote!({
                        let __a = #l;
                        let __b = #r;
                        if __a < __b { __a } else { __b }
                    });
                    return;
                }
                ("clamp", 2) => {
                    let mut x = (*mc.receiver).clone();
                    let mut lo = mc.args[0].clone();
                    let mut hi = mc.args[1].clone();
                    self.visit_expr_mut(&mut x);
                    self.visit_expr_mut(&mut lo);
                    self.visit_expr_mut(&mut hi);
                    *expr = syn::parse_quote!({
                        let __x = #x;
                        let __lo = #lo;
                        let __hi = #hi;
                        if __x < __lo { __lo } else if __x > __hi { __hi } else { __x }
                    });
                    return;
                }
                ("saturating_add", 1) => {
                    let mut l = (*mc.receiver).clone();
                    let mut r = mc.args[0].clone();
                    self.visit_expr_mut(&mut l);
                    self.visit_expr_mut(&mut r);
                    *expr = syn::parse_quote!({
                        let __a = #l;
                        let __b = #r;
                        let __s = __a + __b;
                        if __s < __a { !0 } else { __s }
                    });
                    return;
                }
                ("saturating_sub", 1) => {
                    let mut l = (*mc.receiver).clone();
                    let mut r = mc.args[0].clone();
                    self.visit_expr_mut(&mut l);
                    self.visit_expr_mut(&mut r);
                    *expr = syn::parse_quote!({
                        let __a = #l;
                        let __b = #r;
                        if __a > __b { __a - __b } else { 0 }
                    });
                    return;
                }
                ("saturating_mul", 1) => {
                    let mut l = (*mc.receiver).clone();
                    let mut r = mc.args[0].clone();
                    self.visit_expr_mut(&mut l);
                    self.visit_expr_mut(&mut r);
                    *expr = syn::parse_quote!({
                        let __a = #l;
                        let __b = #r;
                        let __p = __a * __b;
                        if __b != 0 && (__p / __b) != __a { !0 } else { __p }
                    });
                    return;
                }
                ("div_ceil", 1) => {
                    let mut l = (*mc.receiver).clone();
                    let mut r = mc.args[0].clone();
                    self.visit_expr_mut(&mut l);
                    self.visit_expr_mut(&mut r);
                    *expr = syn::parse_quote!({
                        let __a = #l;
                        let __b = #r;
                        if __b == 0 { 0 } else { (__a / __b) + (if (__a % __b) != 0 { 1 } else { 0 }) }
                    });
                    return;
                }
                ("is_multiple_of", 1) => {
                    let mut l = (*mc.receiver).clone();
                    let mut r = mc.args[0].clone();
                    self.visit_expr_mut(&mut l);
                    self.visit_expr_mut(&mut r);
                    *expr = syn::parse_quote!({
                        let __a = #l;
                        let __b = #r;
                        if __b == 0 { __a == 0 } else { (__a % __b) == 0 }
                    });
                    return;
                }
                ("abs_diff", 1) => {
                    let mut l = (*mc.receiver).clone();
                    let mut r = mc.args[0].clone();
                    self.visit_expr_mut(&mut l);
                    self.visit_expr_mut(&mut r);
                    *expr = syn::parse_quote!({
                        let __a = #l;
                        let __b = #r;
                        if __a >= __b { __a - __b } else { __b - __a }
                    });
                    return;
                }
                ("next_multiple_of", 1) => {
                    let mut l = (*mc.receiver).clone();
                    let mut r = mc.args[0].clone();
                    self.visit_expr_mut(&mut l);
                    self.visit_expr_mut(&mut r);
                    *expr = syn::parse_quote!({
                        let __a = #l;
                        let __b = #r;
                        if __b == 0 {
                            0
                        } else {
                            let __rem = __a % __b;
                            if __rem == 0 { __a } else { __a + (__b - __rem) }
                        }
                    });
                    return;
                }
                ("unwrap_or", 1) | ("unwrap_or_default", 0) => {
                    if let Expr::MethodCall(inner) = mc.receiver.as_ref()
                        && inner.args.len() == 1
                        && matches!(
                            inner.method.to_string().as_str(),
                            "checked_add" | "checked_sub" | "checked_mul" | "checked_div"
                        )
                    {
                        let op = inner.method.to_string();
                        let mut l = (*inner.receiver).clone();
                        let mut r = inner.args[0].clone();
                        let mut def: Expr = if mname == "unwrap_or" {
                            mc.args[0].clone()
                        } else {
                            syn::parse_quote!(0)
                        };
                        self.visit_expr_mut(&mut l);
                        self.visit_expr_mut(&mut r);
                        self.visit_expr_mut(&mut def);
                        *expr = match op.as_str() {
                            "checked_add" => syn::parse_quote!({
                                let __a = #l;
                                let __b = #r;
                                let __s = __a + __b;
                                if __s < __a { #def } else { __s }
                            }),
                            "checked_sub" => syn::parse_quote!({
                                let __a = #l;
                                let __b = #r;
                                if __a < __b { #def } else { __a - __b }
                            }),
                            "checked_mul" => syn::parse_quote!({
                                let __a = #l;
                                let __b = #r;
                                let __p = __a * __b;
                                if __b != 0 && (__p / __b) != __a { #def } else { __p }
                            }),
                            _ => syn::parse_quote!({
                                let __a = #l;
                                let __b = #r;
                                if __b == 0 { #def } else { __a / __b }
                            }),
                        };
                        return;
                    }
                }
                _ => {}
            }
        }

        // 4b. In Lean Profile v1 mode, guard variable `/` and `%` against zero divisor
        // so `AutoProve` discharges wrapping UB-freedom cleanly while `probe_fn_source`
        // and `smt_bv` (`bv_decide`) keep the EXACT unguarded `/` and `%` to catch bugs!
        if self.lean_mode
            && let Expr::Binary(b) = expr
            && matches!(b.op, syn::BinOp::Div(_) | syn::BinOp::Rem(_))
            && !matches!(b.right.as_ref(), Expr::Lit(_))
        {
            let mut l = (*b.left).clone();
            let mut r = (*b.right).clone();
            let op = b.op;
            self.visit_expr_mut(&mut l);
            self.visit_expr_mut(&mut r);
            *expr = syn::parse_quote!({
                let __dl = #l;
                let __dr = #r;
                if __dr == 0 { 0 } else { __dl #op __dr }
            });
            return;
        }

        // 5. Same-file & cross-file pure helper AST inlining (`align_up(a, b)`, `mod::helper(a, b)`)
        if let Expr::Call(call) = expr
            && let Expr::Path(ep) = call.func.as_ref()
            && ep.qself.is_none()
        {
            let segs: Vec<String> = ep
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect();
            let helper_key = resolve_helper_key(&segs, self.impl_type, self.inlinable_helpers);
            if let Some(hk) = helper_key
                && let Some(helper) = self.inlinable_helpers.get(&hk)
                && helper.params.len() == call.args.len()
            {
                self.used_inlined_helpers.insert(hk);
                let mut stmts: Vec<Stmt> = Vec::new();
                for (pname, arg) in helper.params.iter().zip(call.args.iter()) {
                    let mut rewritten_arg = arg.clone();
                    self.visit_expr_mut(&mut rewritten_arg);
                    let pident = safe_syn_ident(pname);
                    stmts.push(syn::parse_quote!(let #pident = #rewritten_arg;));
                }
                let mut inlined_body = helper.block.clone();
                self.visit_block_mut(&mut inlined_body);
                *expr = syn::parse_quote!({
                    #(#stmts)*
                    #inlined_body
                });
                return;
            }
        }

        // 6. Enum variants & `Self::CONST` paths
        if let Expr::Path(ep) = expr
            && ep.qself.is_none()
            && ep.path.segments.len() == 2
        {
            let first = ep.path.segments[0].ident.to_string();
            let second = ep.path.segments[1].ident.to_string();
            let resolved_enum = if first == "Self" {
                self.impl_type.filter(|t| self.rctx.is_unit_enum(t))
            } else if self.rctx.is_unit_enum(&first) {
                Some(first.as_str())
            } else {
                None
            };
            if let Some(ename) = resolved_enum {
                self.used_unit_enums.insert(ename.to_owned());
                let ident = Self::enum_const_ident(ename, &second);
                *expr = syn::parse_quote!(#ident);
                return;
            }
            let resolved_owner = if first == "Self" {
                self.impl_type
            } else if self.rctx.struct_map(&first).is_some() {
                Some(first.as_str())
            } else {
                None
            };
            if let Some(owner) = resolved_owner
                && self
                    .rctx
                    .struct_map(owner)
                    .is_some_and(|s| s.assoc_consts.iter().any(|c| c.name == second))
            {
                self.used_assoc_consts.insert(format!("{owner}::{second}"));
                let ident = Self::assoc_const_ident(owner, &second);
                *expr = syn::parse_quote!(#ident);
                return;
            }
        }

        // 7. `as` casts referencing unit enums -> `u32`
        if let Expr::Cast(c) = expr
            && let Some(ty) = self.rctx.parse_scalar(&c.ty)
        {
            let ty_ident = syn::Ident::new(ty.rust_str(), proc_macro2::Span::call_site());
            *c.ty = syn::parse_quote!(#ty_ident);
        }

        visit_mut::visit_expr_mut(self, expr);

        // 8. After visiting arms of a `match`, ensure unit-enum `u32` matches are exhaustive!
        if let Expr::Match(em) = expr {
            let uses_enum = em.arms.iter().any(|a| pat_uses_anneal_enum(&a.pat));
            let has_wild = em.arms.iter().any(|a| pat_is_wildcard(&a.pat));
            if uses_enum && !has_wild && let Some(fallback_arm) = em.arms.last() {
                let fallback_body = (*fallback_arm.body).clone();
                let wild_arm: syn::Arm = syn::parse_quote!(_ => #fallback_body);
                em.arms.push(wild_arm);
            }
        }
    }

    fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
        if let Stmt::Local(local) = stmt {
            local.attrs.clear();
            if let Pat::Type(pt) = &mut local.pat
                && let Some(ty) = self.rctx.parse_scalar(&pt.ty)
            {
                let ty_ident = syn::Ident::new(ty.rust_str(), proc_macro2::Span::call_site());
                *pt.ty = syn::parse_quote!(#ty_ident);
            }
        }
        visit_mut::visit_stmt_mut(self, stmt);
    }
}

/// Isolate all verifiable functions across all parsed files, then run a fast
/// batched `rustc --emit=metadata` pre-flight check to guarantee 100% clean
/// Rust compilation for both Lean and prober sources.
#[allow(clippy::too_many_arguments)]
pub fn isolate_repo(
    files: &[ParsedSourceFile],
    repo_idx: &RepoTypeIndex,
    call_graph: &WorkspaceCallGraph,
    contracts: &ContractBook,
    summaries: &FunctionSummaryBook,
    diff_filter: Option<&BTreeSet<(String, String)>>,
    rustc_bin: &Path,
    target_triple: &str,
) -> IsolationOutcome {
    let mut isolated = Vec::new();
    let mut excluded = Vec::new();
    let mut next_id = 0usize;

    for file in files {
        if let Some(err) = &file.parse_error {
            if diff_filter.is_none() {
                excluded.push(ExcludedFunction {
                    crate_name: file.crate_name.clone(),
                    rel_path: file.rel_path.clone(),
                    line: 1,
                    qual_name: "<file>".to_owned(),
                    reason: ExclusionReason::IsolationCompileFailed,
                    detail: err.clone(),
                });
            }
            continue;
        }

        let rctx = ResolvedContext {
            file_ctx: &file.context,
            repo_idx,
            crate_name: &file.crate_name,
        };

        // Pass 1: merge workspace-wide cross-file pure helpers with same-file
        // helpers (same-file definitions take precedence on name collisions).
        let mut inlinable_helpers = call_graph.helpers.clone();
        inlinable_helpers.extend(collect_inlinable_helpers(file, &rctx));

        // Pass 2: isolate every production function in this file (L0–L3, falling
        // back to L4 statement-level scalar slicing for side-effecting functions).
        let mut file_candidates: Vec<IsolatedFunction> = Vec::new();
        for orig_func in &file.functions {
            if let Some(filter) = diff_filter
                && !filter.contains(&(orig_func.rel_path.clone(), orig_func.qual_name.clone()))
            {
                continue;
            }

            // Pillar #6: try call-site / default scalar generic monomorphization
            // (e.g., `MetalBuffer::from_slice<T>` with `T = u32`, `size_of::<T>() -> 4usize`).
            let mut extra_notes: Vec<String> = Vec::new();
            let mut extra_decls: Vec<String> = Vec::new();
            let mut working_func = orig_func.clone();
            let has_impl_trait = working_func.sig.inputs.iter().any(|arg| {
                matches!(arg, syn::FnArg::Typed(pt) if matches!(pt.ty.as_ref(), syn::Type::ImplTrait(_)))
            });
            if (working_func.has_generics || has_impl_trait)
                && let Some((mono_fn, mono_note)) =
                    monomorphize_generic_function(&working_func, call_graph)
            {
                working_func = mono_fn;
                extra_notes.push(mono_note);
            }

            // Pillar #1: cross-file depth-2 pure `&self` method inlining
            // (`self.head_dim()`, `cfg.rotary_dim()`, etc.) BEFORE field projection!
            if !working_func.is_unsafe && !working_func.has_generics {
                let mut sp_map = BTreeMap::new();
                for arg in &working_func.sig.inputs {
                    if let syn::FnArg::Typed(pt) = arg
                        && let Pat::Ident(pi) = pt.pat.as_ref()
                        && let Some(sname) = param_struct_ident(&pt.ty)
                        && repo_idx.structs.contains_key(&sname)
                    {
                        sp_map.insert(pi.ident.to_string(), sname);
                    }
                }
                let (inlined_block, inlined_methods, inlined_consts) = inline_pure_method_calls(
                    &working_func.block,
                    working_func.impl_type.as_deref(),
                    &sp_map,
                    repo_idx,
                    call_graph,
                );
                if !inlined_methods.is_empty() {
                    working_func.block = inlined_block;
                    for m in inlined_methods {
                        let note = format!("inlined:{m}");
                        if !extra_notes.contains(&note) {
                            extra_notes.push(note);
                        }
                    }
                    for c in inlined_consts {
                        if !extra_decls.contains(&c) {
                            extra_decls.push(c);
                        }
                    }
                }
            }

            match try_isolate_function(
                &working_func,
                &rctx,
                &inlinable_helpers,
                contracts,
                summaries,
                next_id,
            ) {
                Ok(mut iso) => {
                    for n in extra_notes {
                        if !iso.notes.contains(&n) {
                            iso.notes.push(n);
                        }
                    }
                    for d in extra_decls {
                        if !iso.support_decls.contains(&d) {
                            iso.support_decls.push(d);
                        }
                    }
                    next_id += 1;
                    file_candidates.push(iso);
                }
                Err((reason, detail)) => {
                    if let Some(mut l4) = super::slice_l4::try_isolate_l4(
                        &working_func,
                        &rctx,
                        &inlinable_helpers,
                        contracts,
                        summaries,
                        next_id,
                    ) {
                        for n in extra_notes {
                            if !l4.notes.contains(&n) {
                                l4.notes.push(n);
                            }
                        }
                        for d in extra_decls {
                            if !l4.support_decls.contains(&d) {
                                l4.support_decls.push(d);
                            }
                        }
                        next_id += 1;
                        file_candidates.push(l4);
                    } else {
                        excluded.push(ExcludedFunction {
                            crate_name: orig_func.crate_name.clone(),
                            rel_path: orig_func.rel_path.clone(),
                            line: orig_func.line,
                            qual_name: orig_func.qual_name.clone(),
                            reason,
                            detail,
                        });
                    }
                }
            }
        }

        // Pass 3: batched rustc --emit=metadata pre-flight (1-2 calls per file,
        // falling back to per-candidate only when a file has a compile error).
        if file_candidates.is_empty() {
            continue;
        }
        let all_refs: Vec<&IsolatedFunction> = file_candidates.iter().collect();
        if preflight_compile_batch(&all_refs, rustc_bin, target_triple).is_ok() {
            isolated.extend(file_candidates);
        } else {
            for cand in file_candidates {
                match preflight_compile_batch(&[&cand], rustc_bin, target_triple) {
                    Ok(()) => isolated.push(cand),
                    Err(msg) => {
                        excluded.push(ExcludedFunction {
                            crate_name: cand.crate_name,
                            rel_path: cand.rel_path,
                            line: cand.line,
                            qual_name: cand.orig_qual_name,
                            reason: ExclusionReason::IsolationCompileFailed,
                            detail: msg,
                        });
                    }
                }
            }
        }
    }

    IsolationOutcome { isolated, excluded }
}

fn collect_inlinable_helpers(
    file: &ParsedSourceFile,
    rctx: &ResolvedContext<'_>,
) -> BTreeMap<String, InlinableHelper> {
    let empty_helpers = BTreeMap::new();
    let empty_structs = BTreeMap::new();
    let empty_opaque = BTreeSet::new();
    let mut helpers = BTreeMap::new();

    for f in &file.functions {
        if f.is_async || f.is_unsafe || f.has_generics || f.is_trait_impl {
            continue;
        }
        // Only inline functions without `self` receiver and with direct scalar return.
        let Ok(ret_shape) = classify_return_type(&f.sig.output, f.impl_type.as_deref(), rctx)
        else {
            continue;
        };
        if !matches!(ret_shape, RetShape::Scalar(_)) {
            continue;
        }
        let mut pnames = Vec::new();
        let mut ok_params = true;
        for arg in &f.sig.inputs {
            match arg {
                syn::FnArg::Receiver(_) => {
                    ok_params = false;
                    break;
                }
                syn::FnArg::Typed(pt) => {
                    if rctx.parse_scalar(&pt.ty).is_none() {
                        ok_params = false;
                        break;
                    }
                    if let Pat::Ident(pi) = pt.pat.as_ref() {
                        pnames.push(pi.ident.to_string());
                    } else {
                        ok_params = false;
                        break;
                    }
                }
            }
        }
        if !ok_params {
            continue;
        }
        let mut inspector = BodyInspector {
            rctx,
            impl_type: f.impl_type.as_deref(),
            ret_shape: &ret_shape,
            inlinable_helpers: &empty_helpers,
            struct_params: &empty_structs,
            opaque_params: &empty_opaque,
            projected_fields: BTreeMap::new(),
            ext_queries: BTreeMap::new(),
            used_helpers: BTreeSet::new(),
            used_l3: false,
            saw_meaningful_scalar_work: false,
            rejection: None,
        };
        inspector.visit_block(&f.block);
        if inspector.rejection.is_some() || !inspector.ext_queries.is_empty() {
            continue;
        }
        // Do not inline bodies containing `return` statements (would return from caller!).
        let block_tokens = quote!(#(&f.block)).to_string();
        if block_tokens.split(|c: char| !c.is_alphanumeric() && c != '_').any(|t| t == "return") {
            continue;
        }
        let key = match &f.impl_type {
            Some(ty) => format!("{ty}::{}", f.bare_name),
            None => f.bare_name.clone(),
        };
        let used_consts: Vec<String> = rctx
            .all_consts()
            .into_iter()
            .filter(|c| source_contains_ident(&block_tokens, &c.name))
            .map(|c| c.name.clone())
            .collect();
        helpers.insert(
            key,
            InlinableHelper {
                params: pnames,
                block: f.block.clone(),
                used_consts,
            },
        );
    }
    helpers
}

fn try_isolate_function(
    func: &DiscoveredFunction,
    rctx: &ResolvedContext<'_>,
    inlinable_helpers: &BTreeMap<String, InlinableHelper>,
    contract_book: &ContractBook,
    summaries: &FunctionSummaryBook,
    id: usize,
) -> Result<IsolatedFunction, (ExclusionReason, String)> {
    if func.is_async {
        return Err((ExclusionReason::AsyncFn, "async fn".to_owned()));
    }
    if func.is_unsafe {
        return Err((ExclusionReason::UnsafeCode, "unsafe fn".to_owned()));
    }
    if func.has_generics {
        return Err((
            ExclusionReason::GenericItem,
            "generic function or impl".to_owned(),
        ));
    }

    let out_ty = &func.sig.output;
    let ret_shape = classify_return_type(out_ty, func.impl_type.as_deref(), rctx)
        .map_err(|r| (r, format!("return type `{}`", quote!(#out_ty))))?;

    let mut has_receiver = false;
    let mut receiver_mut = false;
    let mut scalar_params: Vec<ScalarParamSpec> = Vec::new();
    let mut struct_params: BTreeMap<String, String> = BTreeMap::new();
    let mut opaque_params: BTreeSet<String> = BTreeSet::new();

    for input in &func.sig.inputs {
        match input {
            syn::FnArg::Receiver(r) => {
                has_receiver = true;
                receiver_mut = r.mutability.is_some();
            }
            syn::FnArg::Typed(pt) => {
                if contains_float_type(&pt.ty) {
                    return Err((
                        ExclusionReason::FloatArithmetic,
                        format!("float parameter `{}`", quote!(#pt)),
                    ));
                }
                let (pname, is_mut) = match pt.pat.as_ref() {
                    Pat::Ident(pi) => (pi.ident.to_string(), pi.mutability.is_some()),
                    _ => {
                        let pat = &pt.pat;
                        return Err((
                            ExclusionReason::NonScalarSignature,
                            format!("complex parameter pattern `{}`", quote!(#pat)),
                        ));
                    }
                };
                if let Some((ty, ref_mut, is_nonzero)) = rctx.parse_scalar_or_ref(&pt.ty) {
                    scalar_params.push(ScalarParamSpec {
                        name: pname,
                        ty,
                        is_mut: is_mut || ref_mut,
                        is_nonzero,
                        enum_variant_count: rctx.unit_enum_variant_count(&pt.ty),
                    });
                } else if let Some(sname) = param_struct_ident(&pt.ty)
                    && rctx.struct_map(&sname).is_some()
                {
                    struct_params.insert(pname, sname);
                } else if is_container_or_ref_param(&pt.ty) {
                    opaque_params.insert(pname);
                } else {
                    return Err((
                        ExclusionReason::NonScalarSignature,
                        format!("non-scalar parameter `{}`", quote!(#pt)),
                    ));
                }
            }
        }
    }

    if has_receiver && func.impl_type.is_none() {
        return Err((
            ExclusionReason::ExternalFieldOrMethod,
            "method receiver without known type".to_owned(),
        ));
    }

    let mut inspector = BodyInspector {
        rctx,
        impl_type: func.impl_type.as_deref(),
        ret_shape: &ret_shape,
        inlinable_helpers,
        struct_params: &struct_params,
        opaque_params: &opaque_params,
        projected_fields: BTreeMap::new(),
        ext_queries: BTreeMap::new(),
        used_helpers: BTreeSet::new(),
        used_l3: !struct_params.is_empty()
            || !opaque_params.is_empty()
            || ret_shape.is_composite(),
        saw_meaningful_scalar_work: false,
        rejection: None,
    };

    if ret_shape.is_composite() {
        if !inspector.inspect_composite_block(&func.block) && inspector.rejection.is_none() {
            inspector.reject(
                ExclusionReason::NonScalarSignature,
                "composite return body is not a projectable struct/tuple expression",
            );
        }
    } else {
        inspector.visit_block(&func.block);
    }

    if let Some((reason, detail)) = inspector.rejection {
        return Err((reason, detail));
    }

    // Prevent vacuous L3 composite-return slices with zero scalar params and zero logic.
    if ret_shape.is_composite() && !inspector.saw_meaningful_scalar_work {
        return Err((
            ExclusionReason::NonScalarSignature,
            "composite return has no scalar logic to verify".to_owned(),
        ));
    }

    // Determine isolation tier & human-readable projection notes.
    let mut notes = Vec::new();
    let tier = if inspector.used_l3 {
        if !inspector.ext_queries.is_empty() {
            notes.push(format!(
                "projected {} external scalar query(ies)",
                inspector.ext_queries.len()
            ));
        }
        if ret_shape.is_composite() {
            notes.push("composite/tuple return scalar fields folded to u64".to_owned());
        }
        if !struct_params.is_empty() || !opaque_params.is_empty() {
            notes.push("non-scalar parameter(s) projected to accessed scalars".to_owned());
        }
        IsolationTier::L3BoundaryProjected
    } else if ret_shape.is_wrapped() {
        notes.push(match ret_shape {
            RetShape::OptionOf(_) => "Option<T> stripped to scalar sentinel".to_owned(),
            RetShape::ResultOf(_) => "Result<T, E> external error stripped".to_owned(),
            _ => String::new(),
        });
        if has_receiver {
            notes.push("self scalar fields projected to parameters".to_owned());
        }
        IsolationTier::L2ErrorStripped
    } else if has_receiver {
        let self_count = inspector
            .projected_fields
            .keys()
            .filter(|(r, _)| r == "self")
            .count();
        notes.push(format!(
            "projected {self_count} pure field(s) from `{}`",
            func.impl_type.as_deref().unwrap_or("Self")
        ));
        IsolationTier::L1FieldProjected
    } else {
        IsolationTier::L0ExactPure
    };

    // Rewrite body twice: once for Lean Profile v1 (`lean_mode = true`), once for
    // `-C overflow-checks=yes` MIR audit & counterexample probing (`lean_mode = false`).
    let mut lean_block = func.block.clone();
    let mut lean_rewriter = SliceRewriter {
        rctx,
        impl_type: func.impl_type.as_deref(),
        ret_shape: &ret_shape,
        inlinable_helpers,
        ext_queries: &inspector.ext_queries,
        lean_mode: true,
        used_unit_enums: BTreeSet::new(),
        used_assoc_consts: BTreeSet::new(),
        used_inlined_helpers: BTreeSet::new(),
    };
    lean_rewriter.rewrite_tail_block(&mut lean_block);
    lean_rewriter.visit_block_mut(&mut lean_block);
    lean_block.stmts = eliminate_early_returns_value_stmts(&lean_block.stmts);

    let mut probe_block = func.block.clone();
    let mut probe_rewriter = SliceRewriter {
        rctx,
        impl_type: func.impl_type.as_deref(),
        ret_shape: &ret_shape,
        inlinable_helpers,
        ext_queries: &inspector.ext_queries,
        lean_mode: false,
        used_unit_enums: BTreeSet::new(),
        used_assoc_consts: BTreeSet::new(),
        used_inlined_helpers: BTreeSet::new(),
    };
    probe_rewriter.rewrite_tail_block(&mut probe_block);
    probe_rewriter.visit_block_mut(&mut probe_block);

    // Assemble parameter list cleanly, collecting unit-enum & NonZero bounds.
    let mut params = Vec::new();
    let mut param_tokens = Vec::new();
    let mut nonzero_params = BTreeSet::new();
    let mut enum_param_bounds = BTreeMap::new();

    if has_receiver {
        let owner = func.impl_type.as_deref().unwrap_or("");
        if let Some(ue) = rctx.unit_enum(owner) {
            let mut_kw = if receiver_mut { "mut " } else { "" };
            param_tokens.push(format!("{mut_kw}__self_enum: u32"));
            enum_param_bounds.insert("__self_enum".to_owned(), ue.variants.len());
            params.push(IsolatedParam {
                name: "__self_enum".to_owned(),
                display_name: "self".to_owned(),
                ty: "u32".to_owned(),
                enum_variant_count: Some(ue.variants.len()),
            });
        }
    }

    for ((root, chain), ty) in &inspector.projected_fields {
        let pname = projected_field_ident(root, chain);
        let mut_kw = if root == "self" && receiver_mut {
            "mut "
        } else {
            ""
        };
        let root_ty = if root == "self" {
            func.impl_type.as_deref()
        } else {
            struct_params.get(root).map(String::as_str)
        };
        let enum_cnt = root_ty.and_then(|rt| rctx.field_chain_enum_count(rt, chain));
        if let Some(c) = enum_cnt {
            enum_param_bounds.insert(pname.clone(), c);
        }
        if root_ty.is_some_and(|rt| rctx.field_chain_is_nonzero(rt, chain)) {
            nonzero_params.insert(pname.clone());
        }
        param_tokens.push(format!("{mut_kw}{pname}: {}", ty.rust_str()));
        params.push(IsolatedParam {
            name: pname,
            display_name: format!("{root}.{}", chain.join(".")),
            ty: ty.rust_str().to_owned(),
            enum_variant_count: enum_cnt,
        });
    }

    for sp in &scalar_params {
        let mut_kw = if sp.is_mut { "mut " } else { "" };
        if sp.is_nonzero {
            nonzero_params.insert(sp.name.clone());
        }
        if let Some(c) = sp.enum_variant_count {
            enum_param_bounds.insert(sp.name.clone(), c);
        }
        param_tokens.push(format!("{mut_kw}{}: {}", sp.name, sp.ty.rust_str()));
        params.push(IsolatedParam {
            name: sp.name.clone(),
            display_name: sp.name.clone(),
            ty: sp.ty.rust_str().to_owned(),
            enum_variant_count: sp.enum_variant_count,
        });
    }

    for proj in inspector.ext_queries.values() {
        param_tokens.push(format!("{}: {}", proj.param_name, proj.ty.rust_str()));
        params.push(IsolatedParam {
            name: proj.param_name.clone(),
            display_name: proj.display_name.clone(),
            ty: proj.ty.rust_str().to_owned(),
            enum_variant_count: None,
        });
    }

    let mut resolved_contracts = contract_book.resolve_for_function(
        func,
        &params,
        rctx.repo_idx,
        &struct_params,
        &nonzero_params,
        &enum_param_bounds,
    );
    let (ag_pre, ag_notes) =
        summaries.propagate_to_params(&params, &struct_params, func.impl_type.as_deref());
    for p in ag_pre {
        if !resolved_contracts.preconditions.contains(&p) {
            resolved_contracts.preconditions.push(p);
        }
    }
    resolved_contracts.notes.extend(ag_notes);

    let ret_ty = ret_shape.projected_ret();
    let sanitized_base: String = func
        .qual_name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let isolated_name = format!("__anneal_{id}_{sanitized_base}");

    let param_list = param_tokens.join(", ");
    let lean_body_src = if resolved_contracts.preconditions.is_empty() {
        quote!(#lean_block).to_string()
    } else {
        let guard = resolved_contracts.preconditions.join(" && ");
        let body_str = quote!(#lean_block).to_string();
        let sentinel = ret_ty.zero_literal();
        format!("{{ if {guard} {body_str} else {{ {sentinel} }} }}")
    };
    let probe_body_src = quote!(#probe_block).to_string();

    let fn_source = format!(
        "#[allow(unused_variables, unused_assignments, dead_code, unused_mut, non_snake_case, clippy::all)]\n\
         pub fn {isolated_name}({param_list}) -> {} {lean_body_src}",
        ret_ty.rust_str()
    );
    let probe_fn_source = format!(
        "#[allow(unused_variables, unused_assignments, dead_code, unused_mut, non_snake_case, clippy::all)]\n\
         pub fn {isolated_name}({param_list}) -> {} {probe_body_src}",
        ret_ty.rust_str()
    );

    // Collect supporting pure consts, unit-enum discriminants, and assoc consts.
    let mut support_decls = Vec::new();
    let mut needed_consts = BTreeSet::new();
    for hkey in &lean_rewriter.used_inlined_helpers {
        if let Some(h) = inlinable_helpers.get(hkey) {
            needed_consts.extend(h.used_consts.iter().cloned());
        }
    }
    let mut emitted_consts = BTreeSet::new();
    for c in rctx.all_consts() {
        if (source_contains_ident(&fn_source, &c.name)
            || source_contains_ident(&probe_fn_source, &c.name)
            || needed_consts.contains(&c.name))
            && emitted_consts.insert(c.name.clone())
        {
            support_decls.push(format_const_decl(c, None));
        }
    }
    let all_enums: BTreeSet<String> = lean_rewriter
        .used_unit_enums
        .union(&probe_rewriter.used_unit_enums)
        .cloned()
        .collect();
    for ename in &all_enums {
        if let Some(e) = rctx.unit_enum(ename) {
            for (idx, variant) in e.variants.iter().enumerate() {
                support_decls.push(format!(
                    "#[allow(dead_code, non_upper_case_globals)] const __ANNEAL_ENUM_{}_{}: u32 = {idx}u32;",
                    sanitize_ident_part(ename),
                    sanitize_ident_part(variant),
                ));
            }
        }
    }
    let all_assoc: BTreeSet<String> = lean_rewriter
        .used_assoc_consts
        .union(&probe_rewriter.used_assoc_consts)
        .cloned()
        .collect();
    for ac in &all_assoc {
        if let Some((owner, cname)) = ac.split_once("::")
            && let Some(s) = rctx.struct_map(owner)
            && let Some(c) = s.assoc_consts.iter().find(|x| x.name == cname)
        {
            support_decls.push(format_const_decl(
                c,
                Some(&format!("__ANNEAL_ASSOC_{owner}_{cname}")),
            ));
        }
    }

    Ok(IsolatedFunction {
        id,
        crate_name: func.crate_name.clone(),
        rel_path: func.rel_path.clone(),
        line: func.line,
        orig_qual_name: func.qual_name.clone(),
        isolated_name,
        tier,
        notes,
        params,
        ret_ty,
        support_decls,
        fn_source,
        probe_fn_source,
        contracts: resolved_contracts,
    })
}

fn format_const_decl(c: &PureConst, override_name: Option<&str>) -> String {
    let name = override_name.unwrap_or(&c.name);
    format!(
        "#[allow(dead_code, non_upper_case_globals)] const {name}: {} = {};",
        c.ty.rust_str(),
        c.expr_src
    )
}

/// Build a `#![no_std]` standalone crate source tuned for Lean 4 Profile v1.
pub fn assemble_isolated_crate(funcs: &[&IsolatedFunction]) -> String {
    assemble_crate_impl(funcs, false)
}

/// Build a `#![no_std]` standalone crate source preserving original
/// `wrapping_*`/`checked_*`/`clamp` calls for `-C overflow-checks=yes` auditing.
pub fn assemble_probe_crate(funcs: &[&IsolatedFunction]) -> String {
    assemble_crate_impl(funcs, true)
}

fn assemble_crate_impl(funcs: &[&IsolatedFunction], probe_mode: bool) -> String {
    let mut out = String::from(
        "#![no_std]\n#![allow(dead_code, unused_variables, unused_mut, unused_assignments, non_upper_case_globals, non_snake_case)]\n\n",
    );
    let mut seen_decls = BTreeSet::new();
    for f in funcs {
        for decl in &f.support_decls {
            if seen_decls.insert(decl.clone()) {
                out.push_str(decl);
                out.push('\n');
            }
        }
    }
    out.push('\n');
    for f in funcs {
        out.push_str(&format!(
            "// Source: {}:{} (`{}` [{}])\n",
            f.rel_path,
            f.line,
            f.orig_qual_name,
            f.tier.as_str()
        ));
        out.push_str(if probe_mode {
            &f.probe_fn_source
        } else {
            &f.fn_source
        });
        out.push_str("\n\n");
    }
    out
}

fn preflight_compile_batch(
    cands: &[&IsolatedFunction],
    rustc_bin: &Path,
    target_triple: &str,
) -> Result<(), String> {
    preflight_compile_source(&assemble_isolated_crate(cands), rustc_bin, target_triple)?;
    preflight_compile_source(&assemble_probe_crate(cands), rustc_bin, target_triple)?;
    Ok(())
}

fn preflight_compile_source(
    src: &str,
    rustc_bin: &Path,
    target_triple: &str,
) -> Result<(), String> {
    let tmp = tempfile::tempdir().map_err(|e| format!("tempdir error: {e}"))?;
    let rs_path = tmp.path().join("lib.rs");
    let rmeta_path = tmp.path().join("libcheck.rmeta");
    fs::write(&rs_path, src).map_err(|e| format!("write error: {e}"))?;

    let out = Command::new(rustc_bin)
        .arg("--crate-type=lib")
        .arg("--crate-name=anneal_preflight")
        .arg("--edition=2024")
        .arg("--emit=metadata")
        .arg("--target")
        .arg(target_triple)
        .arg("-o")
        .arg(&rmeta_path)
        .arg(&rs_path)
        .output()
        .map_err(|e| format!("failed to invoke rustc preflight: {e}"))?;

    if out.status.success() {
        Ok(())
    } else {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let first_err = stderr
            .lines()
            .find(|l| l.starts_with("error"))
            .unwrap_or("rustc preflight failed")
            .trim()
            .to_owned();
        Err(first_err)
    }
}

/// Transform `if cond { <stmts>; return expr; } <rest>` into structured
/// single-exit `if cond { <stmts>; expr } else { <rest> }` so Lean 4
/// `AutoProve.autoVerifyAcyclic` verifies L0–L3 functions with early returns.
fn eliminate_early_returns_value_stmts(stmts: &[Stmt]) -> Vec<Stmt> {
    let mut out = Vec::new();
    for (idx, stmt) in stmts.iter().enumerate() {
        match stmt {
            Stmt::Expr(Expr::Return(eret), _) => {
                if let Some(val) = &eret.expr {
                    out.push(Stmt::Expr((**val).clone(), None));
                } else {
                    out.push(Stmt::Expr(syn::parse_quote!(()), None));
                }
                break;
            }
            Stmt::Expr(Expr::If(eif), _) if eif.else_branch.is_none() => {
                if let Some(Stmt::Expr(Expr::Return(eret), _)) = eif.then_branch.stmts.last() {
                    let cond = &eif.cond;
                    let mut then_stmts: Vec<Stmt> = eif.then_branch.stmts
                        [..eif.then_branch.stmts.len() - 1]
                        .to_vec();
                    if let Some(val) = &eret.expr {
                        then_stmts.push(Stmt::Expr((**val).clone(), None));
                    } else {
                        then_stmts.push(Stmt::Expr(syn::parse_quote!(()), None));
                    }
                    let rest_stmts = eliminate_early_returns_value_stmts(&stmts[idx + 1..]);
                    if !rest_stmts.is_empty() {
                        out.push(Stmt::Expr(
                            syn::parse_quote! {
                                if #cond {
                                    #(#then_stmts)*
                                } else {
                                    #(#rest_stmts)*
                                }
                            },
                            None,
                        ));
                        break;
                    }
                }
                out.push(stmt.clone());
            }
            other => out.push(other.clone()),
        }
    }
    out
}

/// Resolve a call path (`helper`, `Self::helper`, `Type::helper`, or
/// `crate::mod::helper`) against `inlinable_helpers` (same-file + workspace).
pub(super) fn resolve_helper_key(
    segs: &[String],
    impl_type: Option<&str>,
    helpers: &BTreeMap<String, InlinableHelper>,
) -> Option<String> {
    if segs.is_empty() {
        return None;
    }
    let last = segs.last()?.as_str();
    if segs.len() == 1 {
        if helpers.contains_key(last) {
            return Some(last.to_owned());
        }
        return None;
    }
    if segs.len() == 2 {
        let key = if segs[0] == "Self" {
            format!("{}::{last}", impl_type?)
        } else {
            format!("{}::{last}", segs[0])
        };
        if helpers.contains_key(&key) {
            return Some(key);
        }
    }
    // Multi-segment cross-file path (e.g. `crate::math::align_up` or `super::align_up`):
    // check `<prev>::<last>` then unambiguous bare `<last>`.
    if segs.len() >= 2 {
        let pair = format!("{}::{last}", segs[segs.len() - 2]);
        if helpers.contains_key(&pair) {
            return Some(pair);
        }
    }
    if helpers.contains_key(last) {
        return Some(last.to_owned());
    }
    None
}

/// Pillar #6: Monomorphize a generic function (`fn foo<T: Copy>(...)` or
/// `impl Buffer { fn from_slice<T: Copy>(data: &[T]) }`) into a concrete
/// Generic parameter specialization strategy for automatic monomorphization.
#[derive(Clone, Debug)]
enum MonoReplacement {
    Scalar(ScalarTy),
    StrRef,
    ByteSliceRef,
}

impl MonoReplacement {
    fn to_syn_type(&self) -> syn::Type {
        match self {
            Self::Scalar(st) => {
                let ident = syn::Ident::new(st.rust_str(), proc_macro2::Span::call_site());
                syn::parse_quote!(#ident)
            }
            Self::StrRef => syn::parse_quote!(&'static str),
            Self::ByteSliceRef => syn::parse_quote!(&'static [u8]),
        }
    }

    fn display_str(&self) -> &'static str {
        match self {
            Self::Scalar(st) => st.rust_str(),
            Self::StrRef => "&str",
            Self::ByteSliceRef => "&[u8]",
        }
    }
}

fn classify_trait_bounds(bounds: &syn::punctuated::Punctuated<syn::TypeParamBound, syn::Token![+]>) -> Option<Option<MonoReplacement>> {
    let mut preferred: Option<MonoReplacement> = None;
    for bound in bounds {
        if let syn::TypeParamBound::Trait(tb) = bound {
            let Some(seg) = tb.path.segments.last() else {
                continue;
            };
            let tname = seg.ident.to_string();
            let args_str = quote!(#seg).to_string();
            match tname.as_str() {
                "Copy"
                | "Clone"
                | "Sized"
                | "Default"
                | "Send"
                | "Sync"
                | "PartialEq"
                | "Eq"
                | "PartialOrd"
                | "Ord"
                | "Debug"
                | "Hash"
                | "Unpin"
                | "Pod"
                | "Zeroable"
                | "FromBytes"
                | "IntoBytes"
                | "Immutable"
                | "Serialize"
                | "Deserialize"
                | "DeserializeOwned"
                | "Display"
                | "ToString" => {}
                "AsRef" | "Into" | "Borrow" => {
                    if args_str.contains("[u8]") {
                        preferred = Some(MonoReplacement::ByteSliceRef);
                    } else if args_str.contains("Path") || args_str.contains("str") || args_str.contains("String") {
                        preferred = Some(MonoReplacement::StrRef);
                    } else if args_str.contains("usize") {
                        preferred = Some(MonoReplacement::Scalar(ScalarTy::Usize));
                    } else if args_str.contains("u64") {
                        preferred = Some(MonoReplacement::Scalar(ScalarTy::U64));
                    } else if args_str.contains("u32") {
                        preferred = Some(MonoReplacement::Scalar(ScalarTy::U32));
                    } else {
                        // Treat other opaque `AsRef`/`Into` bounds as `&str` so L4 strips IO calls
                        // while preserving all integer arithmetic in the body.
                        preferred = Some(MonoReplacement::StrRef);
                    }
                }
                "Read" | "Write" | "BufRead" | "Seek" | "Error" | "Iterator" | "IntoIterator"
                | "Fn" | "FnMut" | "FnOnce" | "Deref" | "From" => {
                    // Opaque effect/callback/IO generic parameter: specialize to `&str` so L4
                    // strips side-effect calls on it and verifies all scalar arithmetic/guards.
                    preferred.get_or_insert(MonoReplacement::StrRef);
                }
                _ => return None,
            }
        }
    }
    Some(preferred)
}

/// Automatic monomorphization for generic functions, `impl<T>` methods, and
/// `impl Trait` parameters: specializes type parameters using observed call-site
/// types or bound-guided defaults (`u32`, `&str`, `&[u8]`), and evaluates
/// `size_of::<T>()` / `align_of::<T>()` to exact byte constants.
fn monomorphize_generic_function(
    func: &DiscoveredFunction,
    call_graph: &WorkspaceCallGraph,
) -> Option<(DiscoveredFunction, String)> {
    if func.is_unsafe {
        return None;
    }
    let mut type_params: Vec<(String, Option<MonoReplacement>)> = Vec::new();
    let mut const_params: Vec<(String, ScalarTy)> = Vec::new();
    for gp in &func.sig.generics.params {
        match gp {
            syn::GenericParam::Lifetime(_) => {}
            syn::GenericParam::Type(tp) => {
                let pref = classify_trait_bounds(&tp.bounds)?;
                type_params.push((tp.ident.to_string(), pref));
            }
            syn::GenericParam::Const(cp) => {
                let cty = match &cp.ty {
                    syn::Type::Path(tp) if tp.qself.is_none() => tp
                        .path
                        .segments
                        .last()
                        .and_then(|s| ScalarTy::from_ident(&s.ident.to_string())),
                    _ => None,
                }?;
                const_params.push((cp.ident.to_string(), cty));
            }
        }
    }
    // Check whether the signature uses `impl Trait` parameter types (e.g. `p: impl AsRef<Path>`).
    let has_impl_trait_param = func.sig.inputs.iter().any(|arg| {
        matches!(arg, syn::FnArg::Typed(pt) if matches!(pt.ty.as_ref(), syn::Type::ImplTrait(_)))
    });
    // Also allow `impl<T> Struct<T>` methods whose own `sig.generics` is empty (the type param
    // lives on the enclosing `impl` block): clear `has_generics` and specialize common impl
    // type names (`T`, `K`, `V`, `E`) to `u32` so L4 can slice their scalar/index logic!
    let impl_level_only =
        type_params.is_empty() && const_params.is_empty() && !has_impl_trait_param && func.has_generics;

    // Support up to 4 type params and/or up to 2 const generic params (`const N: usize`).
    if type_params.len() > 4 || const_params.len() > 2 {
        return None;
    }
    // Check optional `where` clause for complex non-specializable bounds.
    let mut where_prefs: BTreeMap<String, MonoReplacement> = BTreeMap::new();
    if let Some(wc) = &func.sig.generics.where_clause {
        for pred in &wc.predicates {
            if let syn::WherePredicate::Type(pt) = pred {
                let pref = classify_trait_bounds(&pt.bounds)?;
                if let Some(rep) = pref
                    && let syn::Type::Path(tp) = &pt.bounded_ty
                    && tp.path.segments.len() == 1
                {
                    where_prefs.insert(tp.path.segments[0].ident.to_string(), rep);
                }
            }
        }
    }

    let observed = call_graph
        .generic_call_sites
        .get(&func.qual_name)
        .or_else(|| call_graph.generic_call_sites.get(&func.bare_name));

    let mut subst: BTreeMap<String, MonoReplacement> = BTreeMap::new();
    let mut const_subst: BTreeMap<String, (ScalarTy, u64)> = BTreeMap::new();
    let mut note_parts = Vec::new();
    for (idx, (tp, pref)) in type_params.iter().enumerate() {
        let rep = pref
            .clone()
            .or_else(|| where_prefs.get(tp).cloned())
            .or_else(|| observed.and_then(|v| v.get(idx).copied()).map(MonoReplacement::Scalar))
            .unwrap_or(MonoReplacement::Scalar(ScalarTy::U32));
        note_parts.push(format!("{tp}={}", rep.display_str()));
        subst.insert(tp.clone(), rep);
    }
    if impl_level_only {
        for fallback_tp in ["T", "K", "V", "Item", "Elem"] {
            subst.insert(fallback_tp.to_owned(), MonoReplacement::Scalar(ScalarTy::U32));
        }
        note_parts.push("impl<T>=u32".to_owned());
    }
    for (cname, cty) in &const_params {
        let val = 4u64;
        const_subst.insert(cname.clone(), (*cty, val));
        note_parts.push(format!("{cname}={val}{}", cty.rust_str()));
    }
    if has_impl_trait_param && note_parts.is_empty() {
        note_parts.push("implTrait".to_owned());
    }

    let mut mono = func.clone();
    mono.has_generics = false;
    mono.sig.generics.params = mono
        .sig
        .generics
        .params
        .into_iter()
        .filter(|p| matches!(p, syn::GenericParam::Lifetime(_)))
        .collect();
    mono.sig.generics.where_clause = None;

    let mut rewriter = GenericSubstitutor {
        subst: &subst,
        const_subst: &const_subst,
    };
    rewriter.visit_signature_mut(&mut mono.sig);
    rewriter.visit_block_mut(&mut mono.block);

    Some((mono, format!("monomorphized<{}>", note_parts.join(","))))
}

struct GenericSubstitutor<'a> {
    subst: &'a BTreeMap<String, MonoReplacement>,
    const_subst: &'a BTreeMap<String, (ScalarTy, u64)>,
}

impl VisitMut for GenericSubstitutor<'_> {
    fn visit_type_mut(&mut self, ty: &mut syn::Type) {
        if let syn::Type::ImplTrait(it) = ty {
            let rep = classify_trait_bounds(&it.bounds)
                .flatten()
                .unwrap_or(MonoReplacement::StrRef);
            *ty = rep.to_syn_type();
            return;
        }
        if let syn::Type::Path(tp) = ty
            && tp.qself.is_none()
            && tp.path.segments.len() == 1
            && tp.path.segments[0].arguments.is_empty()
        {
            let name = tp.path.segments[0].ident.to_string();
            if let Some(concrete) = self.subst.get(&name) {
                *ty = concrete.to_syn_type();
                return;
            }
        }
        visit_mut::visit_type_mut(self, ty);
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        // Substitute const generic parameters (`const N: usize` -> `4usize`) in both
        // array lengths `[T; N]` and arithmetic expressions.
        if let Expr::Path(ep) = expr
            && ep.qself.is_none()
            && ep.path.segments.len() == 1
        {
            let name = ep.path.segments[0].ident.to_string();
            if let Some(&(cty, val)) = self.const_subst.get(&name) {
                let lit = syn::LitInt::new(
                    &format!("{val}{}", cty.rust_str()),
                    proc_macro2::Span::call_site(),
                );
                *expr = syn::parse_quote!(#lit);
                return;
            }
        }
        // Rewrite `size_of::<T>()` / `core::mem::size_of::<T>()` / `std::mem::size_of::<T>()`
        // and `align_of::<T>()` into exact `usize` byte constants!
        if let Expr::Call(call) = expr
            && call.args.is_empty()
            && let Expr::Path(ep) = call.func.as_ref()
            && ep.qself.is_none()
            && let Some(last) = ep.path.segments.last()
        {
            let fname = last.ident.to_string();
            if matches!(fname.as_str(), "size_of" | "align_of")
                && let syn::PathArguments::AngleBracketed(ab) = &last.arguments
                && let Some(syn::GenericArgument::Type(syn::Type::Path(tp))) = ab.args.first()
                && tp.qself.is_none()
                && tp.path.segments.len() == 1
            {
                let tname = tp.path.segments[0].ident.to_string();
                let resolved = self
                    .subst
                    .get(&tname)
                    .and_then(|r| match r {
                        MonoReplacement::Scalar(st) => Some(*st),
                        _ => None,
                    })
                    .or_else(|| ScalarTy::from_ident(&tname));
                if let Some(st) = resolved {
                    let bytes = st.byte_size();
                    let lit = syn::LitInt::new(&format!("{bytes}usize"), proc_macro2::Span::call_site());
                    *expr = syn::parse_quote!(#lit);
                    return;
                }
            }
        }
        visit_mut::visit_expr_mut(self, expr);
    }
}
