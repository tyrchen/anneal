// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeMap;

use rustc_hir::def::DefKind;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::def_id::{DefId, LocalDefId};

pub(crate) use crate::mir_shared::{
    canonical_def_path, canonical_def_path_with_args, check_shadowed_def_id,
    find_shadowed_local_def_in_args_visited, instance_path, is_uninstantiated_callable,
    item_identity,
};

use super::Result;

/// The crate-local callee of a direct, provided-`ne`, or sysroot-forwarded
/// call ([`super::RawTerminator::LocalCall`], `InstanceCall`, `LocalCallNe`,
/// or `LocalCallVia`): either a definition captured without instantiation
/// (`Def`) or a monomorphic instance of a generic function (`Instance`).
pub(crate) enum LocalCallTarget<'tcx> {
    Def(LocalDefId),
    Instance(ty::Instance<'tcx>),
}

/// Resolve a call of the generic crate-local function `callee` with the
/// generic arguments `args` of an already monomorphic body to the instance it
/// runs ([`crate::mono::resolve_concrete_instance`]), which capture then
/// extracts as its own body. `#[track_caller]` generic callees are admitted
/// like non-generic intra-crate callees because the instantiated callee body
/// is itself captured and cannot observe `caller_location`.
///
/// `rustc`'s monomorphization collector resolves a direct call the same way,
/// from the callee's `ty::FnDef(def_id, args)`: `ty::Instance::expect_resolve`
/// with `ty::TypingEnv::fully_monomorphized()`, `def_id`, and `args`
/// (`visit_fn_use`).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L951-L959
pub(super) fn generic_call_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    args: ty::GenericArgsRef<'tcx>,
    path: &str,
) -> Result<ty::Instance<'tcx>> {
    crate::mono::resolve_concrete_instance(tcx, callee, args, path)
        .map_err(|reason| format!("call to generic function `{path}`: {reason}"))
}

/// The slot of `instance` in `instances`, appending it when new.
pub(super) fn instance_slot<'tcx>(
    instances: &mut Vec<ty::Instance<'tcx>>,
    instance: ty::Instance<'tcx>,
) -> usize {
    match instances.iter().position(|seen| *seen == instance) {
        Some(slot) => slot,
        None => {
            instances.push(instance);
            instances.len() - 1
        }
    }
}

/// Print `def`'s semantic path with trimming disabled while allowing rustc's
/// visible re-export paths (for example `core::num::NonZero<u8>` for
/// `core::num::nonzero::NonZero<u8>`). Used only as an unambiguous legacy
/// selector alias after fail-closed collision checks pass.
///
/// Upstream `print_def_path` invokes `try_print_visible_def_path(def_id)` when
/// `args.is_empty()`; `try_print_visible_def_path` checks
/// `"if with_no_visible_paths() { return Ok(false); }"` and
/// `try_print_visible_def_path_recur` returns early on
/// `"if def_id.is_local() { return Ok(false); }"` before consulting
/// `visible_parent_map.get(&def_id)`:
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L362-L368
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L535-L553
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2249-L2263
// FIXME: Interim band-aid keeping pinned legacy selectors (such as
// `core::num::NonZero<u8>` in existing proof requests) working while still
// preventing trimming and colliding re-exports, until selectors migrate to
// crate-qualified structural `DefId` identities.
pub(crate) fn untrimmed_visible_def_path(tcx: TyCtxt<'_>, def: impl Into<DefId>) -> String {
    let def = def.into();
    rustc_middle::ty::print::with_no_trimmed_paths!(tcx.def_path_str(def))
}

/// Return `Some(first_segment)` when `path` is a relative plain path (not an
/// `<impl ...>` / `<T as Trait>` path, not `::...`, and not `crate::...`) whose
/// leading segment names any loaded external crate in `tcx.crates(())`
/// (including direct and transitive sysroot/dependency crates, whose defining
/// crate names appear verbatim in `canonical_def_path`).
// FIXME: Interim band-aid refusing external-crate-prefixed relative callable
// selectors that could silently bind to a crate-local shadowing item/module
// (such as `mod core` or `unsafe extern "C" { fn core(); }`) until capture
// migrates to crate-qualified structural `DefId` identities.
pub(crate) fn shadowed_external_crate_prefix<'a>(
    tcx: TyCtxt<'_>,
    path: &'a str,
) -> Option<&'a str> {
    if path.starts_with('<') || path.starts_with("::") || path.starts_with("crate::") {
        return None;
    }
    let first = path.split("::").next()?;
    if first.is_empty() || first == "_" {
        return None;
    }
    tcx.crates(()).iter().any(|&cnum| tcx.crate_name(cnum).as_str() == first).then_some(first)
}

/// Namespace prefix distinguishing trait declarations, impl methods, and free
/// functions in alpha-normalized collision keys so a trait method declaration
/// (`Tr::f`) never collides with a blanket impl (`impl<T> Tr for T`).
pub(crate) fn alpha_callable_owner_tag(tcx: TyCtxt<'_>, def: LocalDefId) -> &'static str {
    match tcx.def_kind(def) {
        DefKind::AssocFn => match tcx.opt_local_parent(def).map(|p| tcx.def_kind(p)) {
            Some(DefKind::Trait) => "trait_decl",
            Some(DefKind::Impl { .. }) => "impl_fn",
            _ => "assoc_fn",
        },
        _ => "free_fn",
    }
}

pub(super) fn collect_param_appearance_order<'tcx>(
    ty: ty::Ty<'tcx>,
    ty_order: &mut BTreeMap<u32, u32>,
    const_order: &mut BTreeMap<u32, u32>,
) {
    for arg in ty.walk() {
        match arg.kind() {
            ty::GenericArgKind::Type(inner) => {
                if let ty::Param(p) = *inner.kind() {
                    let next = ty_order.len() as u32;
                    ty_order.entry(p.index).or_insert(next);
                }
            }
            ty::GenericArgKind::Const(ct) => {
                if let ty::ConstKind::Param(p) = ct.kind() {
                    let next = const_order.len() as u32;
                    const_order.entry(p.index).or_insert(next);
                }
            }
            ty::GenericArgKind::Lifetime(_) => {}
        }
    }
}

/// Print `def`'s owner-namespaced canonical and untrimmed-visible paths with
/// generic type and const parameters normalized by first left-to-right
/// appearance order and all lifetime parameters erased to `'_`, so
/// alpha-renamed or parameter-reordered local impls (`impl<T>` vs `impl<U>`,
/// `impl<B, A>` vs `impl<A, B>`, `impl<'a>` vs `impl<'b>` vs `impl<'_>`) map
/// to the same collision key without colliding trait declarations with blanket
/// impls.
///
/// Relies on pinned `rustc_middle` pretty-printing: `ty::Param` dispatches to
/// `param_ty.print(self)` (`write!(p, "{}", self.name)?`),
/// `ty::ConstKind::Param(ParamConst { name, .. })` runs
/// `write!(self, "{name}")?`, and `ty::ReErased => {}` falls through to
/// `write!(self, "'_")?;`:
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L787
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L1600
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2657-L2666
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L3381-L3386
// FIXME: Interim band-aid guarding against alpha-renamed and
// parameter-reordered generic/lifetime canonical path collisions until capture
// migrates to crate-qualified structural `DefId` identities.
pub(super) fn collect_impl_header_param_order(
    tcx: TyCtxt<'_>,
    impl_def: LocalDefId,
    of_trait: bool,
    ty_order: &mut BTreeMap<u32, u32>,
    const_order: &mut BTreeMap<u32, u32>,
) {
    collect_param_appearance_order(
        tcx.type_of(impl_def).instantiate_identity().skip_norm_wip(),
        ty_order,
        const_order,
    );
    if of_trait {
        let trait_ref =
            tcx.impl_trait_header(impl_def).trait_ref.instantiate_identity().skip_norm_wip();
        for arg in trait_ref.args.iter() {
            match arg.kind() {
                ty::GenericArgKind::Type(arg_ty) => {
                    collect_param_appearance_order(arg_ty, ty_order, const_order);
                }
                ty::GenericArgKind::Const(ct) => {
                    if let ty::ConstKind::Param(p) = ct.kind() {
                        let next = const_order.len() as u32;
                        const_order.entry(p.index).or_insert(next);
                    }
                }
                ty::GenericArgKind::Lifetime(_) => {}
            }
        }
    }
}

pub(super) fn alpha_args_for_def<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    ty_order: &mut BTreeMap<u32, u32>,
    const_order: &mut BTreeMap<u32, u32>,
) -> ty::GenericArgsRef<'tcx> {
    ty::GenericArgs::for_item(tcx, def_id, |param, _| match param.kind {
        ty::GenericParamDefKind::Lifetime => tcx.lifetimes.re_erased.into(),
        ty::GenericParamDefKind::Type { .. } => {
            let next = ty_order.len() as u32;
            let ord = *ty_order.entry(param.index).or_insert(next);
            let name = rustc_span::Symbol::intern(&format!("__anneal_T{ord}"));
            ty::Ty::new_param(tcx, param.index, name).into()
        }
        ty::GenericParamDefKind::Const { .. } => {
            let next = const_order.len() as u32;
            let ord = *const_order.entry(param.index).or_insert(next);
            let name = rustc_span::Symbol::intern(&format!("__anneal_C{ord}"));
            ty::Const::new_param(tcx, ty::ParamConst::new(param.index, name)).into()
        }
    })
}

pub(crate) fn alpha_normalized_def_paths(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
) -> (String, String) {
    let def_id = def.to_def_id();
    let tag = alpha_callable_owner_tag(tcx, def);
    let mut ty_order: BTreeMap<u32, u32> = BTreeMap::new();
    let mut const_order: BTreeMap<u32, u32> = BTreeMap::new();
    if tcx.def_kind(def) == DefKind::AssocFn
        && let Some(parent) = tcx.opt_local_parent(def)
        && let DefKind::Impl { of_trait } = tcx.def_kind(parent)
    {
        collect_impl_header_param_order(tcx, parent, of_trait, &mut ty_order, &mut const_order);
        let args = alpha_args_for_def(tcx, def_id, &mut ty_order, &mut const_order);
        let canon = format!("{tag}::{}", canonical_def_path_with_args(tcx, def_id, args));
        let visible = format!(
            "{tag}::{}",
            rustc_middle::ty::print::with_no_trimmed_paths!(tcx.def_path_str_with_args(
                def_id, args
            ))
        );
        return (canon, visible);
    }
    // Nested callables inside an `impl` method (e.g. `fn inner()` inside
    // `impl<T> Trait for Boxed<T>`) do not inherit the enclosing `impl`'s
    // generics in `tcx.generics_of(def)`, so normalize the nearest enclosing
    // `Impl` ancestor's parameters directly and append the nested suffix.
    let mut suffix: Vec<String> = Vec::new();
    let mut cur = Some(def);
    let mut enclosing_impl = None;
    while let Some(anc) = cur {
        if let DefKind::Impl { of_trait } = tcx.def_kind(anc) {
            enclosing_impl = Some((anc, of_trait));
            break;
        }
        let seg = tcx
            .opt_item_name(anc.to_def_id())
            .map(|sym| sym.as_str().to_owned())
            .unwrap_or_else(|| format!("_{}", anc.local_def_index.as_u32()));
        suffix.push(seg);
        cur = tcx.opt_local_parent(anc);
    }
    if let Some((impl_def, of_trait)) = enclosing_impl {
        suffix.reverse();
        collect_impl_header_param_order(tcx, impl_def, of_trait, &mut ty_order, &mut const_order);
        let impl_args =
            alpha_args_for_def(tcx, impl_def.to_def_id(), &mut ty_order, &mut const_order);
        let impl_canon = canonical_def_path_with_args(tcx, impl_def.to_def_id(), impl_args);
        let impl_visible = rustc_middle::ty::print::with_no_trimmed_paths!(
            tcx.def_path_str_with_args(impl_def.to_def_id(), impl_args)
        );
        let tail = suffix.join("::");
        return (format!("{tag}::{impl_canon}::{tail}"), format!("{tag}::{impl_visible}::{tail}"));
    }
    let args = alpha_args_for_def(tcx, def_id, &mut ty_order, &mut const_order);
    let canon = format!("{tag}::{}", canonical_def_path_with_args(tcx, def_id, args));
    let visible = format!(
        "{tag}::{}",
        rustc_middle::ty::print::with_no_trimmed_paths!(tcx.def_path_str_with_args(def_id, args))
    );
    (canon, visible)
}

pub(super) fn instance_identity<'tcx>(tcx: TyCtxt<'tcx>, instance: ty::Instance<'tcx>) -> String {
    format!("rust-path-v1::{}", instance_path(tcx, instance))
}
