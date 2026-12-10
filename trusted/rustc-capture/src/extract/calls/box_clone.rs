// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Recognition and MIR verification of `Box<T>` `Clone` calls.

use std::collections::BTreeMap;

use rustc_hir::def::DefKind;
use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use crate::extract::Result;
use crate::extract::generics::{
    LocalCallTarget, generic_call_instance, is_uninstantiated_callable, item_identity,
};
use crate::extract::types::ty;
use crate::ir;

use super::{
    check_alloc_global_arg, core_def_path, core_or_alloc_def_path, implements_trivial_clone,
};

/// Recognize `<Box<T> as Clone>::clone`, for the global allocator and a
/// crate-local `T` that is not `TrivialClone`, and return `T`'s crate-local
/// `clone` and `T`.
///
/// `alloc` implements it as (`library/alloc/src/boxed.rs:2043-2049`,
/// `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
///
/// > "let mut boxed = Self::new_uninit_in(self.1.clone());
/// > unsafe {
/// >     (**self).clone_to_uninit(boxed.as_mut_ptr().cast());
/// >     boxed.assume_init()
/// > }"
///
/// `clone_to_uninit` on a sized `T: Clone` is `CopySpec::clone_one`
/// (`library/core/src/clone.rs:631-637`), whose default body for a `T` that
/// is not `TrivialClone` is (`library/core/src/clone/uninit.rs:12-22`):
///
/// > "ptr::write(dst, src.clone());"
///
/// So the call allocates an uninitialized box for `T`, runs `T::clone` on the
/// boxed value, and writes the result into the box;
/// [`verify_sysroot_box_clone_mir`] checks that the pinned `instance_mir`s
/// are exactly that. Capture keeps the call itself, with its argument, as
/// `ir::Terminator::CallVia` with `ir::CallVia::BoxClone`, whose model
/// (`Trusted.MirSemantics.evalCallViaV2`) performs those three steps in that
/// order around a call of the `clone` found here. That `clone` must resolve
/// like an intra-crate callee ([`local_trait_impl_callee`]: either an
/// uninstantiated method or a concrete monomorphic instance of a generic
/// impl method). A `TrivialClone` `T` stays the bitwise copy
/// `CoreCallOp::BoxClone`.
pub(in crate::extract) fn local_box_clone<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    clone_did: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<(LocalCallTarget<'tcx>, ir::Ty)>> {
    if core_def_path(tcx, clone_did).as_deref() != Some("core::clone::Clone::clone") {
        return Ok(None);
    }
    let Some(self_ty) = fn_args.first().and_then(|a| a.as_type()) else {
        return Ok(None);
    };
    let ty::Adt(box_def, _) = *self_ty.kind() else {
        return Ok(None);
    };
    if !box_def.is_box() {
        return Ok(None);
    }
    let pointee = self_ty.expect_boxed_ty();
    let ty::Adt(pointee_adt, _) = *pointee.kind() else {
        return Ok(None);
    };
    if !pointee_adt.did().is_local() {
        return Ok(None);
    }
    let Some(trivial_clone) = tcx.lang_items().get(rustc_hir::LangItem::TrivialClone) else {
        return Err("missing `TrivialClone` lang item for `Box::clone`".into());
    };
    if implements_trivial_clone(tcx, trivial_clone, pointee) {
        return Ok(None);
    }
    let context = format!("`Box<{pointee:?}>::clone`");
    let (impl_did, impl_args) =
        match ty::Instance::try_resolve(tcx, typing_env, clone_did, fn_args) {
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), args })) => {
                (resolved, args)
            }
            _ => return Err(format!("{context} does not resolve to an item")),
        };
    if core_or_alloc_def_path(tcx, impl_did).as_deref()
        != Some("<alloc::boxed::Box<T, A> as core::clone::Clone>::clone")
    {
        return Err(format!("{context} does not resolve to `alloc`'s `Box::clone`"));
    }
    check_alloc_global_arg(tcx, impl_args, 1, &context)?;
    verify_sysroot_box_clone_mir(
        tcx, typing_env, impl_did, impl_args, clone_did, pointee, &context,
    )?;
    let clone_args = tcx.mk_args(&[pointee.into()]);
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, clone_did, clone_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. })) => resolved,
        _ => return Err(format!("{context}: `{pointee:?}::clone` does not resolve to an item")),
    };
    let Some(clone_callee) = resolved.as_local() else {
        return Err(format!("{context}: `{pointee:?}::clone` is not a crate-local function"));
    };
    if !matches!(tcx.def_kind(resolved), DefKind::AssocFn) {
        return Err(format!("{context}: `{pointee:?}::clone` is not a method"));
    }
    let target = if !is_uninstantiated_callable(tcx, resolved) {
        let path = item_identity(tcx, resolved);
        LocalCallTarget::Instance(generic_call_instance(tcx, clone_did, clone_args, &path)?)
    } else {
        LocalCallTarget::Def(clone_callee)
    };
    Ok(Some((target, ty(tcx, pointee)?)))
}

/// Where a local of `alloc`'s `<Box<T, A> as Clone>::clone` body got its
/// value ([`verify_sysroot_box_clone_mir`]).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::extract) enum BoxCloneOrigin {
    /// `self`'s box pointer, `(*self).0.0: NonNull<T>`.
    SelfNonNull,
    /// That pointer transmuted to `*const T`.
    SelfPtr,
    /// `&*` of that pointer: `&**self`.
    SelfRef,
    /// The new box's pointer, `boxed.0.0` transmuted to a raw pointer.
    NewPtr,
    /// `&raw mut *` of the new box's pointer, or a pointer cast of it.
    NewRaw,
}

/// Verify the sysroot MIR that `local_box_clone` relies on.
///
/// `alloc`'s `<Box<T, A> as Clone>::clone` `instance_mir` must be exactly:
/// `x = &(*self).1`; `a = <A as Clone>::clone(x)`, which must resolve to
/// `Global`'s `clone`; `boxed = Box::<T, A>::new_uninit_in(a)`; then, from
/// only `self`'s box pointer and `boxed`'s pointer,
/// `<T as CopySpec>::clone_one(&**self, <boxed as *mut T>)`; then
/// `_0 = boxed` by transmute, and `return`. This is the source quoted at
/// [`local_box_clone`] with `as_mut_ptr`, `cast`, `clone_to_uninit`, and
/// `assume_init` inlined. `<T as CopySpec>::clone_one` must resolve to a body
/// that is exactly `v = <T as Clone>::clone(src)`; `(*dst) = move v`;
/// `return` (the default `ptr::write(dst, src.clone())` with `ptr::write`
/// inlined), not the `TrivialClone` specialization. Any other shape is
/// refused.
#[allow(clippy::too_many_arguments)]
pub(in crate::extract) fn verify_sysroot_box_clone_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    impl_did: DefId,
    impl_args: ty::GenericArgsRef<'tcx>,
    clone_did: DefId,
    pointee: ty::Ty<'tcx>,
    context: &str,
) -> Result<()> {
    fn plain_body(body: &mir::Body<'_>, arg_count: usize) -> bool {
        body.arg_count == arg_count
            && body.tainted_by_errors.is_none()
            && body.coroutine.is_none()
            && body.spread_arg.is_none()
    }
    fn is_marker(stmt: &mir::StatementKind<'_>) -> bool {
        matches!(
            stmt,
            mir::StatementKind::StorageLive(_)
                | mir::StatementKind::StorageDead(_)
                | mir::StatementKind::Nop
        )
    }
    fn unprojected(place: &mir::Place<'_>) -> Option<u32> {
        place.projection.is_empty().then(|| place.local.as_u32())
    }
    fn operand_local(op: &mir::Operand<'_>) -> Option<u32> {
        match op {
            mir::Operand::Copy(p) | mir::Operand::Move(p) => unprojected(p),
            _ => None,
        }
    }
    type Call<'a, 'tcx> = (
        DefId,
        ty::GenericArgsRef<'tcx>,
        &'a [rustc_span::Spanned<mir::Operand<'tcx>>],
        u32,
        mir::BasicBlock,
    );
    // A returning call `dst = f::<args>(ops)` with an unprojected `dst`.
    fn call<'a, 'tcx>(term: &'a mir::TerminatorKind<'tcx>) -> Option<Call<'a, 'tcx>> {
        let mir::TerminatorKind::Call {
            func: mir::Operand::Constant(c),
            args,
            destination,
            target: Some(target),
            ..
        } = term
        else {
            return None;
        };
        let ty::FnDef(did, fn_args) = *c.const_.ty().kind() else {
            return None;
        };
        Some((did, fn_args, args.as_ref(), unprojected(destination)?, *target))
    }
    let instantiate = |fn_args: ty::GenericArgsRef<'tcx>| {
        tcx.try_normalize_erasing_regions(
            typing_env,
            ty::EarlyBinder::bind(fn_args).instantiate(tcx, impl_args),
        )
        .map_err(|_| format!("{context}: failed to normalize sysroot call arguments"))
    };
    let refuse = |what: &str| Err(format!("{context}: unexpected `Box::clone` MIR: {what}"));
    let body = tcx.instance_mir(ty::InstanceKind::Item(impl_did));
    if !plain_body(body, 1) {
        return refuse("signature");
    }
    let block = |bb: mir::BasicBlock| -> Result<&mir::BasicBlockData<'tcx>> {
        let data = &body.basic_blocks[bb];
        if data.is_cleanup {
            return Err(format!("{context}: unexpected `Box::clone` MIR: cleanup block"));
        }
        data.terminator
            .as_ref()
            .map(|_| data)
            .ok_or_else(|| format!("{context}: unexpected `Box::clone` MIR: no terminator"))
    };

    // `x = &(*self).1; a = <A as Clone>::clone(x)`.
    let bb0 = block(mir::START_BLOCK)?;
    let mut alloc_ref = None;
    for stmt in &bb0.statements {
        match &stmt.kind {
            k if is_marker(k) => {}
            mir::StatementKind::Assign(assign)
                if alloc_ref.is_none()
                    && matches!(
                        &assign.1,
                        mir::Rvalue::Ref(_, mir::BorrowKind::Shared, p)
                            if p.local.as_u32() == 1
                                && matches!(
                                    p.projection.as_slice(),
                                    [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)]
                                        if f.as_u32() == 1
                                )
                    ) =>
            {
                alloc_ref = unprojected(&assign.0).filter(|l| *l > 1);
            }
            _ => return refuse("allocator borrow"),
        }
    }
    let Some((did, fn_args, args, alloc_val, bb1)) = call(&bb0.terminator().kind) else {
        return refuse("allocator clone call");
    };
    let alloc_clone = ty::Instance::try_resolve(tcx, typing_env, did, instantiate(fn_args)?);
    if did != clone_did
        || args.len() != 1
        || alloc_ref.is_none()
        || operand_local(&args[0].node) != alloc_ref
        || !matches!(
            alloc_clone,
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(d), .. }))
                if core_or_alloc_def_path(tcx, d).as_deref()
                    == Some("<alloc::alloc::Global as core::clone::Clone>::clone")
        )
    {
        return refuse("allocator clone call");
    }

    // `boxed = Box::<T, A>::new_uninit_in(a)`.
    let bb1 = block(bb1)?;
    let Some((did, _, args, boxed, bb2)) = call(&bb1.terminator().kind) else {
        return refuse("allocation call");
    };
    if !bb1.statements.iter().all(|s| is_marker(&s.kind))
        || core_or_alloc_def_path(tcx, did).as_deref()
            != Some("alloc::boxed::Box::<T, A>::new_uninit_in")
        || args.len() != 1
        || operand_local(&args[0].node) != Some(alloc_val)
        || boxed <= 1
    {
        return refuse("allocation call");
    }

    // `clone_one(&**self, <boxed as *mut T>)`.
    let bb2 = block(bb2)?;
    let mut origin: BTreeMap<u32, BoxCloneOrigin> = BTreeMap::new();
    for stmt in &bb2.statements {
        if is_marker(&stmt.kind) {
            continue;
        }
        let mir::StatementKind::Assign(assign) = &stmt.kind else {
            return refuse("pointer statement");
        };
        let Some(dst) = unprojected(&assign.0).filter(|l| *l > 1 && *l != boxed) else {
            return refuse("pointer statement destination");
        };
        let from = |op: &mir::Operand<'_>| operand_local(op).and_then(|l| origin.get(&l).copied());
        let derefs = |p: &mir::Place<'_>| {
            matches!(p.projection.as_slice(), [mir::ProjectionElem::Deref])
                .then(|| origin.get(&p.local.as_u32()).copied())
                .flatten()
        };
        let is_ptr_field = |p: &mir::Place<'_>, base: u32, deref: bool| {
            let fields = |rest: &[mir::PlaceElem<'_>]| {
                matches!(
                    rest,
                    [mir::ProjectionElem::Field(a, _), mir::ProjectionElem::Field(b, _)]
                        if a.as_u32() == 0 && b.as_u32() == 0
                )
            };
            p.local.as_u32() == base
                && match (deref, p.projection.as_slice()) {
                    (true, [mir::ProjectionElem::Deref, rest @ ..]) => fields(rest),
                    (false, rest) => fields(rest),
                    _ => false,
                }
        };
        let o = match &assign.1 {
            mir::Rvalue::Use(mir::Operand::Copy(p) | mir::Operand::Move(p), _)
                if is_ptr_field(p, 1, true) =>
            {
                BoxCloneOrigin::SelfNonNull
            }
            mir::Rvalue::Cast(mir::CastKind::Transmute, op, _)
                if from(op) == Some(BoxCloneOrigin::SelfNonNull) =>
            {
                BoxCloneOrigin::SelfPtr
            }
            mir::Rvalue::Cast(mir::CastKind::Transmute, mir::Operand::Copy(p), _)
                if is_ptr_field(p, boxed, false) =>
            {
                BoxCloneOrigin::NewPtr
            }
            mir::Rvalue::Ref(_, mir::BorrowKind::Shared, p)
                if derefs(p) == Some(BoxCloneOrigin::SelfPtr) =>
            {
                BoxCloneOrigin::SelfRef
            }
            mir::Rvalue::RawPtr(mir::RawPtrKind::Mut, p)
                if derefs(p) == Some(BoxCloneOrigin::NewPtr) =>
            {
                BoxCloneOrigin::NewRaw
            }
            mir::Rvalue::Cast(mir::CastKind::PtrToPtr, op, _)
                if from(op) == Some(BoxCloneOrigin::NewRaw) =>
            {
                BoxCloneOrigin::NewRaw
            }
            _ => return refuse("pointer statement"),
        };
        if origin.insert(dst, o).is_some() {
            return refuse("pointer local assigned twice");
        }
    }
    let Some((clone_one_did, fn_args, args, _, bb3)) = call(&bb2.terminator().kind) else {
        return refuse("clone_one call");
    };
    let arg_origin = |i: usize| operand_local(&args[i].node).and_then(|l| origin.get(&l).copied());
    if core_def_path(tcx, clone_one_did).as_deref()
        != Some("core::clone::uninit::CopySpec::clone_one")
        || args.len() != 2
        || arg_origin(0) != Some(BoxCloneOrigin::SelfRef)
        || arg_origin(1) != Some(BoxCloneOrigin::NewRaw)
    {
        return refuse("clone_one call");
    }
    let clone_one_args = instantiate(fn_args)?;
    if clone_one_args.first().and_then(|a| a.as_type()) != Some(pointee) {
        return refuse("clone_one type");
    }

    // `_0 = boxed` (by transmute, possibly through a moved copy); `return`.
    let bb3 = block(bb3)?;
    let mut boxed_copy = None;
    let mut returned = false;
    for stmt in &bb3.statements {
        match &stmt.kind {
            k if is_marker(k) => {}
            mir::StatementKind::Assign(assign) => {
                let dst = unprojected(&assign.0);
                match &assign.1 {
                    mir::Rvalue::Use(mir::Operand::Move(p), _)
                        if boxed_copy.is_none()
                            && unprojected(p) == Some(boxed)
                            && dst.is_some_and(|d| d > 1 && d != boxed) =>
                    {
                        boxed_copy = dst;
                    }
                    mir::Rvalue::Cast(mir::CastKind::Transmute, op, _)
                        if !returned
                            && dst == Some(0)
                            && (operand_local(op) == Some(boxed)
                                || (boxed_copy.is_some() && operand_local(op) == boxed_copy)) =>
                    {
                        returned = true;
                    }
                    _ => return refuse("return statement"),
                }
            }
            _ => return refuse("return statement"),
        }
    }
    if !returned || !matches!(bb3.terminator().kind, mir::TerminatorKind::Return) {
        return refuse("return");
    }

    // `<T as CopySpec>::clone_one` must be `(*dst) = <T as Clone>::clone(src)`.
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, clone_one_did, clone_one_args) {
        Ok(Some(ty::Instance { def: def @ ty::InstanceKind::Item(d), .. }))
            if core_def_path(tcx, d).is_some() =>
        {
            def
        }
        _ => return refuse("clone_one resolution"),
    };
    let body = tcx.instance_mir(resolved);
    if !plain_body(body, 2) {
        return refuse("clone_one signature");
    }
    let refuse_one = || Err(format!("{context}: unexpected `CopySpec::clone_one` MIR"));
    let entry = &body.basic_blocks[mir::START_BLOCK];
    let Some((did, fn_args, args, value, next)) =
        entry.terminator.as_ref().and_then(|t| call(&t.kind))
    else {
        return refuse_one();
    };
    let clone_arg = tcx
        .try_normalize_erasing_regions(
            typing_env,
            ty::EarlyBinder::bind(fn_args).instantiate(tcx, clone_one_args),
        )
        .ok()
        .and_then(|a| a.first().and_then(|a| a.as_type()));
    if entry.is_cleanup
        || !entry.statements.iter().all(|s| is_marker(&s.kind))
        || did != clone_did
        || clone_arg != Some(pointee)
        || args.len() != 1
        || operand_local(&args[0].node) != Some(1)
        || value <= 2
    {
        return refuse_one();
    }
    let next = &body.basic_blocks[next];
    let mut wrote = false;
    for stmt in &next.statements {
        match &stmt.kind {
            k if is_marker(k) => {}
            mir::StatementKind::Assign(assign)
                if !wrote
                    && assign.0.local.as_u32() == 2
                    && matches!(assign.0.projection.as_slice(), [mir::ProjectionElem::Deref])
                    && matches!(
                        &assign.1,
                        mir::Rvalue::Use(mir::Operand::Move(p), _) if unprojected(p) == Some(value)
                    ) =>
            {
                wrote = true;
            }
            _ => return refuse_one(),
        }
    }
    if next.is_cleanup
        || !wrote
        || !matches!(next.terminator.as_ref().map(|t| &t.kind), Some(mir::TerminatorKind::Return))
    {
        return refuse_one();
    }
    Ok(())
}
