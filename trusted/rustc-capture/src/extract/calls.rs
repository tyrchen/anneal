// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

mod box_clone;
mod callees;
mod core_ops;
mod core_paths;
mod non_null;
mod panic_format;
mod partial_eq_ord;
mod sysroot_num;
mod sysroot_traits;

use rustc_abi::ExternAbi;
use rustc_hir::def::DefKind;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_span::def_id::DefId;

use crate::ctfe;
use crate::ir;

use super::atomic::check_core_call;
use super::closures::{ClosureTemps, closure_call};
use super::drops::{
    check_drop_glue_tree, lower_validated_drop_terminator, model_needs_drop_ignoring_manually_drop,
    unwind_action,
};
use super::generics::{
    LocalCallTarget, canonical_def_path, generic_call_instance, instance_slot,
    is_uninstantiated_callable, item_identity,
};
use super::places::{local, place};
use super::rvalues::{bin_op, operand};
use super::types::ty;
use super::{CalleeRef, RawTerminator, Result};

pub(super) use self::box_clone::*;
pub(super) use self::callees::*;
pub(super) use self::core_ops::*;
pub(crate) use self::core_paths::*;
pub(crate) use self::non_null::check_non_null_rvalue;
pub(super) use self::non_null::*;
pub(crate) use self::panic_format::{PanicFormatErasure, compute_panic_format_erasure};
pub(super) use self::partial_eq_ord::*;
pub(super) use self::sysroot_num::*;
pub(super) use self::sysroot_traits::*;

// RUSTC-WORKAROUND(#4364): codegen rewrites `Use` calls after capture.
/// Fail closed on `TerminatorKind::Call` with `CallSource::Use` before any
/// future `Call` lowering can run.
///
/// Under `#![feature(ergonomic_clones)]`, `rustc_codegen_ssa` runs
/// `optimize_use_clone` after `Runtime(PostCleanup)` capture (`"Replace
/// `clone` calls that come from `use` statements with direct copies if
/// possible."`), which can rewrite `CallSource::Use` calls on `&T` (`T: Copy`)
/// to bitwise copies even when `<T as Clone>::clone` is non-trivial, diverging
/// from captured MIR and Miri.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L217-L224
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L350-L407
pub(super) fn check_call_source(call_source: mir::CallSource) -> Result<()> {
    match call_source {
        mir::CallSource::Use => Err(
            "CallSource::Use call terminators are unsupported: post-capture \
             optimize_use_clone may rewrite Clone::clone to a bitwise copy \
             for Copy types, diverging from captured MIR"
                .into(),
        ),
        mir::CallSource::Normal
        | mir::CallSource::OverloadedOperator
        | mir::CallSource::MatchCmp
        | mir::CallSource::Misc => Ok(()),
    }
}

/// Whether capture should lower admitted diverging `core::panicking::*` calls
/// (`panic` and `panic_nounwind` with a shared `&str` operand, and
/// literal-message `panic_fmt` panics admitted by
/// `compute_panic_abort_lowering`) into Profile v2
/// [`ir::CoreCallOp::PanicAbort`] terminators. Enabled only under
/// `-Cpanic=abort` without a crate-local `#[panic_handler]`; otherwise
/// `evalCorePanicAbort` would always fault `.unsupported`, so keeping
/// `Terminator::Unsupported` avoids forcing Profile v2 on Profile v1 programs
/// (including those with intra-crate calls).
pub(super) fn admit_core_panicking_abort(tcx: TyCtxt<'_>) -> bool {
    tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort
        && !tcx.lang_items().iter().any(|(lang_item, def)| {
            def.is_local() && matches!(lang_item, rustc_hir::LangItem::PanicImpl)
        })
}

/// Whether a diverging call is `core::hint::unreachable_unchecked()`, which
/// [`terminator`] lowers to `ir::Terminator::Unreachable`: "Reaching this
/// function is *Undefined Behavior*."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/hint.rs
///
/// The lowering needs no panic-strategy gate. The callee takes no operands
/// and never returns, so the lowering drops only the callee's own behavior,
/// and Lean's `.fault .undefined` permits any behavior there.
///
/// The callee must be the sysroot `core` function, with no generic arguments
/// and no operands, so that no other diverging call is lowered as undefined
/// behavior.
pub(super) fn is_unreachable_unchecked_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    func: &mir::Operand<'tcx>,
    arg_count: usize,
) -> bool {
    let Some((_, generic_args, path)) = direct_core_call_callee(tcx, func) else {
        return false;
    };
    path == "core::hint::unreachable_unchecked" && generic_args.is_empty() && arg_count == 0
}

/// `SwitchInt` evaluates its operand and selects an explicit or otherwise edge.
/// `Assert` "Evaluates the operand, which must have type `bool`. If it is not
/// equal to `expected`, initiates a panic." Its condition, expected value,
/// message kind, target, and [`unwind_action`] are preserved without
/// normalization.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L853-L870
/// `Unreachable` is retained because "Executing this terminator is UB."
/// Diverging calls (`TerminatorKind::Call { target: None, .. }`, e.g.
/// `zx_process_exit -> !` or `_start -> !`) never return to a continuation
/// block (`target` is "Where to go after this call returns. If none, the
/// call necessarily diverges."). Under `-Cpanic=abort` without a crate-local
/// `#[panic_handler]`, calls to `core::panicking::{panic, panic_nounwind}`
/// carrying a shared `&str` operand lower 1:1 to `ir::Terminator::CoreCall`
/// (`CoreCallOp::PanicAbort`) with that operand. A diverging
/// `core::hint::unreachable_unchecked()` call lowers to
/// `ir::Terminator::Unreachable` under either panic strategy
/// ([`is_unreachable_unchecked_call`]). Every other diverging call
/// (after [`check_call_source`], including `core::panicking::panic_fmt`)
/// lowers to `ir::Terminator::Unsupported`
/// (`Trusted.MirAst.TerminatorKind.unsupported`), which steps fail-closed to
/// `.fault .unsupported` in `Trusted.MirSemantics` if reachable while
/// permitting verified functions whose diverging guard branches are proved
/// unreachable.
/// Returning calls (`target: Some(_)`) without cleanup unwinds admit four
/// callee classes: intra-crate calls ([`RawTerminator::LocalCall`], direct or
/// dispatched to a crate-local impl by [`local_trait_impl_callee`]),
/// the provided `PartialEq::ne` on crate-local types
/// ([`default_partial_eq_ne`], [`RawTerminator::LocalCallNe`], Profile v2),
/// the closed [`ir::CoreCallOp`] table (Profile v2), and audited `core::num`
/// sysroot calls ([`verify_sysroot_num_call`], both profiles). A sysroot
/// `core` callee in the `CoreCallOp` table always lowers to `CoreCall`.
/// `Drop` is admitted in Profile v2 for unprojected locals and `*r`
/// dereferences (`r: &mut Vec<T>` or `&mut Box<P>`) whose drop glue contains
/// only `Vec`, `Box` (`Global` allocator), structs/tuples/arrays, and `Option`
/// over admitted owned data, with no user `Drop` impls, `ManuallyDrop`, or
/// self-recursive structs ([`check_drop_glue_tree`]).
/// `FalseEdge { real_target, .. }` and `FalseUnwind { real_target, .. }` are
/// operationally unconditional jumps to `real_target` ("At runtime this is
/// semantically just a goto"; `CleanupPostBorrowck` lowers both to `Goto`), so
/// capture lowers them to [`ir::Terminator::Goto`]. Indirect calls, other
/// generic or external callees, unwinds, tail calls, assembly, and other
/// terminators stay refused at capture time. `TerminatorKind::Call` runs
/// [`check_call_source`] first so `CallSource::Use` fails closed even for
/// diverging calls.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L918-L950
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/cleanup_post_borrowck.rs#L67-L74
///
/// Profile v2-only `Assert`s, `Drop`, the provided `ne`, and all `CoreCall`s
/// (both returning ops and diverging `PanicAbort`) select Profile v2;
/// `capture::collect` refuses both Profile v2 and `Assert`-bearing Profile v1
/// bodies under `--stdlib-crate`, where language items such as the `panic_*`
/// family would otherwise shape captured behavior. Admitting other returning
/// calls also widens what `capture.rs` must check under `--stdlib-crate` and
/// what metadata-only emission must evaluate (callee `required_consts`);
/// update `check_stdlib_capability` and the emission note in `capture::run`
/// first.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L692-L740
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L800-L821
pub(super) fn terminator<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    term: &mir::TerminatorKind<'tcx>,
    instances: &mut Vec<ty::Instance<'tcx>>,
    erased_cleanup_blocks: Option<&[bool]>,
    closure_temps: &mut ClosureTemps,
) -> Result<RawTerminator> {
    let local_decls = &body.local_decls;
    Ok(match term {
        mir::TerminatorKind::Goto { target }
        | mir::TerminatorKind::FalseEdge {
            real_target: target,
            ..
        }
        | mir::TerminatorKind::FalseUnwind {
            real_target: target,
            ..
        } => RawTerminator::Resolved(ir::Terminator::Goto {
            block: target.as_u32(),
        }),
        mir::TerminatorKind::SwitchInt { discr, targets } => {
            RawTerminator::Resolved(ir::Terminator::SwitchInt {
                operand: operand(tcx, typing_env, discr)?,
                targets: targets
                    .iter()
                    .map(|(value, block)| (value, block.as_u32()))
                    .collect(),
                otherwise: targets.otherwise().as_u32(),
            })
        }
        mir::TerminatorKind::Assert {
            cond,
            expected,
            msg,
            target,
            unwind,
        } => {
            let unwind = unwind_action(*unwind, "assert", erased_cleanup_blocks)?;
            let msg_ir = match &**msg {
                mir::AssertMessage::Overflow(op, ..) => ir::AssertKind::Overflow {
                    op: bin_op(*op)?,
                },
                mir::AssertMessage::OverflowNeg(..) => ir::AssertKind::OverflowNeg,
                mir::AssertMessage::DivisionByZero(..) => ir::AssertKind::DivByZero,
                mir::AssertMessage::RemainderByZero(..) => ir::AssertKind::RemByZero,
                mir::AssertMessage::BoundsCheck { .. } => ir::AssertKind::BoundsCheck,
                mir::AssertMessage::MisalignedPointerDereference { .. } => {
                    ir::AssertKind::MisalignedPtrDeref
                }
                mir::AssertMessage::NullPointerDereference => ir::AssertKind::NullPtrDeref,
                other => return Err(format!("unsupported assert message: {other:?}")),
            };
            RawTerminator::Resolved(ir::Terminator::Assert {
                cond: operand(tcx, typing_env, cond)?,
                expected: *expected,
                msg: msg_ir,
                target: target.as_u32(),
                unwind,
            })
        }
        mir::TerminatorKind::Return => RawTerminator::Resolved(ir::Terminator::Ret),
        mir::TerminatorKind::Unreachable => RawTerminator::Resolved(ir::Terminator::Unreachable),
        mir::TerminatorKind::Call {
            func,
            args,
            destination,
            target,
            unwind,
            call_source,
            fn_span: _,
        } => {
            check_call_source(*call_source)?;
            let Some(target_bb) = target else {
                if admit_core_panicking_abort(tcx)
                    && destination.projection.is_empty()
                    && body.local_decls[destination.local].ty.is_never()
                    && args.len() == 1
                    && let Ok(uw) = unwind_action(*unwind, "call", erased_cleanup_blocks)
                    && let Some((_, generic_args, path)) = direct_core_call_callee(tcx, func)
                    && generic_args.is_empty()
                    && matches!(
                        path.as_str(),
                        "core::panicking::panic" | "core::panicking::panic_nounwind"
                    )
                    && matches!(
                        ty(tcx, args[0].node.ty(body, tcx)),
                        Ok(ir::Ty::Ref {
                            mutability: ir::Mutability::Shared,
                            pointee,
                        }) if *pointee == ir::Ty::Str
                    )
                    && let Ok(msg_arg) = operand(tcx, typing_env, &args[0].node)
                {
                    return Ok(RawTerminator::Resolved(ir::Terminator::CoreCall {
                        op: ir::CoreCallOp::PanicAbort,
                        args: vec![msg_arg],
                        dst: place(tcx, destination)?,
                        target: None,
                        unwind: uw,
                    }));
                }
                ctfe::check_diverging_call_no_location(tcx, typing_env, body, func, args)?;
                if is_unreachable_unchecked_call(tcx, func, args.len()) {
                    return Ok(RawTerminator::Resolved(ir::Terminator::Unreachable));
                }
                return Ok(RawTerminator::Resolved(ir::Terminator::Unsupported));
            };
            let mir::Operand::Constant(const_op) = func else {
                return Err(format!("indirect calls are unsupported: {func:?}"));
            };
            if !matches!(
                const_op.const_,
                mir::Const::Val(mir::ConstValue::ZeroSized, _)
            ) {
                return Err(format!("non-zero-sized call callee is unsupported: {func:?}"));
            }
            let ty::FnDef(callee_did, generic_args) = *const_op.const_.ty().kind() else {
                return Err(format!(
                    "calls through non-FnDef values are unsupported: {:?}",
                    const_op.const_.ty()
                ));
            };
            // Foreign items with unwinding ABIs (such as `ForeignMod`
            // `extern "C-unwind"` / `extern "system-unwind"` declarations, or
            // any future unwinding foreign ABI) can still unwind under
            // `-Cpanic=abort` (`rustc_middle::ty::layout::fn_can_unwind`
            // returns `true` for foreign unwinding ABIs), so
            // `AbortUnwindingCalls` retains live `UnwindAction::Cleanup` edges
            // on calls to them. Pass `None` for all `tcx.is_foreign_item`
            // callees so live `Cleanup` edges on foreign calls fail closed
            // immediately while admitted `extern "Rust"`, `extern "C"`, and
            // `extern "system"` foreign stubs (whose `unwind` is `Unreachable`
            // under `-Cpanic=abort`) stay admitted.
            let call_erased_cleanup =
                erased_cleanup_blocks.filter(|_| !tcx.is_foreign_item(callee_did));
            // A `Fn*` trait call on a static closure is a direct call of the
            // closure body with its argument tuple untupled.
            if let Some(call) = closure_call(
                tcx,
                typing_env,
                body,
                term,
                *destination,
                callee_did,
                generic_args,
                args,
                closure_temps,
            )? {
                return Ok(RawTerminator::LocalCall {
                    callee: call.callee,
                    args: call.args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
                });
            }
            let args = args
                .iter()
                .map(|spanned| operand(tcx, typing_env, &spanned.node))
                .collect::<Result<Vec<_>>>()?;
            if let Some(callee) =
                local_trait_impl_callee(tcx, typing_env, callee_did, generic_args)?
            {
                match callee {
                    LocalCallTarget::Def(callee) => RawTerminator::LocalCall {
                        callee,
                        args,
                        dst: local(destination)?,
                        target: Some(target_bb.as_u32()),
                        unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
                    },
                    LocalCallTarget::Instance(instance) => RawTerminator::InstanceCall {
                        slot: instance_slot(instances, instance),
                        args,
                        dst: local(destination)?,
                        target: Some(target_bb.as_u32()),
                        unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
                    },
                }
            } else if let Some(eq_callee) =
                default_partial_eq_ne(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::LocalCallNe {
                    eq_callee: callee_ref(instances, eq_callee),
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
                }
            } else if let Some((callee, greater, or_equal)) =
                default_partial_ord(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::LocalCallVia {
                    via: ir::CallVia::PartialOrd { greater, or_equal },
                    callee: callee_ref(instances, callee),
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
                }
            } else if let Some(forwarded) =
                ref_forwarded_local_partial_eq(tcx, typing_env, callee_did, generic_args)?
            {
                let (callee, negate) = match forwarded {
                    RefForwardedPartialEq::Call(callee) => (callee, false),
                    RefForwardedPartialEq::Ne(eq_callee) => (eq_callee, true),
                };
                RawTerminator::LocalCallVia {
                    via: ir::CallVia::RefPartialEq { negate },
                    callee: callee_ref(instances, callee),
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
                }
            } else if let Some((callee, pointee)) =
                local_box_clone(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::LocalCallVia {
                    via: ir::CallVia::BoxClone { pointee },
                    callee: callee_ref(instances, callee),
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
                }
            } else if let Some((trait_id, slot_idx)) =
                virtual_trait_call(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::Resolved(ir::Terminator::VtableCall {
                    trait_id,
                    slot_idx,
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
                })
            } else if let Some(path) = core_or_alloc_def_path(tcx, callee_did) {
                // `core_or_alloc_def_path` pins the callee to the authenticated
                // sysroot `core` or `alloc`, so neither a crate-local
                // `mod core` nor a local crate built with `--crate-name core`
                // reaches this branch. The closed Profile v2 `CoreCallOp`
                // table takes precedence;
                // remaining `core::num` arithmetic goes through the shared
                // sysroot path (both profiles), where `verify_sysroot_num_call`
                // re-checks the callee's `instance_mir` shape.
                match core_call_op(tcx, typing_env, callee_did, generic_args).and_then(|op| {
                    check_core_call(tcx, callee_did, generic_args, &op).map(|()| op)
                }) {
                    Ok(op) => {
                        let unwind = unwind_action(*unwind, "call", call_erased_cleanup)?;
                        RawTerminator::Resolved(ir::Terminator::CoreCall {
                            op,
                            args,
                            dst: place(tcx, destination)?,
                            target: Some(target_bb.as_u32()),
                            unwind,
                        })
                    }
                    Err(core_err) => {
                        if parse_sysroot_num_path(&path).is_none() {
                            return Err(core_err);
                        }
                        if !generic_args.is_empty() {
                            return Err(format!(
                                "sysroot numeric function `{path}` unexpectedly instantiated"
                            ));
                        }
                        let op = verify_sysroot_num_call(tcx, callee_did, &path)?;
                        RawTerminator::Resolved(ir::Terminator::SysrootCall {
                            op,
                            args,
                            dst: local(destination)?,
                            target: Some(target_bb.as_u32()),
                            unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
                        })
                    }
                }
            } else {
                let path = canonical_def_path(tcx, callee_did);
                let Some(local_callee) = callee_did.as_local() else {
                    return Err(format!("calls to external function `{path}` are unsupported"));
                };
                if !is_uninstantiated_callable(tcx, callee_did) {
                    let instance = generic_call_instance(tcx, callee_did, generic_args, &path)?;
                    return Ok(RawTerminator::InstanceCall {
                        slot: instance_slot(instances, instance),
                        args,
                        dst: local(destination)?,
                        target: Some(target_bb.as_u32()),
                        unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
                    });
                }
                RawTerminator::LocalCall {
                    callee: local_callee,
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
                }
            }
        }
        mir::TerminatorKind::Drop {
            place: dropped,
            target,
            unwind,
            replace: _,
            drop,
            async_fut,
        } => {
            // `drop` and `async_fut` exist only "for async drop".
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L784-L787
            if drop.is_some() || async_fut.is_some() {
                return Err("async drop terminators are unsupported".into());
            }
            let unwind_ir = unwind_action(*unwind, "drop", erased_cleanup_blocks)?;
            // After drop elaboration, "`Drop` terminators are a complete nop
            // for types that have no drop glue. For other types, `Drop`
            // terminators behave exactly like a call to
            // `core::mem::drop_glue` with a reference to the given place."
            // The `replace` flag "should only be used for diagnostic purposes,
            // and does not have any operational meaning." Upstream's required
            // `RemoveUnneededDrops` pass rewrites `!ty.needs_drop(...)` `Drop`
            // terminators to `Goto { target }`, `codegen_drop_terminator`
            // emits a direct branch to `target` when `resolve_drop_glue` is
            // `DropGlue(_, None)`, and Miri's `eval_terminator` jumps directly
            // to `target` without running drop glue. Elaboration has already
            // resolved drop flags: a place that is not maybe-initialized
            // becomes `DropStyle::Dead` (the `Drop` is replaced by a `Goto`),
            // and a maybe-uninitialized one is guarded by an explicit boolean
            // flag local and `SwitchInt`.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L742-L760
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/elaborate_drops.rs#L187-L192
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/remove_unneeded_drops.rs#L16-L33
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/block.rs#L595-L612
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/step.rs#L599-L617
            let raw_dropped_ty = dropped.ty(local_decls, tcx).ty;
            let dropped_ty = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(raw_dropped_ty))
                .map_err(|_| {
                    format!("Drop of unnormalizable type {raw_dropped_ty:?} is unsupported")
                })?;
            if dropped_ty.has_non_region_param()
                || dropped_ty.has_non_region_infer()
                || dropped_ty.references_error()
            {
                return Err(format!("Drop of generic type {dropped_ty:?} is unsupported"));
            }
            // If `needs_drop` "returns `false`, then `ty` definitely has no
            // destructor (i.e., no drop glue)". Cross-check that drop glue
            // resolution for such a type is the empty `DropGlue(_, None)` shim,
            // validate `dropped_ty` through `ty`, and verify that the model's
            // drop-glue predicate (with `ManuallyDrop<T>` suppressing drop glue
            // on the elided path) agrees with `rustc`.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/util.rs#L1288-L1290
            let needs_drop = dropped_ty.needs_drop(tcx, typing_env);
            let model_ty = ty(tcx, dropped_ty)?;
            if needs_drop {
                check_drop_glue_tree(tcx, typing_env, dropped_ty, &mut Vec::new())?;
                // A live `Terminator::Drop` executes Lean's `tyNeedsDropV2` /
                // `dropGlueV2` on `model_ty`, so `model_ty.needs_drop_v2()`
                // must agree with `rustc`.
                if !model_ty.needs_drop_v2() {
                    return Err(format!(
                        "Drop of {dropped_ty:?}: rustc `needs_drop` is true, but the \
                         model's drop-glue predicate disagrees"
                    ));
                }
            } else {
                if !matches!(
                    ty::Instance::resolve_drop_glue(tcx, dropped_ty).def,
                    ty::InstanceKind::DropGlue(_, None)
                ) {
                    return Err(format!(
                        "Drop of {dropped_ty:?}: `needs_drop` is false but drop glue is not empty"
                    ));
                }
                if model_needs_drop_ignoring_manually_drop(
                    tcx,
                    typing_env,
                    dropped_ty,
                    &mut Vec::new(),
                )? {
                    return Err(format!(
                        "Drop of {dropped_ty:?}: rustc `needs_drop` is false, but the \
                         model's drop-glue predicate disagrees"
                    ));
                }
            }
            let place_ir = place(tcx, dropped)?;
            RawTerminator::Resolved(lower_validated_drop_terminator(
                needs_drop, place_ir, *target, unwind_ir,
            ))
        }
        other => return Err(format!("unsupported terminator: {other:?}")),
    })
}

fn callee_ref<'tcx>(
    instances: &mut Vec<ty::Instance<'tcx>>,
    target: LocalCallTarget<'tcx>,
) -> CalleeRef {
    match target {
        LocalCallTarget::Def(callee) => CalleeRef::Local(callee),
        LocalCallTarget::Instance(instance) => {
            CalleeRef::Instance(instance_slot(instances, instance))
        }
    }
}

/// Resolve a trait method call that dispatches to a crate-local impl item,
/// such as `<Pair as PartialEq>::eq` for `a == b`, or return `None` when the
/// call does not resolve to a different crate-local item.
///
/// `Instance::try_resolve` "is used to find the precise code that will run
/// for a trait method invocation, if known". The resolved item must satisfy
/// the same restrictions as a direct intra-crate callee (either an
/// uninstantiated method or a concrete monomorphic instance of a generic
/// impl method; `#[track_caller]` is admitted because the callee body is
/// itself captured and cannot observe `caller_location`).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L471-L476
pub(super) fn local_trait_impl_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<LocalCallTarget<'tcx>>> {
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. }))
            if resolved != def_id =>
        {
            resolved
        }
        _ => return Ok(None),
    };
    let Some(local) = resolved.as_local() else {
        return Ok(None);
    };
    let path = item_identity(tcx, resolved);
    if !matches!(tcx.def_kind(resolved), DefKind::AssocFn) {
        return Err(format!(
            "calls to generic or monomorphized functions (`{path}`) are unsupported"
        ));
    }
    // A generic impl item (a generic method, or one of a generic impl) runs
    // as the monomorphic instance the call resolves to.
    if !is_uninstantiated_callable(tcx, resolved) {
        let instance = generic_call_instance(tcx, def_id, fn_args, &path)?;
        return Ok(Some(LocalCallTarget::Instance(instance)));
    }
    Ok(Some(LocalCallTarget::Def(local)))
}

/// Resolve a trait method call that dispatches dynamically through a
/// `&dyn Trait` / `&mut dyn Trait` vtable, returning
/// `Some((trait_id, slot_idx))` when `Instance::try_resolve` yields
/// `InstanceKind::Virtual(trait_item_id, slot_idx)`.
///
/// Upstream `InstanceKind::Virtual(DefId, usize)` models "Dynamic dispatch to
/// `<dyn Trait as Trait>::fn`" ("Calls to `Virtual` instances must be
/// codegen'd as virtual calls through the vtable"), where `slot_idx` equals
/// `tcx.first_method_vtable_slot(trait_ref) + offset` and indexes directly
/// into the full `tcx.vtable_entries(trait_ref)` slice, including the leading
/// `COMMON_VTABLE_ENTRIES` (`MetadataDropInPlace`, `MetadataSize`,
/// `MetadataAlign` at slots `0`, `1`, `2`), as interpreted in
/// `rustc_const_eval` (`vtable_entries.get(idx)` yielding
/// `ty::VtblEntry::Method(fn_inst)`).
///
/// Refuses non-local, non-method, generic (non-lifetime), `#[track_caller]`,
/// unnormalizable, `unsafe`, variadic, or non-Rust-ABI virtual calls before
/// emitting `slot_idx`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L109-L117
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/vtable.rs#L45-L51
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ty_utils/src/instance.rs#L251-L260
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/call.rs#L695-L750
fn virtual_trait_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<(u32, usize)>> {
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) {
        Ok(Some(ty::Instance {
            def: ty::InstanceKind::Virtual(trait_item_id, slot_idx),
            args: rcvr_args,
        })) => (trait_item_id, slot_idx, rcvr_args),
        _ => return Ok(None),
    };
    let (trait_item_id, slot_idx, rcvr_args) = resolved;
    let path = canonical_def_path(tcx, trait_item_id);
    if !trait_item_id.is_local() {
        return Err(format!("non-local virtual trait call `{path}` is unsupported"));
    }
    if !matches!(tcx.def_kind(trait_item_id), DefKind::AssocFn) {
        return Err(format!("virtual call to non-method `{path}` is unsupported"));
    }
    let gens = tcx.generics_of(trait_item_id);
    if gens
        .own_params
        .iter()
        .any(|p| !matches!(p.kind, ty::GenericParamDefKind::Lifetime))
    {
        return Err(format!(
            "virtual call to generic trait method `{path}` is unsupported"
        ));
    }
    if ctfe::def_requires_caller_location(tcx, def_id)
        || ctfe::def_requires_caller_location(tcx, trait_item_id)
        || tcx
            .codegen_fn_attrs(trait_item_id)
            .flags
            .contains(CodegenFnAttrFlags::TRACK_CALLER)
    {
        return Err(format!(
            "virtual call to #[track_caller] trait method `{path}` is unsupported"
        ));
    }
    let bound_sig = tcx.fn_sig(trait_item_id).instantiate(tcx, rcvr_args);
    let Ok(norm_sig) = tcx.try_normalize_erasing_regions(typing_env, bound_sig) else {
        return Err(format!(
            "failed to normalize virtual trait method signature `{path}`"
        ));
    };
    let sig = tcx.instantiate_bound_regions_with_erased(norm_sig);
    if sig.abi() != ExternAbi::Rust || sig.c_variadic() || sig.safety().is_unsafe() {
        return Err(format!(
            "unsafe, variadic, or non-Rust ABI virtual trait method `{path}` is unsupported"
        ));
    }
    let Some(self_ty) = rcvr_args.first().and_then(|a| a.as_type()) else {
        return Err(format!("missing virtual receiver type for `{path}`"));
    };
    let ir::Ty::DynTrait { trait_id } = ty(tcx, self_ty)? else {
        return Err(format!(
            "virtual receiver {self_ty:?} is not dyn Trait in `{path}`"
        ));
    };
    Ok(Some((trait_id, slot_idx)))
}
