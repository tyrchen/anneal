// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeSet;

use rustc_abi::Size;
use rustc_ast::Mutability;
use rustc_middle::mir;
use rustc_middle::mir::interpret::{AllocRange, Allocation};

use crate::ir::{self, ConstLit, IntTy, IntWidth};
use crate::mir_shared::read_rodata_scalar_from_alloc;

use super::calls::*;
use super::drops::*;
use super::rvalues::*;

#[test]
fn use_retag_is_admitted_only_for_retag_noop_types() {
    let u64_ty = ir::Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    assert!(ir::check_use_retag(&u64_ty, false).is_ok());
    assert!(ir::check_use_retag(&u64_ty, true).is_ok());
    assert!(ir::check_use_retag(&ir::Ty::Bool, true).is_ok());
    assert!(ir::check_use_retag(&ir::Ty::Unit, true).is_ok());
    let ety = ir::EnumTy::try_new(
        1,
        IntTy {
            width: IntWidth::Isize,
            signed: true,
        },
        ir::EnumTagRepr::Scalar(IntTy {
            width: IntWidth::I8,
            signed: false,
        }),
        vec![0, 1],
    )
    .unwrap();
    assert!(ir::check_use_retag(&ir::Ty::Enum(ety), true).is_ok());
}

#[test]
fn unsupported_statement_default_deny_fails_closed() {
    let err = reject_unsupported_statement(&mir::StatementKind::ConstEvalCounter)
        .expect_err("ConstEvalCounter must fail closed");
    assert!(err.contains("unsupported statement"), "{err}");
}

#[test]
fn enum_ty_constructor_enforces_discriminant_and_tag_invariants() {
    let isize_discr = IntTy {
        width: IntWidth::Isize,
        signed: true,
    };
    assert!(ir::EnumTy::try_new(1, isize_discr, ir::EnumTagRepr::ZeroSized, vec![0]).is_ok());
    assert!(ir::EnumTy::try_new(1, isize_discr, ir::EnumTagRepr::ZeroSized, vec![]).is_err());
    assert!(
        ir::EnumTy::try_new(1, isize_discr, ir::EnumTagRepr::ZeroSized, vec![0, 1]).is_err()
    );
    let i8_signed = ir::EnumTagRepr::Scalar(IntTy {
        width: IntWidth::I8,
        signed: true,
    });
    let u8_unsigned = ir::EnumTagRepr::Scalar(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    assert!(
        ir::EnumTy::try_new(2, isize_discr, i8_signed, vec![u128::from(u64::MAX), 0, 1])
            .is_ok()
    );
    assert!(ir::EnumTy::try_new(2, isize_discr, i8_signed, vec![7, 7]).is_err());
    assert!(
        ir::EnumTy::try_new(
            2,
            isize_discr,
            u8_unsigned,
            vec![u128::from(u64::MAX), 0, 1]
        )
        .is_err()
    );
    assert!(
        ir::EnumTy::try_new(
            3,
            IntTy {
                width: IntWidth::I8,
                signed: false,
            },
            u8_unsigned,
            vec![256]
        )
        .is_err()
    );
}

#[test]
fn body_and_program_constructors_enforce_static_admission_and_unique_identities() {
    let block = ir::Block {
        statements: vec![],
        terminator: ir::Terminator::Ret,
    };
    assert!(
        ir::Body::try_new(
            0,
            false,
            vec![ir::Ty::Unit],
            vec![],
            "rust-path-v1::empty".into(),
        )
        .is_err()
    );
    assert!(
        ir::Body::try_new(
            1,
            false,
            vec![ir::Ty::Unit],
            vec![block.clone()],
            "rust-path-v1::bad_args".into(),
        )
        .is_err()
    );
    assert!(
        ir::Body::try_new(
            0,
            false,
            vec![ir::Ty::Unit],
            vec![ir::Block {
                statements: vec![ir::Statement::StorageLive { local: 3 }],
                terminator: ir::Terminator::Ret,
            }],
            "rust-path-v1::oob_storage".into(),
        )
        .is_err()
    );

    let valid = ir::Body::try_new(
        0,
        false,
        vec![ir::Ty::Unit],
        vec![block],
        "rust-path-v1::entry".into(),
    )
    .unwrap();
    assert!(ir::Program::try_new(ir::Scope::Crate { excluded_traits: BTreeSet::new() }, vec![]).is_err());
    assert!(
        ir::Program::try_new(
            ir::Scope::SelectedUnit {
                roots: std::collections::BTreeSet::new(),
                instantiations: std::collections::BTreeSet::new(),
            },
            vec![valid.clone()],
        )
        .is_err()
    );
    let duplicate =
        ir::Program::try_new(ir::Scope::Crate { excluded_traits: BTreeSet::new() }, vec![valid.clone(), valid]).unwrap_err();
    assert!(duplicate.contains("ambiguous captured function identity"));
}

#[test]
fn body_constructor_rejects_storage_dead_return_place_and_invalid_constants() {
    let u8_ty = ir::Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let storage_dead_ret = ir::Body::try_new(
        0,
        false,
        vec![u8_ty.clone()],
        vec![ir::Block {
            statements: vec![ir::Statement::StorageDead { local: 0 }],
            terminator: ir::Terminator::Ret,
        }],
        "rust-path-v1::dead_ret".into(),
    )
    .unwrap_err();
    assert!(storage_dead_ret.contains("StorageDead on return place _0"));

    let u8_overflow = ir::Body::try_new(
        0,
        false,
        vec![u8_ty.clone()],
        vec![ir::Block {
            statements: vec![ir::Statement::Assign {
                local: 0,
                value: ir::Rvalue::Use {
                    operand: ir::Operand::Constant {
                        ty: u8_ty.clone(),
                        lit: ConstLit::Scalar { bits: 300 },
                    },
                    with_retag: false,
                },
            }],
            terminator: ir::Terminator::Ret,
        }],
        "rust-path-v1::u8_overflow".into(),
    )
    .unwrap_err();
    assert!(u8_overflow.contains("exceeds 8-bit width"));

    let signed_enum = ir::EnumTy::try_new(
        7,
        IntTy {
            width: IntWidth::Isize,
            signed: true,
        },
        ir::EnumTagRepr::Scalar(IntTy {
            width: IntWidth::I8,
            signed: true,
        }),
        vec![u128::from(u64::MAX), 0, 1],
    )
    .unwrap();
    let enum_ty = ir::Ty::Enum(signed_enum);
    let enum_tag_overflow = ir::Body::try_new(
        0,
        false,
        vec![enum_ty.clone()],
        vec![ir::Block {
            statements: vec![ir::Statement::Assign {
                local: 0,
                value: ir::Rvalue::Use {
                    operand: ir::Operand::Constant {
                        ty: enum_ty.clone(),
                        lit: ConstLit::Scalar { bits: 256 },
                    },
                    with_retag: false,
                },
            }],
            terminator: ir::Terminator::Ret,
        }],
        "rust-path-v1::enum_overflow".into(),
    )
    .unwrap_err();
    assert!(enum_tag_overflow.contains("exceeds 8-bit tag width"));

    let enum_bad_variant = ir::Body::try_new(
        0,
        false,
        vec![enum_ty.clone()],
        vec![ir::Block {
            statements: vec![ir::Statement::Assign {
                local: 0,
                value: ir::Rvalue::Use {
                    operand: ir::Operand::Constant {
                        ty: enum_ty.clone(),
                        lit: ConstLit::Scalar { bits: 5 },
                    },
                    with_retag: false,
                },
            }],
            terminator: ir::Terminator::Ret,
        }],
        "rust-path-v1::enum_bad_variant".into(),
    )
    .unwrap_err();
    assert!(enum_bad_variant.contains("does not match any declared variant"));

    let valid_neg = ir::Body::try_new(
        0,
        false,
        vec![enum_ty.clone()],
        vec![ir::Block {
            statements: vec![ir::Statement::Assign {
                local: 0,
                value: ir::Rvalue::Use {
                    operand: ir::Operand::Constant {
                        ty: enum_ty,
                        lit: ConstLit::Scalar { bits: 0xff },
                    },
                    with_retag: false,
                },
            }],
            terminator: ir::Terminator::Ret,
        }],
        "rust-path-v1::enum_neg_tag".into(),
    )
    .unwrap();
    let zst_enum = ir::Ty::Enum(
        ir::EnumTy::try_new(
            8,
            IntTy {
                width: IntWidth::Isize,
                signed: true,
            },
            ir::EnumTagRepr::ZeroSized,
            vec![42],
        )
        .unwrap(),
    );
    let valid_zst = ir::Body::try_new(
        0,
        false,
        vec![zst_enum.clone()],
        vec![ir::Block {
            statements: vec![ir::Statement::Assign {
                local: 0,
                value: ir::Rvalue::Use {
                    operand: ir::Operand::Constant {
                        ty: zst_enum,
                        lit: ConstLit::ZeroSized,
                    },
                    with_retag: false,
                },
            }],
            terminator: ir::Terminator::Ret,
        }],
        "rust-path-v1::enum_zst".into(),
    )
    .unwrap();
    let prog = ir::Program::try_new(
        ir::Scope::SelectedUnit {
            roots: std::collections::BTreeSet::from(["enum_neg_tag".into(), "enum_zst".into()]),
            instantiations: std::collections::BTreeSet::new(),
        },
        vec![valid_neg, valid_zst],
    )
    .unwrap();
    let rendered = crate::lean::render(&prog);
    assert!(
        rendered.contains("ConstLit.scalar (BitVec.ofNat 128 255)"),
        "{rendered}"
    );
    assert!(rendered.contains("ConstLit.zeroSized"), "{rendered}");

    let non_enum_discr = ir::Body::try_new(
        1,
        false,
        vec![u8_ty.clone(), u8_ty],
        vec![ir::Block {
            statements: vec![ir::Statement::Assign {
                local: 0,
                value: ir::Rvalue::Discriminant {
                    place: ir::Place {
                        local: 1,
                        projection: vec![],
                    },
                },
            }],
            terminator: ir::Terminator::Ret,
        }],
        "rust-path-v1::non_enum_discr".into(),
    )
    .unwrap_err();
    assert!(non_enum_discr.contains("requires an enum, Ordering, or Option place"));
}

#[test]
fn operator_and_cast_extractors_admit_modeled_variants_and_refuse_others() {
    assert_eq!(un_op(mir::UnOp::Not).unwrap(), ir::UnOp::Not);
    assert_eq!(un_op(mir::UnOp::Neg).unwrap(), ir::UnOp::Neg);
    assert_eq!(un_op(mir::UnOp::PtrMetadata).unwrap(), ir::UnOp::PtrMetadata);

    assert_eq!(
        cast_kind(mir::CastKind::IntToInt).unwrap(),
        ir::CastKind::IntToInt
    );
    assert_eq!(
        cast_kind(mir::CastKind::PtrToPtr).unwrap(),
        ir::CastKind::PtrToPtr
    );
    assert_eq!(
        cast_kind(mir::CastKind::PointerWithExposedProvenance).unwrap(),
        ir::CastKind::IntToPtr
    );
    assert_eq!(cast_kind(mir::CastKind::PointerExposeProvenance).unwrap(), ir::CastKind::PtrToInt);
    assert_eq!(cast_kind(mir::CastKind::Transmute).unwrap(), ir::CastKind::Transmute);
    for refused_cast in [
        mir::CastKind::FloatToInt,
        mir::CastKind::FloatToFloat,
        mir::CastKind::IntToFloat,
        mir::CastKind::FnPtrToPtr,
        mir::CastKind::Subtype,
    ] {
        let err = cast_kind(refused_cast).unwrap_err();
        assert!(err.contains("unsupported cast kind"), "{err}");
    }
    // `CleanupPostBorrowck` rewrites `MutToConstPointer` and
    // `ArrayToPointer` to `PtrToPtr` before `Runtime(PostCleanup)`, so
    // capture refuses every `PointerCoercion` except `Unsize`.
    use rustc_middle::ty::adjustment::PointerCoercion;
    assert_eq!(
        cast_kind(mir::CastKind::PointerCoercion(
            PointerCoercion::Unsize,
            mir::CoercionSource::Implicit,
        ))
        .unwrap(),
        ir::CastKind::Unsize
    );
    for coercion in [
        PointerCoercion::MutToConstPointer,
        PointerCoercion::ArrayToPointer,
        PointerCoercion::UnsafeFnPointer,
    ] {
        let err = cast_kind(mir::CastKind::PointerCoercion(
            coercion,
            mir::CoercionSource::Implicit,
        ))
        .unwrap_err();
        assert!(err.contains("unsupported cast kind"), "{err}");
    }

    assert_eq!(
        unwind_action(mir::UnwindAction::Continue, "call", None).unwrap(),
        ir::UnwindAction::Continue
    );
    assert_eq!(
        unwind_action(mir::UnwindAction::Unreachable, "call", None).unwrap(),
        ir::UnwindAction::Unreachable
    );
    for (reason, expected) in [
        (
            mir::UnwindTerminateReason::Abi,
            ir::UnwindAction::Terminate { reason: ir::UnwindTerminateReason::Abi },
        ),
        (
            mir::UnwindTerminateReason::InCleanup,
            ir::UnwindAction::Terminate { reason: ir::UnwindTerminateReason::InCleanup },
        ),
    ] {
        assert_eq!(
            unwind_action(mir::UnwindAction::Terminate(reason), "assert", None).unwrap(),
            expected
        );
    }
    let err = unwind_action(mir::UnwindAction::Cleanup(mir::START_BLOCK), "assert", None)
        .unwrap_err();
    assert!(err.contains("cleanup unwinds on assert are unsupported"), "{err}");

    // Under `-Cpanic=abort` Rust-ABI dead cleanup erasure
    // (`Some(cleanup_blocks)`), `Cleanup(target)` lowers to `Unreachable` iff
    // `target` is a validated erased cleanup block; non-cleanup or
    // out-of-bounds targets stay refused.
    let cleanup_mask = [false, true];
    let bb1 = mir::BasicBlock::from_u32(1);
    let bb2 = mir::BasicBlock::from_u32(2);
    assert_eq!(
        unwind_action(mir::UnwindAction::Cleanup(bb1), "call", Some(&cleanup_mask)).unwrap(),
        ir::UnwindAction::Unreachable
    );
    let err_non_cleanup = unwind_action(
        mir::UnwindAction::Cleanup(mir::START_BLOCK),
        "call",
        Some(&cleanup_mask),
    )
    .unwrap_err();
    assert!(
        err_non_cleanup.contains("cleanup unwinds on call are unsupported"),
        "{err_non_cleanup}"
    );
    let err_oob = unwind_action(
        mir::UnwindAction::Cleanup(bb2),
        "drop",
        Some(&cleanup_mask),
    )
    .unwrap_err();
    assert!(
        err_oob.contains("cleanup unwinds on drop are unsupported"),
        "{err_oob}"
    );

    for (mir_op, expected) in [
        (mir::BinOp::Shl, ir::BinOp::Shl),
        (mir::BinOp::ShlUnchecked, ir::BinOp::ShlUnchecked),
        (mir::BinOp::Shr, ir::BinOp::Shr),
        (mir::BinOp::ShrUnchecked, ir::BinOp::ShrUnchecked),
        (mir::BinOp::AddUnchecked, ir::BinOp::AddUnchecked),
        (mir::BinOp::SubUnchecked, ir::BinOp::SubUnchecked),
        (mir::BinOp::MulUnchecked, ir::BinOp::MulUnchecked),
        (mir::BinOp::Div, ir::BinOp::Div),
        (mir::BinOp::Rem, ir::BinOp::Rem),
        (mir::BinOp::AddWithOverflow, ir::BinOp::AddWithOverflow),
        (mir::BinOp::SubWithOverflow, ir::BinOp::SubWithOverflow),
        (mir::BinOp::MulWithOverflow, ir::BinOp::MulWithOverflow),
        (mir::BinOp::Cmp, ir::BinOp::Cmp),
        (mir::BinOp::Offset, ir::BinOp::Offset),
    ] {
        assert_eq!(bin_op(mir_op).unwrap(), expected);
    }
    // Pin every method-to-kind entry and the operator each kind's pinned
    // body must apply (`Trusted.MirSemantics.sysrootNumBinOp`).
    for (method, kind, op) in [
        ("unchecked_add", ir::SysrootNumKind::UncheckedAdd, mir::BinOp::AddUnchecked),
        ("unchecked_sub", ir::SysrootNumKind::UncheckedSub, mir::BinOp::SubUnchecked),
        ("unchecked_mul", ir::SysrootNumKind::UncheckedMul, mir::BinOp::MulUnchecked),
        ("wrapping_add", ir::SysrootNumKind::WrappingAdd, mir::BinOp::Add),
        ("wrapping_sub", ir::SysrootNumKind::WrappingSub, mir::BinOp::Sub),
        ("wrapping_mul", ir::SysrootNumKind::WrappingMul, mir::BinOp::Mul),
    ] {
        let path = format!("core::num::<impl u16>::{method}");
        let (ity, parsed) = parse_sysroot_num_path(&path).unwrap();
        assert_eq!(parsed, kind, "{method}");
        assert_eq!(ity, IntTy { width: IntWidth::I16, signed: false });
        assert_eq!(sysroot_kind_mir_op(kind), op, "{method}");
    }
    assert!(parse_sysroot_num_path("core::num::<impl u16>::saturating_add").is_none());
    assert!(parse_sysroot_num_path("core::num::<impl f32>::unchecked_add").is_none());
}

#[test]
fn call_source_use_fails_closed_while_other_call_sources_pass_guard() {
    let err = check_call_source(mir::CallSource::Use).unwrap_err();
    assert!(err.contains("CallSource::Use"), "{err}");
    assert!(err.contains("optimize_use_clone"), "{err}");

    for other in [
        mir::CallSource::Normal,
        mir::CallSource::OverloadedOperator,
        mir::CallSource::MatchCmp,
        mir::CallSource::Misc,
    ] {
        assert!(check_call_source(other).is_ok(), "{other:?}");
    }
}

#[test]
fn rodata_global_alloc_reader_enforces_immutability_init_bounds_endian_and_no_provenance() {
    use rustc_abi::{AddressSpace, Align, TargetDataLayout};
    use rustc_middle::mir::interpret::{AllocId, CtfeProvenance, Pointer, Scalar};
    use std::num::NonZero;

    let le_dl = TargetDataLayout::parse_from_llvm_datalayout_string(
        "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
        AddressSpace::ZERO,
    )
    .ok()
    .expect("valid little-endian data layout");
    let be_dl = TargetDataLayout::parse_from_llvm_datalayout_string(
        "E-m:e-p:64:64-i64:64-i128:128-n32:64-S128",
        AddressSpace::ZERO,
    )
    .ok()
    .expect("valid big-endian data layout");

    // 1. Valid immutable `.rodata` scalar at non-zero offset (little-endian).
    let bytes = [
        0xaa, 0xbb, 0x01, 0x00, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
    ];
    let ro_alloc: Allocation<CtfeProvenance> =
        Allocation::from_bytes(bytes.as_slice(), Align::EIGHT, Mutability::Not, ());
    assert_eq!(
        read_rodata_scalar_from_alloc(&le_dl, &ro_alloc, Size::from_bytes(3), 64).unwrap(),
        0x0807_0605_0403_0200
    );
    assert_eq!(
        read_rodata_scalar_from_alloc(&le_dl, &ro_alloc, Size::from_bytes(2), 8).unwrap(),
        1
    );

    // 2. Reject big-endian layouts, mutable allocations, and out-of-bounds
    // ranges.
    let be_err =
        read_rodata_scalar_from_alloc(&be_dl, &ro_alloc, Size::ZERO, 8).unwrap_err();
    assert!(be_err.contains("non-little-endian"), "{be_err}");

    let mut_alloc: Allocation<CtfeProvenance> =
        Allocation::from_bytes(bytes.as_slice(), Align::EIGHT, Mutability::Mut, ());
    let mut_err =
        read_rodata_scalar_from_alloc(&le_dl, &mut_alloc, Size::ZERO, 64).unwrap_err();
    assert!(mut_err.contains("mutable global allocations"), "{mut_err}");

    let oob_err =
        read_rodata_scalar_from_alloc(&le_dl, &ro_alloc, Size::from_bytes(8), 64).unwrap_err();
    assert!(oob_err.contains("exceeds allocation size"), "{oob_err}");

    // 3. Reject uninitialized bytes inside range.
    let mut uninit_alloc: Allocation<CtfeProvenance> = Allocation::from_bytes(
        [1u8, 2, 3, 4, 5, 6, 7, 8].as_slice(),
        Align::EIGHT,
        Mutability::Mut,
        (),
    );
    uninit_alloc.write_uninit(
        &le_dl,
        AllocRange {
            start: Size::from_bytes(2),
            size: Size::from_bytes(1),
        },
    );
    uninit_alloc.mutability = Mutability::Not;
    let uninit_err =
        read_rodata_scalar_from_alloc(&le_dl, &uninit_alloc, Size::ZERO, 64).unwrap_err();
    assert!(uninit_err.contains("unreadable global allocation"), "{uninit_err}");

    // 4. Reject pointer provenance inside the read range.
    let mut prov_alloc: Allocation<CtfeProvenance> =
        Allocation::from_bytes([0u8; 8].as_slice(), Align::EIGHT, Mutability::Mut, ());
    let ptr = Pointer::new(
        CtfeProvenance::from(AllocId(NonZero::new(7).unwrap())),
        Size::from_bytes(16),
    );
    prov_alloc
        .write_scalar(
            &le_dl,
            AllocRange {
                start: Size::ZERO,
                size: Size::from_bytes(8),
            },
            Scalar::from_pointer(ptr, &le_dl),
        )
        .unwrap();
    prov_alloc.mutability = Mutability::Not;
    let prov_err =
        read_rodata_scalar_from_alloc(&le_dl, &prov_alloc, Size::ZERO, 64).unwrap_err();
    assert!(prov_err.contains("provenance-bearing"), "{prov_err}");
}

#[test]
fn validate_dead_cleanup_blocks_enforces_unreachable_normal_edges() {
    use rustc_index::IndexVec;
    use rustc_span::DUMMY_SP;

    let make_block = |is_cleanup: bool, kind: mir::TerminatorKind<'static>| {
        mir::BasicBlockData::new(
            Some(mir::Terminator {
                source_info: mir::SourceInfo::outermost(DUMMY_SP),
                kind,
            }),
            is_cleanup,
        )
    };

    let bb0 = mir::START_BLOCK;
    let bb1 = mir::BasicBlock::from_u32(1);
    let bb2 = mir::BasicBlock::from_u32(2);
    let bb3 = mir::BasicBlock::from_u32(3);

    // 1. Valid body: bb0 returns, bb1 is a non-cleanup block branching to bb0,
    // and bb2 is a dead cleanup block unreachable from normal edges.
    let mut valid = IndexVec::new();
    valid.push(make_block(false, mir::TerminatorKind::Return));
    valid.push(make_block(false, mir::TerminatorKind::Goto { target: bb0 }));
    valid.push(make_block(true, mir::TerminatorKind::UnwindResume));
    assert_eq!(validate_dead_cleanup_blocks(&valid).unwrap(), vec![false, false, true]);

    // 2. Valid body with Drop unwind into cleanup bb2 and cleanup-to-cleanup
    // edge bb2 -> bb3.
    let mut valid_unwind = IndexVec::new();
    valid_unwind.push(make_block(
        false,
        mir::TerminatorKind::Drop {
            place: mir::Place::from(mir::RETURN_PLACE),
            target: bb1,
            unwind: mir::UnwindAction::Cleanup(bb2),
            replace: false,
            drop: None,
            async_fut: None,
        },
    ));
    valid_unwind.push(make_block(false, mir::TerminatorKind::Return));
    valid_unwind.push(make_block(true, mir::TerminatorKind::Goto { target: bb3 }));
    valid_unwind.push(make_block(true, mir::TerminatorKind::UnwindResume));
    assert_eq!(
        validate_dead_cleanup_blocks(&valid_unwind).unwrap(),
        vec![false, false, true, true]
    );

    // 3. Refuse cleanup entry block bb0.
    let mut cleanup_entry = IndexVec::new();
    cleanup_entry.push(make_block(true, mir::TerminatorKind::UnwindResume));
    let err = validate_dead_cleanup_blocks(&cleanup_entry).unwrap_err();
    assert!(err.contains("cleanup entry block bb0 is unsupported"), "{err}");

    // 4. Refuse normal Goto edge from non-cleanup bb0 to cleanup bb1.
    let mut goto_cleanup = IndexVec::new();
    goto_cleanup.push(make_block(false, mir::TerminatorKind::Goto { target: bb1 }));
    goto_cleanup.push(make_block(true, mir::TerminatorKind::UnwindResume));
    let err = validate_dead_cleanup_blocks(&goto_cleanup).unwrap_err();
    assert!(
        err.contains("normal control-flow edge from bb0 to cleanup block bb1 is unsupported"),
        "{err}"
    );

    // 5. Refuse SwitchInt targeting a cleanup block.
    let mut switch_cleanup = IndexVec::new();
    switch_cleanup.push(make_block(
        false,
        mir::TerminatorKind::SwitchInt {
            discr: mir::Operand::Copy(mir::Place::from(mir::RETURN_PLACE)),
            targets: mir::SwitchTargets::new([(0, bb1)].into_iter(), bb2),
        },
    ));
    switch_cleanup.push(make_block(false, mir::TerminatorKind::Return));
    switch_cleanup.push(make_block(true, mir::TerminatorKind::UnwindResume));
    let err = validate_dead_cleanup_blocks(&switch_cleanup).unwrap_err();
    assert!(
        err.contains("normal control-flow edge from bb0 to cleanup block bb2 is unsupported"),
        "{err}"
    );

    // 6. Refuse Drop normal target or coroutine drop target entering cleanup.
    let mut drop_cleanup = IndexVec::new();
    drop_cleanup.push(make_block(
        false,
        mir::TerminatorKind::Drop {
            place: mir::Place::from(mir::RETURN_PLACE),
            target: bb1,
            unwind: mir::UnwindAction::Unreachable,
            replace: false,
            drop: Some(bb2),
            async_fut: None,
        },
    ));
    drop_cleanup.push(make_block(false, mir::TerminatorKind::Return));
    drop_cleanup.push(make_block(true, mir::TerminatorKind::UnwindResume));
    let err = validate_dead_cleanup_blocks(&drop_cleanup).unwrap_err();
    assert!(
        err.contains("normal control-flow edge from bb0 to cleanup block bb2 is unsupported"),
        "{err}"
    );
}

#[test]
fn lower_validated_drop_terminator_preserves_needs_drop_and_elides_noop() {
    let target = mir::BasicBlock::from_u32(3);
    let place = ir::Place {
        local: 1,
        projection: Vec::new(),
    };
    assert_eq!(
        lower_validated_drop_terminator(
            false,
            place.clone(),
            target,
            ir::UnwindAction::Unreachable,
        ),
        ir::Terminator::Goto { block: 3 }
    );
    assert_eq!(
        lower_validated_drop_terminator(
            true,
            place.clone(),
            target,
            ir::UnwindAction::Unreachable,
        ),
        ir::Terminator::Drop {
            place,
            target: 3,
            unwind: ir::UnwindAction::Unreachable,
        }
    );
}

#[test]
fn noop_statements_runtime_checks_and_false_edges_extract_cleanly() {
    use std::{path::PathBuf, sync::Mutex};

    use rustc_abi::VariantIdx;
    use rustc_index::IndexVec;
    use rustc_middle::ty::{self, TyCtxt, TypingEnv};
    use rustc_span::DUMMY_SP;

    use super::RawTerminator;
    use super::closures::ClosureTemps;
    use super::places::mir_terminator_mentions_local;

    static EXTRACT_TEST_COMPILER_LOCK: Mutex<()> = Mutex::new(());

    fn test_explicit_sysroot() -> PathBuf {
        for key in ["ANNEAL_SYSROOT", "ANNEAL_TEST_RUST_SYSROOT", "ANNEAL_RUST_SYSROOT"] {
            if let Some(dir) = std::env::var_os(key).filter(|v| !v.is_empty()) {
                return PathBuf::from(dir);
            }
        }
        let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        let out = std::process::Command::new(rustc)
            .args(["--print", "sysroot"])
            .output()
            .expect("query rustc --print sysroot");
        assert!(
            out.status.success(),
            "rustc --print sysroot failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        PathBuf::from(String::from_utf8(out.stdout).expect("utf-8 sysroot").trim())
    }

    fn run_unit_tcx(
        name: &str,
        configure: impl FnOnce(&mut rustc_session::config::Options),
        f: impl FnOnce(TyCtxt<'_>) + Send,
    ) {
        let _guard = EXTRACT_TEST_COMPILER_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        static USING_INTERNAL_FEATURES: std::sync::atomic::AtomicBool =
            std::sync::atomic::AtomicBool::new(false);
        let sysroot = test_explicit_sysroot();
        let mut opts = rustc_session::config::Options::default();
        opts.sysroot.explicit = Some(sysroot.clone());
        opts.sysroot.default = sysroot;
        configure(&mut opts);
        let config = rustc_interface::Config {
            opts,
            crate_cfg: Vec::new(),
            crate_check_cfg: Vec::new(),
            input: rustc_session::config::Input::Str {
                name: rustc_span::FileName::Custom(name.into()),
                input: "pub fn helper(x: u8) -> u8 { x }".to_owned(),
            },
            output_dir: None,
            output_file: None,
            ice_file: None,
            file_loader: None,
            lint_caps: Default::default(),
            psess_created: None,
            track_state: None,
            register_lints: None,
            override_queries: None,
            extra_symbols: Vec::new(),
            make_codegen_backend: None,
            using_internal_features: &USING_INTERNAL_FEATURES,
        };
        rustc_interface::run_compiler(config, |compiler| {
            let krate = rustc_interface::passes::parse(&compiler.sess);
            rustc_interface::passes::create_and_enter_global_ctxt(compiler, krate, f);
        });
    }

    // 1. All runtime-check flags disabled (`false`).
    run_unit_tcx(
        "extract_noop_rt_checks_off",
        |opts| {
            opts.debug_assertions = false;
            opts.cg.overflow_checks = Some(false);
            opts.unstable_opts.ub_checks = Some(false);
            opts.unstable_opts.contract_checks = Some(false);
        },
        |tcx| {
            let helper = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "helper")
                .expect("find helper");
            let mir_body = tcx.mir_drops_elaborated_and_const_checked(helper).borrow();
            let typing_env = TypingEnv::fully_monomorphized();
            let ret_place = mir::Place::from(mir::RETURN_PLACE);

            // All five runtime-no-op StatementKind variants lower to Nop.
            let noop_stmts = [
                mir::StatementKind::FakeRead(Box::new((
                    mir::FakeReadCause::ForLet(None),
                    ret_place,
                ))),
                mir::StatementKind::AscribeUserType(
                    Box::new((
                        ret_place,
                        mir::UserTypeProjection {
                            base: ty::UserTypeAnnotationIndex::from_u32(0),
                            projs: Vec::new(),
                        },
                    )),
                    ty::Variance::Invariant,
                ),
                mir::StatementKind::Coverage(mir::coverage::CoverageKind::SpanMarker),
                mir::StatementKind::ConstEvalCounter,
                mir::StatementKind::BackwardIncompatibleDropHint {
                    place: Box::new(ret_place),
                    reason: mir::BackwardIncompatibleDropReason::Edition2024,
                },
            ];
            for stmt_kind in &noop_stmts {
                assert_eq!(
                    statement(tcx, typing_env, &mir_body.local_decls, stmt_kind).unwrap(),
                    ir::Statement::Nop,
                    "expected Nop for {stmt_kind:?}"
                );
            }

            // SetDiscriminant still fails closed while Intrinsic(Assume) lowers
            // to Statement::IntrinsicAssume.
            let set_discr = mir::StatementKind::SetDiscriminant {
                place: Box::new(ret_place),
                variant_index: VariantIdx::from_u32(0),
            };
            let err = statement(tcx, typing_env, &mir_body.local_decls, &set_discr).unwrap_err();
            assert!(err.contains("unsupported statement"), "{err}");
            let assume_stmt = mir::StatementKind::Intrinsic(Box::new(
                mir::NonDivergingIntrinsic::Assume(mir::Operand::Copy(ret_place)),
            ));
            assert_eq!(
                statement(tcx, typing_env, &mir_body.local_decls, &assume_stmt).unwrap(),
                ir::Statement::IntrinsicAssume {
                    cond: ir::Operand::Copy {
                        local: ret_place.local.as_u32(),
                    },
                },
            );

            // RuntimeChecks operands lower to constant bool `false` (bits = 0).
            for check in [
                mir::RuntimeChecks::UbChecks,
                mir::RuntimeChecks::ContractChecks,
                mir::RuntimeChecks::OverflowChecks,
            ] {
                assert_eq!(
                    operand(tcx, typing_env, &mir::Operand::RuntimeChecks(check)).unwrap(),
                    ir::Operand::Constant {
                        ty: ir::Ty::Bool,
                        lit: ConstLit::Scalar { bits: 0 },
                    },
                    "expected false for {check:?}"
                );
            }

            // FalseEdge and FalseUnwind lower unconditionally to
            // Goto(real_target), while TailCall remains refused fail-closed.
            let bb1 = mir::BasicBlock::from_u32(1);
            let bb2 = mir::BasicBlock::from_u32(2);
            let mut instances = Vec::new();
            let mut closure_temps = ClosureTemps::new(mir_body.local_decls.len());
            let false_edge = mir::TerminatorKind::FalseEdge {
                real_target: bb2,
                imaginary_target: bb1,
            };
            assert!(!mir_terminator_mentions_local(&false_edge, 0));
            let res = terminator(
                tcx,
                typing_env,
                &mir_body,
                &false_edge,
                &mut instances,
                None,
                &mut closure_temps,
            )
            .unwrap();
            assert!(
                matches!(res, RawTerminator::Resolved(ir::Terminator::Goto { block: 2 })),
                "unexpected FalseEdge lowering: {res:?}"
            );

            for unwind in [
                mir::UnwindAction::Continue,
                mir::UnwindAction::Unreachable,
                mir::UnwindAction::Cleanup(bb1),
            ] {
                let false_unwind = mir::TerminatorKind::FalseUnwind {
                    real_target: bb2,
                    unwind,
                };
                assert!(!mir_terminator_mentions_local(&false_unwind, 0));
                let res = terminator(
                    tcx,
                    typing_env,
                    &mir_body,
                    &false_unwind,
                    &mut instances,
                    None,
                    &mut closure_temps,
                )
                .unwrap();
                assert!(
                    matches!(res, RawTerminator::Resolved(ir::Terminator::Goto { block: 2 })),
                    "unexpected FalseUnwind({unwind:?}) lowering: {res:?}"
                );
            }

            let tail_call = mir::TerminatorKind::TailCall {
                func: mir::Operand::Copy(ret_place),
                args: Vec::new().into_boxed_slice(),
                fn_span: DUMMY_SP,
            };
            let err = terminator(
                tcx,
                typing_env,
                &mir_body,
                &tail_call,
                &mut instances,
                None,
                &mut closure_temps,
            )
            .unwrap_err();
            assert!(err.contains("unsupported terminator"), "{err}");
        },
    );

    // 2. All runtime-check flags enabled (`true`) lower to bool `true`
    //    (bits = 1).
    run_unit_tcx(
        "extract_rt_checks_on",
        |opts| {
            opts.debug_assertions = false;
            opts.cg.overflow_checks = Some(true);
            opts.unstable_opts.ub_checks = Some(true);
            opts.unstable_opts.contract_checks = Some(true);
        },
        |tcx| {
            let typing_env = TypingEnv::fully_monomorphized();
            for check in [
                mir::RuntimeChecks::UbChecks,
                mir::RuntimeChecks::ContractChecks,
                mir::RuntimeChecks::OverflowChecks,
            ] {
                assert_eq!(
                    operand(tcx, typing_env, &mir::Operand::RuntimeChecks(check)).unwrap(),
                    ir::Operand::Constant {
                        ty: ir::Ty::Bool,
                        lit: ConstLit::Scalar { bits: 1 },
                    },
                    "expected true for {check:?}"
                );
            }
        },
    );

    // 3. `validate_dead_cleanup_blocks` accepts FalseEdge/FalseUnwind targeting
    // non-cleanup blocks and rejects FalseEdge/FalseUnwind entering cleanup.
    let make_block = |is_cleanup: bool, kind: mir::TerminatorKind<'static>| {
        mir::BasicBlockData::new(
            Some(mir::Terminator {
                source_info: mir::SourceInfo::outermost(DUMMY_SP),
                kind,
            }),
            is_cleanup,
        )
    };
    let bb1 = mir::BasicBlock::from_u32(1);
    let bb2 = mir::BasicBlock::from_u32(2);
    let mut ok_blocks = IndexVec::new();
    ok_blocks.push(make_block(
        false,
        mir::TerminatorKind::FalseEdge {
            real_target: bb1,
            imaginary_target: bb1,
        },
    ));
    ok_blocks.push(make_block(
        false,
        mir::TerminatorKind::FalseUnwind {
            real_target: bb1,
            unwind: mir::UnwindAction::Cleanup(bb2),
        },
    ));
    ok_blocks.push(make_block(true, mir::TerminatorKind::UnwindResume));
    assert_eq!(validate_dead_cleanup_blocks(&ok_blocks).unwrap(), vec![false, false, true]);

    let mut bad_blocks = IndexVec::new();
    bad_blocks.push(make_block(
        false,
        mir::TerminatorKind::FalseUnwind {
            real_target: bb1,
            unwind: mir::UnwindAction::Continue,
        },
    ));
    bad_blocks.push(make_block(true, mir::TerminatorKind::UnwindResume));
    let err = validate_dead_cleanup_blocks(&bad_blocks).unwrap_err();
    assert!(err.contains("normal control-flow edge from bb0 to cleanup block bb1"), "{err}");
}

#[test]
fn generic_adt_unsatisfied_trait_bound_is_refused() {
    let src = r#"
pub trait Tr {}
impl Tr for u8 {}
pub struct Bounded<T: Tr>(pub T);
pub struct Buf<const N: usize>(pub [u8; N]);
"#;
    crate::family::lower::tests::run_unit_tcx("generic_adt_predicates", src, |tcx| {
        let find_adt = |name: &str| {
            let def = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                .unwrap_or_else(|| panic!("find {name}"));
            tcx.adt_def(def.to_def_id())
        };
        let bounded = find_adt("Bounded");
        let ok_ty = rustc_middle::ty::Ty::new_adt(tcx, bounded, tcx.mk_args(&[tcx.types.u8.into()]));
        assert!(super::ty(tcx, ok_ty).is_ok(), "satisfied trait bound should pass");

        let bad_ty =
            rustc_middle::ty::Ty::new_adt(tcx, bounded, tcx.mk_args(&[tcx.types.u16.into()]));
        let err = super::ty(tcx, bad_ty).expect_err("unsatisfied trait bound must fail closed");
        assert!(err.contains("unsatisfied"), "unexpected error: {err}");

        let buf = find_adt("Buf");
        let bad_const = rustc_middle::ty::Const::from_bits(
            tcx,
            1,
            rustc_middle::ty::TypingEnv::fully_monomorphized(),
            tcx.types.bool,
        );
        let bad_buf_ty =
            rustc_middle::ty::Ty::new_adt(tcx, buf, tcx.mk_args(&[bad_const.into()]));
        let err =
            super::ty(tcx, bad_buf_ty).expect_err("mismatched const arg type must fail closed");
        assert!(err.contains("unsatisfied"), "unexpected error: {err}");
    });
}

#[test]
fn generic_adt_non_scalar_const_arg_is_refused() {
    let src = "pub struct S<const N: usize>(pub u8);\n";
    crate::family::lower::tests::run_unit_tcx("generic_adt_non_scalar_const", src, |tcx| {
        let def = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "S")
            .expect("find S");
        let adt = tcx.adt_def(def.to_def_id());
        let branch = rustc_middle::ty::ValTree::from_branches(tcx, []);
        let non_scalar = rustc_middle::ty::Const::new_value(tcx, branch, tcx.types.unit);
        let bad_ty = rustc_middle::ty::Ty::new_adt(tcx, adt, tcx.mk_args(&[non_scalar.into()]));
        let err = super::ty(tcx, bad_ty)
            .expect_err("non-scalar const generic argument must fail closed");
        assert!(err.contains("non-scalar const generic argument"), "unexpected error: {err}");
    });
}

#[test]
fn resolve_callee_ref_handles_and_bounds_checks_instance_slots() {
    use std::collections::BTreeMap;

    let body_indices = BTreeMap::from([(7u32, 3usize)]);
    let instance_indices = [11usize, 17usize];
    let local = rustc_span::def_id::LocalDefId {
        local_def_index: rustc_span::def_id::DefIndex::from_u32(7),
    };
    assert_eq!(
        super::resolve_callee_ref(super::CalleeRef::Local(local), &body_indices, &instance_indices),
        Ok(3),
    );
    assert_eq!(
        super::resolve_callee_ref(super::CalleeRef::Instance(1), &body_indices, &instance_indices),
        Ok(17),
    );
    let missing_local = rustc_span::def_id::LocalDefId {
        local_def_index: rustc_span::def_id::DefIndex::from_u32(99),
    };
    let err = super::resolve_callee_ref(
        super::CalleeRef::Local(missing_local),
        &body_indices,
        &instance_indices,
    )
    .expect_err("missing local callee must fail closed");
    assert!(err.contains("resolved body index missing for local callee"), "{err}");
    let err = super::resolve_callee_ref(
        super::CalleeRef::Instance(2),
        &body_indices,
        &instance_indices,
    )
    .expect_err("out-of-bounds instance slot must fail closed");
    assert!(err.contains("resolved body index missing for instance callee 2"), "{err}");
}

#[test]
fn generic_call_ne_and_call_via_helpers_resolve_instances_and_refuse_unsatisfied_bounds() {
    let src = r#"
extern crate alloc;
extern crate core;
use alloc::boxed::Box;
use core::cmp::Ordering;

pub trait Key { fn key(&self) -> u32; }
impl Key for u32 { fn key(&self) -> u32 { *self } }
pub struct NoKey(pub u32);
pub struct Wrap<T>(pub T);

impl<T: Key> PartialEq for Wrap<T> {
    fn eq(&self, other: &Self) -> bool { self.0.key() == other.0.key() }
}
impl<T: Key> PartialOrd for Wrap<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        let (a, b) = (self.0.key(), other.0.key());
        if a < b { Some(Ordering::Less) }
        else if a == b { Some(Ordering::Equal) }
        else { Some(Ordering::Greater) }
    }
}
impl<T: Clone> Clone for Wrap<T> {
    fn clone(&self) -> Self { Self(self.0.clone()) }
}
pub fn probe_types(
    _a: Wrap<u32>,
    _b: Wrap<NoKey>,
    _ra: &Wrap<u32>,
    _ba: Box<Wrap<u32>>,
    _bb: Box<Wrap<NoKey>>,
) {}
"#;
    crate::family::lower::tests::run_unit_tcx("generic_call_via_helpers", src, |tcx| {
        use rustc_middle::ty::TypingEnv;
        let tenv = TypingEnv::fully_monomorphized();
        let probe_def = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "probe_types")
            .expect("find probe_types");
        let normalized_sig = tcx
            .try_normalize_erasing_regions(
                tenv,
                tcx.fn_sig(probe_def.to_def_id()).instantiate_identity(),
            )
            .expect("normalize probe_types sig");
        let probe_sig = tcx.instantiate_bound_regions_with_erased(normalized_sig);
        let inputs = probe_sig.inputs();
        let wrap_u32 = inputs[0];
        let wrap_no_key = inputs[1];
        let ref_wrap_u32 = inputs[2];
        let box_wrap_u32 = inputs[3];
        let box_wrap_no_key = inputs[4];

        let find_trait_item = |method_name: &str| {
            tcx.hir_crate_items(())
                .definitions()
                .filter(|d| tcx.def_kind(d.to_def_id()) == rustc_hir::def::DefKind::AssocFn)
                .filter(|d| tcx.item_name(d.to_def_id()).as_str() == method_name)
                .find_map(|d| tcx.associated_item(d.to_def_id()).trait_item_def_id())
                .unwrap_or_else(|| panic!("find trait method {method_name}"))
        };
        let peq_eq = find_trait_item("eq");
        let peq_ne = tcx
            .associated_item_def_ids(tcx.parent(peq_eq))
            .iter()
            .copied()
            .find(|d| tcx.item_name(*d).as_str() == "ne")
            .expect("find PartialEq::ne");
        let pord_pcmp = find_trait_item("partial_cmp");
        let pord_lt = tcx
            .associated_item_def_ids(tcx.parent(pord_pcmp))
            .iter()
            .copied()
            .find(|d| tcx.item_name(*d).as_str() == "lt")
            .expect("find PartialOrd::lt");
        let clone_fn = find_trait_item("clone");

        let eq_args = tcx.mk_args(&[wrap_u32.into(), wrap_u32.into()]);
        assert!(matches!(
            default_partial_eq_ne(tcx, tenv, peq_ne, eq_args),
            Ok(Some(super::generics::LocalCallTarget::Instance(_)))
        ));
        let ref_args = tcx.mk_args(&[ref_wrap_u32.into(), ref_wrap_u32.into()]);
        assert!(matches!(
            ref_forwarded_local_partial_eq(tcx, tenv, peq_eq, ref_args),
            Ok(Some(RefForwardedPartialEq::Call(super::generics::LocalCallTarget::Instance(_))))
        ));
        assert!(matches!(
            ref_forwarded_local_partial_eq(tcx, tenv, peq_ne, ref_args),
            Ok(Some(RefForwardedPartialEq::Ne(super::generics::LocalCallTarget::Instance(_))))
        ));
        assert!(matches!(
            default_partial_ord(tcx, tenv, pord_lt, eq_args),
            Ok(Some((super::generics::LocalCallTarget::Instance(_), false, false)))
        ));
        let box_args = tcx.mk_args(&[box_wrap_u32.into()]);
        assert!(matches!(
            local_box_clone(tcx, tenv, clone_fn, box_args),
            Ok(Some((super::generics::LocalCallTarget::Instance(_), _)))
        ));

        // Unsatisfied bounds on `Wrap<NoKey>` must fail closed.
        let bad_eq_args = tcx.mk_args(&[wrap_no_key.into(), wrap_no_key.into()]);
        assert!(default_partial_eq_ne(tcx, tenv, peq_ne, bad_eq_args).is_err());
        assert!(default_partial_ord(tcx, tenv, pord_lt, bad_eq_args).is_err());
        let bad_box_args = tcx.mk_args(&[box_wrap_no_key.into()]);
        assert!(local_box_clone(tcx, tenv, clone_fn, bad_box_args).is_err());
    });
}

#[test]
fn projection_extractors_refuse_opaque_cast_and_unwrap_unsafe_binder() {
    crate::family::lower::tests::run_unit_tcx("proj_refuse", "pub fn f() {}", |tcx| {
        let base = mir::Place::from(mir::Local::from_u32(1));
        let opaque = base.project_deeper(&[mir::ProjectionElem::OpaqueCast(tcx.types.u32)], tcx);
        let err = super::places::place(tcx, &opaque)
            .expect_err("OpaqueCast projection must fail closed");
        assert!(err.contains("unsupported place projection"), "{err}");
        assert!(err.contains("OpaqueCast"), "{err}");

        let unwrap = base.project_deeper(
            &[mir::ProjectionElem::UnwrapUnsafeBinder(tcx.types.u32)],
            tcx,
        );
        let err = super::places::place(tcx, &unwrap)
            .expect_err("UnwrapUnsafeBinder projection must fail closed");
        assert!(err.contains("unsupported place projection"), "{err}");
        assert!(err.contains("UnwrapUnsafeBinder"), "{err}");
    });
}

#[test]
fn rvalue_extractors_handle_reborrow_subtype_and_refuse_copy_for_deref_and_wrap_binder() {
    let src = r#"
pub struct MutWrap<'a>(pub &'a mut u32);
pub struct ShrWrap<'a>(pub &'a u32);
pub struct BadWrap<'a>(pub &'a u64);
pub struct PlainA(pub u32);
pub struct PlainB(pub u32);
"#;
    crate::family::lower::tests::run_unit_tcx("rvalue_reborrow_subtype", src, |tcx| {
        use rustc_index::IndexVec;
        use rustc_middle::ty::{self, TypingEnv};
        use rustc_span::DUMMY_SP;

        let find_adt = |name: &str| {
            let def = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                .unwrap_or_else(|| panic!("find {name}"));
            tcx.adt_def(def.to_def_id())
        };
        let re = tcx.lifetimes.re_erased;
        let mut_wrap_ty = ty::Ty::new_adt(tcx, find_adt("MutWrap"), tcx.mk_args(&[re.into()]));
        let shr_wrap_ty = ty::Ty::new_adt(tcx, find_adt("ShrWrap"), tcx.mk_args(&[re.into()]));
        let bad_wrap_ty = ty::Ty::new_adt(tcx, find_adt("BadWrap"), tcx.mk_args(&[re.into()]));
        let plain_a_ty = ty::Ty::new_adt(tcx, find_adt("PlainA"), ty::List::empty());
        let plain_b_ty = ty::Ty::new_adt(tcx, find_adt("PlainB"), ty::List::empty());
        let ref_u32_ty = ty::Ty::new_imm_ref(tcx, re, tcx.types.u32);

        let mut local_decls: IndexVec<mir::Local, mir::LocalDecl<'_>> = IndexVec::new();
        let l_ret = local_decls.push(mir::LocalDecl::new(tcx.types.u32, DUMMY_SP));
        let l_mut_wrap = local_decls.push(mir::LocalDecl::new(mut_wrap_ty, DUMMY_SP));
        let l_shr_wrap = local_decls.push(mir::LocalDecl::new(shr_wrap_ty, DUMMY_SP));
        let l_plain_a = local_decls.push(mir::LocalDecl::new(plain_a_ty, DUMMY_SP));
        let l_ref_u32 = local_decls.push(mir::LocalDecl::new(ref_u32_ty, DUMMY_SP));

        let tenv = TypingEnv::fully_monomorphized();

        // Pre-runtime `CopyForDeref` and incomplete `WrapUnsafeBinder` fail
        // closed explicitly.
        let copy_deref = mir::Rvalue::CopyForDeref(mir::Place::from(l_ret));
        let err = rvalue(tcx, tenv, &local_decls, &copy_deref)
            .expect_err("CopyForDeref must fail closed");
        assert!(err.contains("unsupported rvalue") && err.contains("CopyForDeref"), "{err}");

        let wrap_binder = mir::Rvalue::WrapUnsafeBinder(
            mir::Operand::Copy(mir::Place::from(l_ret)),
            tcx.types.u32,
        );
        let err = rvalue(tcx, tenv, &local_decls, &wrap_binder)
            .expect_err("WrapUnsafeBinder must fail closed");
        assert!(
            err.contains("unsupported rvalue") && err.contains("WrapUnsafeBinder"),
            "{err}"
        );

        // Exclusive `Reborrow` lowers to `UseRetag` on ref-bearing structs and
        // `Use { with_retag: true }` on plain-data structs.
        let reborrow_mut =
            mir::Rvalue::Reborrow(mut_wrap_ty, Mutability::Mut, mir::Place::from(l_mut_wrap));
        assert!(matches!(
            rvalue(tcx, tenv, &local_decls, &reborrow_mut).unwrap(),
            ir::Rvalue::UseRetag {
                operand: ir::Operand::Copy { local }
            } if local == l_mut_wrap.as_u32()
        ));

        let reborrow_plain =
            mir::Rvalue::Reborrow(plain_a_ty, Mutability::Mut, mir::Place::from(l_plain_a));
        assert!(matches!(
            rvalue(tcx, tenv, &local_decls, &reborrow_plain).unwrap(),
            ir::Rvalue::Use {
                operand: ir::Operand::Copy { local },
                with_retag: true,
            } if local == l_plain_a.as_u32()
        ));

        // Shared `Reborrow` (`CoerceShared`) lowers `&mut -> &` struct pairs
        // and equal-size plain-data struct pairs to `CastKind::Transmute`.
        let coerce_ref =
            mir::Rvalue::Reborrow(shr_wrap_ty, Mutability::Not, mir::Place::from(l_mut_wrap));
        assert!(matches!(
            rvalue(tcx, tenv, &local_decls, &coerce_ref).unwrap(),
            ir::Rvalue::Cast {
                cast_kind: ir::CastKind::Transmute,
                operand: ir::Operand::Copy { local },
                ..
            } if local == l_mut_wrap.as_u32()
        ));

        let coerce_plain =
            mir::Rvalue::Reborrow(plain_b_ty, Mutability::Not, mir::Place::from(l_plain_a));
        assert!(matches!(
            rvalue(tcx, tenv, &local_decls, &coerce_plain).unwrap(),
            ir::Rvalue::Cast {
                cast_kind: ir::CastKind::Transmute,
                operand: ir::Operand::Copy { local },
                ..
            } if local == l_plain_a.as_u32()
        ));

        // Negative `Reborrow` guards: mutability upgrade, pointee mismatch,
        // exclusive type mismatch, and non-struct source all fail closed.
        let bad_upgrade =
            mir::Rvalue::Reborrow(mut_wrap_ty, Mutability::Not, mir::Place::from(l_shr_wrap));
        let err = rvalue(tcx, tenv, &local_decls, &bad_upgrade)
            .expect_err("shared -> mut Reborrow upgrade must fail closed");
        assert!(err.contains("unsupported shared Reborrow"), "{err}");

        let bad_pointee =
            mir::Rvalue::Reborrow(bad_wrap_ty, Mutability::Not, mir::Place::from(l_mut_wrap));
        let err = rvalue(tcx, tenv, &local_decls, &bad_pointee)
            .expect_err("pointee-mismatched CoerceShared must fail closed");
        assert!(err.contains("unsupported shared Reborrow"), "{err}");

        let bad_excl_mismatch =
            mir::Rvalue::Reborrow(shr_wrap_ty, Mutability::Mut, mir::Place::from(l_mut_wrap));
        let err = rvalue(tcx, tenv, &local_decls, &bad_excl_mismatch)
            .expect_err("mismatched exclusive Reborrow must fail closed");
        assert!(err.contains("mismatched types"), "{err}");

        let bad_non_struct =
            mir::Rvalue::Reborrow(tcx.types.u32, Mutability::Mut, mir::Place::from(l_ret));
        let err = rvalue(tcx, tenv, &local_decls, &bad_non_struct)
            .expect_err("non-struct Reborrow must fail closed");
        assert!(err.contains("non-struct"), "{err}");

        // Same-lowered-type equal-layout `CastKind::Subtype` lowers to
        // `Use`/`UseRetag`; distinct lowered types fail closed.
        let sub_u32 = mir::Rvalue::Cast(
            mir::CastKind::Subtype,
            mir::Operand::Move(mir::Place::from(l_ret)),
            tcx.types.u32,
        );
        assert!(matches!(
            rvalue(tcx, tenv, &local_decls, &sub_u32).unwrap(),
            ir::Rvalue::Use {
                operand: ir::Operand::Move { local },
                with_retag: true,
            } if local == l_ret.as_u32()
        ));

        let sub_ref = mir::Rvalue::Cast(
            mir::CastKind::Subtype,
            mir::Operand::Move(mir::Place::from(l_ref_u32)),
            ref_u32_ty,
        );
        assert!(matches!(
            rvalue(tcx, tenv, &local_decls, &sub_ref).unwrap(),
            ir::Rvalue::UseRetag {
                operand: ir::Operand::Move { local },
            } if local == l_ref_u32.as_u32()
        ));

        let bad_sub = mir::Rvalue::Cast(
            mir::CastKind::Subtype,
            mir::Operand::Move(mir::Place::from(l_ret)),
            tcx.types.i32,
        );
        let err = rvalue(tcx, tenv, &local_decls, &bad_sub)
            .expect_err("distinct-type CastKind::Subtype must fail closed");
        assert!(err.contains("distinct lowered types"), "{err}");
    });
}

#[test]
fn closure_ty_refuses_interior_mutable_under_tree_borrows() {
    let src = r#"
extern crate core;
pub fn selected(y: u32) -> u32 {
    let c = core::cell::Cell::new(y);
    let f = move || c.get();
    f()
}
"#;
    crate::family::lower::tests::run_unit_tcx("closure_non_freeze_tb", src, |tcx| {
        let def = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "selected")
            .expect("find selected");
        let body = tcx.mir_built(def).borrow();
        let closure_ty = body
            .local_decls
            .iter()
            .map(|d| d.ty)
            .find(|t| matches!(t.kind(), rustc_middle::ty::Closure(..)))
            .expect("find closure local type");
        let err = super::types::with_aliasing_mode(crate::ir::AliasingMode::TreeBorrowsV3, || {
            super::ty(tcx, closure_ty)
        })
        .expect_err("interior-mutable closure must fail closed under TreeBorrowsV3");
        assert!(
            err.contains("interior-mutable closures are unsupported"),
            "unexpected error: {err}"
        );
    });
}
