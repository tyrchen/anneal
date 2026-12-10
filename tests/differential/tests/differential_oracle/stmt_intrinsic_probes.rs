// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for
//! `StatementKind::Intrinsic` (`NonDivergingIntrinsic::Assume` and
//! `NonDivergingIntrinsic::CopyNonOverlapping`):
//!
//! 1. `Assume(true)` continues without modifying observable state;
//!    `Assume(false)` faults with `.undefined`, matching live Miri UB.
//! 2. `CopyNonOverlapping` copies untyped bytes across disjoint allocations,
//!    within a single allocation on non-overlapping ranges, and accepts
//!    zero-count copies through aligned null pointers.
//! 3. Deliberate-UB probes for `CopyNonOverlapping` on overlapping ranges,
//!    non-zero null source pointer, misaligned zero-count pointer, and
//!    out-of-bounds source length agree between live Miri and Lean
//!    `decide +kernel` (`.fault .undefined`).

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocation, LeanIntWidth, LeanMutability, LeanQuery, LeanVal, LegOutcome,
        ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case,
    observed_to_leg, ptr_arg, render_lean_query_literal, scalar_val, width_str,
};

// `core::intrinsics::{assume, copy_nonoverlapping}` require
// `#![feature(intrinsics)]`, while `--stdlib-crate=core` admits only Profile v1
// bodies; end-to-end `rustc` MIR extraction and `ir::Body::try_new` admission
// up to that policy gate are covered in `casts_and_pointers.rs`, and the
// runtime probes below compare live Miri against the matching Profile v2 Lean
// MIR bodies.
const STMT_INTRINSIC_ENTRIES_LEAN: &str = r#"
import Trusted.MirAst
import Trusted.MirModel

open Trusted.MirAst

private def siU8Ty : MirTy := .int .i8 false
private def siU32Ty : MirTy := .int .i32 false
private def siUsizeTy : MirTy := .int .isize false
private def siConstPtrU32Ty : MirTy := .rawPtr .shared siU32Ty
private def siMutPtrU32Ty : MirTy := .rawPtr .mut siU32Ty

private def body_assume_then_ret : Body := {
  argumentCount := 2
  locals := [siU8Ty, .bool, siU8Ty]
  isUnsafe := true
  identity := "rust-path-v1::assume_then_ret"
  basicBlocks := [{
    statements := [
      .intrinsicAssume (.copy ⟨1, []⟩),
      .assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))
    ]
    terminator := .return_
    cleanup := false
  }]
}

private def body_cno_u32_read : Body := {
  argumentCount := 3
  locals := [siU32Ty, siConstPtrU32Ty, siMutPtrU32Ty, siUsizeTy]
  isUnsafe := true
  identity := "rust-path-v1::cno_u32_read"
  basicBlocks := [{
    statements := [
      .intrinsicCopyNonoverlapping siU32Ty
        (.copy ⟨1, []⟩) (.copy ⟨2, []⟩) (.copy ⟨3, []⟩),
      .assign ⟨0, []⟩ (.use (.copy ⟨2, [.deref]⟩))
    ]
    terminator := .return_
    cleanup := false
  }]
}

private def body_cno_u32_only : Body := {
  argumentCount := 3
  locals := [siU8Ty, siConstPtrU32Ty, siMutPtrU32Ty, siUsizeTy]
  isUnsafe := true
  identity := "rust-path-v1::cno_u32_only"
  basicBlocks := [{
    statements := [
      .intrinsicCopyNonoverlapping siU32Ty
        (.copy ⟨1, []⟩) (.copy ⟨2, []⟩) (.copy ⟨3, []⟩),
      .assign ⟨0, []⟩ (.use (.constant ⟨siU8Ty, .scalar (BitVec.ofNat 128 7)⟩))
    ]
    terminator := .return_
    cleanup := false
  }]
}

private def stmtIntrinsicProgramBase : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [
    body_assume_then_ret,
    body_cno_u32_read,
    body_cno_u32_only
  ]
}

def prog_assume_then_ret : Program := { stmtIntrinsicProgramBase with entryDefId := 0 }
def prog_cno_u32_read : Program := { stmtIntrinsicProgramBase with entryDefId := 1 }
def prog_cno_u32_only : Program := { stmtIntrinsicProgramBase with entryDefId := 2 }
"#;

const STMT_INTRINSIC_MIRI_SRC: &str = r#"
#![feature(core_intrinsics)]
#![allow(internal_features)]

pub fn miri_assume_true_ok() -> u8 {
    unsafe { core::intrinsics::assume(core::hint::black_box(true)); }
    core::hint::black_box(42)
}

pub fn miri_assume_false_ub() -> u8 {
    unsafe { core::intrinsics::assume(core::hint::black_box(false)); }
    core::hint::black_box(42)
}

pub fn miri_cno_disjoint_u32_ok() -> u32 {
    let src: [u32; 2] = core::hint::black_box([0x1122_3344, 0x5566_7788]);
    let mut dst: [u32; 2] = core::hint::black_box([0, 0]);
    unsafe {
        core::intrinsics::copy_nonoverlapping(src.as_ptr().add(1), dst.as_mut_ptr(), 1);
        *dst.as_ptr()
    }
}

pub fn miri_cno_same_alloc_nonoverlapping_ok() -> u32 {
    let mut buf: [u32; 2] = core::hint::black_box([0x1234_5678, 0]);
    let p = buf.as_mut_ptr();
    unsafe {
        core::intrinsics::copy_nonoverlapping(p as *const u32, p.add(1), 1);
        *p.add(1)
    }
}

pub fn miri_cno_zero_count_null_ok() -> u8 {
    unsafe {
        core::intrinsics::copy_nonoverlapping(
            core::ptr::null::<u32>(),
            core::ptr::null_mut::<u32>(),
            core::hint::black_box(0),
        );
    }
    7
}

pub fn miri_cno_overlap_ub() -> u8 {
    let mut buf: [u32; 3] = core::hint::black_box([1, 2, 3]);
    let p = buf.as_mut_ptr();
    unsafe {
        core::intrinsics::copy_nonoverlapping(p as *const u32, p.add(1), 2);
    }
    7
}

pub fn miri_cno_null_nonzero_ub() -> u8 {
    let mut dst: u32 = core::hint::black_box(0);
    unsafe {
        core::intrinsics::copy_nonoverlapping(
            core::ptr::null::<u32>(),
            &raw mut dst,
            1,
        );
    }
    7
}

pub fn miri_cno_misaligned_zero_count_ub() -> u8 {
    let src = core::ptr::without_provenance::<u32>(1);
    let dst = core::ptr::without_provenance_mut::<u32>(4);
    unsafe {
        core::intrinsics::copy_nonoverlapping(src, dst, 0);
    }
    7
}

pub fn miri_cno_oob_src_ub() -> u8 {
    let src: [u32; 1] = core::hint::black_box([1]);
    let mut dst: [u32; 2] = core::hint::black_box([0, 0]);
    unsafe {
        core::intrinsics::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), 2);
    }
    7
}
"#;

fn s_u8(v: u8) -> LeanVal {
    scalar_val(LeanIntWidth::I8, u128::from(v))
}

fn s_usz(v: u64) -> LeanVal {
    scalar_val(LeanIntWidth::Isize, u128::from(v))
}

fn alloc_u32s(id: u64, mutability: LeanMutability, vals: &[u32]) -> LeanAllocation {
    let mut bytes = Vec::with_capacity(vals.len() * 4);
    for v in vals {
        bytes.extend(le_bytes_with_prov(&v.to_le_bytes(), None));
    }
    LeanAllocation { alloc_id: id, align_log2: 2, mutability, bytes, live: true }
}

#[test]
fn stmt_intrinsic_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-stmt-intrinsic-")
        .tempdir()
        .expect("create stmt_intrinsic differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let lean_dir = work_dir.join("stmt_intrinsic_lean");
    let olean_dir = lean_dir.join("olean");
    fs::create_dir_all(&olean_dir).expect("create olean dir");

    let entries_lean = lean_dir.join("Entries.lean");
    fs::write(&entries_lean, STMT_INTRINSIC_ENTRIES_LEAN).expect("write Entries.lean");
    let lean_path =
        env.lean_session.lean_path_with(Some(&olean_dir)).expect("build LEAN_PATH");
    env.compile_lean_to_olean(
        &lean_dir,
        &lean_dir,
        &lean_path,
        &entries_lean,
        &olean_dir.join("Entries.olean"),
    );

    #[derive(Clone, Copy)]
    enum ProbeKind {
        OkU8(u8),
        OkU32(u32),
        Ub,
    }

    let q_assume = |b: bool, ret: u8| LeanQuery {
        args: vec![LeanVal::Bool(b), s_u8(ret)],
        caller_mem: vec![],
    };
    let q_disjoint = LeanQuery {
        args: vec![ptr_arg(Some(2), 4), ptr_arg(Some(3), 0), s_usz(1)],
        caller_mem: vec![
            alloc_u32s(2, LeanMutability::Shared, &[0x1122_3344, 0x5566_7788]),
            alloc_u32s(3, LeanMutability::Mut, &[0, 0]),
        ],
    };
    let q_same_alloc_ok = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), ptr_arg(Some(2), 4), s_usz(1)],
        caller_mem: vec![alloc_u32s(2, LeanMutability::Mut, &[0x1234_5678, 0])],
    };
    let q_zero_null = LeanQuery {
        args: vec![ptr_arg(None, 0), ptr_arg(None, 0), s_usz(0)],
        caller_mem: vec![],
    };
    let q_overlap = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), ptr_arg(Some(2), 4), s_usz(2)],
        caller_mem: vec![alloc_u32s(2, LeanMutability::Mut, &[1, 2, 3])],
    };
    let q_null_nonzero = LeanQuery {
        args: vec![ptr_arg(None, 0), ptr_arg(Some(3), 0), s_usz(1)],
        caller_mem: vec![alloc_u32s(3, LeanMutability::Mut, &[0])],
    };
    let q_misaligned_zero = LeanQuery {
        args: vec![ptr_arg(None, 1), ptr_arg(None, 4), s_usz(0)],
        caller_mem: vec![],
    };
    let q_oob_src = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), ptr_arg(Some(3), 0), s_usz(2)],
        caller_mem: vec![
            alloc_u32s(2, LeanMutability::Shared, &[1]),
            alloc_u32s(3, LeanMutability::Mut, &[0, 0]),
        ],
    };

    let probes: [(&str, &str, LeanQuery, ProbeKind); 9] = [
        ("assume_true_ok", "assume_then_ret", q_assume(true, 42), ProbeKind::OkU8(42)),
        ("assume_false_ub", "assume_then_ret", q_assume(false, 42), ProbeKind::Ub),
        ("cno_disjoint_u32_ok", "cno_u32_read", q_disjoint, ProbeKind::OkU32(0x5566_7788)),
        (
            "cno_same_alloc_nonoverlapping_ok",
            "cno_u32_read",
            q_same_alloc_ok,
            ProbeKind::OkU32(0x1234_5678),
        ),
        ("cno_zero_count_null_ok", "cno_u32_only", q_zero_null, ProbeKind::OkU8(7)),
        ("cno_overlap_ub", "cno_u32_only", q_overlap, ProbeKind::Ub),
        ("cno_null_nonzero_ub", "cno_u32_only", q_null_nonzero, ProbeKind::Ub),
        ("cno_misaligned_zero_count_ub", "cno_u32_only", q_misaligned_zero, ProbeKind::Ub),
        ("cno_oob_src_ub", "cno_u32_only", q_oob_src, ProbeKind::Ub),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::OkU8(bits) => format!(
                "isScalar {} {} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I8).0,
                bits
            ),
            ProbeKind::OkU32(bits) => format!(
                "isScalar {} {} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0,
                bits
            ),
            ProbeKind::Ub => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&lean_dir, &lean_path, "StmtIntrinsicMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("stmt_intrinsic_miri.rs");
    fs::write(&miri_src_path, STMT_INTRINSIC_MIRI_SRC).expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::OkU8(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U8, bits: u128::from(v) }),
                ),
                ProbeKind::OkU32(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(v) }),
                ),
                ProbeKind::Ub => (Expectation::Ub, None),
            };
            mk_miri_case(id, &miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for stmt_intrinsic probes");

    for (id, _, _, kind) in &probes {
        let lean_leg = match *kind {
            ProbeKind::OkU8(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U8,
                bits: u128::from(v),
            })),
            ProbeKind::OkU32(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U32,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        // `tools/anneal-mir-eval` does not model statement intrinsics yet, so
        // the optional mirror leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_stmt_intrinsic_lag".into());
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}"
        );
        assert_eq!(
            v.disposition,
            ThreeWayDisposition::MirrorLag,
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
        );
    }
}
