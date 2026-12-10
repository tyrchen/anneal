// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for
//! `ProjectionElem::Subslice`:
//!
//! 1. Shared and mutable slice subslice patterns (`[_, m @ .., _]`) including
//!    non-empty, empty middle (`len == 2`), too-short fallback (`len < 2`),
//!    in-place mutation through `&mut (*s)[1:-1]`, and nested subslices.
//! 2. Fixed-size array subslices by value (`copy a[1..4]`), shared reference
//!    (`&(*a)[1..4]`), mutable reference (`&mut (*a)[1..4]`), and one-past-end
//!    empty array subslice (`&(*a)[3..3]`).
//! 3. Deliberate-UB probes passing an uninitialized `&[u8]` slice (rejected as
//!    `.fault .undefined` by both live Miri and Lean `decide +kernel`), plus
//!    direct kernel-checked Lean theorems for `subsliceRange` bounds,
//!    `sliceSubslicePtrV2` dangling/OOB pointers, and `checkAssignCopyHazardV2`
//!    overlapping vs. disjoint immediate array subslice copies.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery,
        LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case,
    observed_to_leg, ptr_arg, render_lean_query_literal, width_str,
};

const SUBSLICE_DEFS: &str = r#"
pub fn slice_mid_len(s: &[u8]) -> u8 {
    match s {
        [_, m @ .., _] => m.len() as u8,
        _ => 255,
    }
}

pub fn slice_mid_edges_sum(s: &[u8]) -> u8 {
    match s {
        [_, m @ .., _] => {
            if m.is_empty() {
                0
            } else {
                m[0].wrapping_add(m[m.len() - 1])
            }
        }
        _ => 255,
    }
}

pub fn slice_mut_subslice_write(s: &mut [u8]) -> u8 {
    match s {
        [_, m @ .., _] => {
            if !m.is_empty() {
                m[0] = 99;
                m[0]
            } else {
                0
            }
        }
        _ => 255,
    }
}

pub fn slice_nested_subslice_first(s: &[u8]) -> u8 {
    match s {
        [_, mid @ .., _] => match mid {
            [_, inner @ ..] => {
                if inner.is_empty() {
                    0
                } else {
                    inner[0]
                }
            }
            _ => 254,
        },
        _ => 255,
    }
}

pub fn array_subslice_val_sum(a: &[u8; 5]) -> u8 {
    let arr = *a;
    let [_, mid @ .., _] = arr;
    mid[0].wrapping_add(mid[2])
}

pub fn array_subslice_ref_sum(a: &[u8; 5]) -> u8 {
    let [_, mid @ .., _] = a;
    mid[0].wrapping_add(mid[2])
}

pub fn array_subslice_mut_write(a: &mut [u8; 5]) -> u8 {
    let [_, mid @ .., _] = a;
    mid[1] = 77;
    mid[0].wrapping_add(mid[1])
}

pub fn array_empty_subslice_len(a: &[u8; 3]) -> u8 {
    let [_, _, _, rest @ ..] = a;
    rest.len() as u8
}
"#;

const SUBSLICE_MIRI_WRAPPERS: &str = r#"
pub fn miri_slice_mid_len_5() -> u8 {
    slice_mid_len(core::hint::black_box(&[10u8, 20, 30, 40, 50][..]))
}

pub fn miri_slice_mid_len_2_empty() -> u8 {
    slice_mid_len(core::hint::black_box(&[10u8, 20][..]))
}

pub fn miri_slice_mid_len_1_fallback() -> u8 {
    slice_mid_len(core::hint::black_box(&[10u8][..]))
}

pub fn miri_slice_mid_edges_sum_5() -> u8 {
    slice_mid_edges_sum(core::hint::black_box(&[10u8, 20, 30, 40, 50][..]))
}

pub fn miri_slice_mut_subslice_write_4() -> u8 {
    let mut buf = core::hint::black_box([1u8, 2, 3, 4]);
    slice_mut_subslice_write(&mut buf[..])
}

pub fn miri_slice_nested_subslice_first_5() -> u8 {
    slice_nested_subslice_first(core::hint::black_box(&[10u8, 20, 30, 40, 50][..]))
}

pub fn miri_array_subslice_val_sum_5() -> u8 {
    array_subslice_val_sum(core::hint::black_box(&[1u8, 2, 3, 4, 5]))
}

pub fn miri_array_subslice_ref_sum_5() -> u8 {
    array_subslice_ref_sum(core::hint::black_box(&[10u8, 20, 30, 40, 50]))
}

pub fn miri_array_subslice_mut_write_5() -> u8 {
    let mut arr = core::hint::black_box([1u8, 10, 20, 30, 40]);
    array_subslice_mut_write(&mut arr)
}

pub fn miri_array_empty_subslice_len_3() -> u8 {
    array_empty_subslice_len(core::hint::black_box(&[7u8, 8, 9]))
}

pub fn miri_slice_uninit_subslice_ub() -> u8 {
    let u = core::mem::MaybeUninit::<[u8; 4]>::uninit();
    let s: &[u8] = unsafe { core::slice::from_raw_parts(u.as_ptr().cast::<u8>(), 4) };
    slice_mid_edges_sum(core::hint::black_box(s))
}
"#;

fn slice_val(alloc_id: Option<u64>, offset_bytes: u64, len: u64) -> LeanVal {
    LeanVal::SlicePtr {
        ptr: LeanPtrVal { alloc_id, offset_bytes, width: LeanIntWidth::Isize },
        len,
    }
}

fn byte_alloc(id: u64, mutability: LeanMutability, data: &[u8]) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 0,
        mutability,
        bytes: le_bytes_with_prov(data, None),
        live: true,
    }
}

fn uninit_byte_alloc(id: u64, len: usize) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 0,
        mutability: LeanMutability::Shared,
        bytes: vec![LeanAllocByte::Uninit; len],
        live: true,
    }
}

#[test]
fn subslice_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-subslice-")
        .tempdir()
        .expect("create subslice differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("subslice_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("subslice_v2.rs");
    fs::write(&src_path, SUBSLICE_DEFS).expect("write subslice_v2.rs");
    let selected = [
        "slice_mid_len",
        "slice_mid_edges_sum",
        "slice_mut_subslice_write",
        "slice_nested_subslice_first",
        "array_subslice_val_sum",
        "array_subslice_ref_sum",
        "array_subslice_mut_write",
        "array_empty_subslice_len",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "subslice_v2", &src_path, &selected);

    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let cap_text = cap_doc.to_string();
    assert!(cap_text.contains("\"kind\":\"subslice\""), "expected subslice projection in capture");

    #[derive(Clone, Copy)]
    enum ProbeKind {
        Ok(u8),
        Ub,
    }

    let q_slice = |data: &[u8], mutability: LeanMutability| LeanQuery {
        args: vec![slice_val(Some(2), 0, data.len() as u64)],
        caller_mem: vec![byte_alloc(2, mutability, data)],
    };
    let q_arr = |data: &[u8], mutability: LeanMutability| LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![byte_alloc(2, mutability, data)],
    };
    let q_uninit_slice = LeanQuery {
        args: vec![slice_val(Some(2), 0, 4)],
        caller_mem: vec![uninit_byte_alloc(2, 4)],
    };

    let probes: [(&str, &str, LeanQuery, ProbeKind); 11] = [
        (
            "slice_mid_len_5",
            "slice_mid_len",
            q_slice(&[10, 20, 30, 40, 50], LeanMutability::Shared),
            ProbeKind::Ok(3),
        ),
        (
            "slice_mid_len_2_empty",
            "slice_mid_len",
            q_slice(&[10, 20], LeanMutability::Shared),
            ProbeKind::Ok(0),
        ),
        (
            "slice_mid_len_1_fallback",
            "slice_mid_len",
            q_slice(&[10], LeanMutability::Shared),
            ProbeKind::Ok(255),
        ),
        (
            "slice_mid_edges_sum_5",
            "slice_mid_edges_sum",
            q_slice(&[10, 20, 30, 40, 50], LeanMutability::Shared),
            ProbeKind::Ok(60),
        ),
        (
            "slice_mut_subslice_write_4",
            "slice_mut_subslice_write",
            q_slice(&[1, 2, 3, 4], LeanMutability::Mut),
            ProbeKind::Ok(99),
        ),
        (
            "slice_nested_subslice_first_5",
            "slice_nested_subslice_first",
            q_slice(&[10, 20, 30, 40, 50], LeanMutability::Shared),
            ProbeKind::Ok(30),
        ),
        (
            "array_subslice_val_sum_5",
            "array_subslice_val_sum",
            q_arr(&[1, 2, 3, 4, 5], LeanMutability::Shared),
            ProbeKind::Ok(6),
        ),
        (
            "array_subslice_ref_sum_5",
            "array_subslice_ref_sum",
            q_arr(&[10, 20, 30, 40, 50], LeanMutability::Shared),
            ProbeKind::Ok(60),
        ),
        (
            "array_subslice_mut_write_5",
            "array_subslice_mut_write",
            q_arr(&[1, 10, 20, 30, 40], LeanMutability::Mut),
            ProbeKind::Ok(87),
        ),
        (
            "array_empty_subslice_len_3",
            "array_empty_subslice_len",
            q_arr(&[7, 8, 9], LeanMutability::Shared),
            ProbeKind::Ok(0),
        ),
        ("slice_uninit_subslice_ub", "slice_mid_edges_sum", q_uninit_slice, ProbeKind::Ub),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalar {} {} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I8).0,
                bits
            ),
            ProbeKind::Ub => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    batch_lean.push_str(
        r#"
private theorem direct_subsliceRange_fromEnd_oob_ub :
    (match subsliceRange 2 2 1 true with
     | .error .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_subsliceRange_underflow_ub :
    (match subsliceRange 5 4 2 false with
     | .error .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_subsliceRange_to_oob_ub :
    (match subsliceRange 5 1 6 false with
     | .error .undefined => true
     | _ => false) = true := by decide +kernel

private noncomputable def directSubsliceMem : MemoryState := {
  nextAllocId := 3,
  allocations := [
    { allocId := 1, alignLog2 := 0, mutability := .shared,
      bytes := List.replicate 4 (AllocByte.init (UInt8.ofNat 0) none),
      live := true },
    { allocId := 2, alignLog2 := 0, mutability := .shared,
      bytes := List.replicate 4 (AllocByte.init (UInt8.ofNat 0) none),
      live := false }
  ]
}

private theorem direct_sliceSubslicePtrV2_dead_alloc_ub :
    (match sliceSubslicePtrV2 directSubsliceMem (.int .i8 false)
        ⟨some 2, UInt64.ofNat 0, .isize⟩ 4 [.subslice 1 1 true] with
     | .error .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_subslice_copy_hazard_overlap_ub :
    let arr5 := MirTy.array (.int .i32 false) 5
    let arr3 := MirTy.array (.int .i32 false) 3
    let bodyLocals := [arr5]
    let locals := [LocalSlot.immediate (some (.array []))]
    let dest := PlaceDestV2.localProj 0 arr5 [.subslice 0 3 false]
    let rv := Rvalue.use (.copy ⟨0, [.subslice 2 5 false]⟩)
    (match checkAssignCopyHazardV2 bodyLocals locals MemoryState.empty
        dest arr3 rv with
     | .error .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_subslice_copy_hazard_disjoint_ok :
    let arr5 := MirTy.array (.int .i32 false) 5
    let arr2 := MirTy.array (.int .i32 false) 2
    let bodyLocals := [arr5]
    let locals := [LocalSlot.immediate (some (.array []))]
    let dest := PlaceDestV2.localProj 0 arr5 [.subslice 0 2 false]
    let rv := Rvalue.use (.copy ⟨0, [.subslice 2 4 false]⟩)
    (match checkAssignCopyHazardV2 bodyLocals locals MemoryState.empty
        dest arr2 rv with
     | .ok () => true
     | _ => false) = true := by decide +kernel
"#,
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "SubsliceMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("subslice_miri.rs");
    fs::write(&miri_src_path, format!("{SUBSLICE_DEFS}\n{SUBSLICE_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::Ok(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U8, bits: u128::from(v) }),
                ),
                ProbeKind::Ub => (Expectation::Ub, None),
            };
            mk_miri_case(id, &miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for subslice probes");

    for (id, _, _, kind) in &probes {
        let lean_leg = match *kind {
            ProbeKind::Ok(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U8,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let mirror_leg = LegOutcome::Unsupported("mir_eval_subslice_array_lag".into());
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
