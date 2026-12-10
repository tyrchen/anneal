// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for `#[repr(packed)]`
//! and `#[repr(packed(N))]` structs:
//!
//! 1. Positive differential parity across live Miri and Lean `decide +kernel`
//!    for `#[repr(C, packed)]` and `#[repr(C, packed(2))]` field reads and
//!    writes by value, `&P`, `&mut P`, `*const P` / `*mut P` with
//!    `ptr::read_unaligned` / `ptr::write_unaligned`, safe borrows of
//!    1-aligned fields (`&p.a`), `&mut [P]` slice-element field projection,
//!    nested `Unalign<u32>` wrapper projection, and `Option<u32>` downcast
//!    inside a packed struct.
//! 2. Deliberate-UB differential probes verifying that dereferencing a raw
//!    pointer to an unaligned packed field (`*(&raw const p.b)`) or reading a
//!    `#[repr(C, packed(2))]` struct through an odd-aligned raw pointer
//!    triggers UB in Miri and `.error .undefined` in Lean.
//! 3. Direct Lean kernel theorems checking `structFieldSpansV2`,
//!    `loadIndirectAtV2` / `storeIndirectAtV2` round-trip and definitional
//!    `rfl` agreement with `loadIndirectV2` / `storeIndirectV2`,
//!    `pathIsUnderAlignedV2`, and `evalRefRvalueV2` returning
//!    `.error .unsupported` on under-aligned packed field paths.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

const PACKED_STRUCT_FNS: &str = r#"
#[repr(C, packed)]
pub struct Packed1 {
    pub a: u8,
    pub b: u32,
}

#[repr(C, packed(2))]
pub struct Packed2 {
    pub a: u8,
    pub b: u32,
}

#[repr(C, packed)]
pub struct UnalignU32(pub u32);

#[repr(C, packed)]
pub struct OuterPacked {
    pub pad: u8,
    pub inner: UnalignU32,
}

#[repr(C, packed)]
pub struct PackedOpt {
    pub a: u8,
    pub opt: Option<u32>,
}

pub fn packed1_local_roundtrip(a: u8, b: u32) -> u32 {
    let mut p = Packed1 { a, b };
    p.b = p.b.wrapping_add(p.a as u32);
    p.b
}

pub fn packed1_ref_and_mut_roundtrip(a: u8, b: u32) -> u32 {
    let mut p = Packed1 { a, b };
    let r_mut: &mut Packed1 = &mut p;
    r_mut.b = r_mut.b.wrapping_add(10);
    let pa: &u8 = &p.a;
    let r: &Packed1 = &p;
    r.b.wrapping_add(*pa as u32)
}

pub unsafe fn packed1_raw_ptr_unaligned_rw(a: u8, b: u32, next: u32) -> u32 {
    let mut p = Packed1 { a, b };
    let b_ptr: *mut u32 = &raw mut p.b;
    let old = unsafe { core::ptr::read_unaligned(b_ptr) };
    unsafe { core::ptr::write_unaligned(b_ptr, old.wrapping_add(next)) };
    let p_ptr: *const Packed1 = &raw const p;
    unsafe { (*p_ptr).b }
}

pub fn packed2_field_rw(a: u8, b: u32, delta: u32) -> u32 {
    let mut p = Packed2 { a, b };
    let r_mut: &mut Packed2 = &mut p;
    r_mut.b = r_mut.b.wrapping_add(delta);
    let r: &Packed2 = &p;
    r.b.wrapping_add(r.a as u32)
}

pub fn packed_slice_elem_field_rw(b0: u32, b1: u32, idx: usize) -> u32 {
    let mut arr: [Packed1; 2] = [Packed1 { a: 1, b: b0 }, Packed1 { a: 2, b: b1 }];
    let s: &mut [Packed1] = &mut arr;
    s[idx].b = s[idx].b.wrapping_add(s[idx].a as u32);
    s[idx].b
}

pub fn packed_unalign_wrapper(v: u32) -> u32 {
    let mut o = OuterPacked { pad: 9, inner: UnalignU32(v) };
    let r_mut: &mut OuterPacked = &mut o;
    r_mut.inner.0 = r_mut.inner.0.wrapping_add(r_mut.pad as u32);
    let r: &OuterPacked = &o;
    r.inner.0
}

pub fn packed_option_downcast(a: u8, tag: u8, v: u32) -> u32 {
    let opt = if tag == 0 { None } else { Some(v) };
    let mut p = PackedOpt { a, opt };
    let r: &mut PackedOpt = &mut p;
    match r.opt {
        Some(x) => x.wrapping_add(r.a as u32),
        None => r.a as u32,
    }
}

pub unsafe fn ub_deref_raw_ptr_to_packed_field(a: u8, b: u32) -> u32 {
    let p = Packed1 { a, b };
    let ptr: *const u32 = &raw const p.b;
    unsafe { *ptr }
}

pub unsafe fn ub_deref_misaligned_packed2_ptr() -> u32 {
    let buf: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 8];
    let base: *const u8 = &raw const buf as *const u8;
    let odd: *const Packed2 = unsafe { base.add(1) as *const Packed2 };
    unsafe { (*odd).b }
}
"#;

const PACKED_KERNEL_THEOREMS: &str = r#"
private theorem packed_layout_and_access_laws :
    let u8Ty : MirTy := .int .i8 false
    let u16Ty : MirTy := .int .i16 false
    let u32Ty : MirTy := .int .i32 false
    let packed1Ty : MirTy := .struct_ ⟨201, 5, 0, [0, 1]⟩ [u8Ty, u32Ty]
    let packed2Ty : MirTy := .struct_ ⟨202, 6, 1, [0, 2]⟩ [u8Ty, u32Ty]
    let packed2BadTy : MirTy := .struct_ ⟨203, 6, 1, [0, 1]⟩ [u8Ty, u32Ty]
    let packed2U16Ty : MirTy := .struct_ ⟨204, 8, 1, [0, 2]⟩ [u16Ty, u32Ty]
    let unalignU8Ty : MirTy := .struct_ ⟨205, 1, 0, [0]⟩ [u8Ty]
    let unalignU32Ty : MirTy := .struct_ ⟨206, 4, 0, [0]⟩ [u32Ty]
    let innerAlignedTy : MirTy := .struct_ ⟨207, 8, 2, [0, 4]⟩ [u32Ty, u8Ty]
    let outerPackedTy : MirTy := .struct_ ⟨208, 9, 0, [0, 1]⟩ [u8Ty, innerAlignedTy]
    let oddMem : MemoryState := {
      nextAllocId := 2
      allocations := [{
        allocId := 1
        alignLog2 := 0
        mutability := .mut
        bytes := List.replicate 8 (.init 0 none)
        live := true
      }]
    }
    let alignedMem : MemoryState := {
      nextAllocId := 2
      allocations := [{
        allocId := 1
        alignLog2 := 2
        mutability := .mut
        bytes := List.replicate 8 (.init 0 none)
        live := true
      }]
    }
    let v32 : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 0x12345678⟩
    layoutOfTyV2 packed1Ty = some ⟨5, 0⟩ ∧
    layoutOfTyV2 packed2Ty = some ⟨6, 1⟩ ∧
    layoutOfTyV2 packed2BadTy = none ∧
    ((storeIndirectAtV2 oddMem u32Ty ⟨1, 1⟩ 0 v32).bind
      (fun m1 => loadIndirectAtV2 m1 u32Ty ⟨1, 1⟩ 0)) = .ok (some v32) ∧
    loadIndirectAtV2 alignedMem u32Ty ⟨1, 0⟩ 2 =
      loadIndirectV2 alignedMem u32Ty ⟨1, 0⟩ ∧
    storeIndirectAtV2 alignedMem u32Ty ⟨1, 0⟩ 2 v32 =
      storeIndirectV2 alignedMem u32Ty ⟨1, 0⟩ v32 ∧
    pathIsUnderAlignedV2 packed1Ty [.field 0 u8Ty] = false ∧
    pathIsUnderAlignedV2 packed1Ty [.field 1 u32Ty] = true ∧
    pathIsUnderAlignedV2 packed2U16Ty [.field 0 u16Ty] = false ∧
    pathIsUnderAlignedV2 packed2U16Ty [.field 1 u32Ty] = true ∧
    pathIsUnderAlignedV2 unalignU8Ty [.field 0 u8Ty] = false ∧
    pathIsUnderAlignedV2 unalignU32Ty [.field 0 u32Ty] = true ∧
    pathIsUnderAlignedV2 outerPackedTy
      [.field 1 innerAlignedTy, .field 0 u32Ty] = true ∧
    pathIsUnderAlignedV2 outerPackedTy
      [.field 1 innerAlignedTy, .field 1 u8Ty] = false ∧
    evalRefRvalueV2 [.ref .shared u32Ty, unalignU32Ty]
      [.immediate none, .indirect ⟨1, 0⟩] alignedMem
      (.ref .shared u32Ty) .shared
      { localId := 1, projection := [.field 0 u32Ty] } = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
"#;

#[test]
fn packed_struct_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-packed-struct-")
        .tempdir()
        .expect("create packed struct differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("packed_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("packed_v2.rs");
    fs::write(&src_path, PACKED_STRUCT_FNS).expect("write packed_v2.rs");
    let selected = [
        "packed1_local_roundtrip",
        "packed1_ref_and_mut_roundtrip",
        "packed1_raw_ptr_unaligned_rw",
        "packed2_field_rw",
        "packed_slice_elem_field_rw",
        "packed_unalign_wrapper",
        "packed_option_downcast",
        "ub_deref_raw_ptr_to_packed_field",
        "ub_deref_misaligned_packed2_ptr",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "packed_v2", &src_path, &selected);

    enum ProbeOutcome {
        Ok { ret_w: LeanIntWidth, ret_kind: IntKind, expected: u128 },
        Ub,
    }

    struct Probe {
        id: &'static str,
        func: &'static str,
        args: Vec<(LeanIntWidth, u128, &'static str)>,
        ret_rust: &'static str,
        outcome: ProbeOutcome,
    }

    let ok_u32 = |expected: u128| ProbeOutcome::Ok {
        ret_w: LeanIntWidth::I32,
        ret_kind: IntKind::U32,
        expected,
    };

    let probes = [
        Probe {
            id: "packed1_local",
            func: "packed1_local_roundtrip",
            args: vec![(LeanIntWidth::I8, 7, "u8"), (LeanIntWidth::I32, 0x1234_5678, "u32")],
            ret_rust: "u32",
            outcome: ok_u32(0x1234_567f),
        },
        Probe {
            id: "packed1_ref_mut",
            func: "packed1_ref_and_mut_roundtrip",
            args: vec![(LeanIntWidth::I8, 5, "u8"), (LeanIntWidth::I32, 100, "u32")],
            ret_rust: "u32",
            outcome: ok_u32(115),
        },
        Probe {
            id: "packed1_raw_unaligned",
            func: "packed1_raw_ptr_unaligned_rw",
            args: vec![
                (LeanIntWidth::I8, 3, "u8"),
                (LeanIntWidth::I32, 0x0010_0001, "u32"),
                (LeanIntWidth::I32, 0x0000_0020, "u32"),
            ],
            ret_rust: "u32",
            outcome: ok_u32(0x0010_0021),
        },
        Probe {
            id: "packed2_rw",
            func: "packed2_field_rw",
            args: vec![
                (LeanIntWidth::I8, 4, "u8"),
                (LeanIntWidth::I32, 0x2000_0000, "u32"),
                (LeanIntWidth::I32, 30, "u32"),
            ],
            ret_rust: "u32",
            outcome: ok_u32(0x2000_0022),
        },
        Probe {
            id: "packed_slice_idx1",
            func: "packed_slice_elem_field_rw",
            args: vec![
                (LeanIntWidth::I32, 10, "u32"),
                (LeanIntWidth::I32, 40, "u32"),
                (LeanIntWidth::Isize, 1, "usize"),
            ],
            ret_rust: "u32",
            outcome: ok_u32(42),
        },
        Probe {
            id: "packed_unalign",
            func: "packed_unalign_wrapper",
            args: vec![(LeanIntWidth::I32, 0x0000_1000, "u32")],
            ret_rust: "u32",
            outcome: ok_u32(0x0000_1009),
        },
        Probe {
            id: "packed_opt_some",
            func: "packed_option_downcast",
            args: vec![
                (LeanIntWidth::I8, 6, "u8"),
                (LeanIntWidth::I8, 1, "u8"),
                (LeanIntWidth::I32, 70, "u32"),
            ],
            ret_rust: "u32",
            outcome: ok_u32(76),
        },
        Probe {
            id: "packed_opt_none",
            func: "packed_option_downcast",
            args: vec![
                (LeanIntWidth::I8, 6, "u8"),
                (LeanIntWidth::I8, 0, "u8"),
                (LeanIntWidth::I32, 70, "u32"),
            ],
            ret_rust: "u32",
            outcome: ok_u32(6),
        },
        Probe {
            id: "ub_raw_packed_field_deref",
            func: "ub_deref_raw_ptr_to_packed_field",
            args: vec![(LeanIntWidth::I8, 1, "u8"), (LeanIntWidth::I32, 0xDEAD_BEEF, "u32")],
            ret_rust: "u32",
            outcome: ProbeOutcome::Ub,
        },
        Probe {
            id: "ub_misaligned_packed2_deref",
            func: "ub_deref_misaligned_packed2_ptr",
            args: vec![],
            ret_rust: "u32",
            outcome: ProbeOutcome::Ub,
        },
    ];

    let mk_query = |p: &Probe| LeanQuery {
        args: p.args.iter().map(|(w, v, _)| -> LeanVal { scalar_val(*w, *v) }).collect(),
        caller_mem: vec![],
    };

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for p in &probes {
        let q = mk_query(p);
        let q_lit = render_lean_query_literal(&q);
        let check = match p.outcome {
            ProbeOutcome::Ok { ret_w, expected, .. } => {
                format!(
                    "isScalar {} {expected} (runCase prog_{} {q_lit})",
                    width_str(ret_w).0,
                    p.func
                )
            }
            ProbeOutcome::Ub => format!("isUb (runCase prog_{} {q_lit})", p.func),
        };
        batch_lean
            .push_str(&format!("theorem case_{} : {check} = true := by decide +kernel\n", p.id));
    }
    batch_lean.push_str(PACKED_KERNEL_THEOREMS);
    env.check_lean_file(&cap_dir, &compiled.lean_path, "PackedStructMatrix.lean", &batch_lean);

    let mut miri_src = String::from(PACKED_STRUCT_FNS);
    for p in &probes {
        let args_str = p
            .args
            .iter()
            .map(|(_, v, r)| format!("core::hint::black_box({v:#x}_{r})"))
            .collect::<Vec<_>>()
            .join(", ");
        let call = if p.func.starts_with("ub_") || p.func == "packed1_raw_ptr_unaligned_rw" {
            format!("unsafe {{ {}({args_str}) }}", p.func)
        } else {
            format!("{}({args_str})", p.func)
        };
        miri_src.push_str(&format!("\npub fn miri_{}() -> {} {{ {call} }}\n", p.id, p.ret_rust));
    }
    let miri_src_path = work_dir.join("packed_struct_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write packed_struct_miri.rs");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|p| {
            let (exp, ret) = match p.outcome {
                ProbeOutcome::Ok { ret_kind, expected, .. } => {
                    (Expectation::Pass, Some(MirValue::Int { int_kind: ret_kind, bits: expected }))
                }
                ProbeOutcome::Ub => (Expectation::Ub, None),
            };
            mk_miri_case(p.id, &miri_src_path, &format!("miri_{}", p.id), exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for packed struct probes");

    for p in &probes {
        let lean_leg = match p.outcome {
            ProbeOutcome::Ok { ret_kind, expected, .. } => {
                LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                    int_kind: ret_kind,
                    bits: expected,
                }))
            }
            ProbeOutcome::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[p.id]);
        let body_id = compiled.body_ids_by_fn[p.func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &mk_query(p))
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}",
            p.id
        );
        assert!(
            matches!(v.disposition, ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag),
            "{}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}",
            p.id
        );
    }
}
