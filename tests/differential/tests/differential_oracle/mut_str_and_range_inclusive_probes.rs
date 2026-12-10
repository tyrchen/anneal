// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for `&mut str`
//! (including reborrows, intra-body `&&mut str`, struct fields, and UTF-8 /
//! mutability / initialization validity boundaries), non-`usize` `Range<I>`,
//! `RangeToInclusive<I>`, `RangeInclusive<I>` constants, and `RangeFull`.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery,
        LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

const MUT_STR_AND_RANGE_FNS: &str = r#"
use core::ops::{Range, RangeFull, RangeInclusive, RangeToInclusive};

const CONST_INC: RangeInclusive<u32> = 1..=5;

pub struct MutStrWrap<'a> {
    pub s: &'a mut str,
}

pub fn mut_str_len(s: &mut str) -> usize {
    s.as_bytes().len()
}

pub fn mut_str_first_byte(s: &mut str) -> u8 {
    s.as_bytes()[0]
}

pub fn mut_str_reborrow_size(s: &mut str) -> usize {
    let r: &mut str = &mut *s;
    core::mem::size_of_val(&*r)
}

pub fn mut_str_nested_local_len(s: &mut str) -> usize {
    let r: &&mut str = &s;
    (*r).as_bytes().len()
}

pub fn mut_str_struct_len(w: MutStrWrap<'_>) -> usize {
    w.s.as_bytes().len()
}

pub fn range_u32_span(start: u32, end: u32) -> u32 {
    let r: Range<u32> = start..end;
    r.end.wrapping_sub(r.start)
}

pub fn range_to_inclusive_u16_end(end: u16) -> u16 {
    let r: RangeToInclusive<u16> = ..=end;
    r.end
}

pub fn range_full_size() -> usize {
    let r: RangeFull = ..;
    core::mem::size_of_val(&r)
}

pub fn range_inclusive_const_size() -> usize {
    let r: RangeInclusive<u32> = CONST_INC;
    core::mem::size_of_val(&r)
}
"#;

const MUT_STR_AND_RANGE_MIRI_WRAPPERS: &str = r#"
pub fn miri_mut_str_len_ok() -> usize {
    let mut b = *b"hi";
    let s = core::str::from_utf8_mut(&mut b).unwrap();
    mut_str_len(core::hint::black_box(s))
}

pub fn miri_mut_str_first_byte_ok() -> u8 {
    let mut b = *b"hi";
    let s = core::str::from_utf8_mut(&mut b).unwrap();
    mut_str_first_byte(core::hint::black_box(s))
}

pub fn miri_mut_str_reborrow_size_ok() -> usize {
    let mut b = *b"abc";
    let s = core::str::from_utf8_mut(&mut b).unwrap();
    mut_str_reborrow_size(core::hint::black_box(s))
}

pub fn miri_mut_str_nested_local_len_ok() -> usize {
    let mut b = *b"rust";
    let s = core::str::from_utf8_mut(&mut b).unwrap();
    mut_str_nested_local_len(core::hint::black_box(s))
}

pub fn miri_mut_str_struct_len_ok() -> usize {
    let mut b = *b"ok";
    let s = core::str::from_utf8_mut(&mut b).unwrap();
    mut_str_struct_len(MutStrWrap { s: core::hint::black_box(s) })
}

// Per Rust Reference `[undefined.validity.str]`, `str` language validity is
// initialized `[u8]` (UTF-8 is a library safety invariant), so reading
// metadata on a mutable pointer cast from initialized non-UTF-8 bytes is
// language-valid in Miri and matches Lean's `refValidInMem`.
pub fn miri_mut_str_invalid_utf8_len_lang_valid() -> usize {
    let mut b: [u8; 2] = [0xff, 0xfe];
    let s: &mut str = unsafe { &mut *(&raw mut b as *mut [u8] as *mut str) };
    mut_str_len(core::hint::black_box(s))
}

pub fn miri_range_u32_span_ok() -> u32 {
    range_u32_span(core::hint::black_box(10_u32), core::hint::black_box(42_u32))
}

pub fn miri_range_to_inclusive_u16_end_ok() -> u16 {
    range_to_inclusive_u16_end(core::hint::black_box(77_u16))
}

pub fn miri_range_full_size_ok() -> usize {
    range_full_size()
}

pub fn miri_range_inclusive_const_size_ok() -> usize {
    range_inclusive_const_size()
}

pub fn miri_mut_str_uninit_first_byte_ub() -> u8 {
    let mut b = core::mem::MaybeUninit::<[u8; 2]>::uninit();
    let s: &mut str = unsafe { &mut *(b.as_mut_ptr() as *mut [u8] as *mut str) };
    mut_str_first_byte(core::hint::black_box(s))
}

pub fn miri_mut_str_dangling_ub() -> usize {
    let b = Box::new(*b"ok");
    let raw = Box::into_raw(b);
    let p = raw as *mut [u8] as *mut str;
    unsafe { drop(Box::from_raw(raw)); }
    let s: &mut str = unsafe { &mut *p };
    mut_str_len(core::hint::black_box(s))
}

// Deliberate library-safety UB probe: truncated 2-byte UTF-8 sequence `0xc3`
// violates `from_utf8_unchecked_mut`'s UTF-8 safety invariant and hits UB
// when `chars().next()` reads the missing continuation byte.
pub fn miri_mut_str_invalid_utf8_chars_lib_ub() -> u32 {
    let mut b: [u8; 1] = [0xc3];
    let s: &mut str = unsafe { core::str::from_utf8_unchecked_mut(&mut b) };
    match core::hint::black_box(s).chars().next() {
        Some(c) => c as u32,
        None => 0,
    }
}
"#;

fn init_bytes(bs: &[u8]) -> Vec<LeanAllocByte> {
    bs.iter().map(|&byte| LeanAllocByte::Init { byte, prov: None }).collect()
}

fn str_alloc(alloc_id: u64, mutability: LeanMutability, bytes: Vec<LeanAllocByte>) -> LeanAllocation {
    LeanAllocation { alloc_id, align_log2: 0, mutability, bytes, live: true }
}

fn str_ptr(alloc_id: u64, len: u64) -> LeanVal {
    LeanVal::SlicePtr {
        ptr: LeanPtrVal { alloc_id: Some(alloc_id), offset_bytes: 0, width: LeanIntWidth::Isize },
        len,
    }
}

enum ProbeKind {
    Ok { ret_w: LeanIntWidth, ret_kind: IntKind, expected: u128 },
    Ub,
}

#[test]
fn mut_str_and_range_inclusive_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-mut-str-range-")
        .tempdir()
        .expect("create mut str / range differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("mut_str_range_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("mut_str_range_v2.rs");
    fs::write(&src_path, MUT_STR_AND_RANGE_FNS).expect("write mut_str_range_v2.rs");
    let selected = [
        "mut_str_len",
        "mut_str_first_byte",
        "mut_str_reborrow_size",
        "mut_str_nested_local_len",
        "mut_str_struct_len",
        "range_u32_span",
        "range_to_inclusive_u16_end",
        "range_full_size",
        "range_inclusive_const_size",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "mut_str_range_v2", &src_path, &selected);

    struct Probe {
        id: &'static str,
        func: &'static str,
        query: LeanQuery,
        kind: ProbeKind,
    }

    let probes = vec![
        Probe {
            id: "mut_str_len_ok",
            func: "mut_str_len",
            query: LeanQuery {
                args: vec![str_ptr(1, 2)],
                caller_mem: vec![str_alloc(1, LeanMutability::Mut, init_bytes(b"hi"))],
            },
            kind: ProbeKind::Ok {
                ret_w: LeanIntWidth::Isize,
                ret_kind: IntKind::Usize,
                expected: 2,
            },
        },
        Probe {
            id: "mut_str_first_byte_ok",
            func: "mut_str_first_byte",
            query: LeanQuery {
                args: vec![str_ptr(1, 2)],
                caller_mem: vec![str_alloc(1, LeanMutability::Mut, init_bytes(b"hi"))],
            },
            kind: ProbeKind::Ok {
                ret_w: LeanIntWidth::I8,
                ret_kind: IntKind::U8,
                expected: u128::from(b'h'),
            },
        },
        Probe {
            id: "mut_str_reborrow_size_ok",
            func: "mut_str_reborrow_size",
            query: LeanQuery {
                args: vec![str_ptr(1, 3)],
                caller_mem: vec![str_alloc(1, LeanMutability::Mut, init_bytes(b"abc"))],
            },
            kind: ProbeKind::Ok {
                ret_w: LeanIntWidth::Isize,
                ret_kind: IntKind::Usize,
                expected: 3,
            },
        },
        Probe {
            id: "mut_str_nested_local_len_ok",
            func: "mut_str_nested_local_len",
            query: LeanQuery {
                args: vec![str_ptr(1, 4)],
                caller_mem: vec![str_alloc(1, LeanMutability::Mut, init_bytes(b"rust"))],
            },
            kind: ProbeKind::Ok {
                ret_w: LeanIntWidth::Isize,
                ret_kind: IntKind::Usize,
                expected: 4,
            },
        },
        Probe {
            id: "mut_str_struct_len_ok",
            func: "mut_str_struct_len",
            query: LeanQuery {
                args: vec![LeanVal::Tuple(vec![str_ptr(1, 2)])],
                caller_mem: vec![str_alloc(1, LeanMutability::Mut, init_bytes(b"ok"))],
            },
            kind: ProbeKind::Ok {
                ret_w: LeanIntWidth::Isize,
                ret_kind: IntKind::Usize,
                expected: 2,
            },
        },
        Probe {
            id: "mut_str_invalid_utf8_len_lang_valid",
            func: "mut_str_len",
            query: LeanQuery {
                args: vec![str_ptr(1, 2)],
                caller_mem: vec![str_alloc(1, LeanMutability::Mut, init_bytes(&[0xff, 0xfe]))],
            },
            kind: ProbeKind::Ok {
                ret_w: LeanIntWidth::Isize,
                ret_kind: IntKind::Usize,
                expected: 2,
            },
        },
        Probe {
            id: "range_u32_span_ok",
            func: "range_u32_span",
            query: LeanQuery {
                args: vec![scalar_val(LeanIntWidth::I32, 10), scalar_val(LeanIntWidth::I32, 42)],
                caller_mem: vec![],
            },
            kind: ProbeKind::Ok {
                ret_w: LeanIntWidth::I32,
                ret_kind: IntKind::U32,
                expected: 32,
            },
        },
        Probe {
            id: "range_to_inclusive_u16_end_ok",
            func: "range_to_inclusive_u16_end",
            query: LeanQuery {
                args: vec![scalar_val(LeanIntWidth::I16, 77)],
                caller_mem: vec![],
            },
            kind: ProbeKind::Ok {
                ret_w: LeanIntWidth::I16,
                ret_kind: IntKind::U16,
                expected: 77,
            },
        },
        Probe {
            id: "range_full_size_ok",
            func: "range_full_size",
            query: LeanQuery { args: vec![], caller_mem: vec![] },
            kind: ProbeKind::Ok {
                ret_w: LeanIntWidth::Isize,
                ret_kind: IntKind::Usize,
                expected: 0,
            },
        },
        Probe {
            id: "range_inclusive_const_size_ok",
            func: "range_inclusive_const_size",
            query: LeanQuery { args: vec![], caller_mem: vec![] },
            kind: ProbeKind::Ok {
                ret_w: LeanIntWidth::Isize,
                ret_kind: IntKind::Usize,
                expected: 12,
            },
        },
        Probe {
            id: "mut_str_uninit_first_byte_ub",
            func: "mut_str_first_byte",
            query: LeanQuery {
                args: vec![str_ptr(1, 2)],
                caller_mem: vec![str_alloc(
                    1,
                    LeanMutability::Mut,
                    vec![LeanAllocByte::Uninit, LeanAllocByte::Uninit],
                )],
            },
            kind: ProbeKind::Ub,
        },
        Probe {
            id: "mut_str_dangling_ub",
            func: "mut_str_len",
            query: LeanQuery {
                args: vec![str_ptr(1, 2)],
                caller_mem: vec![LeanAllocation {
                    alloc_id: 1,
                    align_log2: 0,
                    mutability: LeanMutability::Mut,
                    bytes: init_bytes(b"ok"),
                    live: false,
                }],
            },
            kind: ProbeKind::Ub,
        },
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for p in &probes {
        let q_lit = render_lean_query_literal(&p.query);
        let check = match p.kind {
            ProbeKind::Ok { ret_w, expected, .. } => {
                format!("isScalar {} {expected} (runCase prog_{} {q_lit})", width_str(ret_w).0, p.func)
            }
            ProbeKind::Ub => format!("isUb (runCase prog_{} {q_lit})", p.func),
        };
        batch_lean.push_str(&format!("theorem case_{} : {check} = true := by decide +kernel\n", p.id));
    }
    // Profile v2 conservatively rejects `&mut str` backed by a `.shared`
    // allocation (even when the body never writes through it, whereas Miri
    // `-Zmiri-tree-borrows` keeps an unwritten `&mut str` Reserved).
    let shared_alloc_q = render_lean_query_literal(&LeanQuery {
        args: vec![str_ptr(1, 2)],
        caller_mem: vec![str_alloc(1, LeanMutability::Shared, init_bytes(b"ok"))],
    });
    batch_lean.push_str(&format!(
        "theorem case_mut_str_shared_alloc_lean_ub : \
         isUb (runCase prog_mut_str_len {shared_alloc_q}) = true := by decide +kernel\n"
    ));
    batch_lean.push_str(
        "private theorem mut_str_bytes_codec_and_utf8_oracle :\n\
             ((encodeValV2 profileV2TargetEndian (.ref .mut .str)\n\
                 (.slicePtr ⟨some 7, 16, .isize⟩ 5) >>=\n\
               decodeValV2 profileV2TargetEndian (.ref .mut .str)) =\n\
                .ok (some (.slicePtr ⟨some 7, 16, .isize⟩ 5))) ∧\n\
             (let aOk : Allocation := { allocId := 1, alignLog2 := 0, mutability := .mut, bytes := [.init 111 none, .init 107 none], live := true }\n\
              let mOk : MemoryState := { allocations := [aOk], nextAllocId := 2 }\n\
              strSliceUtf8InMem mOk ⟨some 1, 0, .isize⟩ 2 = true) ∧\n\
             (let aBad1 : Allocation := { allocId := 1, alignLog2 := 0, mutability := .mut, bytes := [.init 0xff none, .init 0xfe none], live := true }\n\
              let mBad1 : MemoryState := { allocations := [aBad1], nextAllocId := 2 }\n\
              strSliceUtf8InMem mBad1 ⟨some 1, 0, .isize⟩ 2 = false) ∧\n\
             (let aBad2 : Allocation := { allocId := 1, alignLog2 := 0, mutability := .mut, bytes := [.init 0xc3 none], live := true }\n\
              let mBad2 : MemoryState := { allocations := [aBad2], nextAllocId := 2 }\n\
              strSliceUtf8InMem mBad2 ⟨some 1, 0, .isize⟩ 1 = false) :=\n\
             ⟨rfl, rfl, rfl, rfl⟩\n",
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "MutStrAndRangeMatrix.lean", &batch_lean);

    let miri_src = format!("{MUT_STR_AND_RANGE_FNS}\n{MUT_STR_AND_RANGE_MIRI_WRAPPERS}");
    let miri_src_path = work_dir.join("mut_str_range_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let mut miri_cases: Vec<_> = probes
        .iter()
        .map(|p| {
            let miri_fn = format!("miri_{}", p.id);
            match p.kind {
                ProbeKind::Ok { ret_kind, expected, .. } => mk_miri_case(
                    p.id,
                    &miri_src_path,
                    &miri_fn,
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: ret_kind, bits: expected }),
                ),
                ProbeKind::Ub => mk_miri_case(p.id, &miri_src_path, &miri_fn, Expectation::Ub, None),
            }
        })
        .collect();
    miri_cases.push(mk_miri_case(
        "mut_str_invalid_utf8_chars_lib_ub",
        &miri_src_path,
        "miri_mut_str_invalid_utf8_chars_lib_ub",
        Expectation::Ub,
        None,
    ));
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for mut str and range probes");

    for p in &probes {
        let miri = &miri_outcomes[p.id];
        let body_id = compiled.body_ids_by_fn[p.func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &p.query)
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        match p.kind {
            ProbeKind::Ok { ret_kind, expected, .. } => {
                let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                    int_kind: ret_kind,
                    bits: expected,
                }));
                let miri_leg = observed_to_leg(miri);
                let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
                assert!(
                    !v.blocks_merge,
                    "three-way gate blocked on {}: miri={miri_leg:?} lean={lean_leg:?} \
                     mirror={mirror_leg:?} verdict={v:?}",
                    p.id
                );
                assert!(
                    matches!(
                        v.disposition,
                        ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag
                    ),
                    "{}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}",
                    p.id
                );
            }
            ProbeKind::Ub => {
                assert!(
                    matches!(
                        miri,
                        ObservedOutcome::UndefinedBehavior { .. }
                            | ObservedOutcome::AbnormalAbort { .. }
                    ),
                    "{}: Miri must reject deliberate UB, got {miri:?}",
                    p.id
                );
                let miri_leg = LegOutcome::Ub(format!("{miri:?}"));
                let lean_leg = LegOutcome::Ub("lean_fault_undefined".into());
                let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
                assert!(
                    !v.blocks_merge,
                    "three-way UB gate blocked on {}: miri={miri_leg:?} lean={lean_leg:?} \
                     mirror={mirror_leg:?} verdict={v:?}",
                    p.id
                );
            }
        }
    }

    let utf8_lib_ub = &miri_outcomes["mut_str_invalid_utf8_chars_lib_ub"];
    assert!(
        matches!(
            utf8_lib_ub,
            ObservedOutcome::UndefinedBehavior { .. } | ObservedOutcome::AbnormalAbort { .. }
        ),
        "mut_str_invalid_utf8_chars_lib_ub: Miri must reject invalid UTF-8 library UB, \
         got {utf8_lib_ub:?}"
    );
}
