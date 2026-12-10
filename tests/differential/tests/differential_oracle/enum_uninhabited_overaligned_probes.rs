// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for uninhabited
//! payload enums (`AdtTagEncoding::Empty`), uninhabited variants inside
//! `Direct` and `Niche` enums, and overaligned fieldless / zero-variant enums
//! (`#[repr(uN, align(N))]`, `#[repr(align(N))]`):
//!
//! 1. Overaligned `#[repr(u8, align(4))]` enum loads ignore arbitrary trailing
//!    padding bytes for valid discriminants, fault UB on invalid discriminants,
//!    and fault UB on misaligned pointer loads.
//! 2. Overaligned `#[repr(align(8))]` array stride and `size_of` match `rustc`
//!    and Miri (`8` bytes).
//! 3. Overaligned zero-sized `#[repr(align(16))]` 1-variant enum succeeds on a
//!    16-byte-aligned load and faults UB on a misaligned load.
//! 4. `Direct` enum with an uninhabited middle variant (`ThreeBig`) round-trips
//!    inhabited variants cleanly and faults UB on the uninhabited variant's tag
//!    and out-of-range tags.
//! 5. `Niche` enum with a mid-range uninhabited variant (`NicheMid`) decodes
//!    inhabited variants cleanly and faults UB on the uninhabited niche byte
//!    (`3`) and out-of-range byte (`5`).
//! 6. Completely uninhabited `AdtTagEncoding::Empty` enums (`OnlyEmpty`,
//!    `AlignEmpty`) work inside `Option<OnlyEmpty>::None` and fault UB when
//!    dereferenced directly.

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

const ENUM_FNS: &str = r#"
#[derive(Copy, Clone)]
pub enum Empty {}

#[repr(align(16))]
#[derive(Copy, Clone)]
pub struct Align16Zst;

#[derive(Copy, Clone)]
pub enum AlignEmpty {
    A(Align16Zst, Empty),
}

#[repr(align(16))]
#[derive(Copy, Clone)]
pub struct Buf16(pub [u8; 16]);

#[repr(u8, align(4))]
#[derive(Copy, Clone)]
pub enum OverA4 {
    X = 0,
    Y = 1,
}

#[repr(align(8))]
#[derive(Copy, Clone)]
pub enum OverA8 {
    A,
    B,
}

#[repr(align(16))]
#[derive(Copy, Clone)]
pub enum OverZst {
    Only,
}

#[repr(u8)]
#[derive(Copy, Clone)]
pub enum ThreeBig {
    A(u8) = 0,
    B(u64, Empty) = 1,
    C(u16) = 2,
}

#[derive(Copy, Clone)]
pub enum NicheMid {
    A(bool),
    B,
    Z(Empty),
    C,
}

#[derive(Copy, Clone)]
pub enum OnlyEmpty {
    A(Empty),
}

pub fn over_a4_dirty_pad(tag: u32) -> u32 {
    let buf: u32 = (tag & 0xff) | 0x55AA_FF00;
    let p = &raw const buf as *const OverA4;
    let v: OverA4 = unsafe { *p };
    match v {
        OverA4::X => 10,
        OverA4::Y => 20,
    }
}

pub fn over_a4_misaligned() -> u32 {
    let buf: [u32; 2] = [0, 0];
    let p = unsafe { (&raw const buf as *const u8).add(1) as *const OverA4 };
    let v: OverA4 = unsafe { *p };
    match v {
        OverA4::X => 1,
        OverA4::Y => 2,
    }
}

pub fn over_a8_stride_and_size() -> u32 {
    let arr: [OverA8; 2] = [OverA8::A, OverA8::B];
    let p = &raw const arr as *const OverA8;
    let v0 = unsafe { *p };
    let v1 = unsafe { *p.add(1) };
    let r0: u32 = match v0 {
        OverA8::A => 1,
        OverA8::B => 2,
    };
    let r1: u32 = match v1 {
        OverA8::A => 10,
        OverA8::B => 20,
    };
    r0 + r1 + (core::mem::size_of::<OverA8>() as u32) * 100
}

pub fn over_zst_load_at_offset(off: u32) -> u32 {
    let buf = Buf16([0u8; 16]);
    let p = unsafe { (&raw const buf as *const u8).add(off as usize) as *const OverZst };
    let v: OverZst = unsafe { core::ptr::read(p) };
    match v {
        OverZst::Only => 77 + (core::mem::size_of::<OverZst>() as u32),
    }
}

pub fn three_big_roundtrip(which: u32) -> u32 {
    let x = if which == 0 { ThreeBig::A(7) } else { ThreeBig::C(0x1234) };
    let p = &raw const x;
    let y = unsafe { *p };
    match y {
        ThreeBig::A(a) => 100 + (a as u32),
        ThreeBig::B(_, e) => match e {},
        ThreeBig::C(c) => 200 + (c as u32),
    }
}

pub fn three_big_from_tag(tag: u32) -> u32 {
    let buf: [u64; 2] = [(tag & 0xff) as u64, 0];
    let p = &raw const buf as *const ThreeBig;
    let y: ThreeBig = unsafe { *p };
    match y {
        ThreeBig::A(a) => 100 + (a as u32),
        ThreeBig::B(_, e) => match e {},
        ThreeBig::C(c) => 200 + (c as u32),
    }
}

pub fn niche_mid_from_byte(b: u32) -> u32 {
    let buf: u8 = b as u8;
    let p = &raw const buf as *const NicheMid;
    let y: NicheMid = unsafe { *p };
    match y {
        NicheMid::A(false) => 10,
        NicheMid::A(true) => 11,
        NicheMid::B => 20,
        NicheMid::Z(e) => match e {},
        NicheMid::C => 40,
    }
}

pub fn opt_only_empty_roundtrip() -> u32 {
    let x: Option<OnlyEmpty> = None;
    let p = &raw const x;
    let y = unsafe { *p };
    match y {
        None => 99,
        Some(e) => match e {
            OnlyEmpty::A(z) => match z {},
        },
    }
}

pub fn deref_only_empty_ub() -> u32 {
    let buf: u8 = 0;
    let p = &raw const buf as *const OnlyEmpty;
    let e: OnlyEmpty = unsafe { *p };
    match e {
        OnlyEmpty::A(z) => match z {},
    }
}

pub fn deref_align_empty_ub() -> u32 {
    let buf = Buf16([0u8; 16]);
    let p = &raw const buf as *const AlignEmpty;
    let e: AlignEmpty = unsafe { *p };
    match e {
        AlignEmpty::A(_, z) => match z {},
    }
}
"#;

#[derive(Clone, Copy)]
enum ProbeKind {
    Ok(u32),
    Ub,
}

#[test]
fn enum_uninhabited_overaligned_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-enum-uninhab-over-")
        .tempdir()
        .expect("create enum differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("enum_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("enum_v2.rs");
    fs::write(&src_path, ENUM_FNS).expect("write enum_v2.rs");
    let selected = [
        "over_a4_dirty_pad",
        "over_a4_misaligned",
        "over_a8_stride_and_size",
        "over_zst_load_at_offset",
        "three_big_roundtrip",
        "three_big_from_tag",
        "niche_mid_from_byte",
        "opt_only_empty_roundtrip",
        "deref_only_empty_ub",
        "deref_align_empty_ub",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "enum_v2", &src_path, &selected);
    let cap_doc: serde_json::Value = serde_json::from_slice(
        &fs::read(&compiled.capture_json).expect("read capture.json"),
    )
    .expect("parse capture.json");
    fn has_encoding(v: &serde_json::Value, enc: &str) -> bool {
        match v {
            serde_json::Value::Object(m) => {
                (m.get("encoding")
                    .and_then(|e| e.get("kind"))
                    .and_then(|k| k.as_str())
                    == Some(enc))
                    || m.values().any(|x| has_encoding(x, enc))
            }
            serde_json::Value::Array(xs) => xs.iter().any(|x| has_encoding(x, enc)),
            _ => false,
        }
    }
    for enc in ["empty", "single", "direct", "niche"] {
        assert!(
            has_encoding(&cap_doc, enc),
            "capture.json must exercise AdtTagEncoding::{enc}"
        );
    }

    // (id, function, optional u32 arg, expected outcome)
    let probes: [(&str, &str, Option<u32>, ProbeKind); 20] = [
        ("over_a4_x_dirty_pad", "over_a4_dirty_pad", Some(0), ProbeKind::Ok(10)),
        ("over_a4_y_dirty_pad", "over_a4_dirty_pad", Some(1), ProbeKind::Ok(20)),
        ("over_a4_invalid_tag_2_ub", "over_a4_dirty_pad", Some(2), ProbeKind::Ub),
        ("over_a4_invalid_tag_255_ub", "over_a4_dirty_pad", Some(255), ProbeKind::Ub),
        ("over_a4_misaligned_ub", "over_a4_misaligned", None, ProbeKind::Ub),
        ("over_a8_stride_and_size", "over_a8_stride_and_size", None, ProbeKind::Ok(821)),
        ("over_zst_aligned_ok", "over_zst_load_at_offset", Some(0), ProbeKind::Ok(77)),
        ("over_zst_misaligned_ub", "over_zst_load_at_offset", Some(1), ProbeKind::Ub),
        ("three_big_a_ok", "three_big_roundtrip", Some(0), ProbeKind::Ok(107)),
        ("three_big_c_ok", "three_big_roundtrip", Some(1), ProbeKind::Ok(4860)),
        ("three_big_uninhab_b_ub", "three_big_from_tag", Some(1), ProbeKind::Ub),
        ("three_big_invalid_tag_3_ub", "three_big_from_tag", Some(3), ProbeKind::Ub),
        ("niche_mid_a_false_ok", "niche_mid_from_byte", Some(0), ProbeKind::Ok(10)),
        ("niche_mid_a_true_ok", "niche_mid_from_byte", Some(1), ProbeKind::Ok(11)),
        ("niche_mid_b_ok", "niche_mid_from_byte", Some(2), ProbeKind::Ok(20)),
        ("niche_mid_uninhab_z_ub", "niche_mid_from_byte", Some(3), ProbeKind::Ub),
        ("niche_mid_c_ok", "niche_mid_from_byte", Some(4), ProbeKind::Ok(40)),
        ("niche_mid_invalid_5_ub", "niche_mid_from_byte", Some(5), ProbeKind::Ub),
        ("opt_only_empty_none_ok", "opt_only_empty_roundtrip", None, ProbeKind::Ok(99)),
        ("deref_only_empty_ub", "deref_only_empty_ub", None, ProbeKind::Ub),
    ];
    let extra_ub = [("deref_align_empty_ub", "deref_align_empty_ub", None, ProbeKind::Ub)];
    let all_probes: Vec<_> = probes.into_iter().chain(extra_ub).collect();

    let mk_query = |arg: Option<u32>| LeanQuery {
        args: arg
            .map(|v| -> LeanVal { scalar_val(LeanIntWidth::I32, u128::from(v)) })
            .into_iter()
            .collect(),
        caller_mem: vec![],
    };

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, arg, kind) in &all_probes {
        let q_lit = render_lean_query_literal(&mk_query(*arg));
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalar {} {bits} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0
            ),
            ProbeKind::Ub => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(
        &cap_dir,
        &compiled.lean_path,
        "EnumUninhabitedOveralignedMatrix.lean",
        &batch_lean,
    );

    let mut miri_src = String::from(ENUM_FNS);
    for (id, func, arg, _) in &all_probes {
        let call = match arg {
            Some(bits) => format!("{func}(core::hint::black_box({bits}_u32))"),
            None => format!("{func}()"),
        };
        miri_src.push_str(&format!("\npub fn miri_{id}() -> u32 {{ {call} }}\n"));
    }
    let miri_src_path = work_dir.join("enum_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let miri_cases: Vec<_> = all_probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::Ok(v) => (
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
        .expect("execute live Miri batch for uninhabited/overaligned enum probes");

    for (id, func, arg, kind) in &all_probes {
        let lean_leg = match *kind {
            ProbeKind::Ok(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U32,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let body_id = compiled.body_ids_by_fn[*func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &mk_query(*arg))
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}"
        );
        assert!(
            matches!(v.disposition, ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag),
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
        );
    }
}
