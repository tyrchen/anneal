// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for IEEE 754 unary
//! negation (`UnOp::Neg`) and comparisons (`Eq`/`Ne`/`Lt`/`Le`/`Gt`/`Ge`) on
//! `f32` and `f64`:
//!
//! 1. Unary negation flips solely the IEEE 754 sign bit across normals,
//!    subnormals, signed zeros (`+0.0 <-> -0.0`), infinities, and quiet and
//!    signaling NaN payloads (without quieting or canonicalizing payloads),
//!    including a `zerocopy`-style byte-wrapper negation helper.
//! 2. All six IEEE 754 comparisons agree across `-0.0 == +0.0`, signed
//!    subnormals, subnormal/normal boundaries, infinities, and unordered
//!    quiet/signaling NaN operands (where only `!=` returns `true`).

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

const FLOAT_NEG_CMP_FNS: &str = r#"
pub fn f32_neg_bits(bits: u32) -> u32 {
    let f: f32 = unsafe { core::mem::transmute(bits) };
    let n = -f;
    unsafe { core::mem::transmute(n) }
}

pub fn f64_neg_bits(bits: u64) -> u64 {
    let f: f64 = unsafe { core::mem::transmute(bits) };
    let n = -f;
    unsafe { core::mem::transmute(n) }
}

pub fn f32_le_wrap_neg(bits: u32) -> u32 {
    let bytes = bits.to_le_bytes();
    let f: f32 = unsafe { core::mem::transmute(u32::from_le_bytes(bytes)) };
    let n = -f;
    let out: u32 = unsafe { core::mem::transmute(n) };
    u32::from_le_bytes(out.to_le_bytes())
}

pub fn f32_cmp_mask(a_bits: u32, b_bits: u32) -> u8 {
    let a: f32 = unsafe { core::mem::transmute(a_bits) };
    let b: f32 = unsafe { core::mem::transmute(b_bits) };
    let eq = (a == b) as u8;
    let ne = (a != b) as u8;
    let lt = (a < b) as u8;
    let le = (a <= b) as u8;
    let gt = (a > b) as u8;
    let ge = (a >= b) as u8;
    eq | (ne << 1) | (lt << 2) | (le << 3) | (gt << 4) | (ge << 5)
}

pub fn f64_cmp_mask(a_bits: u64, b_bits: u64) -> u8 {
    let a: f64 = unsafe { core::mem::transmute(a_bits) };
    let b: f64 = unsafe { core::mem::transmute(b_bits) };
    let eq = (a == b) as u8;
    let ne = (a != b) as u8;
    let lt = (a < b) as u8;
    let le = (a <= b) as u8;
    let gt = (a > b) as u8;
    let ge = (a >= b) as u8;
    eq | (ne << 1) | (lt << 2) | (le << 3) | (gt << 4) | (ge << 5)
}

pub fn f64_const_lt_u8() -> u8 {
    (1.0_f64 < 2.0_f64) as u8
}
"#;

#[derive(Clone, Copy)]
enum Width {
    W8,
    W32,
    W64,
}

impl Width {
    fn lean(self) -> LeanIntWidth {
        match self {
            Self::W8 => LeanIntWidth::I8,
            Self::W32 => LeanIntWidth::I32,
            Self::W64 => LeanIntWidth::I64,
        }
    }

    fn int_kind(self) -> IntKind {
        match self {
            Self::W8 => IntKind::U8,
            Self::W32 => IntKind::U32,
            Self::W64 => IntKind::U64,
        }
    }

    fn rust(self) -> &'static str {
        match self {
            Self::W8 => "u8",
            Self::W32 => "u32",
            Self::W64 => "u64",
        }
    }
}

// Comparison mask bits: eq=1, ne=2, lt=4, le=8, gt=16, ge=32.
const CMP_EQ: u128 = 1 | 8 | 32; // 0x29
const CMP_LT: u128 = 2 | 4 | 8; // 0x0e
const CMP_GT: u128 = 2 | 16 | 32; // 0x32
const CMP_UNORDERED: u128 = 2; // 0x02

struct Probe {
    id: &'static str,
    func: &'static str,
    arg_width: Width,
    args: &'static [u128],
    ret_width: Width,
    expected: u128,
}

#[test]
fn float_neg_and_cmp_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-float-neg-cmp-")
        .tempdir()
        .expect("create float neg/cmp differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("float_neg_cmp_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("float_neg_cmp_v2.rs");
    fs::write(&src_path, FLOAT_NEG_CMP_FNS).expect("write float_neg_cmp_v2.rs");
    let selected = [
        "f32_neg_bits",
        "f64_neg_bits",
        "f32_le_wrap_neg",
        "f32_cmp_mask",
        "f64_cmp_mask",
        "f64_const_lt_u8",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "float_neg_cmp_v2", &src_path, &selected);

    let probes: &[Probe] = &[
        // Unary negation (`f32`)
        Probe {
            id: "f32_neg_pos_zero",
            func: "f32_neg_bits",
            arg_width: Width::W32,
            args: &[0x0000_0000],
            ret_width: Width::W32,
            expected: 0x8000_0000,
        },
        Probe {
            id: "f32_neg_neg_zero",
            func: "f32_neg_bits",
            arg_width: Width::W32,
            args: &[0x8000_0000],
            ret_width: Width::W32,
            expected: 0x0000_0000,
        },
        Probe {
            id: "f32_neg_one",
            func: "f32_neg_bits",
            arg_width: Width::W32,
            args: &[0x3f80_0000],
            ret_width: Width::W32,
            expected: 0xbf80_0000,
        },
        Probe {
            id: "f32_neg_min_subnormal",
            func: "f32_neg_bits",
            arg_width: Width::W32,
            args: &[0x0000_0001],
            ret_width: Width::W32,
            expected: 0x8000_0001,
        },
        Probe {
            id: "f32_neg_pos_inf",
            func: "f32_neg_bits",
            arg_width: Width::W32,
            args: &[0x7f80_0000],
            ret_width: Width::W32,
            expected: 0xff80_0000,
        },
        Probe {
            id: "f32_neg_snan_payload",
            func: "f32_neg_bits",
            arg_width: Width::W32,
            args: &[0x7f80_0001],
            ret_width: Width::W32,
            expected: 0xff80_0001,
        },
        Probe {
            id: "f32_neg_neg_qnan_all_ones",
            func: "f32_neg_bits",
            arg_width: Width::W32,
            args: &[0xffff_ffff],
            ret_width: Width::W32,
            expected: 0x7fff_ffff,
        },
        Probe {
            id: "f32_wrap_neg_qnan",
            func: "f32_le_wrap_neg",
            arg_width: Width::W32,
            args: &[0x7fc0_1234],
            ret_width: Width::W32,
            expected: 0xffc0_1234,
        },
        // Unary negation (`f64`)
        Probe {
            id: "f64_neg_pos_zero",
            func: "f64_neg_bits",
            arg_width: Width::W64,
            args: &[0x0000_0000_0000_0000],
            ret_width: Width::W64,
            expected: 0x8000_0000_0000_0000,
        },
        Probe {
            id: "f64_neg_neg_zero",
            func: "f64_neg_bits",
            arg_width: Width::W64,
            args: &[0x8000_0000_0000_0000],
            ret_width: Width::W64,
            expected: 0x0000_0000_0000_0000,
        },
        Probe {
            id: "f64_neg_snan_payload",
            func: "f64_neg_bits",
            arg_width: Width::W64,
            args: &[0x7ff0_0000_0000_0001],
            ret_width: Width::W64,
            expected: 0xfff0_0000_0000_0001,
        },
        Probe {
            id: "f64_neg_neg_qnan",
            func: "f64_neg_bits",
            arg_width: Width::W64,
            args: &[0xfff8_0000_dead_beef],
            ret_width: Width::W64,
            expected: 0x7ff8_0000_dead_beef,
        },
        // Comparisons (`f32`)
        Probe {
            id: "f32_cmp_pos_neg_zero",
            func: "f32_cmp_mask",
            arg_width: Width::W32,
            args: &[0x0000_0000, 0x8000_0000],
            ret_width: Width::W8,
            expected: CMP_EQ,
        },
        Probe {
            id: "f32_cmp_neg_zero_vs_min_subnormal",
            func: "f32_cmp_mask",
            arg_width: Width::W32,
            args: &[0x8000_0000, 0x0000_0001],
            ret_width: Width::W8,
            expected: CMP_LT,
        },
        Probe {
            id: "f32_cmp_neg_min_subnormal_vs_neg_zero",
            func: "f32_cmp_mask",
            arg_width: Width::W32,
            args: &[0x8000_0001, 0x8000_0000],
            ret_width: Width::W8,
            expected: CMP_LT,
        },
        Probe {
            id: "f32_cmp_neg_two_vs_neg_one",
            func: "f32_cmp_mask",
            arg_width: Width::W32,
            args: &[0xc000_0000, 0xbf80_0000],
            ret_width: Width::W8,
            expected: CMP_LT,
        },
        Probe {
            id: "f32_cmp_neg_one_vs_neg_two",
            func: "f32_cmp_mask",
            arg_width: Width::W32,
            args: &[0xbf80_0000, 0xc000_0000],
            ret_width: Width::W8,
            expected: CMP_GT,
        },
        Probe {
            id: "f32_cmp_max_subnormal_vs_min_normal",
            func: "f32_cmp_mask",
            arg_width: Width::W32,
            args: &[0x007f_ffff, 0x0080_0000],
            ret_width: Width::W8,
            expected: CMP_LT,
        },
        Probe {
            id: "f32_cmp_neg_inf_eq",
            func: "f32_cmp_mask",
            arg_width: Width::W32,
            args: &[0xff80_0000, 0xff80_0000],
            ret_width: Width::W8,
            expected: CMP_EQ,
        },
        Probe {
            id: "f32_cmp_neg_inf_vs_pos_inf",
            func: "f32_cmp_mask",
            arg_width: Width::W32,
            args: &[0xff80_0000, 0x7f80_0000],
            ret_width: Width::W8,
            expected: CMP_LT,
        },
        Probe {
            id: "f32_cmp_qnan_self",
            func: "f32_cmp_mask",
            arg_width: Width::W32,
            args: &[0x7fc0_0000, 0x7fc0_0000],
            ret_width: Width::W8,
            expected: CMP_UNORDERED,
        },
        Probe {
            id: "f32_cmp_snan_vs_zero",
            func: "f32_cmp_mask",
            arg_width: Width::W32,
            args: &[0x7f80_0001, 0x0000_0000],
            ret_width: Width::W8,
            expected: CMP_UNORDERED,
        },
        // Comparisons (`f64`)
        Probe {
            id: "f64_cmp_neg_pos_zero",
            func: "f64_cmp_mask",
            arg_width: Width::W64,
            args: &[0x8000_0000_0000_0000, 0x0000_0000_0000_0000],
            ret_width: Width::W8,
            expected: CMP_EQ,
        },
        Probe {
            id: "f64_cmp_pos_inf_vs_max",
            func: "f64_cmp_mask",
            arg_width: Width::W64,
            args: &[0x7ff0_0000_0000_0000, 0x7fef_ffff_ffff_ffff],
            ret_width: Width::W8,
            expected: CMP_GT,
        },
        Probe {
            id: "f64_cmp_neg_inf_vs_neg_max",
            func: "f64_cmp_mask",
            arg_width: Width::W64,
            args: &[0xfff0_0000_0000_0000, 0xffef_ffff_ffff_ffff],
            ret_width: Width::W8,
            expected: CMP_LT,
        },
        Probe {
            id: "f64_cmp_one_vs_neg_qnan",
            func: "f64_cmp_mask",
            arg_width: Width::W64,
            args: &[0x3ff0_0000_0000_0000, 0xfff8_0000_0000_0001],
            ret_width: Width::W8,
            expected: CMP_UNORDERED,
        },
        Probe {
            id: "f64_const_lt",
            func: "f64_const_lt_u8",
            arg_width: Width::W64,
            args: &[],
            ret_width: Width::W8,
            expected: 1,
        },
    ];

    let query = |p: &Probe| LeanQuery {
        args: p
            .args
            .iter()
            .map(|&bits| -> LeanVal { scalar_val(p.arg_width.lean(), bits) })
            .collect(),
        caller_mem: vec![],
    };

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for p in probes {
        let q_lit = render_lean_query_literal(&query(p));
        batch_lean.push_str(&format!(
            "theorem case_{} : isScalar {} {} (runCase prog_{} {q_lit}) = true := by \
             decide +kernel\n",
            p.id,
            width_str(p.ret_width.lean()).0,
            p.expected,
            p.func,
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "FloatNegCmpMatrix.lean", &batch_lean);

    let mut miri_src = String::from(FLOAT_NEG_CMP_FNS);
    for p in probes {
        let arg_list: Vec<String> = p
            .args
            .iter()
            .map(|&bits| format!("core::hint::black_box({bits:#x}_{})", p.arg_width.rust()))
            .collect();
        miri_src.push_str(&format!(
            "\npub fn miri_{}() -> {} {{ {}({}) }}\n",
            p.id,
            p.ret_width.rust(),
            p.func,
            arg_list.join(", "),
        ));
    }
    let miri_src_path = work_dir.join("float_neg_cmp_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|p| {
            mk_miri_case(
                p.id,
                &miri_src_path,
                &format!("miri_{}", p.id),
                Expectation::Pass,
                Some(MirValue::Int { int_kind: p.ret_width.int_kind(), bits: p.expected }),
            )
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for float neg/cmp probes");

    for p in probes {
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
            int_kind: p.ret_width.int_kind(),
            bits: p.expected,
        }));
        let miri_leg = observed_to_leg(&miri_outcomes[p.id]);
        let body_id = compiled.body_ids_by_fn[p.func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &query(p))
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
