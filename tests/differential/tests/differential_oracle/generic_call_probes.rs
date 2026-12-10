// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes under `-Cpanic=abort`
//! for concrete generic-impl dispatch across `CallNe` and `CallVia`:
//!
//! 1. Provided `PartialEq::ne` on generic local `Wrap<T>` (`CallNe` with
//!    monomorphic instance callee).
//! 2. Reference-forwarded `<&Wrap<T> as PartialEq>::{eq, ne}` for both default
//!    `ne` and an overriding `ne` (`CallVia::RefPartialEq`).
//! 3. Provided `PartialOrd::{lt, ge}` on generic local `Wrap<T>` across
//!    multiple distinct instantiations (`Wrap<u32>` and `Wrap<u16>`,
//!    `CallVia::PartialOrd`).
//! 4. Non-trivial `<Box<Wrap<T>> as Clone>::clone` (`CallVia::BoxClone`).

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

/// Definitions shared by the captured Profile v2 crate and the live Miri crate.
const GENERIC_CALL_DEFS: &str = r#"
extern crate alloc;
use alloc::boxed::Box;
use core::cmp::Ordering;

pub trait Key {
    fn key(&self) -> u32;
}

impl Key for u32 {
    fn key(&self) -> u32 {
        *self
    }
}

impl Key for u16 {
    fn key(&self) -> u32 {
        *self as u32
    }
}

pub struct Wrap<T>(pub T);

impl<T: Key> PartialEq for Wrap<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0.key() == other.0.key()
    }
}

impl<T: Key> PartialOrd for Wrap<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        let a = self.0.key();
        let b = other.0.key();
        if a < b {
            Some(Ordering::Less)
        } else if a == b {
            Some(Ordering::Equal)
        } else {
            Some(Ordering::Greater)
        }
    }
}

impl<T: Clone> Clone for Wrap<T> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

pub struct OverrideNe<T>(pub T);

impl<T: Key> PartialEq for OverrideNe<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0.key() == other.0.key()
    }

    fn ne(&self, other: &Self) -> bool {
        self.0.key() != other.0.key()
    }
}

pub fn generic_ne_u32(a: u32, b: u32) -> u32 {
    let wa = Wrap(a);
    let wb = Wrap(b);
    if wa != wb { 1 } else { 0 }
}

pub fn generic_ref_eq_ne_u32(a: u32, b: u32) -> u32 {
    let wa = Wrap(a);
    let wb = Wrap(b);
    let ra = &wa;
    let rb = &wb;
    let mut acc = 0u32;
    if ra == rb {
        acc = acc.wrapping_add(1);
    }
    if ra != rb {
        acc = acc.wrapping_add(2);
    }
    acc
}

pub fn generic_ord_u32(a: u32, b: u32) -> u32 {
    let wa = Wrap(a);
    let wb = Wrap(b);
    let mut acc = 0u32;
    if wa < wb {
        acc = acc.wrapping_add(1);
    }
    if wa >= wb {
        acc = acc.wrapping_add(2);
    }
    acc
}

pub fn generic_multi_inst_u16(a: u32, b: u32) -> u32 {
    let wa = Wrap(a as u16);
    let wb = Wrap(b as u16);
    let mut acc = 0u32;
    if wa != wb {
        acc = acc.wrapping_add(1);
    }
    if wa < wb {
        acc = acc.wrapping_add(4);
    }
    acc
}

pub fn generic_ref_override_ne(a: u32, b: u32) -> u32 {
    let oa = OverrideNe(a);
    let ob = OverrideNe(b);
    let ra = &oa;
    let rb = &ob;
    let mut acc = 0u32;
    if ra == rb {
        acc = acc.wrapping_add(1);
    }
    if ra != rb {
        acc = acc.wrapping_add(2);
    }
    acc
}

pub fn generic_box_clone_u32(x: u32) -> u32 {
    let b = Box::new(Wrap(x));
    let c = b.clone();
    let r: &Wrap<u32> = &*c;
    r.0.wrapping_add(3)
}
"#;

const GENERIC_CALL_MIRI_WRAPPERS: &str = r#"
pub fn miri_generic_ne_eq() -> u32 {
    generic_ne_u32(core::hint::black_box(7), core::hint::black_box(7))
}

pub fn miri_generic_ne_diff() -> u32 {
    generic_ne_u32(core::hint::black_box(7), core::hint::black_box(9))
}

pub fn miri_generic_ref_eq() -> u32 {
    generic_ref_eq_ne_u32(core::hint::black_box(11), core::hint::black_box(11))
}

pub fn miri_generic_ref_ne() -> u32 {
    generic_ref_eq_ne_u32(core::hint::black_box(11), core::hint::black_box(12))
}

pub fn miri_generic_ord_lt() -> u32 {
    generic_ord_u32(core::hint::black_box(3), core::hint::black_box(8))
}

pub fn miri_generic_ord_ge() -> u32 {
    generic_ord_u32(core::hint::black_box(8), core::hint::black_box(8))
}

pub fn miri_generic_u16_lt() -> u32 {
    generic_multi_inst_u16(core::hint::black_box(2), core::hint::black_box(5))
}

pub fn miri_generic_u16_eq() -> u32 {
    generic_multi_inst_u16(core::hint::black_box(5), core::hint::black_box(5))
}

pub fn miri_generic_override_eq() -> u32 {
    generic_ref_override_ne(core::hint::black_box(4), core::hint::black_box(4))
}

pub fn miri_generic_override_ne() -> u32 {
    generic_ref_override_ne(core::hint::black_box(4), core::hint::black_box(9))
}

pub fn miri_generic_box_clone() -> u32 {
    generic_box_clone_u32(core::hint::black_box(39))
}
"#;

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

#[test]
fn generic_call_ne_and_call_via_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-generic-calls-")
        .tempdir()
        .expect("create generic_calls differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("generic_calls_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("generic_calls_v2.rs");
    fs::write(&src_path, GENERIC_CALL_DEFS).expect("write generic_calls_v2.rs");

    let selected = [
        "generic_ne_u32",
        "generic_ref_eq_ne_u32",
        "generic_ord_u32",
        "generic_multi_inst_u16",
        "generic_ref_override_ne",
        "generic_box_clone_u32",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "generic_calls_v2", &src_path, &selected);

    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    for expected_callee in [
        "::<Wrap<u32> as core::cmp::PartialEq>::eq",
        "::<Wrap<u16> as core::cmp::PartialEq>::eq",
        "::<Wrap<u32> as core::cmp::PartialOrd>::partial_cmp",
        "::<Wrap<u16> as core::cmp::PartialOrd>::partial_cmp",
        "::<Wrap<u32> as core::clone::Clone>::clone",
        "::<OverrideNe<u32> as core::cmp::PartialEq>::eq",
        "::<OverrideNe<u32> as core::cmp::PartialEq>::ne",
    ] {
        assert!(
            bodies.iter().any(|b| b["identity"].as_str().unwrap_or("").ends_with(expected_callee)),
            "missing captured generic callee {expected_callee}"
        );
    }

    let q1 = |x: u32| LeanQuery { args: vec![s_u32(x)], caller_mem: vec![] };
    let q2 = |a: u32, b: u32| LeanQuery { args: vec![s_u32(a), s_u32(b)], caller_mem: vec![] };

    let probes: [(&str, &str, LeanQuery, u32); 11] = [
        ("generic_ne_eq", "generic_ne_u32", q2(7, 7), 0),
        ("generic_ne_diff", "generic_ne_u32", q2(7, 9), 1),
        ("generic_ref_eq", "generic_ref_eq_ne_u32", q2(11, 11), 1),
        ("generic_ref_ne", "generic_ref_eq_ne_u32", q2(11, 12), 2),
        ("generic_ord_lt", "generic_ord_u32", q2(3, 8), 1),
        ("generic_ord_ge", "generic_ord_u32", q2(8, 8), 2),
        ("generic_u16_lt", "generic_multi_inst_u16", q2(2, 5), 5),
        ("generic_u16_eq", "generic_multi_inst_u16", q2(5, 5), 0),
        ("generic_override_eq", "generic_ref_override_ne", q2(4, 4), 1),
        ("generic_override_ne", "generic_ref_override_ne", q2(4, 9), 2),
        ("generic_box_clone", "generic_box_clone_u32", q1(39), 42),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, query, expected_bits) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = format!(
            "isScalar {} {expected_bits} (runCase prog_{func} {q_lit})",
            width_str(LeanIntWidth::I32).0
        );
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "GenericCallMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("generic_calls_miri.rs");
    fs::write(&miri_src_path, format!("{GENERIC_CALL_DEFS}\n{GENERIC_CALL_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, expected_bits)| {
            let miri_fn = format!("miri_{id}");
            mk_miri_case(
                id,
                &miri_src_path,
                &miri_fn,
                Expectation::Pass,
                Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(*expected_bits) }),
            )
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for generic call probes");

    for (id, func, query, expected_bits) in &probes {
        let miri = &miri_outcomes[*id];
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
            int_kind: IntKind::U32,
            bits: u128::from(*expected_bits),
        }));
        let miri_leg = observed_to_leg(miri);
        let body_id = compiled.body_ids_by_fn[*func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, query)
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
