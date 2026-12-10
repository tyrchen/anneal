// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` + `anneal-mir-eval` differential probes
//! for `CastKind::PointerExposeProvenance` (`CastKind.ptrToInt`) and
//! `CastKind::PointerWithExposedProvenance` (`CastKind.intToPtr`):
//!
//! 1. Positive round-trip probes: exposing `*const T` / `*mut T` to integer
//!    addresses (`usize`, `i64`, `u64`), adding byte offsets, casting back to
//!    raw pointers, and dereferencing or mutating live exposed allocations.
//! 2. Address invariants: exposed live pointer addresses are non-null, aligned
//!    to the pointee alignment, preserve pointer differences across offsets,
//!    and round-trip provenance-less dangling integers verbatim.
//! 3. Negative UB probes: dereferencing a pointer cast from an unexposed
//!    integer address (`8usize as *const u8`), or reconstituting a pointer
//!    after the exposed stack local's storage has ended (use-after-free),
//!    faults with `.undefined` in Lean matching live Miri UB.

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

const PTR_EXPOSE_FNS: &str = r#"
pub fn expose_const_roundtrip_read(x: u32) -> u32 {
    let p: *const u32 = &raw const x;
    let addr: usize = p as usize;
    let q: *const u32 = addr as *const u32;
    unsafe { *q }
}

pub fn expose_mut_roundtrip_write(mut x: u32, y: u32) -> u32 {
    let p: *mut u32 = &raw mut x;
    let addr: usize = p as usize;
    let q: *mut u32 = addr as *mut u32;
    unsafe { *q = y; }
    x
}

pub fn expose_array_offset_read(b0: u8, b1: u8, b2: u8, b3: u8) -> u8 {
    let arr: [u8; 4] = [b0, b1, b2, b3];
    let p: *const u8 = (&raw const arr) as *const u8;
    let addr: usize = p as usize;
    let q: *const u8 = addr.wrapping_add(2) as *const u8;
    unsafe { *q }
}

pub fn expose_two_allocs_roundtrip(a: u32, b: u32) -> u32 {
    let pa: *const u32 = &raw const a;
    let pb: *const u32 = &raw const b;
    let aa: usize = pa as usize;
    let ab: usize = pb as usize;
    let qa: *const u32 = aa as *const u32;
    let qb: *const u32 = ab as *const u32;
    unsafe { (*qa).wrapping_add(*qb) }
}

pub fn expose_i64_roundtrip_read(x: u32) -> u32 {
    let p: *const u32 = &raw const x;
    let addr: i64 = p as i64;
    let q: *const u32 = addr as *const u32;
    unsafe { *q }
}

pub fn expose_addr_nonzero_and_aligned(x: u32) -> u8 {
    let p: *const u32 = &raw const x;
    let addr: usize = p as usize;
    if addr != 0 && (addr & 3) == 0 { 1 } else { 0 }
}

pub fn expose_dangling_int_roundtrip(addr: usize) -> usize {
    let p: *const u8 = addr as *const u8;
    p as usize
}

pub fn expose_narrow_u8_offset_diff() -> u8 {
    let arr: [u32; 2] = [10, 20];
    let p0: *const u32 = (&raw const arr) as *const u32;
    let p1: *const u32 = unsafe { p0.add(1) };
    let lo0: u8 = p0 as u8;
    let lo1: u8 = p1 as u8;
    lo1.wrapping_sub(lo0)
}

pub fn ub_unexposed_int_deref() -> u8 {
    let q: *const u8 = 8usize as *const u8;
    unsafe { *q }
}

#[inline(never)]
fn expose_dangling_stack_addr() -> usize {
    let local: u32 = 77;
    (&raw const local) as usize
}

pub fn ub_exposed_stack_uaf() -> u32 {
    let addr: usize = expose_dangling_stack_addr();
    let q: *const u32 = addr as *const u32;
    unsafe { *q }
}
"#;

#[test]
fn ptr_expose_provenance_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-ptr-expose-")
        .tempdir()
        .expect("create ptr expose provenance differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("ptr_expose_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("ptr_expose_v2.rs");
    fs::write(&src_path, PTR_EXPOSE_FNS).expect("write ptr_expose_v2.rs");
    let selected = [
        "expose_const_roundtrip_read",
        "expose_mut_roundtrip_write",
        "expose_array_offset_read",
        "expose_two_allocs_roundtrip",
        "expose_i64_roundtrip_read",
        "expose_addr_nonzero_and_aligned",
        "expose_dangling_int_roundtrip",
        "expose_narrow_u8_offset_diff",
        "ub_unexposed_int_deref",
        "ub_exposed_stack_uaf",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "ptr_expose_v2", &src_path, &selected);

    struct PassProbe {
        id: &'static str,
        func: &'static str,
        args: Vec<(LeanIntWidth, u128, &'static str)>,
        ret_w: LeanIntWidth,
        ret_kind: IntKind,
        ret_rust: &'static str,
        expected: u128,
    }

    let pass_probes = [
        PassProbe {
            id: "const_roundtrip",
            func: "expose_const_roundtrip_read",
            args: vec![(LeanIntWidth::I32, 42, "u32")],
            ret_w: LeanIntWidth::I32,
            ret_kind: IntKind::U32,
            ret_rust: "u32",
            expected: 42,
        },
        PassProbe {
            id: "mut_roundtrip",
            func: "expose_mut_roundtrip_write",
            args: vec![(LeanIntWidth::I32, 7, "u32"), (LeanIntWidth::I32, 99, "u32")],
            ret_w: LeanIntWidth::I32,
            ret_kind: IntKind::U32,
            ret_rust: "u32",
            expected: 99,
        },
        PassProbe {
            id: "array_offset",
            func: "expose_array_offset_read",
            args: vec![
                (LeanIntWidth::I8, 10, "u8"),
                (LeanIntWidth::I8, 20, "u8"),
                (LeanIntWidth::I8, 30, "u8"),
                (LeanIntWidth::I8, 40, "u8"),
            ],
            ret_w: LeanIntWidth::I8,
            ret_kind: IntKind::U8,
            ret_rust: "u8",
            expected: 30,
        },
        PassProbe {
            id: "two_allocs",
            func: "expose_two_allocs_roundtrip",
            args: vec![(LeanIntWidth::I32, 11, "u32"), (LeanIntWidth::I32, 22, "u32")],
            ret_w: LeanIntWidth::I32,
            ret_kind: IntKind::U32,
            ret_rust: "u32",
            expected: 33,
        },
        PassProbe {
            id: "i64_roundtrip",
            func: "expose_i64_roundtrip_read",
            args: vec![(LeanIntWidth::I32, 1234, "u32")],
            ret_w: LeanIntWidth::I32,
            ret_kind: IntKind::U32,
            ret_rust: "u32",
            expected: 1234,
        },
        PassProbe {
            id: "nonzero_aligned",
            func: "expose_addr_nonzero_and_aligned",
            args: vec![(LeanIntWidth::I32, 5, "u32")],
            ret_w: LeanIntWidth::I8,
            ret_kind: IntKind::U8,
            ret_rust: "u8",
            expected: 1,
        },
        PassProbe {
            id: "dangling_roundtrip",
            func: "expose_dangling_int_roundtrip",
            args: vec![(LeanIntWidth::Isize, 0x1234, "usize")],
            ret_w: LeanIntWidth::Isize,
            ret_kind: IntKind::Usize,
            ret_rust: "usize",
            expected: 0x1234,
        },
        PassProbe {
            id: "narrow_u8_diff",
            func: "expose_narrow_u8_offset_diff",
            args: vec![],
            ret_w: LeanIntWidth::I8,
            ret_kind: IntKind::U8,
            ret_rust: "u8",
            expected: 4,
        },
    ];

    struct UbProbe {
        id: &'static str,
        func: &'static str,
        ret_rust: &'static str,
    }

    let ub_probes = [
        UbProbe { id: "ub_unexposed", func: "ub_unexposed_int_deref", ret_rust: "u8" },
        UbProbe { id: "ub_uaf", func: "ub_exposed_stack_uaf", ret_rust: "u32" },
    ];

    let mk_query = |args: &[(LeanIntWidth, u128, &str)]| LeanQuery {
        args: args.iter().map(|(w, v, _)| -> LeanVal { scalar_val(*w, *v) }).collect(),
        caller_mem: vec![],
    };

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for p in &pass_probes {
        let q = mk_query(&p.args);
        let q_lit = render_lean_query_literal(&q);
        batch_lean.push_str(&format!(
            "theorem case_{} : isScalar {} {} (runCase prog_{} {q_lit}) = true := by \
             decide +kernel\n",
            p.id,
            width_str(p.ret_w).0,
            p.expected,
            p.func
        ));
    }
    for u in &ub_probes {
        let q = mk_query(&[]);
        let q_lit = render_lean_query_literal(&q);
        batch_lean.push_str(&format!(
            "theorem case_{} : isUb (runCase prog_{} {q_lit}) = true := by decide +kernel\n",
            u.id, u.func
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "PtrExposeMatrix.lean", &batch_lean);

    let mut miri_src = String::from(PTR_EXPOSE_FNS);
    for p in &pass_probes {
        let args_str = p
            .args
            .iter()
            .map(|(_, v, r)| format!("core::hint::black_box({v:#x}_{r})"))
            .collect::<Vec<_>>()
            .join(", ");
        miri_src.push_str(&format!(
            "\npub fn miri_{}() -> {} {{ {}({args_str}) }}\n",
            p.id, p.ret_rust, p.func
        ));
    }
    for u in &ub_probes {
        miri_src
            .push_str(&format!("\npub fn miri_{}() -> {} {{ {}() }}\n", u.id, u.ret_rust, u.func));
    }
    let miri_src_path = work_dir.join("ptr_expose_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");

    let mut miri_cases = Vec::new();
    for p in &pass_probes {
        miri_cases.push(mk_miri_case(
            p.id,
            &miri_src_path,
            &format!("miri_{}", p.id),
            Expectation::Pass,
            Some(MirValue::Int { int_kind: p.ret_kind, bits: p.expected }),
        ));
    }
    for u in &ub_probes {
        miri_cases.push(mk_miri_case(
            u.id,
            &miri_src_path,
            &format!("miri_{}", u.id),
            Expectation::Ub,
            None,
        ));
    }
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for ptr expose provenance");

    for p in &pass_probes {
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
            int_kind: p.ret_kind,
            bits: p.expected,
        }));
        let miri_leg = observed_to_leg(&miri_outcomes[p.id]);
        let body_id = compiled.body_ids_by_fn[p.func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &mk_query(&p.args))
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

    for u in &ub_probes {
        let lean_leg = LegOutcome::Ub("lean_undefined".into());
        let miri_leg = observed_to_leg(&miri_outcomes[u.id]);
        let body_id = compiled.body_ids_by_fn[u.func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &mk_query(&[]))
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way UB gate blocked on {}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}",
            u.id
        );
        assert!(
            matches!(v.disposition, ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag),
            "{}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}",
            u.id
        );
    }
}
