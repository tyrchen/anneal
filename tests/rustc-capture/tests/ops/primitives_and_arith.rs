// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Scalar arithmetic, checked/unchecked ops, overflow checks, floats, NonZero,
//! and primitive clones.

use crate::common::*;

#[test]
fn scalar_cast_cmp_div_unary_and_overflow_pair_constructs_capture_and_typecheck_in_lean() {
    // Part 1: Normal-crate capture with zero `#![feature(...)]` covers 128-bit
    // scalars, unary `Not`/`Neg`, `char`, `IntToInt` casts, `Ordering` matches,
    // and `(u64, bool)` overflow-pair types.
    let normal_source = br#"
#[repr(u128)]
pub enum WideImplicit {
    Zero,
    One,
}

pub fn wide_scalars(a: u128, b: i128, tag: WideImplicit) -> u128 {
    let max_val: u128 = 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_u128;
    let min_val: i128 = -0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_i128 - 1;
    let neg_b: i128 = -b;
    let not_a: u128 = !a;
    let tag_val: u128 = match tag {
        WideImplicit::Zero => 0,
        WideImplicit::One => 1,
    };
    match a {
        0 => (min_val as u128) ^ tag_val,
        340282366920938463463374607431768211455 => not_a,
        _ => max_val & (neg_b as u128),
    }
}

pub fn char_and_casts(c: char, byte: u8, flag: bool, signed: i16) -> u32 {
    let from_byte: char = byte as char;
    let flag_int: i64 = flag as i64;
    let ext: i128 = signed as i128;
    if c < from_byte || c == '\u{03bb}' || c >= '\u{10ffff}' {
        (c as u32) ^ (flag_int as u32)
    } else {
        match c {
            'a' => 1,
            '\u{e000}' => ext as u32,
            _ => 0,
        }
    }
}

pub fn match_ordering(ord: core::cmp::Ordering) -> i8 {
    match ord {
        core::cmp::Ordering::Less => -1i8,
        core::cmp::Ordering::Equal => 0i8,
        core::cmp::Ordering::Greater => 1i8,
    }
}

pub fn pass_overflow_pair(p: (u64, bool)) -> (u64, bool) {
    p
}
"#;

    let fixture = Capture::new(normal_source);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        output.status.success(),
        "expected crate capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    assert_eq!(manifest["schema_version"], 5);
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 4);

    let manifest_text = std::fs::read_to_string(fixture.output.join("capture.json")).unwrap();
    assert!(
        manifest_text.contains("\"340282366920938463463374607431768211455\""),
        "expected canonical decimal string for u128::MAX in capture.json:\n{manifest_text}"
    );
    assert!(manifest_text.contains("\"kind\": \"overflow_pair\""));
    assert!(manifest_text.contains("\"kind\": \"ordering\""));
    assert!(manifest_text.contains("\"kind\": \"char\""));
    assert!(manifest_text.contains("\"cast_kind\": \"int_to_int\""));

    let lean_path = fixture.output.join("Captured.lean");
    let lean_src = std::fs::read_to_string(&lean_path).unwrap();
    for expected_token in [
        "Trusted.MirAst.IntWidth.i128",
        "Trusted.MirAst.MirTy.char",
        "Trusted.MirAst.MirTy.ordering",
        "(Trusted.MirAst.MirTy.tuple [(Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false), Trusted.MirAst.MirTy.bool])",
        "Trusted.MirAst.UnOp.not",
        "Trusted.MirAst.UnOp.neg",
        "Trusted.MirAst.CastKind.intToInt",
        "BitVec.ofNat 128 340282366920938463463374607431768211455",
    ] {
        assert!(
            lean_src.contains(expected_token),
            "Captured.lean missing {expected_token:?}:\n{lean_src}"
        );
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // Part 2: Direct intrinsic-lowered Profile v1 `BinOp.cmp`, unchecked
    // `BinOp.div`/`rem`, and `BinOp.*WithOverflow` are exercised under
    // `--stdlib-crate=core`, where `#![feature(intrinsics)]` is in the pinned
    // allowlist.
    let core_intrinsics_src = br#"#![feature(no_core, lang_items, intrinsics)]
#![allow(internal_features)]
#![no_core]

#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "copy"]
pub trait Copy {}
impl Copy for bool {}
impl Copy for char {}
impl Copy for i8 {}
impl Copy for i64 {}
impl Copy for u64 {}
impl Copy for u128 {}
impl Copy for Ordering {}

#[lang = "Ordering"]
#[repr(i8)]
pub enum Ordering {
    Less = 0xff_u8 as i8,
    Equal = 0,
    Greater = 1,
}

#[rustc_intrinsic]
pub fn three_way_compare<T: Copy>(lhs: T, rhs: T) -> Ordering;
#[rustc_intrinsic]
pub unsafe fn unchecked_div<T: Copy>(x: T, y: T) -> T;
#[rustc_intrinsic]
pub unsafe fn unchecked_rem<T: Copy>(x: T, y: T) -> T;
#[rustc_intrinsic]
pub fn add_with_overflow<T: Copy>(x: T, y: T) -> (T, bool);
#[rustc_intrinsic]
pub fn sub_with_overflow<T: Copy>(x: T, y: T) -> (T, bool);
#[rustc_intrinsic]
pub fn mul_with_overflow<T: Copy>(x: T, y: T) -> (T, bool);

pub fn ordering_and_cmp(x: i64, y: i64, c1: char, c2: char) -> i8 {
    let ord_i: Ordering = three_way_compare(x, y);
    let ord_c: Ordering = three_way_compare(c1, c2);
    let first = match ord_i {
        Ordering::Less => 0xff_u8 as i8,
        Ordering::Equal => 0i8,
        Ordering::Greater => 1i8,
    };
    let second = match ord_c {
        Ordering::Less => 0xff_u8 as i8,
        Ordering::Equal => 0i8,
        Ordering::Greater => 1i8,
    };
    match first {
        0 => second,
        _ => first,
    }
}

pub unsafe fn unchecked_div_rem(a: i64, b: i64, u: u128, v: u128) -> u128 {
    let q: i64 = unsafe { unchecked_div(a, b) };
    let r: i64 = unsafe { unchecked_rem(a, b) };
    let uq: u128 = unsafe { unchecked_div(u, v) };
    let ur: u128 = unsafe { unchecked_rem(u, v) };
    match q {
        0 => match r {
            0 => uq,
            _ => ur,
        },
        _ => ur,
    }
}

pub fn overflow_pairs(a: u64, b: u64, take_add: bool) -> (u64, bool) {
    let p_add: (u64, bool) = add_with_overflow(a, b);
    let _p_sub: (u64, bool) = sub_with_overflow(a, b);
    let p_mul: (u64, bool) = mul_with_overflow(a, b);
    let copied: (u64, bool) = p_add;
    if take_add {
        copied
    } else {
        p_mul
    }
}
"#;
    let core_fixture = Capture::new(core_intrinsics_src);
    let core_out = core_fixture
        .command_with("core", true)
        .args([
            "--stdlib-crate=core",
            "--select=ordering_and_cmp",
            "--select=unchecked_div_rem",
            "--select=overflow_pairs",
        ])
        .output()
        .unwrap();
    assert!(
        core_out.status.success(),
        "expected --stdlib-crate=core intrinsics capture to succeed:\n{}\n{}",
        stdout(&core_out),
        stderr(&core_out)
    );
    let core_lean_path = core_fixture.output.join("Captured.lean");
    let core_lean_src = std::fs::read_to_string(&core_lean_path).unwrap();
    for expected_token in [
        "Trusted.MirAst.MirTy.ordering",
        "(Trusted.MirAst.MirTy.tuple [(Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false), Trusted.MirAst.MirTy.bool])",
        "Trusted.MirAst.BinOp.div",
        "Trusted.MirAst.BinOp.rem",
        "Trusted.MirAst.BinOp.addWithOverflow",
        "Trusted.MirAst.BinOp.subWithOverflow",
        "Trusted.MirAst.BinOp.mulWithOverflow",
        "Trusted.MirAst.BinOp.cmp",
    ] {
        assert!(
            core_lean_src.contains(expected_token),
            "core Captured.lean missing {expected_token:?}:\n{core_lean_src}"
        );
    }
    compile_captured_lean_if_trusted_sources_present(&core_lean_path);

    // Explicit 128-bit signed enum discriminants (`-1i128 == u128::MAX`) also
    // capture cleanly in `selected_unit` scope.
    let i128_enum_src = br#"#[repr(i128)]
pub enum Signed128 {
    NegOne = -1,
    Zero = 0,
    High = 1 << 100,
}
pub fn selected(x: Signed128) -> i128 {
    match x {
        Signed128::NegOne => -1,
        Signed128::Zero => 0,
        Signed128::High => 1 << 100,
    }
}
"#;
    let i128_fixture = Capture::new(i128_enum_src);
    let i128_out = i128_fixture.selected_command().output().unwrap();
    assert!(i128_out.status.success(), "{i128_out:?}");
    let i128_manifest = i128_fixture.manifest();
    assert_eq!(
        i128_manifest["program"]["bodies"][0]["local_tys"][1]["discriminants"],
        serde_json::json!([
            "340282366920938463463374607431768211455",
            "0",
            "1267650600228229401496703205376"
        ])
    );
    compile_captured_lean_if_trusted_sources_present(&i128_fixture.output.join("Captured.lean"));
}

#[test]
fn unmodeled_projections_tuples_casts_and_operators_fail_closed() {
    // Under Profile v2, tuple aggregates, `.field` projections, and
    // `TerminatorKind::Assert` are captured at `mir_profile_version == 2`.
    let v2_admitted_cases: &[(&str, &[u8])] = &[
        ("overflow_pair_field_0_projection", b"pub fn selected(p: (u32, bool)) -> u32 { p.0 }\n"),
        ("overflow_pair_field_1_projection", b"pub fn selected(p: (u32, bool)) -> bool { p.1 }\n"),
        (
            "overflow_pair_tuple_aggregate",
            b"pub fn selected(x: u32, flag: bool) -> (u32, bool) { (x, flag) }\n",
        ),
        (
            "non_overflow_pair_tuple_bool_int",
            b"pub fn selected(p: (bool, u32)) -> (bool, u32) { p }\n",
        ),
        (
            "non_overflow_pair_tuple_char_bool",
            b"pub fn selected(p: (char, bool)) -> (char, bool) { p }\n",
        ),
        ("triple_tuple", b"pub fn selected(p: (u32, bool, bool)) -> (u32, bool, bool) { p }\n"),
        ("checked_div_with_ref_param", b"pub fn selected(a: &u32, b: u32) -> u32 { *a / b }\n"),
        (
            "checked_add_option_call",
            b"pub fn selected(a: u32, b: u32) -> Option<u32> { a.checked_add(b) }\n",
        ),
        ("slice_index_projection", b"pub fn selected(s: &[u8], i: usize) -> u8 { s[i] }\n"),
    ];
    for (name, source) in v2_admitted_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert!(output.status.success(), "{name}: {output:?}");
        assert_eq!(fixture.manifest()["program"]["mir_profile_version"], 2, "{name}");
    }

    // Primitive checked division without Profile v2 locals stays on Profile v1
    // with its `TerminatorKind.assert` preserved verbatim.
    let v1_div = Capture::new(b"pub fn selected(a: u32, b: u32) -> u32 { a / b }\n");
    let v1_div_out = v1_div.selected_command().output().unwrap();
    assert!(v1_div_out.status.success(), "{v1_div_out:?}");
    assert_eq!(v1_div.manifest()["program"]["mir_profile_version"], 1);
    assert!(v1_div.lean_source().contains("TerminatorKind.assert"));

    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "checked_div_option_call",
            b"pub fn selected(a: u32, b: u32) -> Option<u32> { a.checked_div(b) }\n",
            "unsupported",
        ),
        (
            "transmute_cast_kind",
            b"pub unsafe fn selected(p: *const u8) -> usize {\n\
                  unsafe { core::mem::transmute::<*const u8, usize>(p) }\n\
              }\n",
            "unsupported cast Transmute",
        ),
        (
            "raw_slice_len_core_call_unsupported",
            b"pub fn selected(p: *const [u8]) -> usize { p.len() }\n",
            "unsupported",
        ),
    ];

    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    // `BinOp::{ShlUnchecked, ShrUnchecked}` capture cleanly in Profile v1 under
    // `--stdlib-crate=core` (including distinct RHS integer widths).
    let unchecked_shifts_core = b"#![feature(no_core, lang_items, intrinsics)]\n\
        #![allow(internal_features)]\n\
        #![no_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for u32 {}\n\
        impl Copy for u8 {}\n\
        impl Copy for i8 {}\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unchecked_shl<T: Copy, U: Copy>(x: T, y: U) -> T;\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unchecked_shr<T: Copy, U: Copy>(x: T, y: U) -> T;\n\
        pub unsafe fn selected(a: u32, b: u8, c: i8) -> u32 {\n\
            let x = unsafe { unchecked_shl(a, b) };\n\
            unsafe { unchecked_shr(x, c) }\n\
        }\n";
    let shift_fixture = Capture::new(unchecked_shifts_core);
    let shift_output = shift_fixture
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected"])
        .output()
        .unwrap();
    assert!(shift_output.status.success(), "{shift_output:?}");
    let shift_manifest = shift_fixture.manifest();
    assert_eq!(shift_manifest["program"]["mir_profile_version"], 1);
    let shift_lean = shift_fixture.lean_source();
    for tok in ["BinOp.shlUnchecked", "BinOp.shrUnchecked"] {
        assert!(shift_lean.contains(tok), "missing {tok}:\n{shift_lean}");
    }
}

#[test]
fn unchecked_arith_intrinsics_and_intra_crate_and_sysroot_num_calls_capture() {
    // Direct unchecked_add/sub/mul intrinsics capture as `BinOp.*Unchecked`
    // under `--stdlib-crate=core` (where `#![feature(intrinsics)]` is pinned).
    let intrinsics_source = b"#![feature(no_core, lang_items, intrinsics)]\n\
        #![allow(internal_features)]\n\
        #![no_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for u32 {}\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unchecked_add<T: Copy>(x: T, y: T) -> T;\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unchecked_sub<T: Copy>(x: T, y: T) -> T;\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unchecked_mul<T: Copy>(x: T, y: T) -> T;\n\
        pub unsafe fn selected(a: u32, b: u32) -> u32 {\n\
            let s = unsafe { unchecked_add(a, b) };\n\
            let d = unsafe { unchecked_sub(s, 1) };\n\
            unsafe { unchecked_mul(d, 2) }\n\
        }\n";
    let intrinsics_fixture = Capture::new(intrinsics_source);
    let out = intrinsics_fixture
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let subject = intrinsics_fixture.lean_source();
    for tok in ["BinOp.addUnchecked", "BinOp.subUnchecked", "BinOp.mulUnchecked"] {
        assert!(subject.contains(tok), "missing {tok}:\n{subject}");
    }

    // `zerocopy::layout::add_scaled_metadata` pattern (`usize::unchecked_mul`
    // + `usize::unchecked_add`) captures cleanly as `sysrootCall` on
    // `selected`.
    let add_scaled_source = b"pub unsafe fn add_scaled_metadata(base: usize, metadata: usize, multiple: usize) -> usize {\n\
            let scaled = unsafe { metadata.unchecked_mul(multiple) };\n\
            unsafe { base.unchecked_add(scaled) }\n\
        }\n";
    let scaled_fixture = Capture::new(add_scaled_source);
    let out = scaled_fixture.command().arg("--select=add_scaled_metadata").output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let subject = scaled_fixture.lean_source();
    assert!(
        subject.contains("Trusted.MirAst.TerminatorKind.sysrootCall")
            && subject.contains("Trusted.MirAst.SysrootNumKind.uncheckedMul")
            && subject.contains("Trusted.MirAst.SysrootNumKind.uncheckedAdd")
            && subject.contains("Trusted.MirAst.IntWidth.isize false"),
        "{subject}"
    );
    let manifest = scaled_fixture.manifest();
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 1);
    assert_eq!(manifest["selected"][0]["path"], "add_scaled_metadata");
    assert_eq!(manifest["selected"][0]["body_index"], 0);

    // All 6 whitelisted `core::num` ops capture across signed/unsigned types.
    let all_sysroot_source = b"pub unsafe fn selected(a: u16, b: i128) -> u16 {\n\
            let u0 = a.wrapping_add(1);\n\
            let u1 = u0.wrapping_sub(2);\n\
            let u2 = u1.wrapping_mul(3);\n\
            let u3 = unsafe { u2.unchecked_add(1) };\n\
            let u4 = unsafe { u3.unchecked_sub(1) };\n\
            let u5 = unsafe { u4.unchecked_mul(2) };\n\
            let _s0 = b.wrapping_add(1);\n\
            let _s1 = unsafe { b.unchecked_sub(1) };\n\
            u5\n\
        }\n";
    let all_sysroot_fixture = Capture::new(all_sysroot_source);
    let out = all_sysroot_fixture.selected_command().output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let subject = all_sysroot_fixture.lean_source();
    for kind in [
        "SysrootNumKind.wrappingAdd",
        "SysrootNumKind.wrappingSub",
        "SysrootNumKind.wrappingMul",
        "SysrootNumKind.uncheckedAdd",
        "SysrootNumKind.uncheckedSub",
        "SysrootNumKind.uncheckedMul",
    ] {
        assert!(subject.contains(kind), "missing {kind}:\n{subject}");
    }

    // Intra-crate multi-hop calls pull private helpers into `program.bodies`
    // while keeping `--select` root at `body_index: 0` and leaving
    // `census.selected` strictly for `--select` roots.
    let call_source = b"#[inline(never)] fn leaf(x: u16) -> u16 { x.wrapping_add(3) }\n\
        #[inline(never)] fn mid(x: u16) -> u16 { leaf(x).wrapping_mul(2) }\n\
        #[allow(dead_code)] fn unused_ptr(p: *const u8) -> *const u8 { p }\n\
        pub fn selected(x: u16) -> u16 { mid(x) }\n";
    let call_fixture = Capture::new(call_source);
    let out = call_fixture.selected_command().output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let subject = call_fixture.lean_source();
    assert!(
        subject.contains("Trusted.MirAst.TerminatorKind.call")
            && subject.contains("body_0")
            && subject.contains("body_1")
            && subject.contains("body_2"),
        "{subject}"
    );
    let manifest = call_fixture.manifest();
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 3);
    // Reachable helpers stay out of `selected` (and so out of the receipt).
    assert_eq!(manifest["selected"].as_array().unwrap().len(), 1, "{manifest}");
    assert_eq!(manifest["selected"][0]["path"], "selected");
    assert_eq!(manifest["selected"][0]["body_index"], 0);
    let census = manifest["census"].as_array().unwrap();
    let mid_census = census.iter().find(|item| item["path"] == "mid").unwrap();
    assert_eq!(mid_census["selected"], false, "{mid_census}");

    // A top-level crate-local `mod core` transitive callee fails closed on
    // external-crate shadowing rather than emitting a `core::...` identity,
    // while a nested crate-local look-alike of `core::num::wrapping_add` stays
    // an ordinary intra-crate `call`, never a pinned `sysrootCall`.
    let shadow_callee_source = b"mod core {\n\
            pub mod num {\n\
                #[inline(never)]\n\
                pub fn wrapping_add(a: u16, b: u16) -> u16 { a ^ b }\n\
            }\n\
        }\n\
        pub fn selected(x: u16) -> u16 { crate::core::num::wrapping_add(x, 1) }\n";
    let shadow_fixture = Capture::new(shadow_callee_source);
    let shadow_out = shadow_fixture.selected_command().output().unwrap();
    assert_eq!(shadow_out.status.code(), Some(1), "{shadow_out:?}");
    let shadow_body = status(&shadow_out);
    assert_eq!(shadow_body["status"], "unsupported", "{shadow_body}");
    assert!(
        shadow_body.to_string().contains("external crate shadowing"),
        "top-level mod core callee must fail closed: {shadow_body}"
    );
    shadow_fixture.assert_no_capture_artifacts();

    let spoof_source = b"mod local {\n\
            pub mod core {\n\
                pub mod num {\n\
                    #[inline(never)]\n\
                    pub fn wrapping_add(a: u16, b: u16) -> u16 { a ^ b }\n\
                }\n\
            }\n\
        }\n\
        pub fn selected(x: u16) -> u16 { crate::local::core::num::wrapping_add(x, 1) }\n";
    let spoof_fixture = Capture::new(spoof_source);
    let out = spoof_fixture.selected_command().output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let subject = spoof_fixture.lean_source();
    assert!(
        subject.contains("Trusted.MirAst.TerminatorKind.call")
            && !subject.contains("sysrootCall")
            && !subject.contains("SysrootNumKind"),
        "{subject}"
    );
}

#[test]
fn overflow_checks_capture_every_optional_overflow_assert_under_both_panic_strategies() {
    // Each of `+`, `-`, `*`, unary `-`, `<<`, and `>>` is an optional
    // overflow check: rustc emits its `Assert` only under
    // `-Coverflow-checks=yes`, which `--overflow-checks` selects.
    let source = b"\
        pub fn selected(a: u16, b: u16, sh: u32, x: i32) -> i32 {\n\
            if a > 100 || b > 100 || a < b || sh >= 16 || x == i32::MIN {\n\
                return 0;\n\
            }\n\
            let shifted = ((((a + b) * (a - b)) as u32) << sh) >> sh;\n\
            -x + (shifted as i32)\n\
        }\n";
    let asserts = [
        "AssertKind.overflow Trusted.MirAst.BinOp.add",
        "AssertKind.overflow Trusted.MirAst.BinOp.sub",
        "AssertKind.overflow Trusted.MirAst.BinOp.mul",
        "AssertKind.overflow Trusted.MirAst.BinOp.shl",
        "AssertKind.overflow Trusted.MirAst.BinOp.shr",
        "AssertKind.overflowNeg",
    ];
    for panic in ["--panic=abort", "--panic=unwind"] {
        let fixture = Capture::new(source);
        let output =
            fixture.selected_command().args([panic, "--overflow-checks"]).output().unwrap();
        assert!(
            output.status.success(),
            "{panic}: capture should succeed:\n{}\n{}",
            stdout(&output),
            stderr(&output)
        );
        let manifest = fixture.manifest();
        assert_eq!(manifest["configuration"]["overflow_checks"], true, "{panic}: {manifest}");
        assert_eq!(manifest["program"]["overflow_checks"], true, "{panic}: {manifest}");
        assert_eq!(manifest["program"]["mir_profile_version"], 2, "{panic}: {manifest}");
        let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
        assert!(lean.contains("overflowChecks := true"), "{panic}: {lean}");
        for expected in asserts.iter().chain(&[
            "BinOp.addWithOverflow",
            "BinOp.subWithOverflow",
            "BinOp.mulWithOverflow",
        ]) {
            assert!(lean.contains(expected), "{panic}: no {expected} in\n{lean}");
        }
        compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
    }

    // The default keeps `-Coverflow-checks=no`: wrapping arithmetic and no
    // optional overflow assert.
    let fixture = Capture::new(source);
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    assert_eq!(manifest["configuration"]["overflow_checks"], false, "{manifest}");
    assert_eq!(manifest["program"]["overflow_checks"], false, "{manifest}");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("overflowChecks := false"), "{lean}");
    for absent in asserts.iter().chain(&["WithOverflow"]) {
        assert!(!lean.contains(absent), "unexpected {absent} in\n{lean}");
    }
}

#[test]
fn assert_terminators_for_checked_div_and_rem_capture_and_typecheck_in_lean() {
    let source = br#"
pub fn safe_div_u32(a: u32, b: u32) -> u32 {
    if b == 0 { 0 } else { a / b }
}

pub fn safe_rem_u32(a: u32, b: u32) -> u32 {
    if b == 0 { 0 } else { a % b }
}

pub fn checked_div_i32(a: i32, b: i32) -> i32 {
    a / b
}

pub fn checked_rem_i32(a: i32, b: i32) -> i32 {
    a % b
}
"#;
    let fixture = Capture::new(source);
    let output = fixture.command().args(["--scope=crate", "--panic=unwind"]).output().unwrap();
    assert!(
        output.status.success(),
        "expected assert capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    assert_eq!(manifest["schema_version"], 5);
    assert_eq!(manifest["program"]["mir_profile_version"], 1);
    assert_eq!(manifest["program"]["panic"], "unwind");
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 4);

    let captured_lean = fixture.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    for expected in [
        "panicStrategy := Trusted.MirAst.PanicStrategy.unwind",
        "Trusted.MirAst.TerminatorKind.assert",
        "Trusted.MirAst.AssertKind.divByZero",
        "Trusted.MirAst.AssertKind.remByZero",
        "(Trusted.MirAst.AssertKind.overflow Trusted.MirAst.BinOp.div)",
        "(Trusted.MirAst.AssertKind.overflow Trusted.MirAst.BinOp.rem)",
        "Trusted.MirAst.UnwindAction.continue_",
    ] {
        assert!(
            lean_text.contains(expected),
            "missing {expected} in emitted Captured.lean:\n{lean_text}"
        );
    }

    compile_captured_lean_if_trusted_sources_present(&captured_lean);
}

#[test]
fn preserves_primitive_divisor_asserts_verbatim_in_profile_v1() {
    let div_src = br#"#![no_std]
pub fn udiv16(x: u64) -> u64 {
    x / 16
}
pub fn urem16(x: u64) -> u64 {
    x % 16
}
pub fn idiv16(x: i64) -> i64 {
    x / 16
}
pub fn irem16(x: i64) -> i64 {
    x % 16
}
pub fn const_div(x: u64) -> u64 {
    const D: u64 = 16;
    x / D
}
#[allow(unconditional_panic)]
pub fn div_zero(x: u64) -> u64 {
    x / 0
}
pub fn div_neg_one(x: i64) -> i64 {
    x / -1
}
pub fn div_var(x: u64, d: u64) -> u64 {
    x / d
}
"#;
    let div_fix = Capture::new(div_src);
    let div_out = div_fix.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(div_out.status.success(), "{div_out:?}");
    let div_manifest = div_fix.manifest();
    assert_eq!(
        div_manifest["program"]["mir_profile_version"], 1,
        "primitive divisor Asserts stay on Profile v1 without CFG folding: {div_manifest}"
    );
    let div_lean_path = div_fix.output.join("Captured.lean");
    let div_lean = std::fs::read_to_string(&div_lean_path).unwrap();
    assert!(
        div_lean.contains("AssertKind.divByZero")
            && div_lean.contains("AssertKind.remByZero")
            && div_lean.contains("AssertKind.overflow Trusted.MirAst.BinOp.div")
            && div_lean.contains("AssertKind.overflow Trusted.MirAst.BinOp.rem"),
        "all primitive divisor Asserts must be captured verbatim:\n{div_lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&div_lean_path);
}

#[test]
fn profile_v2_admits_sysroot_wrapping_and_unchecked_arith_while_preserving_v1() {
    // Pure scalar `wrapping_add` remains Profile v1 with `sysrootCall`.
    let v1_fixture =
        Capture::new(b"pub fn selected(a: u64, b: u64) -> u64 { a.wrapping_add(b) }\n");
    let v1_out = v1_fixture.selected_command().output().unwrap();
    assert!(v1_out.status.success(), "{v1_out:?}");
    assert_eq!(v1_fixture.manifest()["program"]["mir_profile_version"], 1);
    let v1_lean = v1_fixture.lean_source();
    assert!(
        v1_lean.contains("Trusted.MirAst.TerminatorKind.sysrootCall")
            && v1_lean.contains("Trusted.MirAst.SysrootNumKind.wrappingAdd"),
        "{v1_lean}"
    );

    // Profile v2 bodies (references + multi-element tuples) calling
    // `wrapping_{add,sub,mul}` and `unchecked_{add,sub,mul}` across widths
    // capture as Profile v2 using `sysrootCall` (preserving `instance_mir`
    // shape verification).
    let v2_fixture = Capture::new(
        b"pub fn wrapping_ops(a: &u64, b: &u64) -> (u64, u64, u64) {\n\
              ((*a).wrapping_add(*b), (*a).wrapping_sub(*b), (*a).wrapping_mul(*b))\n\
          }\n\
          pub fn wrapping_i32_u8(a: &i32, b: &i32, c: &u8, d: &u8) -> (i32, u8) {\n\
              ((*a).wrapping_add(*b), (*c).wrapping_mul(*d))\n\
          }\n\
          pub unsafe fn unchecked_ops(a: &u64, b: &u64) -> (u64, u64, u64) {\n\
              unsafe {\n\
                  ((*a).unchecked_add(*b), (*a).unchecked_sub(*b), (*a).unchecked_mul(*b))\n\
              }\n\
          }\n",
    );
    let v2_out = v2_fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(v2_out.status.success(), "{v2_out:?}");
    assert_eq!(v2_fixture.manifest()["program"]["mir_profile_version"], 2);
    let v2_lean = v2_fixture.lean_source();
    for needle in [
        "Trusted.MirAst.TerminatorKind.sysrootCall",
        "Trusted.MirAst.SysrootNumKind.wrappingAdd",
        "Trusted.MirAst.SysrootNumKind.wrappingSub",
        "Trusted.MirAst.SysrootNumKind.wrappingMul",
        "Trusted.MirAst.SysrootNumKind.uncheckedAdd",
        "Trusted.MirAst.SysrootNumKind.uncheckedSub",
        "Trusted.MirAst.SysrootNumKind.uncheckedMul",
    ] {
        assert!(v2_lean.contains(needle), "missing {needle} in:\n{v2_lean}");
    }
}

#[test]
fn captures_derived_clone_for_primitive_scalars() {
    let src = br#"
#[derive(Clone)]
pub struct Desc {
    pub offset: usize,
    pub active: bool,
    pub tag: char,
    pub count: u64,
}

pub fn dup(d: &Desc) -> Desc {
    d.clone()
}
"#;
    let good = Capture::new(src);
    let out = good
        .command()
        .arg("--panic=abort")
        .arg("--select=dup")
        .output()
        .expect("capture derived Clone on primitive scalars");
    assert_eq!(out.status.code(), Some(0), "expected capture success: {out:?}");
    let env = status(&out);
    assert_eq!(env["status"], "captured", "{env}");
    let captured_lean = good.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    assert!(lean_text.contains("CoreCallOp.scalarClone"), "{lean_text}");
    assert!(compile_captured_lean_if_trusted_sources_present(&captured_lean));

    // Negative: `f64::clone` must not be admitted as `CoreCallOp::ScalarClone`
    // (floating-point types are outside the modeled scalar fragment).
    let float_src = br#"
pub fn dup_f64(v: &f64) -> f64 {
    v.clone()
}
"#;
    let bad_float = Capture::new(float_src);
    let out_float = bad_float
        .command()
        .arg("--panic=abort")
        .arg("--select=dup_f64")
        .output()
        .expect("refuse f64::clone");
    assert_ne!(out_float.status.code(), Some(0), "expected f64::clone refusal");
    let float_env = status(&out_float);
    assert_eq!(float_env["status"], "unsupported", "{float_env}");
    bad_float.assert_no_capture_artifacts();

    // Negative: a user-defined `Clone` impl on a non-primitive struct must be
    // captured as a regular intra-crate body call, never misclassified as
    // `CoreCallOp::ScalarClone`.
    let custom_src = br#"
pub struct Custom(pub u64);

impl Clone for Custom {
    fn clone(&self) -> Self {
        Custom(self.0.wrapping_add(1))
    }
}

pub fn dup_custom(c: &Custom) -> Custom {
    c.clone()
}
"#;
    let custom = Capture::new(custom_src);
    let out_custom = custom
        .command()
        .arg("--panic=abort")
        .arg("--select=dup_custom")
        .output()
        .expect("capture custom Clone impl");
    assert_eq!(
        out_custom.status.code(),
        Some(0),
        "expected custom Clone capture success: {out_custom:?}"
    );
    let custom_lean = std::fs::read_to_string(custom.output.join("Captured.lean")).unwrap();
    assert!(
        !custom_lean.contains("CoreCallOp.scalarClone"),
        "custom Clone impl must not lower to ScalarClone: {custom_lean}"
    );
}

/// Profile v2 captures `core::num::NonZero<Int>` (type, scalar constant,
/// struct field, niche `Option<NonZero<Int>>`, `new`/`get`/`new_unchecked`, and
/// `Option::<NonZero<Int>>::unwrap`) plus `u*::is_power_of_two`, while failing
/// closed on non-integer `NonZero<char>`.
#[test]
fn profile_v2_captures_nonzero_and_is_power_of_two() {
    let source = b"
use core::num::{NonZero, NonZeroI32, NonZeroUsize};

pub const ALIGN_ONE: NonZeroUsize = NonZeroUsize::MIN;

pub struct LayoutPair {
    pub align: NonZeroUsize,
    pub maybe: Option<NonZeroI32>,
}

pub fn selected(x: usize, y: i32, p: LayoutPair) -> (usize, bool, i32) {
    let a = match NonZeroUsize::new(x) {
        Some(v) => v,
        None => ALIGN_ONE,
    };
    let b = unsafe { NonZero::new_unchecked(x | 1) };
    let c = NonZeroI32::new(y);
    let d = if c.is_some() { c.unwrap().get() } else { 0 };
    (a.get() + b.get() + p.align.get(), x.is_power_of_two(), d)
}
";
    let fixture = Capture::new(source);
    let out = fixture.selected_command().output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(status(&out)["status"], "captured");
    let lean = fixture.lean_source();
    assert!(
        lean.contains("Trusted.MirAst.MirTy.nonZero Trusted.MirAst.IntWidth.isize false"),
        "{lean}"
    );
    assert!(
        lean.contains("Trusted.MirAst.MirTy.nonZero Trusted.MirAst.IntWidth.i32 true"),
        "{lean}"
    );
    assert!(lean.contains("Trusted.MirAst.MirTy.adtEnum "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.nonZeroNew "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.nonZeroNewUnchecked "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.nonZeroGet "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.numIsPowerOfTwo "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.optionUnwrap "), "{lean}");

    let bad_fixture =
        Capture::new(b"pub fn selected(c: core::num::NonZero<char>) -> char { c.get() }\n");
    let bad_out = bad_fixture.selected_command().output().unwrap();
    assert_eq!(bad_out.status.code(), Some(1), "{bad_out:?}");
    let failure = status(&bad_out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("unsupported NonZero element type"), "{failure}");
    bad_fixture.assert_no_capture_artifacts();
}

/// Profile v2 captures `f32` and `f64` bit patterns: arguments, returns,
/// struct fields, constants (as exact bit patterns), reads and writes through
/// raw pointers, and transmutes to and from integers of the same size.
/// Operations with rounding or NaN-payload nondeterminism stay refused: float
/// arithmetic, numeric casts, other transmutes, and `f32::to_bits`.
#[test]
fn profile_v2_captures_floats_as_opaque_bit_patterns() {
    let source = b"
pub struct Pair {
    pub a: f32,
    pub b: f64,
}

pub fn selected(x: f32, p: Pair, out: *mut f64) -> (f32, Pair) {
    let nan = f32::NAN;
    let neg_zero: f64 = -0.0;
    unsafe { *out = neg_zero };
    let q = Pair { a: nan, b: p.b };
    let _keep = p.a;
    let bits: u32 = unsafe { core::mem::transmute(x) };
    let back: f32 = unsafe { core::mem::transmute(bits) };
    let from_bytes: f32 = unsafe { core::mem::transmute([0u8, 0, 0x80, 0x3f]) };
    let _from_usize: f64 = unsafe { core::mem::transmute(0usize) };
    let _ = from_bytes;
    (back, q)
}
";
    let fixture = Capture::new(source);
    let out = fixture.selected_command().output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(status(&out)["status"], "captured");
    let lean = fixture.lean_source();
    for width in ["f32", "f64"] {
        assert!(
            lean.contains(&format!("Trusted.MirAst.MirTy.float Trusted.MirAst.FloatWidth.{width}")),
            "{lean}"
        );
    }
    // `-0.0_f64` is the bit pattern `0x8000_0000_0000_0000`.
    assert!(lean.contains("9223372036854775808"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CastKind.transmute"), "{lean}");

    for (name, bad_src, needle) in [
        ("add", "pub fn selected(x: f32) -> f32 { x + x }\n", "invalid arithmetic operand"),
        ("sub", "pub fn selected(x: f64) -> f64 { x - x }\n", "invalid arithmetic operand"),
        ("mul", "pub fn selected(x: f32) -> f32 { x * x }\n", "invalid arithmetic operand"),
        ("div", "pub fn selected(x: f64) -> f64 { x / x }\n", "invalid arithmetic operand"),
        ("rem", "pub fn selected(x: f32) -> f32 { x % x }\n", "invalid arithmetic operand"),
        ("float_to_int", "pub fn selected(x: f32) -> u32 { x as u32 }\n", "FloatToInt"),
        ("int_to_float", "pub fn selected(x: u32) -> f32 { x as f32 }\n", "IntToFloat"),
        ("float_to_float", "pub fn selected(x: f32) -> f64 { x as f64 }\n", "FloatToFloat"),
        ("to_bits", "pub fn selected(x: f32) -> u32 { x.to_bits() }\n", "to_bits"),
        (
            "transmute_ptr_to_f64",
            "pub fn selected(p: *const u8) -> f64 { unsafe { core::mem::transmute(p) } }\n",
            "unsupported cast Transmute",
        ),
        (
            "transmute_mut_ref_f32",
            "pub fn selected(r: &mut f32) -> &mut u32 { unsafe { core::mem::transmute(r) } }\n",
            "unsupported cast Transmute",
        ),
    ] {
        let bad = Capture::new(bad_src.as_bytes());
        let bad_out = bad.selected_command().output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(fail.to_string().contains(needle), "{name}: expected {needle:?} in {fail}");
        bad.assert_no_capture_artifacts();
    }
}

/// Profile v2 captures `CastKind::Transmute` across equal-size plain data
/// types, same-width raw pointers (excluding `*const` to `*mut`), and
/// same-extent shared references, while refusing pointer-integer,
/// mutability-upgrading, mutable-reference, mismatched-extent, and heap-handle
/// transmutes fail-closed.
#[test]
fn profile_v2_captures_transmute_edge_cases_and_refuses_unsound_pairs() {
    let data_src = b"
use core::cmp::Ordering;
use core::mem::transmute;
use core::num::NonZeroU32;

#[repr(C)]
pub struct Pair { pub lo: u16, pub hi: u16 }

#[repr(u8)]
#[derive(Copy, Clone)]
pub enum Tag { A = 1, B = 2 }

pub fn selected(x: u32, b: u8, o: Option<bool>, r: &u32, s: &[u8]) -> u32 {
    let signed: i32 = unsafe { transmute(x) };
    let bytes: [u8; 4] = unsafe { transmute(x) };
    let pair: Pair = unsafe { transmute(bytes) };
    let _c: char = unsafe { transmute(0x41u32) };
    let _nz: NonZeroU32 = unsafe { transmute(1u32) };
    let _ord: Ordering = unsafe { transmute(0i8) };
    let _tag: Tag = unsafe { transmute(1u8) };
    let flag: bool = unsafe { transmute(b) };
    let ob: u8 = unsafe { transmute(o) };
    let rb: &[u8; 4] = unsafe { transmute(r) };
    let arr: [u8; 4] = *rb;
    let back_u32: u32 = unsafe { transmute(arr) };
    let rs: &str = unsafe { transmute(s) };
    let back: &[u8] = unsafe { transmute(rs) };
    (signed as u32)
        .wrapping_add(flag as u32)
        .wrapping_add(ob as u32)
        .wrapping_add(back_u32)
        .wrapping_add(pair.lo as u32)
        .wrapping_add(back.len() as u32)
}
";
    let data_fix = Capture::new(data_src);
    let data_out = data_fix.selected_command().output().unwrap();
    assert_eq!(data_out.status.code(), Some(0), "{data_out:?}");
    assert_eq!(status(&data_out)["status"], "captured");
    assert_eq!(data_fix.manifest()["program"]["mir_profile_version"], 2);
    assert!(data_fix.lean_source().contains("Trusted.MirAst.CastKind.transmute"));

    let raw_src = b"
use core::mem::transmute;

pub unsafe fn selected(p: *mut [u8], q: *const u32) -> u32 {
    let s: *const str = unsafe { transmute(p) };
    let back: *const [u8] = unsafe { transmute(s) };
    let qi: *const i32 = unsafe { transmute(q) };
    (unsafe { (*back)[0] } as u32).wrapping_add(unsafe { *qi } as u32)
}
";
    let raw_fix = Capture::new(raw_src);
    let raw_out = raw_fix.selected_command().arg("--panic=abort").output().unwrap();
    assert_eq!(raw_out.status.code(), Some(0), "{raw_out:?}");
    assert_eq!(status(&raw_out)["status"], "captured");
    assert!(raw_fix.lean_source().contains("Trusted.MirAst.CastKind.transmute"));

    for (name, bad_src, needle) in [
        (
            "ptr_to_usize",
            "pub unsafe fn selected(p: *const u8) -> usize { unsafe { core::mem::transmute(p) } }\n",
            "unsupported cast Transmute",
        ),
        (
            "usize_to_ptr",
            "pub unsafe fn selected(x: usize) -> *const u8 { unsafe { core::mem::transmute(x) } }\n",
            "unsupported cast Transmute",
        ),
        (
            "const_ptr_to_mut_ptr",
            "pub unsafe fn selected(p: *const u8) -> *mut u8 { unsafe { core::mem::transmute(p) } }\n",
            "refuses `*const T` to `*mut T`",
        ),
        (
            "box_to_usize",
            "pub unsafe fn selected(b: Box<u8>) -> usize { unsafe { core::mem::transmute(b) } }\n",
            "unsupported cast Transmute",
        ),
        (
            "mut_ref_to_mut_ref",
            "pub unsafe fn selected(r: &mut u32) -> &mut [u8; 4] { unsafe { core::mem::transmute(r) } }\n",
            "unsupported cast Transmute",
        ),
        (
            "shared_ref_size_mismatch",
            "pub unsafe fn selected(r: &u8) -> &u16 { unsafe { core::mem::transmute(r) } }\n",
            "unsupported cast Transmute",
        ),
        (
            "shared_slice_elem_size_mismatch",
            "pub unsafe fn selected(s: &[u8]) -> &[u16] { unsafe { core::mem::transmute(s) } }\n",
            "unsupported cast Transmute",
        ),
        (
            "ref_box_to_ref_usize",
            "pub unsafe fn selected(b: &Box<u8>) -> &usize { unsafe { core::mem::transmute(b) } }\n",
            "unsupported cast Transmute",
        ),
    ] {
        let bad = Capture::new(bad_src.as_bytes());
        let bad_out = bad.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(fail.to_string().contains(needle), "{name}: expected {needle:?} in {fail}");
        bad.assert_no_capture_artifacts();
    }
}

/// Profile v2 captures IEEE-754 unary negation (`UnOp::Neg`) and all six
/// IEEE-754 partial-order comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`) on
/// `f32` and `f64`, including `zerocopy`-style byte-wrapper `Neg` patterns and
/// constant-only float comparisons.
#[test]
fn profile_v2_captures_float_neg_and_comparisons() {
    let source = b"
pub struct F32Wrap(pub [u8; 4]);

pub fn neg_f32_wrap(x: F32Wrap) -> F32Wrap {
    let raw = u32::from_le_bytes(x.0);
    let f: f32 = unsafe { core::mem::transmute(raw) };
    let neg = -f;
    let out: u32 = unsafe { core::mem::transmute(neg) };
    F32Wrap(out.to_le_bytes())
}

pub fn selected(a: f32, b: f32, x: f64, y: f64) -> (f32, f64, bool, bool) {
    let na = -a;
    let nx = -x;
    let cmp32 = (a == b) ^ (a != b) ^ (a < b) ^ (a <= b) ^ (a > b) ^ (a >= b);
    let cmp64 = (x == y) ^ (x != y) ^ (x < y) ^ (x <= y) ^ (x > y) ^ (x >= y);
    let const_cmp = 1.0_f64 < 2.0_f64;
    (na, nx, cmp32 ^ cmp64, const_cmp)
}
";
    let fixture = Capture::new(source);
    let out = fixture.selected_command().output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(status(&out)["status"], "captured");
    let lean = fixture.lean_source();
    assert!(lean.contains("Trusted.MirAst.UnOp.neg"), "{lean}");
    for op in ["eq", "ne", "lt", "le", "gt", "ge"] {
        assert!(lean.contains(&format!("Trusted.MirAst.BinOp.{op}")), "missing {op} in {lean}");
    }

    let wrap_fixture = Capture::new(source);
    let wrap_out = wrap_fixture.command().arg("--select=neg_f32_wrap").output().unwrap();
    assert_eq!(wrap_out.status.code(), Some(0), "{wrap_out:?}");
    assert_eq!(status(&wrap_out)["status"], "captured");
    assert!(wrap_fixture.lean_source().contains("Trusted.MirAst.UnOp.neg"));
}
