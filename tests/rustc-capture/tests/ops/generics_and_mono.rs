// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Explicit concrete monomorphization, generic instance capture, and Tarjan SCC
//! sharding.

use std::{
    fmt::Write as _,
    path::{Path, PathBuf},
    process::Command,
};

use serde_json::Value;

use crate::common::*;

#[test]
fn explicit_concrete_monomorphization_captures_generics_consts_lifetimes_and_trait_impls() {
    let source = b"pub fn non_generic(x: u64) -> u64 { x }\n\
        pub fn id<T>(x: T) -> T { x }\n\
        pub fn add_const<const N: usize>(x: usize) -> usize { x + N }\n\
        pub fn with_lt<'a, T: 'a>(x: u64) -> u64 { x }\n\
        pub trait Tag {\n\
            fn tag() -> u8;\n\
        }\n\
        impl Tag for core::mem::ManuallyDrop<u8> {\n\
            fn tag() -> u8 { 7 }\n\
        }\n";
    let fixture = Capture::new(source);
    let output = fixture
        .command()
        .arg("--select=non_generic")
        .arg("--instantiate")
        .arg(r#"{"path":"id","args":["usize"]}"#)
        .arg("--instantiate")
        .arg(r#"{"path":"id","args":["bool"]}"#)
        .arg("--instantiate")
        .arg(r#"{"path":"add_const","args":["42"]}"#)
        .arg("--instantiate")
        .arg(r#"{"path":"with_lt","args":["'static","usize"]}"#)
        .arg("--instantiate")
        .arg(r#"{"path":"with_lt","args":["usize"]}"#)
        .arg("--instantiate")
        .arg(r#"{"path":"Tag::tag","args":["core::mem::ManuallyDrop<u8>"]}"#)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "expected monomorphic instantiation capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    let identities: Vec<&str> = manifest["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["identity"].as_str().unwrap())
        .collect();
    // `with_lt<'static, usize>` and `with_lt<usize>` normalize to the same
    // concrete `ty::Instance` and deduplicate to one body.
    assert_eq!(identities.len(), 6, "unexpected identities: {identities:?}");
    assert!(identities.contains(&"rust-path-v1::non_generic"));
    assert!(identities.contains(&"rust-path-v1::id::<usize>"));
    assert!(identities.contains(&"rust-path-v1::id::<bool>"));
    assert!(identities.contains(&"rust-path-v1::add_const::<42>"));
    assert!(identities.iter().any(|id| id.contains("with_lt") && id.contains("usize")));
    assert!(identities.iter().any(|id| id.contains("ManuallyDrop<u8> as Tag>::tag")));
    let lean_text = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean_text.contains("ConstLit.scalar (BitVec.ofNat 128 42)"), "{lean_text}");
    assert!(lean_text.contains("ConstLit.scalar (BitVec.ofNat 128 7)"), "{lean_text}");
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

#[test]
fn non_generic_instantiation_shares_body_with_reachable_calls() {
    let source = b"#[inline(never)] pub fn helper(x: u16) -> u16 { x.wrapping_add(1) }\n\
        pub fn selected(x: u16) -> u16 { helper(x) }\n\
        #[inline(never)]\n\
        pub fn countdown(n: u16) -> u16 {\n\
            if n == 0 { 0 } else { countdown(n.wrapping_sub(1)) }\n\
        }\n";
    let identities = |manifest: &Value| -> Vec<String> {
        manifest["program"]["bodies"]
            .as_array()
            .unwrap()
            .iter()
            .map(|b| b["identity"].as_str().unwrap().to_owned())
            .collect()
    };
    let call_callees = |body: &Value| -> Vec<u64> {
        body["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|block| block["terminator"]["kind"] == "call")
            .map(|block| block["terminator"]["callee"].as_u64().unwrap())
            .collect()
    };

    // A `--select` root calls a non-generic helper that is also passed via
    // `--instantiate`: the call must reuse the instantiated body.
    let fixture = Capture::new(source);
    let output = fixture
        .selected_command()
        .arg("--instantiate")
        .arg(r#"{"path":"helper","args":[]}"#)
        .output()
        .unwrap();
    assert!(output.status.success(), "{}\n{}", stdout(&output), stderr(&output));
    let manifest = fixture.manifest();
    let ids = identities(&manifest);
    assert_eq!(ids, ["rust-path-v1::selected", "rust-path-v1::helper"], "{manifest}");
    let selected = manifest["selected"].as_array().unwrap();
    assert_eq!(selected.len(), 2, "{manifest}");
    assert_eq!(selected[0]["path"], "selected");
    assert_eq!(selected[0]["body_index"], 0);
    assert_eq!(selected[1]["body_index"], 1);
    assert_eq!(call_callees(&manifest["program"]["bodies"][0]), [1]);

    // A self-recursive non-generic instantiation resolves its own call to
    // its own body index rather than re-extracting itself.
    let recursive = Capture::new(source);
    let output = recursive
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"countdown","args":[]}"#)
        .output()
        .unwrap();
    assert!(output.status.success(), "{}\n{}", stdout(&output), stderr(&output));
    let manifest = recursive.manifest();
    assert_eq!(identities(&manifest), ["rust-path-v1::countdown"], "{manifest}");
    assert_eq!(manifest["selected"].as_array().unwrap().len(), 1, "{manifest}");
    assert_eq!(call_callees(&manifest["program"]["bodies"][0]), [0]);
    compile_captured_lean_if_trusted_sources_present(&recursive.output.join("Captured.lean"));
}

#[test]
fn explicit_concrete_monomorphization_refuses_unsatisfied_bounds_and_invalid_requests() {
    let source = b"pub trait Tag { fn tag() -> u8; }\n\
        impl Tag for u8 { fn tag() -> u8 { 1 } }\n\
        pub fn id<T>(x: T) -> T { x }\n\
        pub extern \"C\" fn bad_abi<T>(x: u64) -> u64 { x }\n\
        #[target_feature(enable = \"avx2\")]\n\
        pub fn bad_tf<T>(x: u64) -> u64 { x }\n";

    let cases: &[(&str, &str, &str)] = &[
        (
            "unsatisfied_trait_bound",
            r#"{"path":"Tag::tag","args":["bool"]}"#,
            "trait or well-formedness predicates unsatisfied",
        ),
        ("wrong_arity", r#"{"path":"id","args":["usize","u8"]}"#, "expects 1 generic arguments"),
        ("malformed_arg_syntax", r#"{"path":"id","args":["usize u8"]}"#, "trailing tokens"),
        ("unknown_path", r#"{"path":"missing_fn","args":["usize"]}"#, "was not found"),
        (
            "bad_abi_generic",
            r#"{"path":"bad_abi","args":["usize"]}"#,
            "only non-variadic Rust ABI functions are admitted",
        ),
        (
            "bad_target_feature_generic",
            r#"{"path":"bad_tf","args":["usize"]}"#,
            "target-feature entry obligations are unsupported",
        ),
    ];

    for (name, inst_json, expected) in cases {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--instantiate").arg(inst_json).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn explicit_monomorphization_enforces_crate_roots_region_bounds_and_self_const_fn() {
    // External crate roots must not silently fall back to local crate types,
    // and leading `::` must require a known crate root.
    let path_source = b"pub struct LocalOnly;\n\
        pub fn tag<T>() -> u64 { 1 }\n";
    for (name, inst_json, expected) in [
        (
            "missing_external_does_not_fallback_to_local",
            r#"{"path":"tag","args":["core::LocalOnly"]}"#,
            "could not be resolved",
        ),
        (
            "leading_colons_reject_unqualified_local_type",
            r#"{"path":"tag","args":["::LocalOnly"]}"#,
            "unknown crate `LocalOnly`",
        ),
        (
            "leading_colons_reject_crate_keyword",
            r#"{"path":"tag","args":["::crate::LocalOnly"]}"#,
            "invalid leading `::crate`",
        ),
    ] {
        let fixture = Capture::new(path_source);
        let output = fixture.command().arg("--instantiate").arg(inst_json).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    // Higher-ranked region/outlives obligations must be checked by region
    // resolution, while valid `'static` impls must not feed `ReErased` back
    // into `InferCtxt`.
    let region_source = b"pub trait Hr<'a> {}\n\
        impl Hr<'static> for u8 {}\n\
        pub fn hrtb_outlives<T>() -> u64 where for<'a> &'a T: 'static { 1 }\n\
        pub fn hrtb_trait<T>() -> u64 where for<'a> T: Hr<'a> { 2 }\n\
        pub trait StaticOnly { fn v() -> u64; }\n\
        impl StaticOnly for &'static u8 { fn v() -> u64 { 9 } }\n\
        pub fn call_static<T: StaticOnly>() -> u64 { 3 }\n";
    for (name, inst_json) in [
        ("hrtb_outlives_unsatisfied", r#"{"path":"hrtb_outlives","args":["u8"]}"#),
        ("hrtb_trait_unsatisfied", r#"{"path":"hrtb_trait","args":["u8"]}"#),
    ] {
        let fixture = Capture::new(region_source);
        let output = fixture.command().arg("--instantiate").arg(inst_json).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains("region or outlives predicates unsatisfied"),
            "{name}: expected region/outlives refusal, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    let ok_static = Capture::new(region_source);
    let ok_static_out = ok_static
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"call_static","args":["&'static u8"]}"#)
        .arg("--instantiate")
        .arg(r#"{"path":"StaticOnly::v","args":["&'static u8"]}"#)
        .output()
        .unwrap();
    assert!(
        ok_static_out.status.success(),
        "expected &'static u8 impl instantiations to succeed:\n{}\n{}",
        stdout(&ok_static_out),
        stderr(&ok_static_out)
    );
    assert_eq!(ok_static.manifest()["program"]["bodies"].as_array().unwrap().len(), 2);

    // A non-generic `const fn` referencing a `const` backed by another
    // `const fn`, plus a generic `const fn` whose associated-const impl
    // evaluates another instantiation of the same `const fn` (`helper::<u8>`),
    // must evaluate cleanly outside the MIR provider hook without triggering a
    // query cycle.
    let self_const_source = b"pub const fn add_one(n: u64) -> u64 { n + 1 }\n\
        const HELPER_VAL: u64 = add_one(41);\n\
        pub const fn uses_const_fn() -> u64 { HELPER_VAL }\n\
        pub trait Base { const VAL: u64; }\n\
        impl Base for u8 { const VAL: u64 = 1; }\n\
        impl Base for u16 { const VAL: u64 = helper::<u8>(); }\n\
        pub const fn helper<T: Base>() -> u64 { T::VAL }\n";
    let self_fixture = Capture::new(self_const_source);
    let self_out = self_fixture
        .command()
        .arg("--select=uses_const_fn")
        .arg("--instantiate")
        .arg(r#"{"path":"helper","args":["u16"]}"#)
        .output()
        .unwrap();
    assert!(
        self_out.status.success(),
        "expected const-fn capture without query cycle:\n{}\n{}",
        stdout(&self_out),
        stderr(&self_out)
    );
    assert_eq!(self_fixture.manifest()["program"]["bodies"].as_array().unwrap().len(), 2);
}

/// Capture the explicit instantiations `requests` (`(path, type argument)`
/// pairs) of `source` and return the captured body identities, or each
/// refusal as `(request, reason)`.
///
/// Panics unless the capture either succeeds or refuses cleanly as
/// `unsupported`, so a compiler panic (`tool_failed`) fails the calling test.
fn instantiate(
    source: &str,
    extra_args: &[&str],
    requests: &[(&str, &str)],
) -> Result<Vec<String>, Vec<(String, String)>> {
    instantiate_in(&sysroot(), source, extra_args, requests)
}

/// [`instantiate`] against the compiler sysroot `sysroot`.
fn instantiate_in(
    sysroot: &Path,
    source: &str,
    extra_args: &[&str],
    requests: &[(&str, &str)],
) -> Result<Vec<String>, Vec<(String, String)>> {
    let fixture = Capture::new(source.as_bytes());
    let mut command = fixture.command_in(sysroot, "session", true);
    command.args(extra_args);
    for (path, arg) in requests {
        let request = serde_json::json!({ "path": path, "args": [arg] });
        command.arg("--instantiate").arg(request.to_string());
    }
    let output = command.output().unwrap();
    if output.status.success() {
        let manifest = fixture.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        return Ok(bodies.iter().map(|b| b["identity"].as_str().unwrap().to_owned()).collect());
    }
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}\n{}", stderr(&output));
    fixture.assert_no_capture_artifacts();
    let refusals = failure["unsupported"].as_array().unwrap();
    Err(refusals
        .iter()
        .map(|r| (r["path"].as_str().unwrap().to_owned(), r["reason"].as_str().unwrap().to_owned()))
        .collect())
}

/// Check that `requests` capture exactly the bodies `expected` (identities
/// without their `rust-path-v1::` prefix, in any order).
fn assert_instantiates(
    source: &str,
    extra_args: &[&str],
    requests: &[(&str, &str)],
    expected: &[&str],
) {
    let mut identities = instantiate(source, extra_args, requests)
        .unwrap_or_else(|refusals| panic!("expected {requests:?} to capture, got {refusals:?}"));
    identities.sort();
    let mut expected: Vec<String> = expected.iter().map(|e| format!("rust-path-v1::{e}")).collect();
    expected.sort();
    assert_eq!(identities, expected, "{requests:?}");
}

/// Check that each `(type argument, resolved type)` row resolves as stated.
///
/// Each type argument instantiates its own `pin{i}<T>()`, so the captured
/// identity `pin{i}::<type>` pins the definition that spelling resolved to.
fn assert_resolves(source: &str, rows: &[(&str, &str)]) {
    let mut pinned = source.to_owned();
    for i in 0..rows.len() {
        writeln!(pinned, "pub fn pin{i}<T>() -> u8 {{ 0 }}").unwrap();
    }
    let pins: Vec<String> = (0..rows.len()).map(|i| format!("pin{i}")).collect();
    let requests: Vec<(&str, &str)> =
        pins.iter().zip(rows).map(|(pin, (arg, _))| (pin.as_str(), *arg)).collect();
    let expected: Vec<String> =
        pins.iter().zip(rows).map(|(pin, (_, ty))| format!("{pin}::<{ty}>")).collect();
    let expected: Vec<&str> = expected.iter().map(String::as_str).collect();
    assert_instantiates(&pinned, &[], &requests, &expected);
}

/// Check that every `(path, type argument, reason)` row is refused with a
/// reason containing the stated text.
fn assert_refuses(source: &str, extra_args: &[&str], rows: &[(&str, &str, &str)]) {
    let requests: Vec<(&str, &str)> = rows.iter().map(|(path, arg, _)| (*path, *arg)).collect();
    let refusals = instantiate(source, extra_args, &requests)
        .expect_err("expected every request to be refused");
    assert_eq!(refusals.len(), rows.len(), "{refusals:?}");
    for (path, arg, expected) in rows {
        let request = format!("{path}<{arg}>");
        let (_, reason) = refusals
            .iter()
            .find(|(refused, _)| *refused == request)
            .unwrap_or_else(|| panic!("no refusal for `{request}`: {refusals:?}"));
        assert!(reason.contains(expected), "`{request}`: expected {expected:?}, got {reason:?}");
    }
}

#[test]
fn explicit_monomorphization_resolves_local_adts_aliases_and_rejects_ambiguities() {
    let source = "#![allow(dead_code, non_snake_case)]\n\
        pub trait Tag { fn tag() -> u8; }\n\
        pub fn id_local<T>() -> u8 { 0 }\n\
        pub mod byteorder_like {\n\
            pub struct BigEndian;\n\
            pub enum Endian { Big, Little }\n\
            pub union RawWord { pub bytes: [u8; 2], pub word: u16 }\n\
            pub struct U16<O>(pub u16, pub core::marker::PhantomData<O>);\n\
            pub type BigAlias = BigEndian;\n\
            pub struct Pair<T>(pub T, pub T);\n\
            pub type PairAlias<T> = Pair<T>;\n\
        }\n\
        pub fn byteorder_like() -> u8 { 1 }\n\
        impl Tag for byteorder_like::U16<byteorder_like::BigEndian> {\n\
            fn tag() -> u8 { 11 }\n\
        }\n\
        impl Tag for byteorder_like::U16<byteorder_like::Endian> {\n\
            fn tag() -> u8 { 22 }\n\
        }\n\
        impl Tag for byteorder_like::U16<byteorder_like::RawWord> {\n\
            fn tag() -> u8 { 33 }\n\
        }\n\
        pub mod reexport {\n\
            pub use crate::byteorder_like::BigEndian as ReexportedBig;\n\
            pub use core::num as ext_num;\n\
            pub use core::num::Wrapping as ExtWrap;\n\
        }\n\
        mod priv_mod {\n\
            pub struct PrivAdt { pub v: u8 }\n\
            pub fn PrivAdt() {}\n\
        }\n\
        mod g1 { pub struct Dup; pub mod sub { pub struct Inner; } }\n\
        mod g2 { pub struct Dup; pub mod sub { pub struct Inner; } }\n\
        pub mod amb {\n\
            #[allow(ambiguous_glob_reexports, unused_imports)]\n\
            pub use super::g1::*;\n\
            #[allow(ambiguous_glob_reexports, unused_imports)]\n\
            pub use super::g2::*;\n\
        }\n\
        mod k_struct { pub struct Tri; }\n\
        mod k_trait { pub trait Tri {} }\n\
        mod k_mod { pub mod Tri { pub struct Inner; } }\n\
        pub mod amb3_leaf {\n\
            #[allow(ambiguous_glob_reexports, unused_imports)]\n\
            pub use super::{k_trait::*, k_struct::*, k_mod::*};\n\
        }\n\
        pub mod amb3_mod {\n\
            #[allow(ambiguous_glob_reexports, unused_imports)]\n\
            pub use super::{k_struct::*, k_mod::*, k_trait::*};\n\
        }\n\
        pub mod anon_amb {\n\
            const _: () = { pub struct Same; };\n\
            const _: () = { pub struct Same; };\n\
        }\n";

    // All 6 `BigEndian` spellings deduplicate to one `ty::Instance`.
    assert_instantiates(
        source,
        &[],
        &[
            ("Tag::tag", "byteorder_like::U16<byteorder_like::BigEndian>"),
            ("Tag::tag", "crate::byteorder_like::U16<crate::byteorder_like::BigEndian>"),
            ("Tag::tag", "session::byteorder_like::U16<session::byteorder_like::BigEndian>"),
            ("Tag::tag", "::session::byteorder_like::U16<::session::byteorder_like::BigEndian>"),
            ("Tag::tag", "byteorder_like::U16<byteorder_like::BigAlias>"),
            ("Tag::tag", "byteorder_like::U16<reexport::ReexportedBig>"),
            ("Tag::tag", "byteorder_like::U16<crate::byteorder_like::Endian>"),
            ("Tag::tag", "byteorder_like::U16<byteorder_like::RawWord>"),
            ("id_local", "byteorder_like::PairAlias<u8>"),
            ("id_local", "reexport::ext_num::Wrapping<u8>"),
            ("id_local", "crate::reexport::ExtWrap<u16>"),
            ("id_local", "priv_mod::PrivAdt"),
        ],
        &[
            "<byteorder_like::U16<byteorder_like::BigEndian> as Tag>::tag",
            "<byteorder_like::U16<byteorder_like::Endian> as Tag>::tag",
            "<byteorder_like::U16<byteorder_like::RawWord> as Tag>::tag",
            "id_local::<byteorder_like::Pair<u8>>",
            "id_local::<core::num::wrapping::Wrapping<u8>>",
            "id_local::<core::num::wrapping::Wrapping<u16>>",
            "id_local::<priv_mod::PrivAdt>",
        ],
    );

    // Pin the definition each spelling of a path resolves to.
    assert_resolves(
        source,
        &[
            ("byteorder_like::BigEndian", "byteorder_like::BigEndian"),
            ("crate::byteorder_like::BigEndian", "byteorder_like::BigEndian"),
            ("session::byteorder_like::BigEndian", "byteorder_like::BigEndian"),
            ("::session::byteorder_like::BigEndian", "byteorder_like::BigEndian"),
            ("byteorder_like::BigAlias", "byteorder_like::BigEndian"),
            ("reexport::ReexportedBig", "byteorder_like::BigEndian"),
            ("crate::byteorder_like::Endian", "byteorder_like::Endian"),
            ("byteorder_like::RawWord", "byteorder_like::RawWord"),
            ("byteorder_like::U16<u8>", "byteorder_like::U16<u8>"),
            ("byteorder_like::PairAlias<u8>", "byteorder_like::Pair<u8>"),
            ("reexport::ext_num::Wrapping<u8>", "core::num::wrapping::Wrapping<u8>"),
            ("crate::reexport::ExtWrap<u16>", "core::num::wrapping::Wrapping<u16>"),
            ("priv_mod::PrivAdt", "priv_mod::PrivAdt"),
        ],
    );

    assert_refuses(
        source,
        &[],
        &[
            // Missing local type.
            ("id_local", "crate::byteorder_like::Missing", "could not be resolved"),
            // Glob-ambiguous leaf and module segments.
            ("id_local", "amb::Dup", "resolved ambiguously at segment `Dup`"),
            ("id_local", "crate::amb::sub::Inner", "resolved ambiguously at segment `sub`"),
            // A three-way glob ambiguity stays ambiguous whichever two of the
            // candidates (trait, struct, module) the compiler records.
            ("id_local", "amb3_leaf::Tri", "resolved ambiguously at segment `Tri`"),
            ("id_local", "amb3_mod::Tri::Inner", "resolved ambiguously at segment `Tri`"),
            // Two definitions share one `def_path_str`.
            ("id_local", "anon_amb::_::Same", "resolved ambiguously"),
            // A trait or a module alone is no ADT or type alias.
            ("id_local", "crate::Tag", "could not be resolved"),
            ("id_local", "crate::byteorder_like", "could not be resolved"),
            // The local crate root alone names no type.
            ("id_local", "session", "does not name a type"),
        ],
    );
}

#[test]
fn explicit_monomorphization_gives_type_aliases_use_site_semantics() {
    // A type alias use means what `rustc` makes of it where it is written:
    // its expansion must be well-formed and must normalize under
    // region-aware trait solving, and the regions that normalization erases
    // come back as `'static`, the only free region this language can name.
    let source = r#"#![allow(dead_code, type_alias_bounds)]
use core::marker::PhantomData;
pub fn need_static<T: 'static>() -> u8 { 1 }
pub trait StaticOnly { fn v() -> u64; }
impl StaticOnly for &'static u8 { fn v() -> u64 { 9 } }
impl StaticOnly for &'static [u8] { fn v() -> u64 { 10 } }
pub struct Wrap<'a, T: 'a>(pub &'a T);
pub struct PairStatic<T: 'static>(pub T, pub T);
pub struct Pair<T>(pub T, pub T);
pub struct Inv<'a>(PhantomData<fn(&'a ()) -> &'a ()>);
pub struct AlwaysHr;
pub trait Hr<'a> {}
impl<'a> Hr<'a> for Inv<'a> {}
impl<'a> Hr<'a> for AlwaysHr {}
pub fn hrtb_outlives<T>() -> u64 where for<'a> &'a T: 'static { 1 }
pub fn hrtb_trait<T>() -> u64 where for<'a> T: Hr<'a> { 2 }
pub trait OnlyHr { type Out; }
impl<T> OnlyHr for T where for<'a> T: Hr<'a> { type Out = u64; }
pub trait RefOf { type Out; }
impl<'a> RefOf for &'a u8 { type Out = &'a [u8]; }
pub trait StaticOut { type Out; }
impl StaticOut for &'static u8 { type Out = u64; }
pub trait Any { type Out; }
impl<T: ?Sized> Any for T { type Out = u8; }
pub type StaticRef = &'static u8;
pub type ByteSlice<'a> = &'a [u8];
pub type WrapStatic = Wrap<'static, u8>;
pub type PairOfRefs = PairStatic<&'static u8>;
pub type InvStatic = Inv<'static>;
pub type HrFn = for<'a> fn(&'a u8) -> &'a u8;
pub type OnlyHrOut<T> = <T as OnlyHr>::Out;
pub type RefOut<'a> = <&'a u8 as RefOf>::Out;
pub type RefOutUnderBinder = for<'a> fn(<&'a u8 as RefOf>::Out);
pub type RefOutNoBinder = fn(<&'static u8 as RefOf>::Out);
pub type UnderBinder = for<'a> fn(<&'a u8 as StaticOut>::Out);
pub type AnyOut<T> = <T as Any>::Out;
pub trait AlwaysU8<T: ?Sized> { type Out; }
impl<T: ?Sized> AlwaysU8<T> for () { type Out = u8; }
pub type Discard<T: ?Sized> = <() as AlwaysU8<T>>::Out;
pub type OuterDiscard<T: ?Sized> = Discard<T>;
pub struct NotCopy;
pub type OnlyCopy<T: Copy> = T;
"#;

    // Every request below names a type that `rustc` accepts at a use site.
    // Region and outlives obligations over an alias expansion must see
    // `'static`, never an erased region, and a region bound inside the
    // expansion must stay bound.
    assert_instantiates(
        source,
        &[],
        &[
            ("need_static", "StaticRef"),
            ("StaticOnly::v", "StaticRef"),
            ("StaticOnly::v", "ByteSlice<'static>"),
            ("StaticOnly::v", "ByteSlice"),
            ("StaticOnly::v", "RefOut<'static>"),
            ("need_static", "WrapStatic"),
            ("need_static", "PairOfRefs"),
            ("need_static", "InvStatic"),
            ("need_static", "HrFn"),
            ("need_static", "RefOutUnderBinder"),
            ("need_static", "RefOutNoBinder"),
            ("need_static", "OnlyHrOut<AlwaysHr>"),
            ("need_static", "AnyOut<str>"),
            ("need_static", "Discard<str>"),
            // As in Rust, the bounds of an eager type alias are not enforced.
            ("need_static", "OnlyCopy<NotCopy>"),
        ],
        &[
            "need_static::<&u8>",
            "<&'static u8 as StaticOnly>::v",
            "<&'static [u8] as StaticOnly>::v",
            "need_static::<Wrap<'_, u8>>",
            "need_static::<PairStatic<&u8>>",
            "need_static::<Inv<'_>>",
            "need_static::<for<'a> fn(&'a u8) -> &'a u8>",
            "need_static::<for<'a> fn(&'a [u8])>",
            "need_static::<fn(&[u8])>",
            "need_static::<u64>",
            "need_static::<u8>",
            "need_static::<NotCopy>",
        ],
    );

    // `rustc` rejects every one of these types at a use site.
    let alias_regions = "type alias region or outlives predicates unsatisfied";
    let alias_wf = "type alias trait or well-formedness predicates unsatisfied";
    assert_refuses(
        source,
        &[],
        &[
            // Higher-ranked bounds of the target over an alias expansion.
            ("hrtb_outlives", "StaticRef", "target region or outlives predicates unsatisfied"),
            ("hrtb_trait", "InvStatic", "target region or outlives predicates unsatisfied"),
            // Normalizing the expansion selects an impl whose higher-ranked
            // `where` clause the argument cannot meet.
            ("need_static", "OnlyHrOut<Inv<'static>>", alias_regions),
            ("need_static", "OnlyHrOut<InvStatic>", alias_regions),
            // The same failure under a binder of the expansion.
            ("need_static", "UnderBinder", alias_regions),
            // Normalization would discard the ill-formed projection input,
            // whether it is the self type or a trait argument, and however
            // many aliases deep it sits.
            ("need_static", "AnyOut<Pair<str>>", alias_wf),
            ("need_static", "Discard<Pair<str>>", alias_wf),
            ("need_static", "OuterDiscard<Pair<str>>", alias_wf),
        ],
    );

    // A lazy type alias (`#![feature(lazy_type_alias)]`) also enforces its
    // own bounds wherever it is used.
    let lazy_source = "#![feature(lazy_type_alias)]\n\
        #![allow(incomplete_features, dead_code)]\n\
        pub struct Plain;\n\
        pub type OnlyCopy<T: Copy> = T;\n\
        pub fn need_static<T: 'static>() -> u8 { 1 }\n";
    let allow_lazy = ["--allow-unstable-feature=lazy_type_alias"];
    assert_instantiates(
        lazy_source,
        &allow_lazy,
        &[("need_static", "OnlyCopy<u8>")],
        &["need_static::<u8>"],
    );
    assert_refuses(
        lazy_source,
        &allow_lazy,
        &[(
            "need_static",
            "OnlyCopy<Plain>",
            "type alias trait or well-formedness predicates unsatisfied",
        )],
    );
}

#[test]
fn explicit_monomorphization_never_looks_up_underscore_segments() {
    // No Rust path can name a `_` binding, so `_` segments resolve only as
    // the `_` that `def_path_str` prints for items inside `const _`.
    let self_import = "#![allow(dead_code)]\n\
        extern crate self as _;\n\
        pub struct Target;\n\
        const _: () = { pub struct Target; };\n";
    assert_resolves(
        self_import,
        &[("Target", "Target"), ("_::Target", "_::Target"), ("crate::_::Target", "_::Target")],
    );

    let two_imports = "#![allow(dead_code)]\n\
        extern crate core as _;\n\
        extern crate self as _;\n\
        const _: () = { pub struct Local; };\n";
    assert_resolves(two_imports, &[("_::Local", "_::Local")]);

    let imports_only = "#![allow(dead_code, unused_imports)]\n\
        extern crate core as _;\n\
        mod m { pub struct X; }\n\
        use m as _;\n\
        pub mod n { pub use super::m::X as _; }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    assert_refuses(
        imports_only,
        &[],
        &[
            ("id_local", "_::num::Wrapping<u8>", "could not be resolved"),
            ("id_local", "_::X", "could not be resolved"),
            ("id_local", "n::_", "could not be resolved"),
            ("id_local", "::_::num::Wrapping<u8>", "unknown crate `_`"),
        ],
    );
}

#[test]
fn explicit_monomorphization_reconciles_readings_of_a_leading_crate_name() {
    // The leading segment of a relative path may read as a crate name or as
    // an item of the crate root. The path resolves only when every reading
    // that resolves agrees on one definition. All fixtures here are captured
    // as crate `session`.
    let ambiguous = "resolved ambiguously: leading segment";

    // A crate-root module shares the local crate's name.
    let module = "#![allow(dead_code)]\n\
        pub struct Inner;\n\
        pub struct OnlyAtRoot;\n\
        pub mod session { pub struct Inner; pub struct OnlyInMod; }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    assert_resolves(
        module,
        &[
            ("session::OnlyInMod", "session::OnlyInMod"),
            ("session::OnlyAtRoot", "OnlyAtRoot"),
            ("session::session::Inner", "session::Inner"),
            ("crate::session::Inner", "session::Inner"),
            ("crate::Inner", "Inner"),
            ("::session::Inner", "Inner"),
            ("::session::session::Inner", "session::Inner"),
        ],
    );
    assert_refuses(module, &[], &[("id_local", "session::Inner", ambiguous)]);

    // A crate-root type shares the local crate's name, and so does a function
    // whose local type `def_path_str` spells `session::Local`. That spelling
    // passes through the struct, so it does not name the function's type.
    let type_and_fn = "#![allow(dead_code, non_camel_case_types)]\n\
        pub struct session {}\n\
        pub fn session() { pub struct Local; }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    assert_resolves(type_and_fn, &[("session", "session"), ("crate::session", "session")]);
    let not_a_module = "segment `session` names a struct, not a module";
    assert_refuses(
        type_and_fn,
        &[],
        &[
            ("id_local", "session::Local", not_a_module),
            ("id_local", "crate::session::Local", not_a_module),
        ],
    );

    // The readings also disagree when `def_path_str` spells one of them: the
    // function `session` declares a second `Local`.
    let spelled = "#![allow(dead_code)]\n\
        pub struct Local;\n\
        pub fn session() { pub struct Local; }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    assert_resolves(
        spelled,
        &[
            ("Local", "Local"),
            ("crate::Local", "Local"),
            ("::session::Local", "Local"),
            ("crate::session::Local", "session::Local"),
        ],
    );
    assert_refuses(spelled, &[], &[("id_local", "session::Local", ambiguous)]);

    // `extern crate self as session;` and `extern crate alloc;` make the
    // crate-root reading agree with the crate-name reading. A crate-root
    // module named `core` does not agree with the external crate `core`.
    let shadowing = "#![allow(dead_code)]\n\
        extern crate self as session;\n\
        extern crate alloc;\n\
        pub struct Inner;\n\
        pub mod core {\n\
            pub struct OnlyLocal;\n\
            pub mod num { pub struct Wrapping<T>(pub T); }\n\
            pub fn in_fn() { pub struct InFn; }\n\
        }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    assert_resolves(
        shadowing,
        &[
            ("session::Inner", "Inner"),
            ("session::session::Inner", "Inner"),
            ("alloc::string::String", "alloc::string::String"),
            ("core::mem::ManuallyDrop<u8>", "core::mem::manually_drop::ManuallyDrop<u8>"),
            ("::core::num::Wrapping<u8>", "core::num::wrapping::Wrapping<u8>"),
        ],
    );
    // Instantiating with crate-local types under a top-level module shadowing
    // an external crate (`mod core`) fails closed so no emitted `Body.identity`
    // can mimic an external crate path.
    for arg in ["core::OnlyLocal", "crate::core::num::Wrapping<u8>", "crate::core::in_fn::InFn"] {
        let fix = Capture::new(shadowing.as_bytes());
        let out = fix
            .command()
            .args(["--instantiate", &format!(r#"{{"path":"id_local","args":["{arg}"]}}"#)])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "shadowed {arg}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "shadowed {arg}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "shadowed {arg} must fail on external crate shadowing: {body}"
        );
        fix.assert_no_capture_artifacts();
    }
    assert_refuses(
        shadowing,
        &[],
        &[
            ("id_local", "core::num::Wrapping<u8>", ambiguous),
            // A path that also reads as an external crate's is never taken
            // as a `def_path_str` spelling.
            ("id_local", "core::in_fn::InFn", "could not be resolved"),
            // The crate-root module `core` is no type either.
            ("id_local", "core", "segment `core` names a module, not a struct"),
        ],
    );

    // A glob import supplies the crate-root reading too.
    let glob = "#![allow(dead_code, unused_imports)]\n\
        mod m { pub mod core { pub struct X; } }\n\
        use m::*;\n";
    assert_resolves(
        glob,
        &[
            ("core::X", "m::core::X"),
            ("core::mem::ManuallyDrop<u8>", "core::mem::manually_drop::ManuallyDrop<u8>"),
        ],
    );
}

/// A copy of the compiler sysroot whose target library directory also holds
/// crate `name`, compiled from `source`, so that a capture can load it with
/// `extern crate`.
fn sysroot_with_crate(directory: &Path, name: &str, source: &str) -> PathBuf {
    let real = sysroot();
    let target_lib = "lib/rustlib/x86_64-unknown-linux-gnu/lib";
    let copy = directory.join("sysroot");
    std::fs::create_dir_all(copy.join("bin")).unwrap();
    std::fs::create_dir_all(copy.join(target_lib)).unwrap();
    std::os::unix::fs::symlink(real.join("bin/rustc"), copy.join("bin/rustc")).unwrap();
    for (from, to) in
        [(real.join("lib"), copy.join("lib")), (real.join(target_lib), copy.join(target_lib))]
    {
        for entry in std::fs::read_dir(from).unwrap() {
            let entry = entry.unwrap();
            if entry.file_name() != "rustlib" {
                std::os::unix::fs::symlink(entry.path(), to.join(entry.file_name())).unwrap();
            }
        }
    }
    let crate_source = directory.join(format!("{name}.rs"));
    std::fs::write(&crate_source, source).unwrap();
    let output = Command::new(real.join("bin/rustc"))
        .arg("--edition=2021")
        .arg("--crate-type=rlib")
        .arg(format!("--crate-name={name}"))
        .arg("--target=x86_64-unknown-linux-gnu")
        .arg("-Awarnings")
        .arg("-o")
        .arg(copy.join(target_lib).join(format!("lib{name}.rlib")))
        .arg(&crate_source)
        .output()
        .unwrap();
    assert!(output.status.success(), "compile {name}: {}", stderr(&output));
    copy
}

#[test]
fn explicit_monomorphization_refuses_glob_ambiguity_in_external_crates() {
    // A name that glob imports make ambiguous in another crate's module is
    // missing from that module's children. It must still be refused as
    // ambiguous, rather than read as absent while the crate-root reading of
    // the same path resolves.
    let directory = tempfile::tempdir().unwrap();
    let sysroot = sysroot_with_crate(
        directory.path(),
        "dep",
        "pub mod a { pub struct Ambig; pub mod sub { pub struct Target; } }\n\
         pub mod b { pub struct Ambig; pub mod sub { pub struct Target; } }\n\
         pub use a::*;\n\
         pub use b::*;\n\
         pub mod clean { pub struct Unique; }\n",
    );
    let ambiguous_at = |seg: &str| format!("resolved ambiguously at segment `{seg}`");
    let refused = |source: &str, rows: &[(&str, String)]| {
        let requests: Vec<(&str, &str)> = rows.iter().map(|(arg, _)| ("id_local", *arg)).collect();
        let refusals = instantiate_in(&sysroot, source, &[], &requests)
            .expect_err("expected every request to be refused");
        assert_eq!(refusals.len(), rows.len(), "{refusals:?}");
        for (arg, expected) in rows {
            let request = format!("id_local<{arg}>");
            let (_, reason) = refusals
                .iter()
                .find(|(refused, _)| *refused == request)
                .unwrap_or_else(|| panic!("no refusal for `{request}`: {refusals:?}"));
            assert!(reason.contains(expected.as_str()), "`{request}`: got {reason:?}");
        }
    };

    // The external crate alone: its ambiguous names are refused as such, and
    // its unambiguous ones still resolve.
    let external_only = "#![allow(dead_code)]\n\
        extern crate dep as _;\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    refused(
        external_only,
        &[("dep::Ambig", ambiguous_at("Ambig")), ("dep::sub::Target", ambiguous_at("sub"))],
    );
    assert_eq!(
        instantiate_in(&sysroot, external_only, &[], &[("id_local", "dep::clean::Unique")]),
        Ok(vec!["rust-path-v1::id_local::<dep::clean::Unique>".to_owned()]),
    );

    // A crate-root module named like the crate resolves both paths uniquely,
    // but the crate-name reading is ambiguous, so the paths are refused.
    let with_local = "#![allow(dead_code)]\n\
        extern crate dep as _;\n\
        pub mod dep { pub struct Ambig; pub mod sub { pub struct Target; } }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    refused(
        with_local,
        &[("dep::Ambig", ambiguous_at("Ambig")), ("dep::sub::Target", ambiguous_at("sub"))],
    );
}

#[test]
fn explicit_monomorphization_refuses_type_namespace_names_of_other_kinds() {
    // A name that a module binds in the type namespace to anything other than
    // the kind of definition the walk wants is not absent: `rustc` would name
    // that binding there or reject the path. So neither a `def_path_str`
    // spelling nor the other reading of a leading segment may resolve the path
    // instead.
    let not_type = |what: &str| format!("names {what}, not a struct, enum, union, or type alias");
    let not_module = |what: &str| format!("names {what}, not a module");

    // `f::Local` spells the type declared in function `f`, but module `f`
    // binds `Local` to something else.
    for (binding, what) in [
        ("pub use core::primitive::u8 as Local;", "a builtin type"),
        ("pub trait Local {}", "a trait"),
        ("pub mod Local {}", "a module"),
    ] {
        let source = format!(
            "#![allow(dead_code, non_snake_case)]\n\
             pub mod f {{ {binding} }}\n\
             pub fn f() {{ pub struct Local; }}\n\
             pub fn id_local<T>() -> u8 {{ 0 }}\n"
        );
        let reason = not_type(what);
        assert_refuses(
            &source,
            &[],
            &[("id_local", "f::Local", &reason), ("id_local", "crate::f::Local", &reason)],
        );
    }

    // The crate-root reading of `core::cmp::Ordering` meets a binding of
    // another kind, so the external type is not taken instead.
    for (binding, what) in [
        ("pub use ::core::primitive::u8 as Ordering;", "a builtin type"),
        ("pub trait Ordering {}", "a trait"),
    ] {
        let source = format!(
            "#![allow(dead_code)]\n\
             pub mod core {{ pub mod cmp {{ {binding} }} }}\n\
             pub fn id_local<T>() -> u8 {{ 0 }}\n"
        );
        assert_refuses(&source, &[], &[("id_local", "core::cmp::Ordering", &not_type(what))]);
        assert_resolves(&source, &[("::core::cmp::Ordering", "core::cmp::Ordering")]);
    }

    // Before the last segment, only a module continues the path.
    let before_last = "#![allow(dead_code)]\n\
        pub mod m { pub use core::primitive::u8 as sub; pub enum E { V } }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    assert_refuses(
        before_last,
        &[],
        &[
            ("id_local", "m::sub::X", &not_module("a builtin type")),
            ("id_local", "m::E::V", &not_module("an enum")),
        ],
    );

    // The same holds in another crate's module.
    let directory = tempfile::tempdir().unwrap();
    let sysroot = sysroot_with_crate(
        directory.path(),
        "dep",
        "pub use core::primitive::u8 as Prim;\npub trait Tr {}\n",
    );
    let with_local = "#![allow(dead_code)]\n\
        extern crate dep as _;\n\
        pub mod dep { pub struct Prim; pub struct Tr; }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    let refusals = instantiate_in(
        &sysroot,
        with_local,
        &[],
        &[("id_local", "dep::Prim"), ("id_local", "dep::Tr")],
    )
    .expect_err("expected both requests to be refused");
    assert_eq!(refusals.len(), 2, "{refusals:?}");
    for (request, what) in
        [("id_local<dep::Prim>", "a builtin type"), ("id_local<dep::Tr>", "a trait")]
    {
        let (_, reason) = refusals
            .iter()
            .find(|(refused, _)| refused == request)
            .unwrap_or_else(|| panic!("no refusal for `{request}`: {refusals:?}"));
        assert!(reason.contains(&not_type(what)), "`{request}`: got {reason:?}");
    }
}

#[test]
fn tarjan_scc_sharding_partitions_cyclic_calls_and_verifies_plan() {
    let mut source = String::from(
        "pub fn leaf_00() -> ! { loop {} }\n\
         pub fn cycle_a(x: u64) -> ! { if x == 0 { loop {} } else { cycle_b(x) } }\n\
         pub fn cycle_b(x: u64) -> ! { cycle_a(x) }\n\
         pub fn top_caller(sel: u64) -> u64 {\n\
             match sel {\n\
                 0 => leaf_00(),\n\
                 1 => leaf_01(1),\n\
                 2 => leaf_02(2),\n\
                 3 => leaf_03(3),\n\
                 4 => leaf_04(4),\n\
                 5 => leaf_05(5),\n\
                 _ => 0,\n\
             }\n\
         }\n",
    );
    for idx in 1..=20usize {
        let _ = writeln!(source, "pub fn leaf_{idx:02}(_x: u64) -> ! {{ loop {{}} }}");
    }
    let fixture = Capture::new(source.as_bytes());
    let output = fixture
        .command()
        .arg("--scope=crate")
        .arg("--shard-min-bodies=4")
        .arg("--shard-max-bodies=4")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "expected cyclic sharded capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let out_status = status(&output);
    assert_eq!(out_status["status"], "captured");
    assert!(out_status["shard_count"].as_u64().unwrap() >= 2, "{out_status}");

    let shards_manifest: serde_json::Value =
        serde_json::from_slice(&std::fs::read(fixture.output.join("capture_shards.json")).unwrap())
            .unwrap();
    assert_eq!(shards_manifest["schema_version"], 1);
    assert_eq!(shards_manifest["total_bodies"], 24);
    assert!(shards_manifest["cyclic_sccs"].as_u64().unwrap() >= 1, "{shards_manifest}");
    let shards = shards_manifest["shards"].as_array().unwrap();
    let cycle_shard = shards
        .iter()
        .find(|s| {
            let ids = s["identities"].as_array().unwrap();
            ids.iter().any(|v| v.as_str().unwrap().ends_with("::cycle_a"))
        })
        .expect("cycle_a shard must exist");
    let cycle_ids = cycle_shard["identities"].as_array().unwrap();
    assert!(
        cycle_ids.iter().any(|v| v.as_str().unwrap().ends_with("::cycle_b")),
        "mutually recursive cycle_a/cycle_b must share one shard: {cycle_shard}"
    );
    assert_eq!(cycle_shard["has_cycle"], true, "{cycle_shard}");

    let leaf_shard_idx = shards
        .iter()
        .find(|s| {
            s["identities"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v.as_str().unwrap().ends_with("::leaf_00"))
        })
        .unwrap()["shard_idx"]
        .as_u64()
        .unwrap();
    let caller_shard = shards
        .iter()
        .find(|s| {
            s["identities"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v.as_str().unwrap().ends_with("::top_caller"))
        })
        .unwrap();
    let caller_idx = caller_shard["shard_idx"].as_u64().unwrap();
    assert!(
        leaf_shard_idx <= caller_idx,
        "callee shard {leaf_shard_idx} must precede or equal caller shard {caller_idx}"
    );
    let callees: Vec<u64> = caller_shard["callee_shards"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    assert!(
        !callees.is_empty(),
        "top_caller calls 6 leaves with shard_max_bodies=4, so at least one callee shard must be strictly earlier: {caller_shard}"
    );
    if leaf_shard_idx < caller_idx {
        assert!(callees.contains(&leaf_shard_idx), "{caller_shard}");
    }

    let captured_lean = fixture.output.join("Captured.lean");
    let captured_src = std::fs::read_to_string(&captured_lean).unwrap();
    assert!(
        captured_src.contains("def body_0 : Trusted.MirAst.Body :="),
        "sharded Captured.lean must retain body_<global_idx> aliases for monolithic roots"
    );
    compile_captured_lean_if_trusted_sources_present(&captured_lean);

    // Construct nominal ShardPlan matching `shards_manifest` and check both
    // acceptance and mismatch rejection under `--verify-shard-plan`.
    let plan_entries: Vec<serde_json::Value> = shards
        .iter()
        .map(|s| {
            serde_json::json!({
                "shard_idx": s["shard_idx"],
                "capture_module": s["capture_module"],
                "proof_module": s["proof_module"],
                "num_bodies": s["num_bodies"],
                "has_cycle": s["has_cycle"],
                "oversized_scc": s["oversized_scc"],
                "callee_shards": s["callee_shards"],
                "global_def_id_range": s["global_def_id_range"],
                "identities": s["identities"],
            })
        })
        .collect();
    let plan = serde_json::json!({
        "schema_version": 1,
        "sharded": true,
        "scope": "crate",
        "shard_min_bodies": 4,
        "shard_max_bodies": 4,
        "shard_max_ast_nodes": 2500,
        "total_bodies": 24,
        "total_shards": shards.len(),
        "id_tree_sha256": shards_manifest["id_tree_sha256"],
        "shards": plan_entries,
    });
    let plan_dir = tempfile::tempdir().unwrap();
    let good_plan = plan_dir.path().join("good.json");
    std::fs::write(&good_plan, serde_json::to_vec_pretty(&plan).unwrap()).unwrap();
    let good_fixture = Capture::new(source.as_bytes());
    let good_out = good_fixture
        .command()
        .arg("--scope=crate")
        .arg("--shard-min-bodies=4")
        .arg("--shard-max-bodies=4")
        .arg("--verify-shard-plan")
        .arg(&good_plan)
        .output()
        .unwrap();
    assert!(
        good_out.status.success(),
        "matching --verify-shard-plan must pass:\n{}\n{}",
        stdout(&good_out),
        stderr(&good_out)
    );

    let mut bad_plan_val = plan;
    bad_plan_val["total_bodies"] = serde_json::json!(25);
    let bad_plan = plan_dir.path().join("bad.json");
    std::fs::write(&bad_plan, serde_json::to_vec_pretty(&bad_plan_val).unwrap()).unwrap();
    let bad_fixture = Capture::new(source.as_bytes());
    let bad_out = bad_fixture
        .command()
        .arg("--scope=crate")
        .arg("--shard-min-bodies=4")
        .arg("--shard-max-bodies=4")
        .arg("--verify-shard-plan")
        .arg(&bad_plan)
        .output()
        .unwrap();
    assert!(!bad_out.status.success(), "drifted --verify-shard-plan must fail");
    let bad_combined = format!("{}{}", stdout(&bad_out), stderr(&bad_out));
    assert!(bad_combined.contains("drifted from captured crate topology"), "{bad_combined}");
    bad_fixture.assert_no_capture_artifacts();
}

#[test]
fn tarjan_scc_sharding_preserves_lifetime_generic_method_and_trait_impl_edges() {
    // Inherent and trait methods on a lifetime-generic type capture with named
    // lifetime `item_identity` (`Wrap::<'a>::step_b`,
    // `<Wrap<'a> as MyMarker>::mark`). Verify callee resolution matches those
    // identities rather than erased `'_` instance strings, keeping mutual
    // recursion in one cyclic shard and ordering the trait callee shard first.
    let source = b"\
        pub struct Wrap<'a>(core::marker::PhantomData<&'a ()>);\n\
        pub trait MyMarker {\n\
            fn mark(x: u64) -> !;\n\
        }\n\
        impl<'a> MyMarker for Wrap<'a> {\n\
            fn mark(_x: u64) -> ! { loop {} }\n\
        }\n\
        impl<'a> Wrap<'a> {\n\
            pub fn step_a(x: u64) -> ! {\n\
                if x == 0 { <Self as MyMarker>::mark(x) } else { Self::step_b(x) }\n\
            }\n\
            pub fn step_b(x: u64) -> ! { Self::step_a(x) }\n\
        }\n\
        pub fn pad_0() -> ! { loop {} }\n\
        pub fn pad_1() -> ! { loop {} }\n";
    let fixture = Capture::new(source);
    let output = fixture
        .command()
        .args([
            "--select=Wrap::<'a>::step_a",
            "--select=Wrap::<'a>::step_b",
            "--select=<Wrap<'a> as MyMarker>::mark",
            "--select=pad_0",
            "--select=pad_1",
            "--shard-min-bodies=2",
            "--shard-max-bodies=2",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "expected lifetime-generic sharded capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let shards_manifest: serde_json::Value =
        serde_json::from_slice(&std::fs::read(fixture.output.join("capture_shards.json")).unwrap())
            .unwrap();
    assert_eq!(shards_manifest["total_bodies"], 5, "{shards_manifest}");
    assert_eq!(shards_manifest["cyclic_sccs"], 1, "{shards_manifest}");
    let shards = shards_manifest["shards"].as_array().unwrap();
    let find_shard = |suffix: &str| {
        shards
            .iter()
            .find(|s| {
                s["identities"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|v| v.as_str().unwrap().ends_with(suffix))
            })
            .unwrap_or_else(|| panic!("missing shard for {suffix}: {shards_manifest}"))
    };
    let step_a_shard = find_shard("::step_a");
    let step_b_shard = find_shard("::step_b");
    let mark_shard = find_shard("::mark");
    assert_eq!(
        step_a_shard["shard_idx"], step_b_shard["shard_idx"],
        "lifetime-generic cycle step_a <-> step_b must share one shard: {shards_manifest}"
    );
    assert_eq!(step_a_shard["has_cycle"], true, "{step_a_shard}");
    let mark_idx = mark_shard["shard_idx"].as_u64().unwrap();
    let cycle_idx = step_a_shard["shard_idx"].as_u64().unwrap();
    assert!(
        mark_idx < cycle_idx,
        "trait impl callee mark (shard {mark_idx}) must strictly precede full 2-body cycle shard \
         {cycle_idx}: {shards_manifest}"
    );
    let cycle_callees: Vec<u64> = step_a_shard["callee_shards"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    assert!(
        cycle_callees.contains(&mark_idx),
        "cycle shard must record trait impl callee shard {mark_idx} in callee_shards: {step_a_shard}"
    );
}

/// The provided `PartialEq::ne` lowers to `CallNe` on the impl's `eq`, an edge
/// that the call operand alone does not name. Sharding must still see it: a
/// `ne` <-> `eq` cycle stays in one shard, and a `ne` caller lands in a later
/// shard than the `eq` it negates, recording it in `callee_shards`.
#[test]
fn sharded_capture_follows_call_ne_edges() {
    let source = b"\
        pub struct Node { pub v: u8 }\n\
        impl PartialEq for Node {\n\
            fn eq(&self, other: &Self) -> bool { check_ne(self, other) }\n\
        }\n\
        pub fn check_ne(a: &Node, b: &Node) -> bool { *a != *b }\n\
        pub struct Zzz { pub v: u8 }\n\
        impl PartialEq for Zzz {\n\
            fn eq(&self, other: &Self) -> bool { self.v == other.v }\n\
        }\n\
        pub fn aaa_check(a: &Zzz, b: &Zzz) -> bool { *a != *b }\n\
        pub fn pad_0() -> u8 { 0 }\n\
        pub fn pad_1() -> u8 { 1 }\n";
    let fixture = Capture::new(source);
    let output = fixture
        .command()
        .args(["--scope=crate", "--shard-min-bodies=2", "--shard-max-bodies=1"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "expected sharded CallNe capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let shards_manifest: serde_json::Value =
        serde_json::from_slice(&std::fs::read(fixture.output.join("capture_shards.json")).unwrap())
            .unwrap();
    assert_eq!(shards_manifest["cyclic_sccs"], 1, "{shards_manifest}");
    let shards = shards_manifest["shards"].as_array().unwrap();
    let find_shard = |pred: &dyn Fn(&str) -> bool, what: &str| {
        shards
            .iter()
            .find(|s| s["identities"].as_array().unwrap().iter().any(|v| pred(v.as_str().unwrap())))
            .unwrap_or_else(|| panic!("missing shard for {what}: {shards_manifest}"))
    };
    let node_eq = find_shard(&|id| id.contains("Node") && id.ends_with("::eq"), "Node::eq");
    let check_ne = find_shard(&|id| id.ends_with("::check_ne"), "check_ne");
    assert_eq!(
        node_eq["shard_idx"], check_ne["shard_idx"],
        "the check_ne <-> Node::eq cycle must share one shard: {shards_manifest}"
    );
    assert_eq!(check_ne["has_cycle"], true, "{check_ne}");
    let zzz_eq = find_shard(&|id| id.contains("Zzz") && id.ends_with("::eq"), "Zzz::eq");
    let aaa_check = find_shard(&|id| id.ends_with("::aaa_check"), "aaa_check");
    let zzz_idx = zzz_eq["shard_idx"].as_u64().unwrap();
    assert!(
        zzz_idx < aaa_check["shard_idx"].as_u64().unwrap(),
        "Zzz::eq must precede its CallNe caller: {shards_manifest}"
    );
    assert!(
        aaa_check["callee_shards"].as_array().unwrap().iter().any(|v| v.as_u64() == Some(zzz_idx)),
        "aaa_check must record Zzz::eq's shard: {shards_manifest}"
    );
}

/// Sharding (more than `shard_min_bodies = 20` bodies) reorders
/// `program.bodies`, and `CallNe::eq_callee` must follow its `eq` body. Here 18
/// `fake_caller_*` helpers push the crate to 21 bodies, and the reorder moves
/// `<Tag as AaaFake>::fake_eq`, which has the same signature as `Tag::eq` but
/// returns `false`, into the slot `Tag::eq` had before. A stale `eq_callee`
/// therefore still type-checks and would make `Tag::A != Tag::A` evaluate to
/// `true`.
#[test]
fn profile_v2_sharded_capture_keeps_call_ne_bound_to_partial_eq_eq() {
    let mut src = String::from(
        "pub enum Tag { A, B }\n\
         impl PartialEq for Tag {\n\
         \x20   fn eq(&self, other: &Self) -> bool {\n\
         \x20       match (self, other) { (Tag::A, Tag::A) | (Tag::B, Tag::B) => true, _ => false }\n\
         \x20   }\n\
         }\n\
         pub trait AaaFake { fn fake_eq(&self, other: &Self) -> bool; }\n\
         impl AaaFake for Tag { fn fake_eq(&self, _: &Self) -> bool { false } }\n\
         pub fn tag_ne(x: Tag, y: Tag) -> bool { x != y }\n",
    );
    for i in 0..18 {
        let _ = writeln!(
            src,
            "pub fn fake_caller_{i:02}(x: &Tag, y: &Tag) -> bool {{ \
             <Tag as AaaFake>::fake_eq(x, y) }}"
        );
    }
    let cap = Capture::new(src.as_bytes());
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "sharded witness capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let shards: Value = serde_json::from_slice(
        &std::fs::read(cap.output.join("capture_shards.json")).expect("sharded capture"),
    )
    .unwrap();
    assert_eq!(shards["total_bodies"], 21, "{shards}");
    let manifest = cap.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies.len(), 21, "{manifest}");
    let index_of = |identity: &str| {
        bodies
            .iter()
            .position(|b| b["identity"] == identity)
            .unwrap_or_else(|| panic!("missing body {identity} in {manifest}"))
    };
    let eq_index = index_of("rust-path-v1::<Tag as core::cmp::PartialEq>::eq");
    let fake_eq_index = index_of("rust-path-v1::<Tag as AaaFake>::fake_eq");
    let call_targets = |identity: &str, kind: &str, field: &str| -> Vec<u64> {
        bodies[index_of(identity)]["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|block| block["terminator"]["kind"] == kind)
            .map(|block| block["terminator"][field].as_u64().unwrap())
            .collect()
    };
    assert_eq!(
        call_targets("rust-path-v1::tag_ne", "call_ne", "eq_callee"),
        [eq_index as u64],
        "{manifest}"
    );
    for i in 0..18 {
        assert_eq!(
            call_targets(&format!("rust-path-v1::fake_caller_{i:02}"), "call", "callee"),
            [fake_eq_index as u64],
            "{manifest}"
        );
    }
}

/// A crate with more than 20 bodies is sharded, which renumbers its bodies
/// callee-first. The `callVia` of `x == y` on `&Tag` must still name
/// `<Tag as PartialEq>::eq` afterwards, not whatever body takes its old slot
/// (here one of the `fake_eq` callers, which return `false`), and `eq` must
/// come first even for a caller whose identity sorts before it.
#[test]
fn profile_v2_sharding_keeps_call_via_bound_to_its_callee() {
    let mut src = String::from(
        "pub enum Tag { A, B }\n\
         impl PartialEq for Tag {\n\
             fn eq(&self, other: &Self) -> bool {\n\
                 match (self, other) { (Tag::A, Tag::A) | (Tag::B, Tag::B) => true, _ => false }\n\
             }\n\
         }\n\
         pub trait AaaFake { fn fake_eq(&self, other: &Self) -> bool; }\n\
         impl AaaFake for Tag { fn fake_eq(&self, _: &Self) -> bool { false } }\n\
         pub fn tag_eq(x: &Tag, y: &Tag) -> bool { x == y }\n\
         pub struct Aaa;\n\
         pub trait AaaCaller { fn call(x: &Tag, y: &Tag) -> bool; }\n\
         impl AaaCaller for Aaa { fn call(x: &Tag, y: &Tag) -> bool { x == y } }\n",
    );
    for i in 0..24 {
        src.push_str(&format!(
            "pub fn fake_caller_{i:02}(x: &Tag, y: &Tag) -> bool {{ <Tag as AaaFake>::fake_eq(x, y) }}\n"
        ));
    }
    let cap = Capture::new(src.as_bytes());
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "capture should succeed:\n{}\n{}", stdout(&out), stderr(&out));
    assert!(cap.output.join("Captured").is_dir(), "expected a sharded capture");
    let manifest = cap.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert!(bodies.len() > 20, "{}", bodies.len());
    let index_of = |identity: &str| {
        bodies
            .iter()
            .position(|body| body["identity"] == identity)
            .unwrap_or_else(|| panic!("missing body {identity}"))
    };
    let eq = index_of("rust-path-v1::<Tag as core::cmp::PartialEq>::eq");
    for identity in ["rust-path-v1::tag_eq", "rust-path-v1::<Aaa as AaaCaller>::call"] {
        let caller_index = index_of(identity);
        assert!(eq < caller_index, "{identity}: {eq} >= {caller_index}");
        let caller = &bodies[caller_index];
        let call = caller["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .map(|block| &block["terminator"])
            .find(|t| t["kind"] == "call_via")
            .unwrap_or_else(|| panic!("no call_via in {caller}"));
        assert_eq!(call["callee"], eq, "{caller}");
    }
}

/// A call from a captured body to a generic crate-local function with
/// concrete arguments is captured as a call to that monomorphic instance,
/// transitively: each distinct instance is its own body with an identity that
/// names its arguments, and a trait's provided generic method runs as the
/// instance the call resolves to.
#[test]
fn profile_v2_captures_called_generic_instances() {
    let fixture = Capture::new(
        b"fn helper<T: Copy>(x: T) -> T { x }\n\
          fn twice<T: Copy>(x: T) -> (T, T) { (helper(x), helper(x)) }\n\
          pub trait V<C> {\n\
              fn op(&mut self, c: &mut C) -> u32;\n\
              fn visit(&mut self, c: &mut C) -> u32 { self.op(c) + 1 }\n\
          }\n\
          pub struct S { pub x: u32 }\n\
          pub struct Ctx { pub y: u32 }\n\
          impl V<Ctx> for S { fn op(&mut self, c: &mut Ctx) -> u32 { self.x + c.y } }\n\
          pub fn selected(a: u32, b: u8) -> u32 { twice(a).0 + helper(b) as u32 }\n\
          pub fn run(s: &mut S, c: &mut Ctx) -> u32 { s.visit(c) }\n",
    );
    // Crate scope still refuses the generic functions themselves, which have
    // no single instantiation to verify, so select the non-generic roots.
    let out = fixture
        .command()
        .args(["--select=selected", "--select=run", "--panic=abort"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let identities: Vec<&str> = manifest["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["identity"].as_str().unwrap())
        .collect();
    for expected in [
        "rust-path-v1::helper::<u32>",
        "rust-path-v1::helper::<u8>",
        "rust-path-v1::twice::<u32>",
        "rust-path-v1::<S as V<Ctx>>::visit",
    ] {
        assert_eq!(
            identities.iter().filter(|id| **id == expected).count(),
            1,
            "{expected}: {identities:?}"
        );
    }
    // Generic functions themselves are never bodies.
    assert!(!identities.contains(&"rust-path-v1::helper"), "{identities:?}");
}

/// A callee whose only generic parameters are lifetimes, without bounds, is
/// captured once as its own definition, as crate scope selects it: a call to
/// it is not a separate instance with the same identity, and a method of an
/// `impl<'a>` block is not split into a second `'static` body.
#[test]
fn profile_v2_captures_lifetime_only_callees_by_definition() {
    for args in [vec!["--scope=crate"], vec!["--select=caller", "--select=zero", "--select=via"]] {
        let fixture = Capture::new(
            b"pub fn zero<'a>() -> u32 { 0 }\n\
              pub fn caller() -> u32 { zero() }\n\
              pub struct S { pub x: u32 }\n\
              pub trait View { fn get(self) -> u32; }\n\
              impl<'a> View for &'a S { fn get(self) -> u32 { self.x } }\n\
              pub fn via(s: &S) -> u32 { s.get() }\n",
        );
        let out = fixture.command().args(&args).arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{args:?}\n{}\n{}", stdout(&out), stderr(&out));
        let manifest = fixture.manifest();
        let identities: Vec<&str> = manifest["program"]["bodies"]
            .as_array()
            .unwrap()
            .iter()
            .map(|b| b["identity"].as_str().unwrap())
            .collect();
        assert_eq!(
            identities.iter().filter(|id| **id == "rust-path-v1::zero").count(),
            1,
            "{args:?}: {identities:?}"
        );
        let gets: Vec<&&str> = identities.iter().filter(|id| id.ends_with("::get")).collect();
        assert_eq!(gets.len(), 1, "{args:?}: {identities:?}");
        assert!(!gets[0].contains("'static"), "{args:?}: {identities:?}");
    }
}

/// Calls of generic functions fail closed past the instantiation bounds and
/// when a `#[track_caller]` generic callee observes `Location::caller()`,
/// while admitting a pure `#[track_caller]` generic callee.
#[test]
fn profile_v2_refuses_unbounded_or_track_caller_generic_instances() {
    let tracked_ok = Capture::new(
        b"#[track_caller]\nfn g<T: Copy>(x: T) -> T { x }\n\
          pub fn selected(a: u32) -> u32 { g(a) }\n",
    );
    let tracked_out = tracked_ok.selected_command().output().unwrap();
    assert!(tracked_out.status.success(), "{tracked_out:?}");

    let mut deep = String::new();
    for i in 0..34 {
        let _ = writeln!(deep, "fn a{i}<T: Copy>(x: T) -> T {{ a{}(x) }}", i + 1);
    }
    deep.push_str("fn a34<T: Copy>(x: T) -> T { x }\npub fn selected(x: u8) -> u8 { a0(x) }\n");
    let mut many =
        String::from("fn id<const N: usize>() -> usize { N }\npub fn selected() -> usize {\n");
    many.push_str("    let mut s = 0;\n");
    for i in 0..513 {
        let _ = writeln!(many, "    s ^= id::<{i}>();");
    }
    many.push_str("    s\n}\n");
    for (name, source, needle) in [
        ("depth", deep, "instantiation depth exceeds 32"),
        ("count", many, "more than 512 generic-function instances"),
        (
            "track-caller-location",
            "#[track_caller]\nfn g<T: Copy>(x: T) -> T {\n\
                 let _ = core::panic::Location::caller();\n\
                 x\n\
             }\n\
             pub fn selected(a: u32) -> u32 { g(a) }\n"
                .to_string(),
            "Location",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// Sharding sees a call of a generic function as an edge to the instance's
/// body, so a caller and the instance it calls land in callee-first order
/// across shards.
#[test]
fn sharding_orders_generic_instance_callees_first() {
    let fixture = Capture::new(
        b"fn helper<T: Copy>(x: T) -> T { x }\n\
          pub fn top(a: u64) -> u64 { helper(a) + mid(a) }\n\
          pub fn mid(a: u64) -> u64 { helper(a as u8) as u64 }\n",
    );
    let output = fixture
        .command()
        .args(["--select=top", "--shard-min-bodies=2", "--shard-max-bodies=2"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{}\n{}", stdout(&output), stderr(&output));
    let shards_manifest: serde_json::Value =
        serde_json::from_slice(&std::fs::read(fixture.output.join("capture_shards.json")).unwrap())
            .unwrap();
    let shards = shards_manifest["shards"].as_array().unwrap();
    assert!(shards.len() >= 2, "{shards_manifest}");
    let shard_of = |suffix: &str| {
        shards
            .iter()
            .position(|s| {
                s["identities"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|v| v.as_str().unwrap().ends_with(suffix))
            })
            .unwrap_or_else(|| panic!("missing {suffix}: {shards_manifest}"))
    };
    assert!(shard_of("::helper::<u64>") <= shard_of("::top"), "{shards_manifest}");
    assert!(shard_of("::helper::<u8>") <= shard_of("::mid"), "{shards_manifest}");
    assert!(shard_of("::mid") <= shard_of("::top"), "{shards_manifest}");
}

/// Concrete generic-impl dispatch for `CallNe` (`a != b`) and `CallVia`
/// (`&a == &b`, `&a != &b`, `a < b`, `Box::new(w).clone()`): captures each
/// monomorphic impl instance once, binds terminators to those instance body
/// indices, orders callee shards first under sharding, admits pure
/// `#[track_caller]` generic impl methods, and fails closed when a
/// `#[track_caller]` generic impl observes `Location::caller()` or when a
/// generic instantiation violates its bounds.
#[test]
fn profile_v2_captures_generic_impl_call_ne_call_via_and_refuses_bad_instances() {
    let source = b"\
        extern crate alloc;\n\
        use alloc::boxed::Box;\n\
        use core::cmp::Ordering;\n\
        pub trait Key { fn key(&self) -> u32; }\n\
        impl Key for u32 { fn key(&self) -> u32 { *self } }\n\
        impl Key for u16 { fn key(&self) -> u32 { *self as u32 } }\n\
        pub struct Wrap<T>(pub T);\n\
        impl<T: Key> PartialEq for Wrap<T> {\n\
            #[track_caller]\n\
            fn eq(&self, other: &Self) -> bool { self.0.key() == other.0.key() }\n\
        }\n\
        impl<T: Key> PartialOrd for Wrap<T> {\n\
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {\n\
                let (a, b) = (self.0.key(), other.0.key());\n\
                if a < b { Some(Ordering::Less) }\n\
                else if a == b { Some(Ordering::Equal) }\n\
                else { Some(Ordering::Greater) }\n\
            }\n\
        }\n\
        impl<T: Clone> Clone for Wrap<T> {\n\
            fn clone(&self) -> Self { Self(self.0.clone()) }\n\
        }\n\
        pub fn generic_ne(a: Wrap<u32>, b: Wrap<u32>) -> bool { a != b }\n\
        pub fn generic_ref_eq(a: &Wrap<u32>, b: &Wrap<u32>) -> bool { a == b && a != b }\n\
        pub fn generic_ord(a: Wrap<u16>, b: Wrap<u16>) -> bool { a < b }\n\
        pub fn generic_box_clone(x: u32) -> u32 {\n\
            let b = Box::new(Wrap(x));\n\
            let c = b.clone();\n\
            let r: &Wrap<u32> = &*c;\n\
            r.0\n\
        }\n";
    let fixture = Capture::new(source);
    let out = fixture
        .command()
        .args([
            "--select=generic_ne",
            "--select=generic_ref_eq",
            "--select=generic_ord",
            "--select=generic_box_clone",
            "--panic=abort",
            "--shard-min-bodies=2",
            "--shard-max-bodies=2",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let identities: Vec<&str> = bodies.iter().map(|b| b["identity"].as_str().unwrap()).collect();
    for expected in [
        "rust-path-v1::<Wrap<u32> as core::cmp::PartialEq>::eq",
        "rust-path-v1::<Wrap<u16> as core::cmp::PartialOrd>::partial_cmp",
        "rust-path-v1::<Wrap<u32> as core::clone::Clone>::clone",
    ] {
        assert_eq!(
            identities.iter().filter(|id| **id == expected).count(),
            1,
            "missing or duplicate {expected} in {identities:?}"
        );
    }
    let idx_of = |id: &str| {
        bodies
            .iter()
            .position(|b| b["identity"].as_str() == Some(id))
            .unwrap_or_else(|| panic!("missing body {id} in {identities:?}"))
    };
    let eq_u32_idx = idx_of("rust-path-v1::<Wrap<u32> as core::cmp::PartialEq>::eq") as u64;
    let pcmp_u16_idx =
        idx_of("rust-path-v1::<Wrap<u16> as core::cmp::PartialOrd>::partial_cmp") as u64;
    let clone_u32_idx = idx_of("rust-path-v1::<Wrap<u32> as core::clone::Clone>::clone") as u64;
    let has_term = |fn_id: &str, kind: &str, field: &str, target: u64| {
        bodies[idx_of(fn_id)]["blocks"].as_array().unwrap().iter().any(|blk| {
            blk["terminator"]["kind"] == kind && blk["terminator"][field].as_u64() == Some(target)
        })
    };
    assert!(has_term("rust-path-v1::generic_ne", "call_ne", "eq_callee", eq_u32_idx));
    assert!(has_term("rust-path-v1::generic_ref_eq", "call_via", "callee", eq_u32_idx));
    assert!(has_term("rust-path-v1::generic_ord", "call_via", "callee", pcmp_u16_idx));
    assert!(has_term("rust-path-v1::generic_box_clone", "call_via", "callee", clone_u32_idx));

    // Sharding must place monomorphic `CallNe`/`CallVia` instances before
    // or alongside their callers.
    let shards_manifest: Value =
        serde_json::from_slice(&std::fs::read(fixture.output.join("capture_shards.json")).unwrap())
            .unwrap();
    let shards = shards_manifest["shards"].as_array().unwrap();
    let shard_of = |id: &str| {
        shards
            .iter()
            .position(|s| {
                s["identities"].as_array().unwrap().iter().any(|v| v.as_str() == Some(id))
            })
            .unwrap_or_else(|| panic!("missing shard for {id}: {shards_manifest}"))
    };
    assert!(
        shard_of("rust-path-v1::<Wrap<u32> as core::cmp::PartialEq>::eq")
            <= shard_of("rust-path-v1::generic_ne"),
        "{shards_manifest}"
    );
    assert!(
        shard_of("rust-path-v1::<Wrap<u32> as core::cmp::PartialEq>::eq")
            <= shard_of("rust-path-v1::generic_ref_eq"),
        "{shards_manifest}"
    );
    assert!(
        shard_of("rust-path-v1::<Wrap<u16> as core::cmp::PartialOrd>::partial_cmp")
            <= shard_of("rust-path-v1::generic_ord"),
        "{shards_manifest}"
    );
    assert!(
        shard_of("rust-path-v1::<Wrap<u32> as core::clone::Clone>::clone")
            <= shard_of("rust-path-v1::generic_box_clone"),
        "{shards_manifest}"
    );

    // Negative: `#[track_caller]` generic impl calling `Location::caller()`
    // through `CallNe`, `RefPartialEq`, `PartialOrd`, or `BoxClone` fails
    // closed.
    let tc_location_cases: &[(&str, &str)] = &[
        (
            "call_ne_track_caller_location",
            "pub trait Key { fn key(&self) -> u32; }\n\
             impl Key for u32 { fn key(&self) -> u32 { *self } }\n\
             pub struct Wrap<T>(pub T);\n\
             impl<T: Key> PartialEq for Wrap<T> {\n\
                 #[track_caller]\n\
                 fn eq(&self, other: &Self) -> bool {\n\
                     let _ = core::panic::Location::caller();\n\
                     self.0.key() == other.0.key()\n\
                 }\n\
             }\n\
             pub fn selected(a: Wrap<u32>, b: Wrap<u32>) -> bool { a != b }\n",
        ),
        (
            "box_clone_track_caller_location",
            "extern crate alloc;\n\
             use alloc::boxed::Box;\n\
             pub struct Wrap<T>(pub T);\n\
             impl<T: Clone> Clone for Wrap<T> {\n\
                 #[track_caller]\n\
                 fn clone(&self) -> Self {\n\
                     let _ = core::panic::Location::caller();\n\
                     Self(self.0.clone())\n\
                 }\n\
             }\n\
             pub fn selected(x: u32) -> u32 {\n\
                 let b = Box::new(Wrap(x));\n\
                 let c = b.clone();\n\
                 let r: &Wrap<u32> = &*c;\n\
                 r.0\n\
             }\n",
        ),
    ];
    for (name, src) in tc_location_cases {
        let cap = Capture::new(src.as_bytes());
        let out = cap.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains("Location"), "{name}: {failure}");
        cap.assert_no_capture_artifacts();
    }

    // Negative: explicit instantiation of a generic caller using `CallNe` /
    // `CallVia` with a type that fails the impl's trait bound fails closed.
    let bound_src = b"\
        pub trait Key { fn key(&self) -> u32; }\n\
        impl Key for u32 { fn key(&self) -> u32 { *self } }\n\
        pub struct NoKey(pub u32);\n\
        pub struct Wrap<T>(pub T);\n\
        impl<T: Key> PartialEq for Wrap<T> {\n\
            fn eq(&self, other: &Self) -> bool { self.0.key() == other.0.key() }\n\
        }\n\
        pub fn cmp_ne<T: Key>(a: Wrap<T>, b: Wrap<T>) -> bool { a != b }\n";
    let cap = Capture::new(bound_src);
    let out = cap
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"cmp_ne","args":["NoKey"]}"#)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "unsatisfied bound: {out:?}");
    let failure = status(&out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("trait or well-formedness predicates unsatisfied"),
        "{failure}"
    );
    cap.assert_no_capture_artifacts();
}
