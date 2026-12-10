// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture of crate-local generic structs and enums instantiated with
//! concrete type arguments (such as `zerocopy`'s `SizeInfo<usize>`), each
//! keyed by its whole instantiation, and the instantiations capture refuses.

// The typed capture profile requires the x86-64 Linux standard library.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::path::PathBuf;
use std::process::{Command, Output};

use serde_json::Value;
use sha2::{Digest, Sha256};

struct Capture {
    directory: tempfile::TempDir,
    source: PathBuf,
    output: PathBuf,
}

impl Capture {
    fn new(source: &str) -> Self {
        let directory = tempfile::tempdir().expect("create capture fixture");
        let source_path = directory.path().join("input.rs");
        std::fs::write(&source_path, source).expect("write capture fixture");
        let output = directory.path().join("output");
        Self { directory, source: source_path, output }
    }

    fn run(&self, scope: &str) -> Output {
        let sysroot =
            anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot");
        Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .current_dir(self.directory.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&self.source)
            .arg("--crate-name=session")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--panic=abort")
            .arg("--out-dir")
            .arg(&self.output)
            .arg("--sysroot")
            .arg(sysroot)
            .arg("--source-file")
            .arg(&self.source)
            .arg(scope)
            .output()
            .expect("run anneal-rustc-capture")
    }

    fn manifest(&self) -> Value {
        serde_json::from_slice(
            &std::fs::read(self.output.join("capture.json")).expect("read capture manifest"),
        )
        .expect("parse capture manifest")
    }
}

/// The `u32` key that capture derives from a pre-hash identity string.
fn key_id(key: &str) -> u64 {
    let digest = Sha256::digest(key.as_bytes());
    u64::from(u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]]))
}

fn local_tys(manifest: &Value, name: &str) -> Vec<Value> {
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let body = bodies
        .iter()
        .find(|b| b["identity"].as_str().unwrap().ends_with(name))
        .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
    body["local_tys"].as_array().unwrap().clone()
}

/// Two instantiations of one generic enum (and of the generic struct in its
/// payload) capture in one program with distinct ids, each derived from the
/// whole instantiation key, with layouts read from `rustc`.
#[test]
fn captures_distinct_instantiations_of_generic_local_adts() {
    let fixture = Capture::new(
        "pub struct Tail<E> { pub offset: usize, pub elem: E }\n\
         pub enum Info<E> { Sized { size: usize }, Slice(Tail<E>) }\n\
         pub fn wide(i: &Info<usize>) -> usize {\n\
             match i { Info::Sized { size } => *size, Info::Slice(t) => t.elem }\n\
         }\n\
         pub fn narrow(x: u8) -> Info<u8> {\n\
             if x > 3 { Info::Slice(Tail { offset: 1, elem: x }) } else { Info::Sized { size: 2 } }\n\
         }\n\
         pub fn selected(x: u8, i: Info<usize>) -> usize {\n\
             match narrow(x) { Info::Slice(t) => t.offset, Info::Sized { .. } => wide(&i) }\n\
         }\n",
    );
    let out = fixture.run("--select=selected");
    assert!(
        out.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let manifest = fixture.manifest();
    let wide = &local_tys(&manifest, "::selected")[2];
    let narrow = &local_tys(&manifest, "::narrow")[0];
    for (ty, arg) in [(wide, "usize"), (narrow, "u8")] {
        assert_eq!(ty["kind"], "adt_enum", "{ty}");
        let key = format!("anneal:enum-inst:v1:rust-path-v1::Info<{arg}>");
        assert_eq!(ty["layout"]["id"], key_id(&key), "{key}: {ty}");
        let tail = &ty["variants"][1]["fields"][0];
        assert_eq!(tail["kind"], "struct", "{ty}");
        let key = format!("anneal:struct-inst:v1:rust-path-v1::Tail<{arg}>");
        assert_eq!(tail["layout"]["id"], key_id(&key), "{key}: {tail}");
    }
    assert_ne!(wide["layout"]["id"], narrow["layout"]["id"]);
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.MirTy.adtEnum"), "{lean}");
    assert!(lean.contains("Rvalue.aggregateAdtEnum"), "{lean}");
}

/// Generic const-parameter, mixed type+const, trait-bounded, fieldless, and
/// zero-variant local ADTs capture cleanly with distinct instantiation keys.
#[test]
fn captures_const_generic_bounded_and_fieldless_local_adts() {
    let fixture = Capture::new(
        "pub trait Tr {}\n\
         impl Tr for u8 {}\n\
         impl Tr for u32 {}\n\
         pub trait HasElem { type Elem; }\n\
         impl HasElem for u8 { type Elem = u32; }\n\
         pub struct Buf<const N: usize>(pub [u8; N]);\n\
         pub struct Bounded<T: Tr>(pub T);\n\
         pub struct Proj<T: HasElem>(pub T::Elem);\n\
         pub enum C<T, const N: usize> { A([T; N]), B }\n\
         pub enum Flag<const N: usize> { A, B }\n\
         pub enum Empty<const N: usize> {}\n\
         pub fn buf4(b: Buf<4>) -> u8 { b.0[2] }\n\
         pub fn buf0(b: Buf<0>) -> usize { core::mem::size_of_val(&b) }\n\
         pub fn bounded_u32(b: Bounded<u32>, p: Proj<u8>) -> u32 { b.0.wrapping_add(p.0) }\n\
         pub fn mixed_enum(c: C<u8, 3>) -> u8 {\n\
             match c { C::A(a) => a[0].wrapping_add(a[2]), C::B => 7 }\n\
         }\n\
         pub fn flag_one(b: bool) -> Flag<1> {\n\
             if b { Flag::<1>::A } else { Flag::<1>::B }\n\
         }\n\
         pub fn flag_two(f: Flag<2>) -> u8 {\n\
             match f { Flag::A => 10, Flag::B => 20 }\n\
         }\n\
         pub fn empty_opt(x: Option<Empty<1>>) -> u8 {\n\
             match x { Some(never) => match never {}, None => 9 }\n\
         }\n\
         pub fn selected(b: bool) -> u8 {\n\
             let x = buf4(Buf([1, 2, 3, 4]));\n\
             let _z = buf0(Buf([]));\n\
             let y = bounded_u32(Bounded(5), Proj(6)) as u8;\n\
             let m = mixed_enum(C::A([10, 20, 30]));\n\
             let f1 = match flag_one(b) { Flag::A => 1, Flag::B => 2 };\n\
             let f2 = flag_two(Flag::<2>::B);\n\
             let e = empty_opt(None);\n\
             x.wrapping_add(y).wrapping_add(m).wrapping_add(f1).wrapping_add(f2).wrapping_add(e)\n\
         }\n",
    );
    let out = fixture.run("--select=selected");
    assert!(
        out.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let manifest = fixture.manifest();
    let buf4_arg = &local_tys(&manifest, "::buf4")[1];
    let buf0_arg = &local_tys(&manifest, "::buf0")[1];
    assert_eq!(buf4_arg["kind"], "struct", "{buf4_arg}");
    assert_eq!(buf0_arg["kind"], "struct", "{buf0_arg}");
    assert_eq!(
        buf4_arg["layout"]["id"],
        key_id("anneal:struct-inst:v1:rust-path-v1::Buf<4>"),
        "{buf4_arg}"
    );
    assert_eq!(
        buf0_arg["layout"]["id"],
        key_id("anneal:struct-inst:v1:rust-path-v1::Buf<0>"),
        "{buf0_arg}"
    );
    assert_ne!(buf4_arg["layout"]["id"], buf0_arg["layout"]["id"]);

    let bounded_arg = &local_tys(&manifest, "::bounded_u32")[1];
    let proj_arg = &local_tys(&manifest, "::bounded_u32")[2];
    assert_eq!(
        bounded_arg["layout"]["id"],
        key_id("anneal:struct-inst:v1:rust-path-v1::Bounded<u32>"),
        "{bounded_arg}"
    );
    assert_eq!(
        proj_arg["layout"]["id"],
        key_id("anneal:struct-inst:v1:rust-path-v1::Proj<u8>"),
        "{proj_arg}"
    );

    let mixed_arg = &local_tys(&manifest, "::mixed_enum")[1];
    assert_eq!(mixed_arg["kind"], "adt_enum", "{mixed_arg}");
    assert_eq!(
        mixed_arg["layout"]["id"],
        key_id("anneal:enum-inst:v1:rust-path-v1::C<u8, 3>"),
        "{mixed_arg}"
    );

    let flag1_ret = &local_tys(&manifest, "::flag_one")[0];
    let flag2_arg = &local_tys(&manifest, "::flag_two")[1];
    assert_eq!(flag1_ret["kind"], "enum", "{flag1_ret}");
    assert_eq!(flag2_arg["kind"], "enum", "{flag2_arg}");
    assert_eq!(
        flag1_ret["id"],
        key_id("anneal:enum-inst:v1:rust-path-v1::Flag<1>"),
        "{flag1_ret}"
    );
    assert_eq!(
        flag2_arg["id"],
        key_id("anneal:enum-inst:v1:rust-path-v1::Flag<2>"),
        "{flag2_arg}"
    );
    assert_ne!(flag1_ret["id"], flag2_arg["id"]);

    let empty_opt_arg = &local_tys(&manifest, "::empty_opt")[1];
    assert_eq!(empty_opt_arg["kind"], "adt_enum", "{empty_opt_arg}");
    assert_eq!(empty_opt_arg["variants"][1]["fields"][0]["kind"], "never", "{empty_opt_arg}");
}

/// A generic struct instantiation that owns a heap buffer is dropped with
/// the drop glue of its fields, as a non-generic struct is.
#[test]
fn captures_drop_of_generic_struct_instantiation() {
    let fixture = Capture::new(
        "pub struct W<T>(pub T);\n\
         pub struct ArrBuf<T, const N: usize>(pub [T; N]);\n\
         pub fn selected(w: W<Vec<u8>>, a: ArrBuf<Vec<u8>, 2>) -> usize {\n\
             w.0.len() + a.0[0].len() + a.0[1].len()\n\
         }\n",
    );
    let out = fixture.run("--select=selected");
    assert!(
        out.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("TerminatorKind.drop"), "{lean}");
}

/// Generic crate-local structs carrying `&T`, `&mut T`, `*const T`, and
/// `*mut T` fields (including `?Sized` slice/`str` pointees and wrapper
/// instantiations such as `Wrap<&u8>` / `Wrap<*mut str>`) capture cleanly in
/// ref-only and raw-pointer-only bodies, keyed by their canonical
/// region-erased instantiation.
#[test]
fn captures_generic_structs_with_ref_mut_ref_and_raw_ptr_fields() {
    let ref_fixture = Capture::new(
        "pub struct RefPtr<'a, T: ?Sized, I> { pub r: &'a T, pub inv: I }\n\
         pub struct MutPtr<'a, T: ?Sized, I> { pub r: &'a mut T, pub inv: I }\n\
         pub struct Wrap<T>(pub T);\n\
         pub fn selected<'a>(a: RefPtr<'a, u8, ()>, b: MutPtr<'a, u8, ()>, s: RefPtr<'a, [u8], u8>, t: Wrap<&'a str>) -> u8 {\n\
             *b.r = (*a.r).wrapping_add(s.inv);\n\
             let n = if s.r.is_empty() { 0 } else { s.r[0] };\n\
             (*b.r).wrapping_add(n).wrapping_add(t.0.as_bytes().len() as u8)\n\
         }\n",
    );
    let ref_out = ref_fixture.run("--select=selected");
    assert!(
        ref_out.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&ref_out.stdout),
        String::from_utf8_lossy(&ref_out.stderr)
    );
    let ref_manifest = ref_fixture.manifest();
    let ref_tys = local_tys(&ref_manifest, "::selected");
    assert_eq!(ref_tys[1]["kind"], "struct", "{ref_tys:?}");
    assert_eq!(ref_tys[2]["kind"], "struct", "{ref_tys:?}");
    assert_eq!(ref_tys[3]["kind"], "struct", "{ref_tys:?}");
    assert_eq!(ref_tys[4]["kind"], "struct", "{ref_tys:?}");
    assert_ne!(ref_tys[1]["layout"]["id"], ref_tys[3]["layout"]["id"]);

    let raw_fixture = Capture::new(
        "pub struct RawPtr<T: ?Sized, I> { pub ptr: *mut T, pub inv: I }\n\
         pub struct ConstWrap<T: ?Sized> { pub ptr: *const T }\n\
         pub unsafe fn selected(a: RawPtr<u8, ()>, b: RawPtr<str, ()>, c: ConstWrap<[u8]>) -> bool {\n\
             unsafe { *a.ptr = 7; }\n\
             let _ = b;\n\
             let p: *const u8 = c.ptr as *const u8;\n\
             !p.is_null()\n\
         }\n",
    );
    let raw_out = raw_fixture.run("--select=selected");
    assert!(
        raw_out.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&raw_out.stdout),
        String::from_utf8_lossy(&raw_out.stderr)
    );
    let raw_manifest = raw_fixture.manifest();
    let raw_tys = local_tys(&raw_manifest, "::selected");
    assert_eq!(raw_tys[1]["kind"], "struct", "{raw_tys:?}");
    assert_eq!(raw_tys[2]["kind"], "struct", "{raw_tys:?}");
    assert_eq!(raw_tys[3]["kind"], "struct", "{raw_tys:?}");
    assert_ne!(raw_tys[1]["layout"]["id"], raw_tys[2]["layout"]["id"]);
}

/// What generic instantiation capture refuses: `Drop` impls, recursion or
/// nesting through the definition, nested `&&T` / mixed ref+raw-ptr /
/// ref+heap fields or references to ref-carrying generic structs,
/// non-`Freeze` or unsupported payloads, distinct definitions
/// that print the same path, definitions under a module named like a loaded
/// crate, and (in whole-crate scope) generic definitions themselves
/// (non-scalar const arguments and unsatisfied bounds are additionally guarded
/// at the `extract::ty` unit level).
#[test]
fn refuses_unmodeled_generic_local_adts() {
    for (name, scope, source, needle) in [
        (
            "const-generic-definition",
            "--scope=crate",
            "pub struct Buf<const N: usize>(pub [u8; N]);\n",
            "struct instantiations with non-concrete arguments are unsupported",
        ),
        (
            "const-generic-enum-definition",
            "--scope=crate",
            "pub enum Flag<const N: usize> { A, B }\n",
            "enum instantiations with non-concrete arguments are unsupported",
        ),
        (
            "fieldless-enum-drop",
            "--select=selected",
            "pub enum Flag<const N: usize> { A, B }\n\
             impl<const N: usize> Drop for Flag<N> { fn drop(&mut self) {} }\n\
             pub fn selected(f: &Flag<1>) -> u8 { match f { Flag::A => 1, Flag::B => 0 } }\n",
            "enums with a Drop impl are unsupported",
        ),
        (
            "sibling-fieldless-enums",
            "--select=selected",
            "pub fn selected(b: bool) -> u8 {\n\
                 let x = {\n\
                     pub enum Flag<const N: usize> { A, B }\n\
                     match if b { Flag::<1>::A } else { Flag::<1>::B } { Flag::A => 1, Flag::B => 2 }\n\
                 };\n\
                 let y = {\n\
                     pub enum Flag<const N: usize> { A, B }\n\
                     match if b { Flag::<1>::A } else { Flag::<1>::B } { Flag::A => 3, Flag::B => 4 }\n\
                 };\n\
                 x ^ y\n\
             }\n",
            "enum identity collision",
        ),
        (
            "enum-drop",
            "--select=selected",
            "pub enum D<T> { A(T), N }\nimpl<T> Drop for D<T> { fn drop(&mut self) {} }\n\
             pub fn selected(d: &D<u8>) -> u8 { match d { D::A(x) => *x, D::N => 0 } }\n",
            "enums with a Drop impl are unsupported",
        ),
        (
            "struct-drop",
            "--select=selected",
            "pub struct W<T>(pub T);\nimpl<T> Drop for W<T> { fn drop(&mut self) {} }\n\
             pub fn selected(w: &W<u8>) -> u8 { w.0 }\n",
            "structs with a Drop impl are unsupported",
        ),
        (
            "recursive",
            "--select=selected",
            "pub enum L<T> { Nil, Cons(T, Box<L<T>>) }\n\
             pub fn selected(l: &L<u8>) -> u8 { match l { L::Cons(x, _) => *x, L::Nil => 0 } }\n",
            "recursive generic enum types are unsupported",
        ),
        (
            "generic-struct-nested-ref-field",
            "--select=selected",
            "pub struct R<'a, T> { pub r: &'a &'a T }\n\
             pub fn selected(r: R<'_, u8>) -> u8 { **r.r }\n",
            "outside the Profile v2 owned data fragment",
        ),
        (
            "generic-struct-mixed-ref-raw-field",
            "--select=selected",
            "pub struct M<'a, T> { pub r: &'a T, pub p: *const T }\n\
             pub fn selected(m: M<'_, u8>) -> bool { *m.r == 0 && m.p.is_null() }\n",
            "body mixes reference and raw-pointer locals",
        ),
        (
            "generic-struct-raw-field-mixed-with-ref-arg",
            "--select=selected",
            "pub struct Raw<T> { pub p: *const T }\n\
             pub fn selected<'a>(r: &'a u8, p: Raw<u8>) -> bool { *r == 0 && p.p.is_null() }\n",
            "body mixes reference and raw-pointer locals",
        ),
        (
            "generic-struct-ref-field-mixed-with-raw-arg",
            "--select=selected",
            "pub struct Ref<'a, T> { pub r: &'a T }\n\
             pub fn selected<'a>(r: Ref<'a, u8>, p: *const u8) -> bool { *r.r == 0 && p.is_null() }\n",
            "body mixes reference and raw-pointer locals",
        ),
        (
            "generic-struct-ref-and-vec",
            "--select=selected",
            "pub struct Bad<'a, T> { pub r: &'a T, pub v: Vec<T> }\n\
             pub fn selected(b: Bad<'_, u8>) -> u8 { *b.r }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "ref-to-generic-ref-struct",
            "--select=selected",
            "pub struct Ref<'a, T> { pub r: &'a T }\n\
             pub fn selected<'a>(r: &'a Ref<'a, u8>) -> u8 { *r.r }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "interior-mutable",
            "--select=selected",
            "pub enum I<T> { A(T), N }\n\
             pub fn selected(i: &I<core::cell::UnsafeCell<u8>>) -> u8 {\n\
                 match i { I::A(_) => 1, I::N => 0 }\n\
             }\n",
            "interior-mutable or unsafe-field enums are unsupported",
        ),
        (
            "unsupported-payload",
            "--select=selected",
            "pub enum U<T> { A(T), N }\n\
             pub fn selected(u: &U<fn()>) -> u8 { match u { U::A(_) => 1, U::N => 0 } }\n",
            "fn()",
        ),
        (
            "nested-instantiation",
            "--select=selected",
            "pub struct W<T>(pub T);\npub fn selected(w: &W<W<u8>>) -> u8 { (w.0).0 }\n",
            "recursive generic struct types are unsupported",
        ),
        (
            "sibling-enums",
            "--select=selected",
            "pub fn selected(x: u8) -> u8 {\n\
                 let a = { pub enum E<T> { A(T), N } match E::A(x) { E::A(v) => v, E::N => 0 } };\n\
                 let b = { pub enum E<T> { A(T), N } match E::A(x) { E::A(v) => v, E::N => 0 } };\n\
                 a ^ b\n\
             }\n",
            "enum identity collision",
        ),
        (
            "sibling-structs",
            "--select=selected",
            "pub fn selected(x: u8) -> u8 {\n\
                 let a = { pub struct W<T>(pub T); W(x).0 };\n\
                 let b = { pub struct W<T>(pub T); W(x).0 };\n\
                 a ^ b\n\
             }\n",
            "struct identity collision",
        ),
        (
            "external-crate-shadowing",
            "--select=selected",
            "pub mod core { pub mod option { pub struct Option<T>(pub T); } }\n\
             pub fn selected(x: &crate::core::option::Option<u8>) -> u8 { x.0 }\n",
            "external crate shadowing",
        ),
        (
            "generic-definition",
            "--scope=crate",
            "pub enum G<T> { A(T), N }\n",
            "enum instantiations with non-concrete arguments are unsupported",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.run(scope);
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = String::from_utf8_lossy(&out.stdout);
        assert!(failure.contains(needle), "{name}: {failure}");
    }
}

/// Concrete instantiations of a generic `#[repr(C, packed)]` wrapper (such as
/// `zerocopy::Unalign<T>`) capture with packed `align_log2 = 0` and exact
/// field offsets.
#[test]
fn captures_generic_packed_unalign_struct() {
    let fixture = Capture::new(
        "#[repr(C, packed)]\n\
         pub struct Unalign<T>(pub T);\n\
         pub fn selected(u: &Unalign<u32>) -> u32 { u.0 }\n",
    );
    let out = fixture.run("--select=selected");
    assert!(out.status.success(), "{out:?}");
    let manifest = fixture.manifest();
    let tys = local_tys(&manifest, "selected");
    assert_eq!(tys[1]["kind"], "ref");
    let pointee = &tys[1]["pointee"];
    assert_eq!(pointee["kind"], "struct");
    assert_eq!(pointee["layout"]["size"], 4);
    assert_eq!(pointee["layout"]["align_log2"], 0);
    assert_eq!(pointee["layout"]["field_offsets"], serde_json::json!([0]));
}
