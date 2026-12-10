// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sysroot identity, Linux residency checks, core anti-spoofing, and pinned
//! extern admission.

use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
};

use crate::common::*;

#[test]
fn pre_capture_identity_check_rejects_missing_or_mismatched_sysroot_as_tool_failed() {
    let fixture = Capture::new(b"pub fn selected(x: u64) -> u64 { x }\n");
    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(fixture.directory.path())
        .arg("capture")
        .arg("--crate-root")
        .arg(&fixture.source)
        .arg("--crate-name=session")
        .arg("--target=x86_64-unknown-linux-gnu")
        .arg("--out-dir")
        .arg(&fixture.output)
        .arg("--select=selected")
        .arg("--source-file")
        .arg(&fixture.source)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_eq!(status(&output)["status"], "tool_failed", "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    fixture.assert_no_capture_artifacts();

    #[cfg(unix)]
    {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let real_sysroot = sysroot();
        let fake_sysroot = fixture.directory.path().join("fake-sysroot");
        std::fs::create_dir_all(fake_sysroot.join("bin")).unwrap();
        std::fs::create_dir_all(fake_sysroot.join("lib")).unwrap();
        symlink(real_sysroot.join("lib/rustlib"), fake_sysroot.join("lib/rustlib")).unwrap();
        let fake_rustc = fake_sysroot.join("bin/rustc");
        std::fs::write(
            &fake_rustc,
            "#!/bin/sh\n\
             printf 'rustc 1.98.0-nightly (f8a08b688 2026-05-30)\\n'\n\
             printf 'binary: rustc\\n'\n\
             printf 'commit-hash: 0000000000000000000000000000000000000000\\n'\n\
             printf 'host: x86_64-unknown-linux-gnu\\n'\n",
        )
        .unwrap();
        std::fs::set_permissions(&fake_rustc, std::fs::Permissions::from_mode(0o755)).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .current_dir(fixture.directory.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&fixture.source)
            .arg("--crate-name=session")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--out-dir")
            .arg(&fixture.output)
            .arg("--sysroot")
            .arg(&fake_sysroot)
            .arg("--select=selected")
            .arg("--source-file")
            .arg(&fixture.source)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert_eq!(status(&output)["status"], "tool_failed", "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[cfg(target_os = "linux")]
#[test]
fn linux_residency_accepts_symlinked_sysroot_and_rejects_mismatched_driver_inode() {
    use std::os::unix::fs::symlink;

    let real_sysroot = sysroot();
    let fixture = Capture::new(b"pub fn selected(x: u64) -> u64 { x }\n");
    let link_sysroot = fixture.directory.path().join("symlinked-sysroot");
    std::fs::create_dir_all(link_sysroot.join("bin")).unwrap();
    std::fs::create_dir_all(link_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap();
    symlink(real_sysroot.join("bin/rustc"), link_sysroot.join("bin/rustc")).unwrap();
    for entry in std::fs::read_dir(real_sysroot.join("lib")).unwrap() {
        let entry = entry.unwrap();
        if entry.file_name() == "rustlib" {
            continue;
        }
        symlink(entry.path(), link_sysroot.join("lib").join(entry.file_name())).unwrap();
    }
    for entry in
        std::fs::read_dir(real_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap()
    {
        let entry = entry.unwrap();
        symlink(
            entry.path(),
            link_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib").join(entry.file_name()),
        )
        .unwrap();
    }

    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(fixture.directory.path())
        .arg("capture")
        .arg("--crate-root")
        .arg(&fixture.source)
        .arg("--crate-name=session")
        .arg("--target=x86_64-unknown-linux-gnu")
        .arg("--out-dir")
        .arg(&fixture.output)
        .arg("--sysroot")
        .arg(&link_sysroot)
        .arg("--select=selected")
        .arg("--source-file")
        .arg(&fixture.source)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fixture.manifest()["schema_version"], 5);

    // Replacing the driver symlink with a distinct regular file inode must fail
    // closed.
    let bad_sysroot = fixture.directory.path().join("bad-driver-sysroot");
    std::fs::create_dir_all(bad_sysroot.join("bin")).unwrap();
    std::fs::create_dir_all(bad_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap();
    symlink(real_sysroot.join("bin/rustc"), bad_sysroot.join("bin/rustc")).unwrap();
    for entry in
        std::fs::read_dir(real_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap()
    {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if let Some(name_str) = name.to_str()
            && name_str.starts_with("librustc_driver-")
            && name_str.ends_with(".so")
        {
            continue;
        }
        symlink(
            entry.path(),
            bad_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib").join(name),
        )
        .unwrap();
    }
    std::fs::write(
        bad_sysroot.join("lib/librustc_driver-0000000000000000.so"),
        b"not the loaded driver",
    )
    .unwrap();
    let bad_output_dir = fixture.directory.path().join("bad-output");
    let bad_output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(fixture.directory.path())
        .arg("capture")
        .arg("--crate-root")
        .arg(&fixture.source)
        .arg("--crate-name=session")
        .arg("--target=x86_64-unknown-linux-gnu")
        .arg("--out-dir")
        .arg(&bad_output_dir)
        .arg("--sysroot")
        .arg(&bad_sysroot)
        .arg("--select=selected")
        .arg("--source-file")
        .arg(&fixture.source)
        .output()
        .unwrap();
    assert_eq!(bad_output.status.code(), Some(1), "{bad_output:?}");
    assert_eq!(status(&bad_output)["status"], "tool_failed", "{bad_output:?}");
    assert!(!bad_output_dir.exists());
}

#[cfg(target_os = "linux")]
#[test]
fn logical_symlinked_sysroot_preserves_path_and_rejects_mismatched_libllvm_and_loader_injection() {
    use std::os::unix::fs::symlink;

    let real_sysroot = sysroot();
    let fixture = Capture::new(b"pub fn selected(x: u64) -> u64 { x }\n");

    // 1. Virtual CAS-style symlink forest accessed through a top-level logical
    //    directory symlink, with a decoy `./lib/rustlib` in `AT_FDCWD`.
    //    Capture must succeed, preserve the logical sysroot path rather than
    //    canonicalizing it away, and never consult `./lib/rustlib`.
    let tree_sysroot = fixture.directory.path().join("cas-tree-sysroot");
    std::fs::create_dir_all(tree_sysroot.join("bin")).unwrap();
    std::fs::create_dir_all(tree_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap();
    symlink(real_sysroot.join("bin/rustc"), tree_sysroot.join("bin/rustc")).unwrap();
    for entry in std::fs::read_dir(real_sysroot.join("lib")).unwrap() {
        let entry = entry.unwrap();
        if entry.file_name() == "rustlib" {
            continue;
        }
        symlink(entry.path(), tree_sysroot.join("lib").join(entry.file_name())).unwrap();
    }
    for entry in
        std::fs::read_dir(real_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap()
    {
        let entry = entry.unwrap();
        symlink(
            entry.path(),
            tree_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib").join(entry.file_name()),
        )
        .unwrap();
    }
    let logical_sysroot = fixture.directory.path().join("logical-sysroot-link");
    symlink(&tree_sysroot, &logical_sysroot).unwrap();

    // Plant a decoy `./lib/rustlib` inside `AT_FDCWD` to confirm explicit
    // `--sysroot` overrides `rustc`'s default relative lookup unconditionally.
    std::fs::create_dir_all(fixture.directory.path().join("lib/rustlib")).unwrap();
    std::fs::write(fixture.directory.path().join("lib/rustlib/decoy.rlib"), b"decoy").unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(fixture.directory.path())
        .arg("capture")
        .arg("--crate-root")
        .arg(&fixture.source)
        .arg("--crate-name=session")
        .arg("--target=x86_64-unknown-linux-gnu")
        .arg("--out-dir")
        .arg(&fixture.output)
        .arg("--sysroot")
        .arg(&logical_sysroot)
        .arg("--select=selected")
        .arg("--source-file")
        .arg(&fixture.source)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "logical symlinked sysroot capture failed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    assert_eq!(
        manifest["compiler"]["sysroot"],
        logical_sysroot.to_str().unwrap(),
        "expected logical sysroot path to be preserved without canonicalization: {manifest}"
    );
    let is_sha256 = |val: &serde_json::Value| {
        val.as_str().is_some_and(|s| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()))
    };
    assert!(
        is_sha256(&manifest["compiler"]["rustc_sha256"]),
        "expected 64-hex rustc_sha256 in manifest: {manifest}"
    );
    let driver = &manifest["compiler"]["driver"];
    let linkage = driver["linkage"].as_str().unwrap();
    assert!(matches!(linkage, "dynamic_dso" | "static_exe"), "unexpected driver linkage: {driver}");
    assert!(
        is_sha256(&driver["driver_sha256"]),
        "expected 64-hex driver_sha256 in manifest: {driver}"
    );
    let dso_digests = driver["dso_digests"].as_object().unwrap();
    for (name, digest) in dso_digests {
        assert!(is_sha256(digest), "expected 64-hex digest for {name}: {driver}");
    }
    if linkage == "dynamic_dso" {
        assert!(
            dso_digests.iter().any(|(name, digest)| name.starts_with("librustc_driver-")
                && digest == &driver["driver_sha256"]),
            "expected dynamic driver digest recorded in dso_digests: {driver}"
        );
    }

    // 2. Replacing `libLLVM*` in the sysroot with a distinct file inode while
    //    keeping `librustc_driver-*.so` matching simulates a spliced mismatched
    //    `libLLVM.so` via `LD_LIBRARY_PATH` and must fail closed as
    //    `tool_failed`. Replace `libLLVM*` in both `lib/` and
    //    `lib/rustlib/<host>/lib/` because multi-component sysroots (such as
    //    those including `llvm-tools`) place a copy in both directories that
    //    deduplicating stores can hardlink to the same `(st_dev, st_ino)`.
    let bad_llvm_sysroot = fixture.directory.path().join("bad-llvm-sysroot");
    std::fs::create_dir_all(bad_llvm_sysroot.join("bin")).unwrap();
    std::fs::create_dir_all(bad_llvm_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib"))
        .unwrap();
    symlink(real_sysroot.join("bin/rustc"), bad_llvm_sysroot.join("bin/rustc")).unwrap();
    let mut replaced_llvm = false;
    for entry in std::fs::read_dir(real_sysroot.join("lib")).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if name == "rustlib" {
            continue;
        }
        if let Some(name_str) = name.to_str()
            && name_str.starts_with("libLLVM")
        {
            std::fs::write(bad_llvm_sysroot.join("lib").join(&name), b"mismatched-llvm").unwrap();
            replaced_llvm = true;
            continue;
        }
        symlink(entry.path(), bad_llvm_sysroot.join("lib").join(name)).unwrap();
    }
    for entry in
        std::fs::read_dir(real_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap()
    {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if let Some(name_str) = name.to_str()
            && name_str.starts_with("libLLVM")
        {
            std::fs::write(
                bad_llvm_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib").join(&name),
                b"mismatched-llvm",
            )
            .unwrap();
            replaced_llvm = true;
            continue;
        }
        symlink(
            entry.path(),
            bad_llvm_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib").join(name),
        )
        .unwrap();
    }
    if dso_digests.keys().any(|k| k.starts_with("libLLVM")) {
        assert!(
            replaced_llvm,
            "expected sysroot to contain libLLVM* when dynamic libLLVM is mapped"
        );
    }
    if replaced_llvm {
        let bad_llvm_out = fixture.directory.path().join("bad-llvm-out");
        let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .current_dir(fixture.directory.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&fixture.source)
            .arg("--crate-name=session")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--out-dir")
            .arg(&bad_llvm_out)
            .arg("--sysroot")
            .arg(&bad_llvm_sysroot)
            .arg("--select=selected")
            .arg("--source-file")
            .arg(&fixture.source)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "tool_failed", "{failure}");
        assert!(
            failure.to_string().contains("libLLVM")
                && failure.to_string().contains("does not match any library in sysroot"),
            "expected closed-world libLLVM residency rejection, got {failure}"
        );
        assert!(!bad_llvm_out.exists());
    }

    // 3. Ambient dynamic-linker injection variables must fail closed on
    //    presence (including empty-string values for presence-triggered flags)
    //    before entering the compiler session.
    for (idx, (var, val)) in
        [("LD_DYNAMIC_WEAK", "1"), ("LD_DYNAMIC_WEAK", ""), ("DYLD_FORCE_FLAT_NAMESPACE", "")]
            .into_iter()
            .enumerate()
    {
        let preload_out = fixture.directory.path().join(format!("preload-out-{idx}"));
        let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .current_dir(fixture.directory.path())
            .env(var, val)
            .arg("capture")
            .arg("--crate-root")
            .arg(&fixture.source)
            .arg("--crate-name=session")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--out-dir")
            .arg(&preload_out)
            .arg("--sysroot")
            .arg(&logical_sysroot)
            .arg("--select=selected")
            .arg("--source-file")
            .arg(&fixture.source)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{var}={val:?}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "tool_failed", "{var}={val:?}: {failure}");
        assert!(
            failure
                .to_string()
                .contains(&format!("forbidden dynamic linker environment variable is set: {var}")),
            "{var}={val:?}: {failure}"
        );
        assert!(!preload_out.exists());
    }
}

#[test]
fn sysroot_only_gate_admits_no_std_core_and_refuses_proc_macro_and_extern_crates() {
    let no_std_fixture = Capture::new(b"#![no_std]\npub fn selected(x: u64) -> u64 { x }\n");
    let output = no_std_fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(no_std_fixture.manifest()["schema_version"], 5);

    let proc_macro_fixture = Capture::new(
        b"#![crate_type = \"proc-macro\"]\n\
          pub fn selected(x: u64) -> u64 { x }\n",
    );
    let output = proc_macro_fixture.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_ne!(status(&output)["status"], "captured", "{output:?}");
    proc_macro_fixture.assert_no_capture_artifacts();

    let extern_proc_macro_fixture = Capture::new(
        b"extern crate proc_macro;\n\
          pub fn selected(x: u64) -> u64 { x }\n",
    );
    let output = extern_proc_macro_fixture.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_ne!(status(&output)["status"], "captured", "{output:?}");
    extern_proc_macro_fixture.assert_no_capture_artifacts();

    let extern_crate_fixture = Capture::new(
        b"extern crate nonexistent_external_dep;\n\
          pub fn selected(x: u64) -> u64 { x }\n",
    );
    let output = extern_crate_fixture.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_eq!(status(&output)["status"], "compiler_failed", "{output:?}");
    extern_crate_fixture.assert_no_capture_artifacts();

    // `#![feature(rustc_private)]` and `#![cfg_attr(..., crate_type = ...)]`
    // must be rejected before macro expansion so sysroot `rustc-dev` proc
    // macros can never load or run.
    for pre_expansion_src in [
        b"#![feature(rustc_private)]\n\
          extern crate rustc_macros;\n\
          pub fn selected(x: u64) -> u64 { x }\n"
            .as_slice(),
        b"#![cfg_attr(all(), feature(rustc_private))]\n\
          extern crate rustc_macros;\n\
          pub fn selected(x: u64) -> u64 { x }\n"
            .as_slice(),
        b"#![cfg_attr(all(), crate_type = \"proc-macro\")]\n\
          pub fn selected(x: u64) -> u64 { x }\n"
            .as_slice(),
    ] {
        let fixture = Capture::new(pre_expansion_src);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert_eq!(status(&output)["status"], "unsupported", "{output:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn crate_named_core_cannot_spoof_trusted_core_items() {
    // A target crate compiled with `--crate-name=core` is itself named
    // `core`, and `def_path_str` prints crate-local paths without a crate
    // prefix, so a local `mod core` prints as `core::...`. Capture must pin
    // trusted `core` items to the sysroot `core` crate (and its lang items),
    // never to the crate name and printed path alone.
    let struct_spoof = b"\
        pub mod core {\n\
            pub mod ops {\n\
                pub mod range {\n\
                    #[derive(Clone, Copy)]\n\
                    pub struct RangeTo<T> { pub end: T, pub pad: T }\n\
                }\n\
            }\n\
        }\n\
        use crate::core::ops::range::RangeTo;\n\
        pub fn selected(r: RangeTo<usize>) -> RangeTo<usize> { r }\n";
    let enum_spoof = b"\
        pub mod core {\n\
            pub mod ops {\n\
                pub mod range {\n\
                    pub enum RangeTo<T> { A(T), B(T) }\n\
                }\n\
            }\n\
        }\n\
        use crate::core::ops::range::RangeTo;\n\
        pub fn selected(x: usize) -> RangeTo<usize> { RangeTo::B(x) }\n";
    let range_spoof = b"\
        pub mod core {\n\
            pub mod ops {\n\
                pub mod range {\n\
                    #[derive(Clone, Copy)]\n\
                    pub struct Range<T> { pub start: T, pub end: T }\n\
                }\n\
            }\n\
        }\n\
        use crate::core::ops::range::Range;\n\
        pub fn selected(a: usize, b: usize) -> Range<usize> {\n\
            Range { start: a, end: b }\n\
        }\n";
    let option_enum_spoof = b"\
        pub mod core {\n\
            pub mod option {\n\
                pub enum Option<T> { None, Some(T) }\n\
            }\n\
        }\n\
        use crate::core::option::Option;\n\
        pub fn selected(x: u64) -> Option<u64> { Option::Some(x) }\n";
    let option_struct_spoof = b"\
        pub mod core {\n\
            pub mod option {\n\
                #[derive(Clone, Copy)]\n\
                pub struct Option<T>(pub T);\n\
            }\n\
        }\n\
        use crate::core::option::Option;\n\
        pub fn selected(x: u64) -> Option<u64> { Option(x) }\n";
    // Local free functions under `pub mod core` compile without E0034 under
    // `--crate-name=core` and print as `core::cmp::min` / `core::mem::replace`.
    // They resolve to crate-local callees rather than the trusted
    // `core_def_path` tables (`CoreCallOp`), so capture routes them as
    // intra-crate generic calls where the external-crate shadowing gate refuses
    // both before capturing any body or emitting `CoreCallOp`.
    let free_fn_spoof = b"\
        pub mod core {\n\
            pub mod cmp {\n\
                pub fn min<T>(_a: T, b: T) -> T { b }\n\
            }\n\
            pub mod mem {\n\
                pub fn replace<T>(_dst: &mut T, src: T) -> T { src }\n\
            }\n\
        }\n\
        pub fn selected(a: u64, b: u64) -> u64 { crate::core::cmp::min(a, b) }\n";
    let mem_replace_spoof = b"\
        pub mod core {\n\
            pub mod mem {\n\
                pub fn replace<T>(_dst: &mut T, src: T) -> T { src }\n\
            }\n\
        }\n\
        pub fn selected(dst: &mut u64, src: u64) -> u64 {\n\
            crate::core::mem::replace(dst, src)\n\
        }\n";
    for (name, source, expected) in [
        ("two-field struct RangeTo", &struct_spoof[..], "external crate shadowing"),
        ("payload enum RangeTo", &enum_spoof[..], "external crate shadowing"),
        ("local struct Range", &range_spoof[..], "external crate shadowing"),
        ("local enum Option", &option_enum_spoof[..], "external crate shadowing"),
        ("local struct Option", &option_struct_spoof[..], "external crate shadowing"),
        ("local core::cmp::min call", &free_fn_spoof[..], "external crate shadowing"),
        ("local core::mem::replace call", &mem_replace_spoof[..], "external crate shadowing"),
    ] {
        let fixture = Capture::new(source);
        let output = fixture.command_with("core", true).arg("--select=selected").output().unwrap();
        assert_refused(name, &fixture, &output, expected);
    }

    // Sysroot near-misses inside the authenticated `core` crate isolate the
    // `LangItem::{RangeTo, RangeFrom, Range}` and `LangItem::Option` checks in
    // `core_range` and `is_core_option` (whose companion
    // `!def.is_local() && sysroot_core_crate` pins are defense-in-depth
    // unkillable by construction, as a local `#[lang = "Range" | "Option"]`
    // fails with E0152 when sysroot `core` is linked and hits the crate-local
    // lang-item refusal under `#![no_core]`).
    let sysroot_ops_bound = b"\
        pub fn selected(b: ::core::ops::Bound<usize>) -> bool {\n\
            let _ = b;\n\
            true\n\
        }\n";
    let sysroot_new_range = b"\
        #![feature(new_range_api)]\n\
        pub fn selected(a: usize, b: usize) -> ::core::range::Range<usize> {\n\
            ::core::range::Range { start: a, end: b }\n\
        }\n";
    let sysroot_poll_enum = b"\
        pub fn selected(x: u64) -> ::core::task::Poll<u64> {\n\
            ::core::task::Poll::Ready(x)\n\
        }\n";
    for (name, source, extra_args, expected) in [
        (
            "sysroot core::ops::Bound<usize>",
            &sysroot_ops_bound[..],
            &[][..],
            "unsupported type",
        ),
        (
            "sysroot core::range::Range<usize> feature gated",
            &sysroot_new_range[..],
            &[][..],
            "#![feature(new_range_api)] is unsupported",
        ),
        (
            "sysroot core::range::Range<usize>",
            &sysroot_new_range[..],
            &["--allow-unstable-feature=new_range_api"][..],
            "unsupported type",
        ),
        ("sysroot core::task::Poll<u64>", &sysroot_poll_enum[..], &[][..], "unsupported type"),
    ] {
        let fixture = Capture::new(source);
        let mut cmd = fixture.selected_command();
        cmd.args(extra_args);
        let output = cmd.output().unwrap();
        assert_refused(name, &fixture, &output, expected);
    }

    // Look-alike `core::slice::<impl [T]>::len`,
    // `core::ptr::const_ptr::<impl *const T>::add`, and
    // `core::num::<impl u64>::checked_add` cannot reach the call table.
    // Defining inherent impls on primitive types requires
    // `#![feature(rustc_attrs)]` + `#![rustc_coherence_is_core]`, which the
    // closed positive feature allowlist now rejects before macro expansion.
    let method_spoof = b"\
        #![feature(rustc_attrs)]\n\
        #![rustc_coherence_is_core]\n\
        pub mod core {\n\
            pub mod slice {\n\
                impl<T> [T] { pub fn len(&self) -> usize { 7 } }\n\
            }\n\
            pub mod ptr {\n\
                pub mod const_ptr {\n\
                    impl<T> *const T {\n\
                        pub unsafe fn add(self, _count: usize) -> Self { self }\n\
                    }\n\
                }\n\
            }\n\
            pub mod num {\n\
                impl u64 {\n\
                    pub fn checked_add(self, _rhs: Self) -> Option<Self> { Some(7) }\n\
                }\n\
            }\n\
        }\n\
        pub fn selected(s: &[u8]) -> usize { s.len() }\n\
        pub fn checked(x: u64) -> Option<u64> { x.checked_add(1) }\n\
        pub unsafe fn add(p: *const u8) -> *const u8 { unsafe { p.add(1) } }\n";
    for sel in ["--select=selected", "--select=checked"] {
        let fixture = Capture::new(method_spoof);
        let output = fixture.command_with("core", true).arg(sel).output().unwrap();
        assert_refused(
            &format!("method spoof ({sel})"),
            &fixture,
            &output,
            "#![feature(rustc_attrs)] is unsupported",
        );
    }

    // Without the sysroot `core` (`#![no_core]`), the closed positive feature
    // allowlist refuses `#![feature(no_core, lang_items, rustc_attrs)]` on
    // normal crates, and even under `--stdlib-crate=core` (where those
    // features are pinned), `s.len()` and `x.checked_add(1)` cannot spoof core
    // contracts: they run the crate's own bodies and fall through to
    // unsupported type or profile refusals.
    let no_core_spoof = b"\
        #![feature(no_core, lang_items, rustc_attrs)]\n\
        #![no_core]\n\
        #![rustc_coherence_is_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for usize {}\n\
        impl Copy for u64 {}\n\
        #[lang = \"legacy_receiver\"] pub trait LegacyReceiver: PointeeSized {}\n\
        impl<T: PointeeSized> LegacyReceiver for &T {}\n\
        pub mod core {\n\
            pub mod option {\n\
                pub enum Option<T> { None, Some(T) }\n\
            }\n\
            pub mod slice {\n\
                impl<T> [T] { pub fn len(&self) -> usize { 7 } }\n\
            }\n\
            pub mod num {\n\
                impl u64 {\n\
                    pub fn checked_add(self, _rhs: Self) -> super::option::Option<Self> {\n\
                        super::option::Option::Some(self)\n\
                    }\n\
                }\n\
            }\n\
        }\n\
        pub fn selected(s: &[u8]) -> usize { s.len() }\n\
        pub fn checked(x: u64) -> crate::core::option::Option<u64> { x.checked_add(1) }\n";
    for sel in ["--select=selected", "--select=checked"] {
        let fixture = Capture::new(no_core_spoof);
        let output = fixture.command_with("core", true).arg(sel).output().unwrap();
        assert_refused(
            &format!("no_core spoof ({sel})"),
            &fixture,
            &output,
            "lang_items, no_core, rustc_attrs",
        );
    }

    let stdlib_fixture = Capture::new(no_core_spoof);
    let stdlib_output = stdlib_fixture
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected"])
        .output()
        .unwrap();
    assert_refused(
        "no_core stdlib spoof",
        &stdlib_fixture,
        &stdlib_output,
        // `s.len()` reaches the crate's own `<[T]>::len::<u8>` instance,
        // never the trusted slice contract, and that body is not Profile v1.
        "--stdlib-crate admits only Profile v1 bodies",
    );
    let stdlib_checked_fixture = Capture::new(no_core_spoof);
    let stdlib_checked_output = stdlib_checked_fixture
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=checked"])
        .output()
        .unwrap();
    assert_refused(
        "no_core stdlib spoof checked",
        &stdlib_checked_fixture,
        &stdlib_checked_output,
        // The local generic `Option<u64>` reaches the instantiation's
        // `Freeze` check, which `rustc` cannot answer in a crate without a
        // `freeze` language item, so the compilation fails closed.
        "rustc rejected the compilation",
    );
}

/// Compile `src` as an `rlib` (or `.rmeta` when `extra` asks for metadata
/// only) named `name` against the pinned sysroot, for `--extern` fixtures.
fn compile_extern_dep(dir: &Path, name: &str, src: &str, out: &str, extra: &[&str]) -> PathBuf {
    let sysroot_dir = sysroot();
    let rs = dir.join(format!("{name}_{out}.rs"));
    std::fs::write(&rs, src).unwrap();
    let artifact = dir.join(out);
    let compile = Command::new(sysroot_dir.join("bin/rustc"))
        .current_dir(dir)
        .env("RUSTC_BOOTSTRAP", "1")
        .arg(&rs)
        .args(["--edition=2024", &format!("--crate-name={name}"), "--crate-type=rlib"])
        .args(["--target=x86_64-unknown-linux-gnu", "-Cpanic=abort", "-L", &dir.to_string_lossy()])
        .args(extra)
        .arg("--sysroot")
        .arg(&sysroot_dir)
        .arg("-o")
        .arg(&artifact)
        .output()
        .expect("run rustc for --extern fixture");
    assert!(compile.status.success(), "compile {name} failed: {}", stderr(&compile));
    artifact
}

fn extern_flag(name: &str, path: &Path) -> String {
    format!("--extern={name}={}", path.display())
}

/// Run a library `--select` capture of `src` with `extra` flags.
fn capture_with_externs(src: &str, select: &str, extra: &[String]) -> (Capture, Output) {
    let fixture = Capture::new(src.as_bytes());
    let out = fixture
        .command()
        .arg("--panic=abort")
        .arg(format!("--select={select}"))
        .args(extra)
        .output()
        .unwrap();
    (fixture, out)
}

fn assert_extern_refusal(fixture: &Capture, out: &Output, needle: &str) {
    assert_eq!(out.status.code(), Some(1), "{needle}: {out:?}");
    let failure = status(out);
    assert_ne!(failure["status"], "captured", "{needle}: {failure}");
    assert!(
        failure.to_string().contains(needle) || stderr(out).contains(needle),
        "expected {needle:?} in {failure} / {}",
        stderr(out)
    );
    fixture.assert_no_capture_artifacts();
}

const EXTERN_DEP_SRC: &str = "pub fn helper(x: u64) -> u64 { x.wrapping_add(1) }\n\
    pub fn die() -> ! { loop {} }\n\
    pub const DEP_CONST: u64 = 7;\n\
    #[derive(Clone, Copy)]\n\
    pub struct DepValue(pub u64);\n\
    pub struct DepDrop(pub u64);\n\
    impl Drop for DepDrop { fn drop(&mut self) {} }\n\
    #[macro_export]\n\
    macro_rules! dep_double { ($x:expr) => { $x.wrapping_mul(2) }; }\n";

/// A multi-module library whose unselected module uses an `--extern` crate
/// captures its selected pure-Rust roots, pinning the artifact's SHA-256 in
/// `configuration.externs` (for both `.rlib` and `.rmeta`), while captures
/// without `--extern` keep omitting the field.
#[test]
fn selected_unit_admits_pinned_extern_used_only_by_unselected_modules() {
    let deps = tempfile::tempdir().unwrap();
    let rlib = compile_extern_dep(deps.path(), "dep", EXTERN_DEP_SRC, "libdep.rlib", &[]);
    let rmeta = compile_extern_dep(
        deps.path(),
        "dep",
        EXTERN_DEP_SRC,
        "libdep.rmeta",
        &["--emit=metadata", "-Zalways-encode-mir"],
    );
    let src = "mod uses_dep {\n\
            pub fn call(x: u64) -> u64 { dep::helper(x) + dep::DEP_CONST }\n\
            pub fn hold(v: dep::DepValue) -> u64 { v.0 }\n\
            pub fn drops(v: dep::DepDrop) -> u64 { let _d = v; 0 }\n\
        }\n\
        pub mod pure {\n\
            pub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n\
            pub fn folded() -> u64 { dep::DEP_CONST.wrapping_add(dep::dep_double!(3u64)) }\n\
        }\n\
        pub fn outer(x: u64) -> u64 { uses_dep::call(x) + uses_dep::hold(dep::DepValue(x)) }\n";
    for artifact in [&rlib, &rmeta] {
        let (fixture, out) =
            capture_with_externs(src, "pure::selected", &[extern_flag("dep", artifact)]);
        assert!(out.status.success(), "{}: {}", artifact.display(), stdout(&out));
        let manifest = fixture.manifest();
        let digest = sha256_hex(&std::fs::read(artifact).unwrap());
        assert_eq!(manifest["configuration"]["externs"], serde_json::json!({ "dep": digest }));
        assert!(manifest["configuration"].get("pruned_native_libraries").is_none(), "{manifest}");
        assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 1, "{manifest}");
    }
    // Constants and declarative macros from the pinned crate are folded into
    // the captured MIR before capture sees it.
    let (fixture, out) = capture_with_externs(src, "pure::folded", &[extern_flag("dep", &rlib)]);
    assert!(out.status.success(), "{}", stdout(&out));
    assert!(fixture.manifest()["configuration"]["externs"]["dep"].is_string());

    // A diagnostic that points into the pinned crate's sources makes rustc
    // probe them for a snippet; that probe is not a capture input, so the
    // capture fails with the compiler's own error.
    let (fixture, out) = capture_with_externs(
        "pub fn selected(x: u64) -> u64 { x }\npub fn bad() -> u64 { dep::helper(true) }\n",
        "selected",
        &[extern_flag("dep", &rlib)],
    );
    assert_eq!(status(&out)["status"], "compiler_failed", "{}", stdout(&out));
    assert!(stderr(&out).contains("dep_libdep.rlib.rs"), "{}", stderr(&out));
    assert!(!stderr(&out).contains("undeclared compiler read"), "{}", stderr(&out));
    fixture.assert_no_capture_artifacts();

    let (plain, out) = capture_with_externs(
        "pub mod pure { pub fn selected(x: u64) -> u64 { x.wrapping_add(1) } }\n",
        "pure::selected",
        &[],
    );
    assert!(out.status.success(), "{}", stdout(&out));
    assert!(plain.manifest()["configuration"].get("externs").is_none());
}

/// Selected MIR that calls into, holds a type from, or drops a value from a
/// pinned `--extern` crate stays refused by the MIR admission gates, while
/// `--assume-stub` boundaries and diverging calls (lowered to unreachable
/// `unsupported` terminators) are the only admitted contact points.
#[test]
fn selected_unit_refuses_runtime_calls_types_and_drop_glue_from_pinned_externs() {
    let deps = tempfile::tempdir().unwrap();
    let rlib = compile_extern_dep(deps.path(), "dep", EXTERN_DEP_SRC, "libdep.rlib", &[]);
    let flag = [extern_flag("dep", &rlib)];
    let src = "pub fn calls(x: u64) -> u64 { dep::helper(x) }\n\
        pub fn holds(x: u64) -> u64 { let v = dep::DepValue(x); v.0 }\n\
        pub fn takes(v: dep::DepValue) -> u64 { v.0 }\n\
        pub fn drops(x: u64) -> u64 { let _d = dep::DepDrop(x); x }\n\
        pub fn reifies() -> u64 { let f: fn(u64) -> u64 = dep::helper; f(1) }\n\
        fn wraps(x: u64) -> u64 { dep::helper(x) }\n\
        pub fn via_stub(x: u64) -> u64 { wraps(x) }\n\
        pub fn diverges(x: u64) -> u64 { if x == 0 { dep::die() } x }\n";
    for (root, reason) in [
        ("calls", "calls to external function `dep::helper` are unsupported"),
        ("holds", "unsupported type: dep::DepValue"),
        ("takes", "unsupported type: dep::DepValue"),
        ("drops", "unsupported type: dep::DepDrop"),
        ("reifies", "unsupported type"),
        ("via_stub", "calls to external function `dep::helper` are unsupported"),
    ] {
        let (fixture, out) = capture_with_externs(src, root, &flag);
        assert_eq!(out.status.code(), Some(1), "{root} must be refused: {}", stdout(&out));
        let failure = status(&out);
        assert_eq!(failure["status"], "unsupported", "{root}: {failure}");
        assert!(failure.to_string().contains(reason), "{root}: expected {reason:?} in {failure}");
        fixture.assert_no_capture_artifacts();
    }
    let mut stub = flag.to_vec();
    stub.push("--assume-stub=wraps".to_owned());
    let (fixture, out) = capture_with_externs(src, "via_stub", &stub);
    assert!(out.status.success(), "{}", stdout(&out));
    assert_eq!(fixture.manifest()["configuration"]["assumed_stubs"], serde_json::json!(["wraps"]));
    let (fixture, out) = capture_with_externs(src, "diverges", &flag);
    assert!(out.status.success(), "{}", stdout(&out));
    assert!(fixture.lean_source().contains("unsupported"), "{}", fixture.lean_source());
}

/// Each declared artifact passes the metadata admission gates even when
/// nothing names it: proc-macro, reserved-name, language-item,
/// global-allocator, panic-runtime, duplicate, and sysroot-artifact
/// `--extern`s are refused, as are sysroot crates loaded after an `--extern`.
#[test]
fn selected_unit_extern_admission_refuses_unsafe_dependency_artifacts() {
    let deps = tempfile::tempdir().unwrap();
    let dir = deps.path();
    let clean_src = "pub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n";
    let plain =
        compile_extern_dep(dir, "plain", "#![no_std]\npub fn f() {}\n", "libplain.rlib", &[]);
    let plain_copy = dir.join("libplain_copy.rlib");
    std::fs::copy(&plain, &plain_copy).unwrap();
    let spoof =
        compile_extern_dep(dir, "core", "#![no_std]\npub fn f() {}\n", "libspoof.rlib", &[]);
    let lang = compile_extern_dep(
        dir,
        "lang",
        "#![no_std]\n#[panic_handler]\nfn p(_: &core::panic::PanicInfo<'_>) -> ! { loop {} }\n",
        "liblang.rlib",
        &[],
    );
    let alloc = compile_extern_dep(
        dir,
        "galloc",
        "use std::alloc::{GlobalAlloc, Layout, System};\npub struct A;\n\
         unsafe impl GlobalAlloc for A {\n\
             unsafe fn alloc(&self, l: Layout) -> *mut u8 { unsafe { System.alloc(l) } }\n\
             unsafe fn dealloc(&self, p: *mut u8, l: Layout) { unsafe { System.dealloc(p, l) } }\n\
         }\n#[global_allocator]\nstatic G: A = A;\n",
        "libgalloc.rlib",
        &[],
    );
    let runtime = compile_extern_dep(
        dir,
        "rt",
        "#![no_std]\n#![feature(panic_runtime)]\n#![panic_runtime]\n",
        "librt.rlib",
        &[],
    );
    let mac_rs = dir.join("mac.rs");
    std::fs::write(&mac_rs, "extern crate proc_macro;\n#[proc_macro]\npub fn m(i: proc_macro::TokenStream) -> proc_macro::TokenStream { i }\n").unwrap();
    let mac_so = dir.join("libmac.so");
    let mac = Command::new(sysroot().join("bin/rustc"))
        .arg(&mac_rs)
        .args(["--edition=2024", "--crate-type=proc-macro", "--crate-name=mac", "--sysroot"])
        .arg(sysroot())
        .arg("-o")
        .arg(&mac_so)
        .output()
        .unwrap();
    assert!(mac.status.success(), "{}", stderr(&mac));
    let mac_rlib = dir.join("libmac.rlib");
    std::fs::copy(&mac_so, &mac_rlib).unwrap();
    let sysroot_libc =
        std::fs::read_dir(sysroot().join("lib/rustlib/x86_64-unknown-linux-gnu/lib"))
            .unwrap()
            .map(|e| e.unwrap().path())
            .find(|p| {
                let name = p.file_name().unwrap().to_string_lossy().into_owned();
                name.starts_with("liblibc-") && name.ends_with(".rmeta")
            })
            .expect("sysroot liblibc rmeta");

    for (src, flags, needle) in [
        (clean_src, vec![extern_flag("shim", &spoof)], "reserved or sysroot crate name `core`"),
        (
            "#![no_std]\npub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n",
            vec![extern_flag("lang", &lang)],
            "language item PanicImpl",
        ),
        (clean_src, vec![extern_flag("galloc", &alloc)], "#[global_allocator] in external crate"),
        (clean_src, vec![extern_flag("rt", &runtime)], "runtime"),
        (clean_src, vec![extern_flag("mac", &mac_so)], "`.rlib` or `.rmeta`"),
        (clean_src, vec![extern_flag("mac", &mac_rlib)], "mac"),
        (clean_src, vec![extern_flag("libc", &sysroot_libc)], "target sysroot artifact"),
        (
            clean_src,
            vec![extern_flag("plain", &plain), extern_flag("plain_copy", &plain_copy)],
            "not loaded as its own crate",
        ),
        (
            "#![no_std]\nextern crate plain;\nextern crate std;\n\
             pub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n",
            vec![extern_flag("plain", &plain)],
            "loaded after an --extern crate",
        ),
        (clean_src, vec![extern_flag("std", &plain)], "invalid or reserved --extern crate name"),
    ] {
        let (fixture, out) = capture_with_externs(src, "selected", &flags);
        if needle.starts_with("invalid or reserved") {
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            fixture.assert_no_capture_artifacts();
            continue;
        }
        assert_extern_refusal(&fixture, &out, needle);
    }

    // A `no_std` crate whose `compiler_builtins` loads after the `no_std`
    // `--extern` is admitted: `compiler_builtins` depends only on `core`.
    let (fixture, out) = capture_with_externs(
        "#![no_std]\npub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n\
         pub fn unselected() { plain::f() }\n",
        "selected",
        &[extern_flag("plain", &plain)],
    );
    assert!(out.status.success(), "{}", stdout(&out));
    assert!(fixture.manifest()["configuration"]["externs"]["plain"].is_string());

    // Whole-crate, binary, and `--stdlib-crate` captures still refuse
    // `--extern` before running the compiler.
    for extra in [["--scope=crate"], ["--crate-type=bin"], ["--stdlib-crate=core"]] {
        let fixture = Capture::new(clean_src.as_bytes());
        let out = fixture.command().args(extra).arg(extern_flag("plain", &plain)).output().unwrap();
        assert_ne!(out.status.code(), Some(0), "{extra:?}: {out:?}");
        fixture.assert_no_capture_artifacts();
    }
}

/// `#[link]` native-library directives, crate-local or from an `--extern`
/// crate, need `--allow-pruned-native-libraries` and are then recorded in
/// `configuration.pruned_native_libraries`.
#[test]
fn selected_unit_native_library_directives_require_explicit_opt_in() {
    let deps = tempfile::tempdir().unwrap();
    let linked = compile_extern_dep(
        deps.path(),
        "linked",
        "#[link(name = \"m\")]\nunsafe extern \"C\" { pub fn cos(x: f64) -> f64; }\n",
        "liblinked.rlib",
        &[],
    );
    let clean = "pub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n";
    let local = "#[link(name = \"m\")]\nunsafe extern \"C\" { fn cos(x: f64) -> f64; }\n\
        pub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n";
    let allow = "--allow-pruned-native-libraries".to_owned();
    for (src, mut flags, needle) in [
        (clean, vec![extern_flag("linked", &linked)], "--extern crate native libraries"),
        (local, vec![], "crate-local native libraries are unsupported"),
    ] {
        let (fixture, out) = capture_with_externs(src, "selected", &flags);
        assert_extern_refusal(&fixture, &out, needle);
        flags.push(allow.clone());
        let (fixture, out) = capture_with_externs(src, "selected", &flags);
        assert!(out.status.success(), "{needle}: {}", stdout(&out));
        assert_eq!(fixture.manifest()["configuration"]["pruned_native_libraries"], true);
    }
    // The opt-in alone, with no directive present, records nothing.
    let (fixture, out) = capture_with_externs(clean, "selected", &[allow]);
    assert!(out.status.success(), "{}", stdout(&out));
    assert!(fixture.manifest()["configuration"].get("pruned_native_libraries").is_none());
}
