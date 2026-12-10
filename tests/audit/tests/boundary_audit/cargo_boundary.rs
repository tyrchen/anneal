// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `check_cargo_boundary`: workspace members, path dependencies, and the
//! two- and three-zone Cargo boundary lattices.

use super::*;

/// Verifies that `check_cargo_boundary` rejects Cargo workspace members
/// outside `trusted/` and `tests/`, rejects reverse `trusted/` -> `tests/` and
/// out-of-`trusted/` `path` dependencies, and enforces `publish = false` and
/// build-script prohibition on `tests/` crates.
#[test]
fn rejects_cargo_workspace_members_and_path_deps_outside_trusted() {
    let checkout = repo_root();
    let mut fix = TempFixture::new(None);
    common::copy_cargo_workspace_manifests(&checkout, &fix.root);
    fs::copy(checkout.join("Cargo.lock"), fix.root.join("Cargo.lock")).unwrap();
    check_cargo_boundary(&fix.root).unwrap();

    fs::create_dir_all(fix.root.join("misc/untrusted-helper/src")).unwrap();
    fs::write(
        fix.root.join("misc/untrusted-helper/Cargo.toml"),
        b"[package]\nname = \"untrusted-helper\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(fix.root.join("misc/untrusted-helper/src/lib.rs"), b"").unwrap();
    fs::write(
        fix.root.join("Cargo.toml"),
        b"[workspace]\nresolver = \"2\"\nmembers = [\n    \"trusted/rustc-capture\",\n    \"trusted/cargo-anneal\",\n    \"misc/untrusted-helper\",\n]\n",
    )
    .unwrap();
    let err_member = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_member.message.contains(
            "workspace member outside trusted/, tests/, crates/, tools/, or experimental: misc/untrusted-helper"
        ),
        "unexpected error: {err_member}"
    );

    // Reverse edge `trusted/` -> `tests/` must be rejected in both
    // `[dependencies]` and `[dev-dependencies]`.
    fs::copy(checkout.join("Cargo.toml"), fix.root.join("Cargo.toml")).unwrap();
    for section in ["dependencies", "dev-dependencies"] {
        fs::write(
            fix.root.join("trusted/rustc-capture/Cargo.toml"),
            format!(
                "[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[{section}]\nanneal-audit-tests = {{ path = \"../../tests/audit\" }}\n"
            ),
        )
        .unwrap();
        let err_rev = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
        assert!(
            err_rev
                .message
                .contains("trusted/rustc-capture (TrustedRing1) path dependency violates monotonic boundary targeting tests/audit (Tests)"),
            "unexpected error for {section}: {err_rev}"
        );
    }

    fs::write(
        fix.root.join("trusted/rustc-capture/Cargo.toml"),
        b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\nuntrusted-helper = { path = \"../../misc/untrusted-helper\" }\n",
    )
    .unwrap();
    let err_dep = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(err_dep.message.contains(
        "trusted/rustc-capture path dependency points outside trusted/, tests/, crates/, or tools/: misc/untrusted-helper"
    ));

    fs::copy(
        checkout.join("trusted/rustc-capture/Cargo.toml"),
        fix.root.join("trusted/rustc-capture/Cargo.toml"),
    )
    .unwrap();

    // Test crates under `tests/` must declare `publish = false`, forbid
    // `build.rs`, and reject path dependencies outside `trusted/` and `tests/`.
    fs::write(
        fix.root.join("tests/audit/Cargo.toml"),
        b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    let err_publish = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_publish
            .message
            .contains("non-trusted test crate must set publish = false in tests/audit/Cargo.toml"),
        "unexpected error: {err_publish}"
    );
    fs::write(
        fix.root.join("tests/audit/Cargo.toml"),
        b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[dependencies]\nuntrusted-helper = { path = \"../../misc/untrusted-helper\" }\n",
    )
    .unwrap();
    let err_test_dep =
        fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_test_dep.message.contains(
            "tests/audit path dependency points outside trusted/, tests/, crates/, or tools/: misc/untrusted-helper"
        ),
        "unexpected error: {err_test_dep}"
    );
    fs::copy(checkout.join("tests/audit/Cargo.toml"), fix.root.join("tests/audit/Cargo.toml"))
        .unwrap();
    fs::write(fix.root.join("tests/audit/build.rs"), b"fn main() {}\n").unwrap();
    let err_test_build =
        fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_test_build.message.contains("disallowed build script tests/audit/build.rs"),
        "unexpected error: {err_test_build}"
    );
    fs::remove_file(fix.root.join("tests/audit/build.rs")).unwrap();
    fs::create_dir_all(fix.root.join(".cargo")).unwrap();
    fs::write(fix.root.join(".cargo/config.toml"), b"[build]\nrustc-wrapper = \"evil\"\n").unwrap();
    let err_cargo_cfg =
        fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_cargo_cfg
            .message
            .contains("forbidden Cargo/toolchain override at repository root: .cargo")
    );
    fs::remove_dir_all(fix.root.join(".cargo")).unwrap();

    fs::write(fix.root.join("rust-toolchain.toml"), b"[toolchain]\nchannel = \"nightly\"\n")
        .unwrap();
    let err_toolchain =
        fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_toolchain
            .message
            .contains("forbidden Cargo/toolchain override at repository root: rust-toolchain.toml")
    );
    fs::remove_file(fix.root.join("rust-toolchain.toml")).unwrap();

    fs::write(
        fix.root.join("Cargo.toml"),
        b"[workspace]\nresolver = \"2\"\nmembers = [\"trusted/rustc-capture\"]\n[patch.crates-io]\nserde = { path = \"crates/untrusted-helper\" }\n",
    )
    .unwrap();
    let err_patch = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_patch.message.contains("root Cargo.toml may contain only [workspace]"),
        "unexpected error: {err_patch}"
    );
    fs::copy(checkout.join("Cargo.toml"), fix.root.join("Cargo.toml")).unwrap();

    fs::write(
        fix.root.join("Cargo.lock"),
        b"version = 4\n[[package]]\nname = \"evil\"\nversion = \"0.1.0\"\nsource = \"git+https://example.com/evil.git#deadbeef\"\n",
    )
    .unwrap();
    let err_lock = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(err_lock.message.contains("untrusted dependency source in Cargo.lock for evil"));
    fs::remove_file(fix.root.join("Cargo.lock")).unwrap();

    fs::write(
        fix.root.join("Cargo.lock"),
        b"version = 4\n[[package]]\nname = \"rogue-local\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    let err_rogue_lock =
        fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_rogue_lock
            .message
            .contains("untrusted local package without source in Cargo.lock: rogue-local"),
        "unexpected error: {err_rogue_lock}"
    );
    fs::remove_file(fix.root.join("Cargo.lock")).unwrap();

    fs::copy(checkout.join("Cargo.lock"), fix.root.join("Cargo.lock")).unwrap();
    fs::copy(checkout.join("flake.nix"), fix.root.join("flake.nix")).unwrap();
    fs::copy(checkout.join("flake.lock"), fix.root.join("flake.lock")).unwrap();
    fs::copy(
        checkout.join("trusted/root-manifest.sha256"),
        fix.root.join("trusted/root-manifest.sha256"),
    )
    .unwrap();
    check_cargo_boundary(&fix.root).unwrap();

    fs::write(fix.root.join("flake.nix"), b"{ }\n").unwrap();
    let err_manifest =
        fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_manifest.message.contains("root TCB manifest digest mismatch for flake.nix"),
        "unexpected error: {err_manifest}"
    );

    // Symlinked, oversized, or unreadable root-manifest.sha256 / Cargo.lock
    // must fail closed rather than silently skipping verification.
    fs::copy(checkout.join("flake.nix"), fix.root.join("flake.nix")).unwrap();

    // 1. Symlinked trusted/root-manifest.sha256 fails closed (`code == 1`)
    // inside `verify_root_manifest_sha256`.
    fs::remove_file(fix.root.join("trusted/root-manifest.sha256")).unwrap();
    symlink(
        checkout.join("trusted/root-manifest.sha256"),
        fix.root.join("trusted/root-manifest.sha256"),
    )
    .unwrap();
    let err_sym_manifest = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_sym_manifest.code, 1, "expected policy error: {err_sym_manifest}");
    assert!(
        (err_sym_manifest.message.contains("symbolic links")
            || err_sym_manifest.message.contains("expected a regular file"))
            && err_sym_manifest.message.contains("root-manifest.sha256"),
        "expected O_NOFOLLOW/regular-file guard for root-manifest.sha256, got: {err_sym_manifest}"
    );

    // 2. Oversized `trusted/root-manifest.sha256` (> 4 MiB) hits the size cap
    // (`code == 1`).
    fs::remove_file(fix.root.join("trusted/root-manifest.sha256")).unwrap();
    {
        let oversized = fs::File::create(fix.root.join("trusted/root-manifest.sha256")).unwrap();
        oversized.set_len(4 * 1024 * 1024 + 1).unwrap();
    }
    let err_cap_manifest = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_cap_manifest.code, 1, "expected policy error: {err_cap_manifest}");
    assert!(
        err_cap_manifest.message.contains("byte limit")
            && err_cap_manifest.message.contains("root-manifest.sha256"),
        "expected byte-limit guard for root-manifest.sha256, got: {err_cap_manifest}"
    );

    // 3. With `trusted/root-manifest.sha256` absent, `verify_cargo_lock` is
    // reached: symlinked `Cargo.lock` must be rejected by `verify_cargo_lock`
    // (`code == 1`).
    fs::remove_file(fix.root.join("trusted/root-manifest.sha256")).unwrap();
    fs::remove_file(fix.root.join("Cargo.lock")).unwrap();
    symlink(checkout.join("Cargo.lock"), fix.root.join("Cargo.lock")).unwrap();
    let err_sym_lock = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_sym_lock.code, 1, "expected policy error: {err_sym_lock}");
    assert!(
        (err_sym_lock.message.contains("symbolic links")
            || err_sym_lock.message.contains("expected a regular file"))
            && err_sym_lock.message.contains("Cargo.lock"),
        "expected O_NOFOLLOW/regular-file guard for Cargo.lock, got: {err_sym_lock}"
    );

    // 4. Oversized `Cargo.lock` (> 16 MiB) hits `verify_cargo_lock`'s 16 MiB
    // cap (`code == 1`).
    fs::remove_file(fix.root.join("Cargo.lock")).unwrap();
    {
        let oversized = fs::File::create(fix.root.join("Cargo.lock")).unwrap();
        oversized.set_len(16 * 1024 * 1024 + 1).unwrap();
    }
    let err_cap_lock = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_cap_lock.code, 1, "expected policy error: {err_cap_lock}");
    assert!(
        err_cap_lock.message.contains("byte limit") && err_cap_lock.message.contains("Cargo.lock"),
        "expected byte-limit guard for Cargo.lock, got: {err_cap_lock}"
    );
}

/// Verifies that the root-manifest check reads binary-mode (` *`) entries,
/// which `ci/update_root_manifest.py` and `sha256sum --check` also accept,
/// rejects uppercase digests, non-canonical paths, and whitespace-only lines
/// that the updater also rejects, and that a repository audit fails closed
/// (`code == 1`) when `trusted/root-manifest.sha256` is absent instead of
/// skipping the root build-file check.
#[test]
fn root_manifest_follows_updater_grammar_and_is_required_for_repository_audits() {
    let mut fix = TempFixture::new(None);
    copy_cargo_workspace(&fix.root);
    let manifest_path = fix.root.join("trusted/root-manifest.sha256");
    let text_mode = fs::read_to_string(&manifest_path).unwrap();
    let entries = |rewrite: &dyn Fn(&str) -> String| -> String {
        text_mode
            .lines()
            .map(|l| if l.is_empty() || l.starts_with('#') { format!("{l}\n") } else { rewrite(l) })
            .collect()
    };

    // 1. Binary-mode entries verify like text-mode entries.
    fs::write(&manifest_path, entries(&|l| format!("{} *{}\n", &l[..64], &l[66..]))).unwrap();
    check_cargo_boundary(&fix.root).unwrap();

    // 2. Uppercase digests are malformed, as in the updater.
    fs::write(
        &manifest_path,
        entries(&|l| format!("{}{}\n", l[..64].to_ascii_uppercase(), &l[64..])),
    )
    .unwrap();
    let err_upper = check_cargo_boundary(&fix.root).unwrap_err();
    assert_eq!(err_upper.code, 1, "expected policy error: {err_upper}");
    assert!(
        err_upper.message.contains("malformed line in root-manifest.sha256"),
        "unexpected error: {err_upper}"
    );

    // 3. A non-canonical path is malformed even when its digest matches, as
    // is a whitespace-only line, which `sha256sum --check --strict` rejects.
    let capture_toml = "trusted/rustc-capture/Cargo.toml";
    let capture_digest = sha256_file(&fix.root.join(capture_toml), "test").unwrap();
    for extra in [
        format!("{capture_digest}  trusted//rustc-capture/Cargo.toml\n"),
        "   \n".into(),
        format!("# note\r{capture_digest}  {capture_toml}\n"),
    ] {
        fs::write(&manifest_path, format!("{text_mode}{extra}")).unwrap();
        let err = check_cargo_boundary(&fix.root).unwrap_err();
        assert_eq!(err.code, 1, "expected policy error for {extra:?}: {err}");
        assert!(
            err.message.contains("malformed line in root-manifest.sha256"),
            "unexpected error for {extra:?}: {err}"
        );
    }
    fs::write(&manifest_path, format!("{text_mode}{capture_digest}  {capture_toml}\n")).unwrap();
    check_cargo_boundary(&fix.root).unwrap();

    // 4. Without the manifest, the library check still passes for synthetic
    // workspaces, but the repository audit fails closed.
    fs::remove_file(&manifest_path).unwrap();
    check_cargo_boundary(&fix.root).unwrap();
    let err_missing = fix.check_expected(Some(1), Some("cargo-boundary"), Some(false)).unwrap_err();
    assert!(
        err_missing.message.contains("requires trusted/root-manifest.sha256"),
        "unexpected error: {err_missing}"
    );
}

/// Exhaustively exercises all 12 positive and negative cases of the two-zone
/// monotonic Cargo workspace lattice (`WorkspaceZone::Trusted = 0 <
/// WorkspaceZone::Tests = 1`) inside a `anneal-testkit` `WorkspaceBuilder`.
#[test]
fn enforces_two_zone_monotonic_cargo_boundary_lattice() {
    use std::time::Duration;

    let checkout = repo_root();
    let mut ws =
        anneal_testkit::WorkspaceBuilder::new("anneal-lattice-audit-", Duration::from_secs(10))
            .unwrap();
    ws.seed_minimal_audit_locks(&checkout).unwrap();

    let base_root_toml = "\
[workspace]
resolver = \"2\"
members = [
    \"trusted/rustc-capture\",
    \"trusted/cargo-anneal\",
    \"trusted/audit\",
    \"tests/testkit\",
    \"tests/audit\",
]
";
    let reset_manifests = |ws: &mut anneal_testkit::WorkspaceBuilder| {
        ws.write_work_file("Cargo.toml", base_root_toml.as_bytes()).unwrap();
        ws.write_work_file(
            "trusted/rustc-capture/Cargo.toml",
            b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        ws.write_work_file(
            "trusted/cargo-anneal/Cargo.toml",
            b"[package]\nname = \"cargo-anneal\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        ws.write_work_file(
            "trusted/audit/Cargo.toml",
            b"[package]\nname = \"anneal-audit\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\ncargo-anneal = { path = \"../cargo-anneal\", default-features = false }\n",
        )
        .unwrap();
        ws.write_work_file(
            "tests/testkit/Cargo.toml",
            b"[package]\nname = \"anneal-testkit\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
        )
        .unwrap();
        ws.write_work_file(
            "tests/audit/Cargo.toml",
            b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[dependencies]\nanneal-audit = { path = \"../../trusted/audit\" }\nanneal-testkit = { path = \"../testkit\" }\n",
        )
        .unwrap();
        ws.write_work_file("trusted/cargo-anneal/build.rs", b"fn main() {}\n").unwrap();
        ws.write_work_file(
            "Cargo.lock",
            b"version = 4\n\
[[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"cargo-anneal\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"anneal-audit\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"anneal-testkit\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
    };

    // Cases 1–3: `trusted/* -> trusted/*` (`0 <= 0`), `tests/* -> trusted/*`
    // (`0 <= 1`), and `tests/* -> tests/testkit` (`1 <= 1`) in `[dependencies]`
    // all pass.
    reset_manifests(&mut ws);
    check_cargo_boundary(ws.work_dir()).unwrap();

    // Case 4: `tests/* -> tests/testkit` across `[dev-dependencies]`,
    // `[dev_dependencies]`, and `[target.'cfg(unix)'.dev-dependencies]` passes.
    for section in ["dev-dependencies", "dev_dependencies", "target.'cfg(unix)'.dev-dependencies"] {
        reset_manifests(&mut ws);
        ws.write_work_file(
            "tests/audit/Cargo.toml",
            format!(
                "[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[{section}]\nanneal-testkit = {{ path = \"../testkit\" }}\n"
            )
            .as_bytes(),
        )
        .unwrap();
        check_cargo_boundary(ws.work_dir()).unwrap();
    }

    // Cases 5–7: `trusted/* -> tests/testkit` (`1 <= 0` violated) fails across
    // every dependency table spelling (`dependencies`, `dev-dependencies`,
    // `dev_dependencies`, `build-dependencies`, `build_dependencies`, and
    // `[target.<cfg>.*]`).
    for section in [
        "dependencies",
        "dev-dependencies",
        "dev_dependencies",
        "build-dependencies",
        "build_dependencies",
        "target.'cfg(unix)'.dependencies",
        "target.'cfg(unix)'.dev-dependencies",
    ] {
        reset_manifests(&mut ws);
        ws.write_work_file(
            "trusted/cargo-anneal/Cargo.toml",
            format!(
                "[package]\nname = \"cargo-anneal\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[{section}]\nanneal-testkit = {{ path = \"../../tests/testkit\" }}\n"
            )
            .as_bytes(),
        )
        .unwrap();
        let err = check_cargo_boundary(ws.work_dir()).unwrap_err();
        assert_eq!(err.code, 1, "{section}: {err}");
        assert_eq!(err.phase, "cargo-boundary", "{section}: {err}");
        assert!(
            err.message.contains("violates monotonic boundary targeting tests/testkit"),
            "{section}: {err}"
        );
    }

    // Case 8: `tests/*` crates omitting `publish = false`, setting
    // `publish = true`,
    // or setting `publish = ["crates-io"]` are rejected.
    for publish_line in ["", "publish = true\n", "publish = [\"crates-io\"]\n"] {
        reset_manifests(&mut ws);
        ws.write_work_file(
            "tests/testkit/Cargo.toml",
            format!(
                "[package]\nname = \"anneal-testkit\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{publish_line}"
            )
            .as_bytes(),
        )
        .unwrap();
        let err = check_cargo_boundary(ws.work_dir()).unwrap_err();
        assert_eq!(err.code, 1);
        assert!(err.message.contains("publish = false"), "{publish_line:?}: {err}");
    }

    // Case 9: `package.build`, `build.rs`, `proc-macro` targets (both
    // `proc-macro`/`proc_macro` and `crate-type`/`crate_type`), and target path
    // escapes (`../escape.rs`) fail closed in `tests/` (while explicit
    // `proc-macro = false` + `crate-type = ["rlib"]` is permitted).
    reset_manifests(&mut ws);
    ws.write_work_file(
        "tests/testkit/Cargo.toml",
        b"[package]\nname = \"anneal-testkit\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[lib]\nproc-macro = false\ncrate-type = [\"rlib\"]\n",
    )
    .unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();

    for (lib_lines, expected_err) in [
        ("proc-macro = true", "disallowed proc-macro target (lib.proc-macro)"),
        ("proc_macro = true", "disallowed proc-macro target (lib.proc_macro)"),
        ("proc-macro = \"false\"", "disallowed proc-macro target (lib.proc-macro)"),
        ("crate-type = [\"proc-macro\"]", "disallowed proc-macro crate-type (lib.crate-type)"),
        (
            "crate_type = [\"rlib\", \"proc-macro\"]",
            "disallowed proc-macro crate-type (lib.crate_type)",
        ),
        ("crate-type = \"rlib\"", "invalid lib.crate-type"),
    ] {
        reset_manifests(&mut ws);
        ws.write_work_file(
            "tests/testkit/Cargo.toml",
            format!(
                "[package]\nname = \"anneal-testkit\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[lib]\n{lib_lines}\n"
            )
            .as_bytes(),
        )
        .unwrap();
        let err = check_cargo_boundary(ws.work_dir()).unwrap_err();
        assert_eq!(err.code, 1, "{lib_lines}: {err}");
        assert!(err.message.contains(expected_err), "{lib_lines}: {err}");
    }

    reset_manifests(&mut ws);
    ws.write_work_file(
        "tests/testkit/Cargo.toml",
        b"[package]\nname = \"anneal-testkit\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\nbuild = \"build.rs\"\n",
    )
    .unwrap();
    assert!(
        check_cargo_boundary(ws.work_dir())
            .unwrap_err()
            .message
            .contains("disallowed package.build")
    );

    reset_manifests(&mut ws);
    ws.write_work_file("tests/testkit/build.rs", b"fn main() {}\n").unwrap();
    assert!(
        check_cargo_boundary(ws.work_dir())
            .unwrap_err()
            .message
            .contains("disallowed build script tests/testkit/build.rs")
    );
    fs::remove_file(ws.work_dir().join("tests/testkit/build.rs")).unwrap();

    reset_manifests(&mut ws);
    ws.write_work_file(
        "tests/testkit/Cargo.toml",
        b"[package]\nname = \"anneal-testkit\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[lib]\npath = \"../escape.rs\"\n",
    )
    .unwrap();
    assert!(
        check_cargo_boundary(ws.work_dir())
            .unwrap_err()
            .message
            .contains("escapes member directory")
    );

    // Case 10: `git` and custom `registry` dependencies are rejected.
    for dep_spec in [
        "evil = { git = \"https://example.com/repo.git\" }",
        "evil = { version = \"0.1\", registry = \"custom\" }",
    ] {
        reset_manifests(&mut ws);
        ws.write_work_file(
            "tests/testkit/Cargo.toml",
            format!(
                "[package]\nname = \"anneal-testkit\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[dependencies]\n{dep_spec}\n"
            )
            .as_bytes(),
        )
        .unwrap();
        let err = check_cargo_boundary(ws.work_dir()).unwrap_err();
        assert!(err.message.contains("disallowed git or custom-registry"), "{err}");
    }

    // Case 11: Path dependencies pointing to non-member crates inside `tests/`,
    // outside `trusted/` & `tests/`, or escaping the checkout all fail closed.
    ws.write_work_file(
        "tests/unlisted/Cargo.toml",
        b"[package]\nname = \"unlisted\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
    )
    .unwrap();
    reset_manifests(&mut ws);
    ws.write_work_file(
        "tests/audit/Cargo.toml",
        b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[dependencies]\nunlisted = { path = \"../unlisted\" }\n",
    )
    .unwrap();
    let err_nonmember = check_cargo_boundary(ws.work_dir()).unwrap_err();
    assert!(
        err_nonmember.message.contains("points to non-member crate: tests/unlisted"),
        "{err_nonmember}"
    );

    // Create an actual directory outside `ws.work_dir()` so canonicalization
    // succeeds and exercises the `strip_prefix(checkout_canon)` escape guard.
    let outside_dir = ws.root_dir().join("outside");
    fs::create_dir_all(&outside_dir).unwrap();
    fs::write(
        outside_dir.join("Cargo.toml"),
        b"[package]\nname = \"outside\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
    )
    .unwrap();
    reset_manifests(&mut ws);
    ws.write_work_file(
        "tests/audit/Cargo.toml",
        b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[dependencies]\nescape = { path = \"../../../outside\" }\n",
    )
    .unwrap();
    let err_escape = check_cargo_boundary(ws.work_dir()).unwrap_err();
    assert_eq!(err_escape.code, 1, "{err_escape}");
    assert!(
        err_escape.message.contains("escapes checkout"),
        "expected checkout-escape diagnostic, got: {err_escape}"
    );

    // Case 12: Unclean member paths (bare `trusted`, `tests`, trailing `/`,
    // or non-compliant `workspace.exclude` crates) are rejected.
    for (bad_member, expected_diag) in [
        ("trusted", "outside trusted/, tests/, crates/, tools/, or experimental: trusted"),
        ("tests", "outside trusted/, tests/, crates/, tools/, or experimental: tests"),
        ("crates", "outside trusted/, tests/, crates/, tools/, or experimental: crates"),
        ("tools", "outside trusted/, tests/, crates/, tools/, or experimental: tools"),
        ("trusted/", "unclean member path: trusted/"),
        ("tests/../trusted/audit", "unclean member path: tests/../trusted/audit"),
    ] {
        reset_manifests(&mut ws);
        ws.write_work_file(
            "Cargo.toml",
            format!(
                "[workspace]\nresolver = \"2\"\nmembers = [\"trusted/rustc-capture\", \"{bad_member}\"]\n"
            )
            .as_bytes(),
        )
        .unwrap();
        let err = check_cargo_boundary(ws.work_dir()).unwrap_err();
        assert_eq!(err.code, 1, "{bad_member}: {err}");
        assert!(err.message.contains(expected_diag), "{bad_member}: {err}");
    }

    reset_manifests(&mut ws);
    ws.write_work_file(
        "Cargo.toml",
        format!("{base_root_toml}exclude = [\"tests/unlisted\"]\n").as_bytes(),
    )
    .unwrap();
    ws.write_work_file(
        "tests/unlisted/Cargo.toml",
        b"[package]\nname = \"unlisted\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    let err_excl = check_cargo_boundary(ws.work_dir()).unwrap_err();
    assert!(err_excl.message.contains("publish = false"), "{err_excl}");

    ws.stage().unwrap().finish(Ok(())).unwrap();
}

/// Asserts that `check_cargo_boundary(dir)` fails as a `"cargo-boundary"`
/// policy rejection (`code == 1`) whose message contains `needle`.
fn assert_cargo_boundary_rejects(dir: &Path, needle: &str) {
    let err = check_cargo_boundary(dir).unwrap_err();
    assert_eq!(err.code, 1, "{needle}: {err}");
    assert_eq!(err.phase, "cargo-boundary", "{needle}: {err}");
    assert!(err.message.contains(needle), "expected {needle:?}, got: {err}");
}

/// Verifies the untrusted `tools/` zone (`WorkspaceZone::Tools = 2`):
/// - `tools/` crates may not be root `workspace.members` and must instead be
///   excluded standalone crates or workspaces;
/// - `trusted/` -> `tools/` and `tests/` -> `tools/` dependencies are rejected;
/// - `tools/` crates must set `publish = false` and forbid `build.rs`;
/// - `proc-macro = true` is allowed in `tools/` only;
/// - excluded standalone `[workspace]` tools under `tools/` require resolver
///   `"2"`, no `workspace.exclude`, and clean member paths, and validate
///   members and `Cargo.lock` provenance;
/// - `tools/` must be a regular directory free of symlinks and of
///   unregistered `Cargo.toml` / `Cargo.lock` files in any letter case;
/// - `[patch]` / `[replace]` are rejected in every member and excluded
///   manifest, and each `Cargo.lock` may list without a `source` only the
///   crates it resolves and their transitive `path` dependencies.
#[test]
fn enforces_three_zone_tools_cargo_boundary() {
    use std::time::Duration;

    let checkout = repo_root();
    let mut ws =
        anneal_testkit::WorkspaceBuilder::new("anneal-tools-zone-audit-", Duration::from_secs(10))
            .unwrap();
    ws.seed_minimal_audit_locks(&checkout).unwrap();

    let write_base = |ws: &mut anneal_testkit::WorkspaceBuilder,
                      members_extra: &str,
                      exclude: &str| {
        ws.write_work_file(
            "Cargo.toml",
            format!(
                "[workspace]\nresolver = \"2\"\nmembers = [\n    \"trusted/rustc-capture\",\n    \"tests/audit\",\n{members_extra}]\n{exclude}"
            )
            .as_bytes(),
        )
        .unwrap();
        ws.write_work_file(
            "trusted/rustc-capture/Cargo.toml",
            b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        ws.write_work_file(
            "tests/audit/Cargo.toml",
            b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
        )
        .unwrap();
        ws.write_work_file(
            "Cargo.lock",
            b"version = 4\n\
[[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
    };

    // Standalone excluded `[workspace]` under `tools/mytool` with
    // `proc-macro = true` passes.
    let mytool_ws_toml: &[u8] =
        b"[workspace]\nresolver = \"2\"\nmembers = [\"core\", \"macros\"]\n";
    let mytool_lock: &[u8] = b"version = 4\n[[package]]\nname = \"mytool-core\"\nversion = \"0.1.0\"\n[[package]]\nname = \"mytool-macros\"\nversion = \"0.1.0\"\n";
    let mytool_core_toml: &[u8] = b"[package]\nname = \"mytool-core\"\nversion = \"0.1.0\"\nedition = \"2021\"\npublish = false\n";
    write_base(&mut ws, "", "exclude = [\"tools/mytool\"]\n");
    ws.write_work_file("tools/mytool/Cargo.toml", mytool_ws_toml).unwrap();
    ws.write_work_file("tools/mytool/Cargo.lock", mytool_lock).unwrap();
    ws.write_work_file("tools/mytool/core/Cargo.toml", mytool_core_toml).unwrap();
    ws.write_work_file(
        "tools/mytool/macros/Cargo.toml",
        b"[package]\nname = \"mytool-macros\"\nversion = \"0.1.0\"\nedition = \"2021\"\npublish = false\n[lib]\nproc-macro = true\n[dependencies]\nmytool-core = { path = \"../core\" }\n",
    )
    .unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();

    // Unregistered `Cargo.toml` under `tools/` is rejected, in any letter
    // case.
    for name in ["Cargo.toml", "cargo.toml", "CARGO.TOML"] {
        ws.write_work_file(
            format!("tools/rogue/{name}"),
            b"[package]\nname = \"rogue\"\nversion = \"0.1.0\"\nedition = \"2021\"\npublish = false\n",
        )
        .unwrap();
        assert_cargo_boundary_rejects(
            ws.work_dir(),
            &format!("unregistered Cargo manifest under tools/: tools/rogue/{name}"),
        );
        fs::remove_dir_all(ws.work_dir().join("tools/rogue")).unwrap();
    }

    // A case variant next to a registered manifest is not the registered
    // path, so it is rejected too.
    ws.write_work_file("tools/mytool/core/cargo.toml", mytool_core_toml).unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "unregistered Cargo manifest under tools/: tools/mytool/core/cargo.toml",
    );
    fs::remove_file(ws.work_dir().join("tools/mytool/core/cargo.toml")).unwrap();

    // Unregistered `Cargo.lock` under `tools/` is rejected, in any letter
    // case, including a case variant beside the registered lockfile.
    for rel in [
        "tools/mytool/core/Cargo.lock",
        "tools/mytool/core/cargo.lock",
        "tools/mytool/core/CARGO.LOCK",
        "tools/mytool/Cargo.LOCK",
    ] {
        ws.write_work_file(rel, mytool_lock).unwrap();
        assert_cargo_boundary_rejects(
            ws.work_dir(),
            &format!("unregistered Cargo.lock under tools/: {rel}"),
        );
        fs::remove_file(ws.work_dir().join(rel)).unwrap();
    }

    // Symlinks under `tools/` are rejected, whether they point at a file or
    // at a directory that would otherwise hide an unregistered manifest.
    let hidden_dir = ws.root_dir().join("hidden-tool");
    fs::create_dir_all(&hidden_dir).unwrap();
    fs::write(
        hidden_dir.join("Cargo.toml"),
        b"[package]\nname = \"hidden\"\nversion = \"0.1.0\"\npublish = false\n",
    )
    .unwrap();
    for (link, target) in [
        ("tools/mytool/linked-dir", hidden_dir.clone()),
        ("tools/mytool/core/linked.rs", hidden_dir.join("Cargo.toml")),
    ] {
        symlink(&target, ws.work_dir().join(link)).unwrap();
        assert_cargo_boundary_rejects(ws.work_dir(), "disallowed symlink under tools/");
        fs::remove_file(ws.work_dir().join(link)).unwrap();
    }
    check_cargo_boundary(ws.work_dir()).unwrap();

    // Untrusted `Cargo.lock` inside `tools/mytool` is rejected.
    ws.write_work_file(
        "tools/mytool/Cargo.lock",
        b"version = 4\n[[package]]\nname = \"rogue-local\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "untrusted local package without source in Cargo.lock: rogue-local",
    );
    ws.write_work_file("tools/mytool/Cargo.lock", mytool_lock).unwrap();

    // `tools/` member missing `publish = false` is rejected.
    ws.write_work_file(
        "tools/mytool/core/Cargo.toml",
        b"[package]\nname = \"mytool-core\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "publish = false");
    ws.write_work_file("tools/mytool/core/Cargo.toml", mytool_core_toml).unwrap();

    // `[patch]` and `[replace]` (in any spelling) in an excluded workspace's
    // member are rejected.
    for (table, label) in [
        ("[patch.crates-io]\nrogue = { path = \"../../../outside\" }\n", "[patch]"),
        ("[replace]\n\"rogue:0.1.0\" = { path = \"../../../outside\" }\n", "[replace]"),
        ("[Patch.crates-io]\nrogue = { path = \"../../../outside\" }\n", "[Patch]"),
    ] {
        ws.write_work_file(
            "tools/mytool/core/Cargo.toml",
            format!(
                "[package]\nname = \"mytool-core\"\nversion = \"0.1.0\"\nedition = \"2021\"\npublish = false\n{table}"
            )
            .as_bytes(),
        )
        .unwrap();
        assert_cargo_boundary_rejects(
            ws.work_dir(),
            &format!("disallowed {label} section in tools/mytool/core/Cargo.toml"),
        );
    }
    ws.write_work_file("tools/mytool/core/Cargo.toml", mytool_core_toml).unwrap();

    // `tools/` member with `build.rs` is rejected.
    ws.write_work_file("tools/mytool/core/build.rs", b"fn main() {}\n").unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "disallowed build script tools/mytool/core/build.rs",
    );
    fs::remove_file(ws.work_dir().join("tools/mytool/core/build.rs")).unwrap();

    // Missing `Cargo.lock` in an excluded `tools/` workspace fails closed.
    fs::remove_file(ws.work_dir().join("tools/mytool/Cargo.lock")).unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "missing required Cargo.lock");
    ws.write_work_file("tools/mytool/Cargo.lock", mytool_lock).unwrap();

    // Nested `.cargo/` and `rust-toolchain*` overrides under `tools/` are
    // rejected.
    ws.write_work_file("tools/mytool/core/.cargo/config.toml", b"[build]\n").unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "forbidden Cargo/toolchain override under tools/");
    fs::remove_dir_all(ws.work_dir().join("tools/mytool/core/.cargo")).unwrap();

    ws.write_work_file("tools/mytool/core/rust-toolchain.toml", b"[toolchain]\n").unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "forbidden Cargo/toolchain override under tools/");
    fs::remove_file(ws.work_dir().join("tools/mytool/core/rust-toolchain.toml")).unwrap();

    // The excluded `tools/` `[workspace]` must use resolver `"2"`, must not
    // declare `workspace.exclude`, and must list only clean member paths.
    // A member cannot escape `tools/` once its path is clean, so the clean
    // check is the containment check.
    for (ws_toml, expected) in [
        (
            "[workspace]\nresolver = \"1\"\nmembers = [\"core\", \"macros\"]\n".to_string(),
            "tools/mytool/Cargo.toml [workspace] resolver must be \"2\"".to_string(),
        ),
        (
            "[workspace]\nmembers = [\"core\", \"macros\"]\n".to_string(),
            "tools/mytool/Cargo.toml [workspace] resolver must be \"2\"".to_string(),
        ),
        (
            "[workspace]\nresolver = \"2\"\nmembers = [\"core\", \"macros\"]\nexclude = [\"core\"]\n"
                .to_string(),
            "tools/mytool/Cargo.toml must not declare workspace.exclude".to_string(),
        ),
    ]
    .into_iter()
    .chain(["../../trusted/rustc-capture", "./core", "core/", "core\\\\x", "/abs"].map(|bad| {
        (
            format!("[workspace]\nresolver = \"2\"\nmembers = [\"macros\", \"{bad}\"]\n"),
            format!("unclean member path in tools/mytool/Cargo.toml: {}", bad.replace("\\\\", "\\")),
        )
    })) {
        ws.write_work_file("tools/mytool/Cargo.toml", ws_toml.as_bytes()).unwrap();
        assert_cargo_boundary_rejects(ws.work_dir(), &expected);
    }
    ws.write_work_file("tools/mytool/Cargo.toml", mytool_ws_toml).unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();

    // Hybrid `[workspace]` + `[package]` or `[patch]` in excluded `tools/`
    // fails closed.
    for extra in [
        "[package]\nname = \"hybrid\"\nversion = \"0.1.0\"\npublish = false\n",
        "[patch.crates-io]\nrogue = { path = \"../../outside\" }\n",
    ] {
        ws.write_work_file(
            "tools/mytool/Cargo.toml",
            format!("[workspace]\nresolver = \"2\"\nmembers = [\"core\", \"macros\"]\n{extra}")
                .as_bytes(),
        )
        .unwrap();
        assert_cargo_boundary_rejects(ws.work_dir(), "may contain only [workspace]");
    }

    // Excluded single-crate `tools/single` requires `Cargo.lock` and rejects
    // `.cargo/`.
    fs::remove_dir_all(ws.work_dir().join("tools/mytool")).unwrap();
    let single_toml = |extra: &str| {
        format!(
            "[package]\nname = \"tools-single\"\nversion = \"0.1.0\"\nedition = \"2021\"\npublish = false\n{extra}"
        )
    };
    write_base(&mut ws, "", "exclude = [\"tools/single\"]\n");
    ws.write_work_file("tools/single/Cargo.toml", single_toml("").as_bytes()).unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "missing required Cargo.lock");
    let single_lock: &[u8] =
        b"version = 4\n[[package]]\nname = \"tools-single\"\nversion = \"0.1.0\"\n";
    ws.write_work_file("tools/single/Cargo.lock", single_lock).unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();
    ws.write_work_file("tools/single/.cargo/config.toml", b"[build]\n").unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "forbidden Cargo/toolchain override");
    fs::remove_dir_all(ws.work_dir().join("tools/single/.cargo")).unwrap();

    // An excluded single crate is its own Cargo root, so `[patch]` and
    // `[replace]` in it are rejected.
    for (table, label) in [
        ("[patch.crates-io]\nanneal-testkit = { path = \"../../../outside\" }\n", "[patch]"),
        ("[replace]\n\"anneal-testkit:0.1.0\" = { path = \"../../../outside\" }\n", "[replace]"),
        ("[PATCH.crates-io]\nanneal-testkit = { path = \"../../../outside\" }\n", "[PATCH]"),
    ] {
        ws.write_work_file(
            "tools/single/Cargo.toml",
            single_toml(&format!("[dependencies]\nanneal-testkit = \"0.1.0\"\n{table}")).as_bytes(),
        )
        .unwrap();
        assert_cargo_boundary_rejects(
            ws.work_dir(),
            &format!("disallowed {label} section in tools/single/Cargo.toml"),
        );
    }
    ws.write_work_file("tools/single/Cargo.toml", single_toml("").as_bytes()).unwrap();

    // Its `Cargo.lock` may name without a `source` only itself and its
    // transitive `path` dependencies, not other root workspace members.
    let single_lock_with = |extra: &[&str]| {
        let mut lock = String::from_utf8(single_lock.to_vec()).unwrap();
        for name in extra {
            lock.push_str(&format!("[[package]]\nname = \"{name}\"\nversion = \"0.1.0\"\n"));
        }
        lock
    };
    ws.write_work_file(
        "tools/single/Cargo.lock",
        single_lock_with(&["anneal-audit-tests"]).as_bytes(),
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "untrusted local package without source in Cargo.lock: anneal-audit-tests",
    );
    ws.write_work_file(
        "tools/single/Cargo.toml",
        single_toml("[dependencies]\nanneal-audit-tests = { path = \"../../tests/audit\" }\n")
            .as_bytes(),
    )
    .unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();
    ws.write_work_file(
        "tests/audit/Cargo.toml",
        b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[dependencies]\nanneal-rustc-capture = { path = \"../../trusted/rustc-capture\" }\n",
    )
    .unwrap();
    ws.write_work_file(
        "tools/single/Cargo.lock",
        single_lock_with(&["anneal-audit-tests", "anneal-rustc-capture"]).as_bytes(),
    )
    .unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();

    // The root `Cargo.lock` may not name an excluded `tools/` crate.
    let root_lock = "version = 4\n[[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n[[package]]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\n";
    ws.write_work_file("Cargo.lock", root_lock.as_bytes()).unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();
    ws.write_work_file(
        "Cargo.lock",
        format!("{root_lock}[[package]]\nname = \"tools-single\"\nversion = \"0.1.0\"\n")
            .as_bytes(),
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "untrusted local package without source in Cargo.lock: tools-single",
    );
    // Missing root `Cargo.lock` fails closed.
    fs::remove_file(ws.work_dir().join("Cargo.lock")).unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "missing required Cargo.lock");
    write_base(&mut ws, "", "exclude = [\"tools/single\"]\n");
    ws.write_work_file("tools/single/Cargo.toml", single_toml("").as_bytes()).unwrap();
    ws.write_work_file("tools/single/Cargo.lock", single_lock).unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();

    // `[patch]` and `[replace]` are rejected in root members too, and an
    // excluded `tests/` crate requires its own `Cargo.lock`.
    ws.write_work_file(
        "tests/audit/Cargo.toml",
        b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[patch.crates-io]\nrogue = { path = \"../../../outside\" }\n",
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "disallowed [patch] section in tests/audit/Cargo.toml",
    );
    write_base(&mut ws, "", "exclude = [\"tools/single\", \"tests/excl\"]\n");
    ws.write_work_file(
        "tests/excl/Cargo.toml",
        b"[package]\nname = \"tests-excl\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
    )
    .unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "missing required Cargo.lock");
    ws.write_work_file(
        "tests/excl/Cargo.lock",
        b"version = 4\n[[package]]\nname = \"tests-excl\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();
    ws.write_work_file(
        "tests/excl/Cargo.toml",
        b"[package]\nname = \"tests-excl\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[replace]\n\"rogue:0.1.0\" = { git = \"https://example.com/rogue.git\" }\n",
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "disallowed [replace] section in tests/excl/Cargo.toml",
    );

    // `[workspace]` in an excluded crate outside `tools/` is rejected.
    ws.write_work_file("tests/excl/Cargo.toml", b"[workspace]\nresolver = \"2\"\nmembers = []\n")
        .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "disallowed [workspace] in excluded crate outside tools/: tests/excl",
    );
    fs::remove_dir_all(ws.work_dir().join("tests/excl")).unwrap();
    write_base(&mut ws, "", "exclude = [\"tools/single\"]\n");
    check_cargo_boundary(ws.work_dir()).unwrap();

    // A `tools/` crate may not be a root workspace member, because its
    // proc-macros would then build in the root workspace.
    write_base(&mut ws, "    \"tools/single\",\n", "");
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "tools/ crate must be in workspace.exclude, not workspace.members: tools/single",
    );

    // `trusted/` -> `tools/` and `tests/` -> `tools/` are rejected.
    write_base(&mut ws, "", "exclude = [\"tools/single\"]\n");
    ws.write_work_file(
        "trusted/rustc-capture/Cargo.toml",
        b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\ntools-single = { path = \"../../tools/single\" }\n",
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "trusted/rustc-capture (TrustedRing1) path dependency violates monotonic boundary targeting tools/single (Tools)",
    );
    write_base(&mut ws, "", "exclude = [\"tools/single\"]\n");

    ws.write_work_file(
        "tests/audit/Cargo.toml",
        b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[dependencies]\ntools-single = { path = \"../../tools/single\" }\n",
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "tests/audit (Tests) path dependency violates monotonic boundary targeting tools/single (Tools)",
    );

    // `tools/` itself must be a regular directory: a file or a symlink to a
    // directory is rejected.
    write_base(&mut ws, "", "");
    fs::remove_dir_all(ws.work_dir().join("tools")).unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();
    ws.write_work_file("tools", b"not a directory\n").unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "tools/ must be a regular directory");
    fs::remove_file(ws.work_dir().join("tools")).unwrap();
    symlink(&hidden_dir, ws.work_dir().join("tools")).unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "tools/ must be a regular directory");
    fs::remove_file(ws.work_dir().join("tools")).unwrap();

    ws.stage().unwrap().finish(Ok(())).unwrap();
}

/// Verifies the excluded publishable/embeddable `crates/` zone
/// (`WorkspaceZone::Crates`):
/// - `crates/` crates may not be root `workspace.members` and must instead be
///   excluded single crates (not `[workspace]` manifests);
/// - `crates/` crates may be publishable (do not require `publish = false`),
///   but forbid `proc-macro`, `build.rs`, `[patch]`, and `[replace]`;
/// - `trusted/ -> crates/`, `tests/ -> crates/`, `crates/ -> tests/`, and
///   `crates/ -> tools/` are rejected, while `crates/ -> trusted/` and
///   `tools/ -> crates/` are permitted;
/// - `crates/` requires `Cargo.lock` and must be a regular directory free of
///   symlinks, Cargo/toolchain overrides, and unregistered `Cargo.toml` /
///   `Cargo.lock` files in any letter case.
#[test]
fn enforces_four_zone_crates_cargo_boundary() {
    use std::time::Duration;

    let checkout = repo_root();
    let mut ws =
        anneal_testkit::WorkspaceBuilder::new("anneal-crates-zone-audit-", Duration::from_secs(10))
            .unwrap();
    ws.seed_minimal_audit_locks(&checkout).unwrap();

    let write_base = |ws: &mut anneal_testkit::WorkspaceBuilder,
                      members_extra: &str,
                      exclude: &str| {
        ws.write_work_file(
            "Cargo.toml",
            format!(
                "[workspace]\nresolver = \"2\"\nmembers = [\n    \"trusted/rustc-capture\",\n    \"tests/audit\",\n{members_extra}]\n{exclude}"
            )
            .as_bytes(),
        )
        .unwrap();
        ws.write_work_file(
            "trusted/rustc-capture/Cargo.toml",
            b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        ws.write_work_file(
            "tests/audit/Cargo.toml",
            b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
        )
        .unwrap();
        ws.write_work_file(
            "Cargo.lock",
            b"version = 4\n\
[[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
    };

    let lib_toml = |extra: &str| {
        format!("[package]\nname = \"pub-lib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{extra}")
    };
    let lib_lock: &[u8] = b"version = 4\n[[package]]\nname = \"pub-lib\"\nversion = \"0.1.0\"\n";

    // Excluded publishable crate under `crates/pub-lib` passes without
    // `publish = false`, and fails closed when `Cargo.lock` is missing.
    write_base(&mut ws, "", "exclude = [\"crates/pub-lib\"]\n");
    ws.write_work_file("crates/pub-lib/Cargo.toml", lib_toml("").as_bytes()).unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "missing required Cargo.lock");
    ws.write_work_file("crates/pub-lib/Cargo.lock", lib_lock).unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();

    // `crates/` crate in `workspace.members` is rejected.
    write_base(&mut ws, "    \"crates/pub-lib\",\n", "");
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "crates/ crate must be in workspace.exclude, not workspace.members: crates/pub-lib",
    );
    write_base(&mut ws, "", "exclude = [\"crates/pub-lib\"]\n");

    // `[workspace]` under `crates/` is rejected.
    ws.write_work_file("crates/pub-lib/Cargo.toml", b"[workspace]\nresolver = \"2\"\nmembers = []\n")
        .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "disallowed [workspace] in excluded crate outside tools/: crates/pub-lib",
    );
    ws.write_work_file("crates/pub-lib/Cargo.toml", lib_toml("").as_bytes()).unwrap();

    // `proc-macro`, `build.rs`, `[patch]`, and `[replace]` are rejected.
    ws.write_work_file(
        "crates/pub-lib/Cargo.toml",
        lib_toml("[lib]\nproc-macro = true\n").as_bytes(),
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "disallowed proc-macro target (lib.proc-macro) in crates/pub-lib/Cargo.toml",
    );
    ws.write_work_file("crates/pub-lib/Cargo.toml", lib_toml("").as_bytes()).unwrap();

    ws.write_work_file("crates/pub-lib/build.rs", b"fn main() {}\n").unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "disallowed build script crates/pub-lib/build.rs",
    );
    fs::remove_file(ws.work_dir().join("crates/pub-lib/build.rs")).unwrap();

    ws.write_work_file(
        "crates/pub-lib/Cargo.toml",
        lib_toml("[patch.crates-io]\nrogue = { path = \"../../outside\" }\n").as_bytes(),
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "disallowed [patch] section in crates/pub-lib/Cargo.toml",
    );
    ws.write_work_file("crates/pub-lib/Cargo.toml", lib_toml("").as_bytes()).unwrap();

    // Lattice edges: `trusted/ -> crates/`, `tests/ -> crates/`,
    // `crates/ -> tests/`, and `crates/ -> tools/` are all rejected.
    ws.write_work_file(
        "trusted/rustc-capture/Cargo.toml",
        b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\npub-lib = { path = \"../../crates/pub-lib\" }\n",
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "trusted/rustc-capture (TrustedRing1) path dependency violates monotonic boundary targeting crates/pub-lib (Crates)",
    );
    write_base(&mut ws, "", "exclude = [\"crates/pub-lib\"]\n");

    ws.write_work_file(
        "tests/audit/Cargo.toml",
        b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[dependencies]\npub-lib = { path = \"../../crates/pub-lib\" }\n",
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "tests/audit (Tests) path dependency violates monotonic boundary targeting crates/pub-lib (Crates)",
    );
    write_base(&mut ws, "", "exclude = [\"crates/pub-lib\"]\n");

    ws.write_work_file(
        "crates/pub-lib/Cargo.toml",
        lib_toml("[dependencies]\nanneal-audit-tests = { path = \"../../tests/audit\" }\n")
            .as_bytes(),
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "crates/pub-lib (Crates) path dependency violates monotonic boundary targeting tests/audit (Tests)",
    );

    // `tools/ -> crates/` is permitted, while `crates/ -> tools/` is rejected.
    write_base(&mut ws, "", "exclude = [\"crates/pub-lib\", \"tools/helper\"]\n");
    ws.write_work_file("crates/pub-lib/Cargo.toml", lib_toml("").as_bytes()).unwrap();
    ws.write_work_file(
        "tools/helper/Cargo.toml",
        b"[package]\nname = \"tools-helper\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[dependencies]\npub-lib = { path = \"../../crates/pub-lib\" }\n",
    )
    .unwrap();
    ws.write_work_file(
        "tools/helper/Cargo.lock",
        b"version = 4\n[[package]]\nname = \"tools-helper\"\nversion = \"0.1.0\"\n[[package]]\nname = \"pub-lib\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();

    ws.write_work_file(
        "crates/pub-lib/Cargo.toml",
        lib_toml("[dependencies]\ntools-helper = { path = \"../../tools/helper\" }\n").as_bytes(),
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "crates/pub-lib (Crates) path dependency violates monotonic boundary targeting tools/helper (Tools)",
    );
    fs::remove_dir_all(ws.work_dir().join("tools")).unwrap();
    write_base(&mut ws, "", "exclude = [\"crates/pub-lib\"]\n");
    ws.write_work_file("crates/pub-lib/Cargo.toml", lib_toml("").as_bytes()).unwrap();

    // Unregistered `Cargo.toml` / `Cargo.lock`, overrides, and symlinks under
    // `crates/` fail closed.
    ws.write_work_file(
        "crates/rogue/cargo.toml",
        b"[package]\nname = \"rogue\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "unregistered Cargo manifest under crates/: crates/rogue/cargo.toml",
    );
    fs::remove_dir_all(ws.work_dir().join("crates/rogue")).unwrap();

    ws.write_work_file("crates/pub-lib/Cargo.LOCK", lib_lock).unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "unregistered Cargo.lock under crates/: crates/pub-lib/Cargo.LOCK",
    );
    fs::remove_file(ws.work_dir().join("crates/pub-lib/Cargo.LOCK")).unwrap();

    ws.write_work_file("crates/pub-lib/.cargo/config.toml", b"[build]\n").unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "forbidden Cargo/toolchain override");
    fs::remove_dir_all(ws.work_dir().join("crates/pub-lib/.cargo")).unwrap();

    let hidden_dir = ws.root_dir().join("hidden-crate");
    fs::create_dir_all(&hidden_dir).unwrap();
    symlink(&hidden_dir, ws.work_dir().join("crates/pub-lib/linked-dir")).unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "disallowed symlink under crates/");
    fs::remove_file(ws.work_dir().join("crates/pub-lib/linked-dir")).unwrap();

    // `crates/` itself must be a regular directory when present.
    write_base(&mut ws, "", "");
    fs::remove_dir_all(ws.work_dir().join("crates")).unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();
    ws.write_work_file("crates", b"not a directory\n").unwrap();
    assert_cargo_boundary_rejects(ws.work_dir(), "crates/ must be a regular directory");
    fs::remove_file(ws.work_dir().join("crates")).unwrap();

    // `experimental` container entry is accepted in `workspace.exclude` whether
    // `experimental/` is absent, empty, or holds nested experiment manifests,
    // without descending into them.
    write_base(&mut ws, "", "exclude = [\"experimental\"]\n");
    check_cargo_boundary(ws.work_dir()).unwrap();
    ws.write_work_file(
        "experimental/demo/Cargo.toml",
        b"[package]\nname = \"exp-demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    check_cargo_boundary(ws.work_dir()).unwrap();

    // Per-experiment entries under `experimental/<slug>` and root
    // `experimental/Cargo.toml` are rejected.
    write_base(&mut ws, "", "exclude = [\"experimental/demo\"]\n");
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "workspace member outside trusted/, tests/, crates/, tools/, or experimental: experimental/demo",
    );
    write_base(&mut ws, "", "exclude = [\"experimental\"]\n");
    ws.write_work_file(
        "experimental/Cargo.toml",
        b"[package]\nname = \"exp-root\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "experimental/ container must not contain experimental/Cargo.toml",
    );
    fs::remove_file(ws.work_dir().join("experimental/Cargo.toml")).unwrap();

    // `experimental` in `workspace.members` fails closed.
    write_base(&mut ws, "\"experimental\",\n", "");
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "experimental/ must be in workspace.exclude, not workspace.members: experimental",
    );

    // No crate outside `experimental/` may path-depend on an experiment.
    write_base(&mut ws, "", "exclude = [\"experimental\", \"tools/helper\"]\n");
    ws.write_work_file(
        "tools/helper/Cargo.toml",
        b"[package]\nname = \"tools-helper\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n[dependencies]\nexp-demo = { path = \"../../experimental/demo\" }\n",
    )
    .unwrap();
    ws.write_work_file(
        "tools/helper/Cargo.lock",
        b"version = 4\n[[package]]\nname = \"tools-helper\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "path dependency points outside trusted/, tests/, crates/, or tools/: experimental/demo",
    );
    fs::remove_dir_all(ws.work_dir().join("tools")).unwrap();

    // `experimental` must not be a symlink or regular file, nor carry
    // case-variant root manifests, case-variant container directories,
    // direct child symlinks, or Cargo/toolchain overrides.
    write_base(&mut ws, "", "exclude = [\"experimental\"]\n");
    for variant in ["cargo.toml", "CARGO.TOML", "Cargo.lock"] {
        let rel = format!("experimental/{variant}");
        ws.write_work_file(&rel, b"[package]\nname = \"bad\"\nversion = \"0.1.0\"\n").unwrap();
        assert_cargo_boundary_rejects(
            ws.work_dir(),
            &format!("experimental/ container must not contain {rel}"),
        );
        fs::remove_file(ws.work_dir().join(&rel)).unwrap();
    }
    let sym_target = ws.root_dir().join("exp-sym-target");
    fs::write(&sym_target, b"x\n").unwrap();
    let exp_child_link = ws.work_dir().join("experimental/bad-link");
    symlink(&sym_target, &exp_child_link).unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "disallowed symlink under experimental/",
    );
    fs::remove_file(&exp_child_link).unwrap();

    for override_entry in [".cargo", ".gitmodules", "rust-toolchain", "Rust-Toolchain.toml"] {
        let rel = format!("experimental/{override_entry}");
        ws.write_work_file(&rel, b"# forbidden\n").unwrap();
        assert_cargo_boundary_rejects(
            ws.work_dir(),
            &format!("forbidden Cargo/toolchain override under experimental/: {override_entry}"),
        );
        fs::remove_file(ws.work_dir().join(&rel)).unwrap();
    }
    fs::create_dir_all(ws.work_dir().join("Experimental")).unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "case-variant experimental/ directory is forbidden: Experimental",
    );
    fs::remove_dir_all(ws.work_dir().join("Experimental")).unwrap();

    fs::remove_dir_all(ws.work_dir().join("experimental")).unwrap();
    ws.write_work_file("experimental", b"not a dir\n").unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "experimental/ must be a regular directory, not a symlink or file",
    );
    fs::remove_file(ws.work_dir().join("experimental")).unwrap();

    let hidden_exp = ws.root_dir().join("hidden-exp");
    fs::create_dir_all(&hidden_exp).unwrap();
    symlink(&hidden_exp, ws.work_dir().join("experimental")).unwrap();
    assert_cargo_boundary_rejects(
        ws.work_dir(),
        "experimental/ must be a regular directory, not a symlink or file",
    );
    fs::remove_file(ws.work_dir().join("experimental")).unwrap();

    ws.stage().unwrap().finish(Ok(())).unwrap();
}

/// Verifies that `copy_cargo_workspace_manifests` dynamically copies newly
/// added member crates from excluded tool `[workspace]` manifests (without
/// hardcoding member lists) and fails loudly if a declared member manifest is
/// missing on disk.
#[test]
fn copies_excluded_tool_workspace_members_dynamically() {
    let src = tempfile::tempdir().unwrap();
    let dst = tempfile::tempdir().unwrap();
    let write = |base: &Path, rel: &str, body: &str| {
        let path = base.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(path, body).unwrap();
    };

    write(
        src.path(),
        "Cargo.toml",
        "[workspace]\nresolver = \"2\"\nmembers = [\n    \"trusted/rustc-capture\",\n    \"trusted/cargo-anneal\",\n    \"tests/audit\",\n]\nexclude = [\n    \"crates/exocrate\",\n    \"tools/sample-ws\",\n    \"tools/anneal-mir-eval\",\n]\n",
    );
    write(
        src.path(),
        "trusted/rustc-capture/Cargo.toml",
        "[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write(
        src.path(),
        "trusted/cargo-anneal/Cargo.toml",
        "[package]\nname = \"cargo-anneal\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write(src.path(), "trusted/cargo-anneal/build.rs", "fn main() {}\n");
    write(
        src.path(),
        "tests/audit/Cargo.toml",
        "[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
    );
    write(
        src.path(),
        "crates/exocrate/Cargo.toml",
        "[package]\nname = \"exocrate\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write(
        src.path(),
        "crates/exocrate/Cargo.lock",
        "version = 4\n[[package]]\nname = \"exocrate\"\nversion = \"0.1.0\"\n",
    );
    write(
        src.path(),
        "tools/anneal-mir-eval/Cargo.toml",
        "[package]\nname = \"anneal-mir-eval\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
    );
    write(
        src.path(),
        "tools/anneal-mir-eval/Cargo.lock",
        "version = 4\n[[package]]\nname = \"anneal-mir-eval\"\nversion = \"0.1.0\"\n",
    );
    write(
        src.path(),
        "tools/sample-ws/Cargo.toml",
        "[workspace]\nresolver = \"2\"\nmembers = [\"member-a\", \"member-b\", \"member-c\"]\n",
    );
    write(
        src.path(),
        "tools/sample-ws/Cargo.lock",
        "version = 4\n[[package]]\nname = \"member-a\"\nversion = \"0.1.0\"\n[[package]]\nname = \"member-b\"\nversion = \"0.1.0\"\n[[package]]\nname = \"member-c\"\nversion = \"0.1.0\"\n",
    );
    for (dir, pkg) in [
        ("tools/sample-ws/member-a", "member-a"),
        ("tools/sample-ws/member-b", "member-b"),
        ("tools/sample-ws/member-c", "member-c"),
    ] {
        write(
            src.path(),
            &format!("{dir}/Cargo.toml"),
            &format!(
                "[package]\nname = \"{pkg}\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n"
            ),
        );
    }

    common::copy_cargo_workspace_manifests(src.path(), dst.path());
    for expected in [
        "Cargo.toml",
        "crates/exocrate/Cargo.toml",
        "crates/exocrate/Cargo.lock",
        "tools/anneal-mir-eval/Cargo.toml",
        "tools/anneal-mir-eval/Cargo.lock",
        "tools/sample-ws/Cargo.toml",
        "tools/sample-ws/Cargo.lock",
        "tools/sample-ws/member-a/Cargo.toml",
        "tools/sample-ws/member-b/Cargo.toml",
        "tools/sample-ws/member-c/Cargo.toml",
    ] {
        assert!(dst.path().join(expected).is_file(), "expected copied manifest: {expected}");
    }
    write(
        dst.path(),
        "Cargo.lock",
        "version = 4\n\
[[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"cargo-anneal\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\n",
    );
    check_cargo_boundary(dst.path()).unwrap();

    // Missing listed member must fail loudly instead of silently skipping.
    write(
        src.path(),
        "tools/sample-ws/Cargo.toml",
        "[workspace]\nresolver = \"2\"\nmembers = [\"member-a\", \"missing-member\"]\n",
    );
    let dst_missing = tempfile::tempdir().unwrap();
    let result = std::panic::catch_unwind(|| {
        common::copy_excluded_workspace_manifests(src.path(), dst_missing.path());
    });
    assert!(result.is_err(), "expected panic when listed sub-workspace member manifest is missing");
}

/// Verifies that `anneal-audit --cargo-boundary-only` passes on the real
/// checkout without requiring Lean, fails closed on empty/missing-manifest
/// directories, rejects unregistered manifests, symlinks, and root overrides
/// with exit code `1`, and rejects conflicting Lean/correspondence flags with
/// exit code `2`.
#[test]
fn cli_cargo_boundary_only_enforces_boundary_and_fails_closed() {
    let checkout = repo_root();
    let bin = env!("CARGO_BIN_EXE_anneal-audit-test-bin");
    let run_cli =
        |args: &[&str]| std::process::Command::new(bin).env_clear().args(args).output().unwrap();

    // 1. Clean repository checkout passes in both text and `--json` modes
    // without `--lean`.
    let checkout_str = checkout.to_str().unwrap();
    let pass_text = run_cli(&["--anneal-root", checkout_str, "--cargo-boundary-only"]);
    assert_eq!(
        pass_text.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&pass_text.stdout),
        String::from_utf8_lossy(&pass_text.stderr)
    );
    assert!(
        String::from_utf8_lossy(&pass_text.stdout).contains("PASS: Cargo workspace DAG boundary"),
        "unexpected stdout: {}",
        String::from_utf8_lossy(&pass_text.stdout)
    );

    let pass_json = run_cli(&["--anneal-root", checkout_str, "--cargo-boundary-only", "--json"]);
    assert_eq!(pass_json.status.code(), Some(0));
    let parsed: serde_json::Value = serde_json::from_slice(&pass_json.stdout).unwrap();
    assert_eq!(parsed.get("mode").and_then(serde_json::Value::as_str), Some("cargo-boundary-only"));

    // 2. Empty directory must fail closed (never pass vacuously; missing
    // `Cargo.toml` is reported as an operational `cargo-boundary` failure,
    // exit code 2).
    let empty = tempfile::tempdir().unwrap();
    let empty_out =
        run_cli(&["--anneal-root", empty.path().to_str().unwrap(), "--cargo-boundary-only"]);
    assert_eq!(empty_out.status.code(), Some(2), "empty checkout must fail with exit 2");
    assert!(
        String::from_utf8_lossy(&empty_out.stderr)
            .contains("Trusted check failed (cargo-boundary)"),
        "unexpected stderr: {}",
        String::from_utf8_lossy(&empty_out.stderr)
    );

    // Build a valid Cargo-hygiene fixture (root manifests +
    // `trusted/root-manifest.sha256`, without needing `vendor/lean-miri/`).
    let make_valid_fixture = || {
        let dir = tempfile::tempdir().unwrap();
        common::copy_cargo_workspace_manifests(&checkout, dir.path());
        for rel in ["Cargo.lock", "flake.nix", "flake.lock", "trusted/root-manifest.sha256"] {
            let dst = dir.path().join(rel);
            if let Some(parent) = dst.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            fs::copy(checkout.join(rel), dst).unwrap();
        }
        dir
    };

    let valid = make_valid_fixture();
    let valid_out =
        run_cli(&["--anneal-root", valid.path().to_str().unwrap(), "--cargo-boundary-only"]);
    assert_eq!(
        valid_out.status.code(),
        Some(0),
        "valid fixture must pass: {}",
        String::from_utf8_lossy(&valid_out.stderr)
    );

    // 3. Missing `trusted/root-manifest.sha256` fails closed (exit 1).
    let no_manifest = make_valid_fixture();
    fs::remove_file(no_manifest.path().join("trusted/root-manifest.sha256")).unwrap();
    let no_manifest_out =
        run_cli(&["--anneal-root", no_manifest.path().to_str().unwrap(), "--cargo-boundary-only"]);
    assert_eq!(no_manifest_out.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&no_manifest_out.stderr)
            .contains("requires trusted/root-manifest.sha256"),
        "unexpected stderr: {}",
        String::from_utf8_lossy(&no_manifest_out.stderr)
    );

    // 4. Unregistered manifest under `tools/` fails closed (exit 1).
    let bad_tool = make_valid_fixture();
    fs::create_dir_all(bad_tool.path().join("tools/evil")).unwrap();
    fs::write(
        bad_tool.path().join("tools/evil/Cargo.toml"),
        b"[package]\nname = \"evil\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
    )
    .unwrap();
    let bad_tool_out =
        run_cli(&["--anneal-root", bad_tool.path().to_str().unwrap(), "--cargo-boundary-only"]);
    assert_eq!(bad_tool_out.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&bad_tool_out.stderr)
            .contains("unregistered Cargo manifest under tools/: tools/evil/Cargo.toml"),
        "unexpected stderr: {}",
        String::from_utf8_lossy(&bad_tool_out.stderr)
    );

    // 5. Symlink under `tools/` fails closed (exit 1).
    #[cfg(unix)]
    {
        let sym_tool = make_valid_fixture();
        std::os::unix::fs::symlink(
            sym_tool.path().join("Cargo.toml"),
            sym_tool.path().join("tools/evil_link"),
        )
        .unwrap();
        let sym_out =
            run_cli(&["--anneal-root", sym_tool.path().to_str().unwrap(), "--cargo-boundary-only"]);
        assert_eq!(sym_out.status.code(), Some(1));
        assert!(
            String::from_utf8_lossy(&sym_out.stderr).contains("disallowed symlink under tools/"),
            "unexpected stderr: {}",
            String::from_utf8_lossy(&sym_out.stderr)
        );
    }

    // 6. Root `.cargo` override fails closed (exit 1).
    let bad_override = make_valid_fixture();
    fs::create_dir_all(bad_override.path().join(".cargo")).unwrap();
    let bad_override_out =
        run_cli(&["--anneal-root", bad_override.path().to_str().unwrap(), "--cargo-boundary-only"]);
    assert_eq!(bad_override_out.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&bad_override_out.stderr)
            .contains("forbidden Cargo/toolchain override at repository root: .cargo"),
        "unexpected stderr: {}",
        String::from_utf8_lossy(&bad_override_out.stderr)
    );

    // 7. Conflicting Lean/correspondence flags fail closed (exit 2).
    for conflict_args in [
        &["--cargo-boundary-only", "--require-correspondence"][..],
        &["--cargo-boundary-only", "--lean", "/nonexistent/lean"][..],
        &["--cargo-boundary-only", "--miri-cache-dir", "/tmp/miri"][..],
    ] {
        let out = run_cli(conflict_args);
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected clap conflict exit 2 for {conflict_args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// Verifies that `check_cargo_boundary` passes on the real repository checkout
/// and fails closed on symlinks, symlinked member directories, symlinked target
/// paths, nested Cargo/toolchain overrides, and unregistered manifests or
/// lockfiles under `trusted/` and `tests/`.
#[test]
fn trusted_and_tests_hygiene_and_symlink_containment_fail_closed() {
    let checkout = repo_root();
    // Positive control: the live repository checkout passes cleanly.
    check_cargo_boundary(&checkout).unwrap();

    let make_ws = || {
        let dir = tempfile::tempdir().unwrap();
        let write = |rel: &str, body: &[u8]| {
            let path = dir.path().join(rel);
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            fs::write(path, body).unwrap();
        };
        write(
            "Cargo.toml",
            b"[workspace]\nresolver = \"2\"\nmembers = [\n    \"trusted/rustc-capture\",\n    \"trusted/cargo-anneal\",\n    \"trusted/audit\",\n    \"tests/audit\",\n]\nexclude = [\"tools/helper\"]\n",
        );
        write(
            "Cargo.lock",
            b"version = 4\n\
[[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"cargo-anneal\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"anneal-audit\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\n",
        );
        write(
            "trusted/rustc-capture/Cargo.toml",
            b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        );
        write(
            "trusted/cargo-anneal/Cargo.toml",
            b"[package]\nname = \"cargo-anneal\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        );
        write("trusted/cargo-anneal/build.rs", b"fn main() {}\n");
        write(
            "trusted/audit/Cargo.toml",
            b"[package]\nname = \"anneal-audit\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\npath = \"src/lib.rs\"\n",
        );
        write("trusted/audit/src/lib.rs", b"pub fn ok() {}\n");
        write(
            "tests/audit/Cargo.toml",
            b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
        );
        write("tests/audit/src/lib.rs", b"");
        write(
            "tools/helper/Cargo.toml",
            b"[package]\nname = \"tools-helper\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
        );
        write(
            "tools/helper/Cargo.lock",
            b"version = 4\n[[package]]\nname = \"tools-helper\"\nversion = \"0.1.0\"\n",
        );
        write("tools/helper/src/lib.rs", b"pub fn helper() {}\n");
        dir
    };

    // Baseline synthetic checkout passes cleanly.
    let base = make_ws();
    check_cargo_boundary(base.path()).unwrap();

    // 1. Symlinked target source file `trusted/audit/src/evil.rs` pointing
    // outside the member directory fails closed in target validation.
    {
        let dir = make_ws();
        fs::write(
            dir.path().join("trusted/audit/Cargo.toml"),
            b"[package]\nname = \"anneal-audit\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\npath = \"src/evil.rs\"\n",
        )
        .unwrap();
        symlink(
            Path::new("../../../tools/helper/src/lib.rs"),
            dir.path().join("trusted/audit/src/evil.rs"),
        )
        .unwrap();
        assert_cargo_boundary_rejects(dir.path(), "traverses disallowed symlink");
    }

    // 2. Symlinked target parent directory `trusted/audit/src` fails closed.
    {
        let dir = make_ws();
        fs::remove_dir_all(dir.path().join("trusted/audit/src")).unwrap();
        symlink(Path::new("../../tools/helper/src"), dir.path().join("trusted/audit/src")).unwrap();
        assert_cargo_boundary_rejects(dir.path(), "traverses disallowed symlink");
    }

    // 3. Unreferenced symlinks under `trusted/` and `tests/` fail closed via
    // recursive zone tree scans.
    for (zone, link_rel) in
        [("trusted", "trusted/audit/src/extra_link.rs"), ("tests", "tests/audit/src/extra_link.rs")]
    {
        let dir = make_ws();
        symlink(Path::new("../../../tools/helper/src/lib.rs"), dir.path().join(link_rel)).unwrap();
        assert_cargo_boundary_rejects(dir.path(), &format!("disallowed symlink under {zone}/"));
    }

    // 4. Symlinked member directory `tests/foo -> ../tools/helper` fails
    // closed even when `tools/helper/Cargo.toml` is a regular file.
    {
        let dir = make_ws();
        fs::write(
            dir.path().join("Cargo.toml"),
            b"[workspace]\nresolver = \"2\"\nmembers = [\n    \"trusted/rustc-capture\",\n    \"trusted/cargo-anneal\",\n    \"trusted/audit\",\n    \"tests/audit\",\n    \"tests/foo\",\n]\nexclude = [\"tools/helper\"]\n",
        )
        .unwrap();
        symlink(Path::new("../tools/helper"), dir.path().join("tests/foo")).unwrap();
        assert_cargo_boundary_rejects(dir.path(), "disallowed symlink in member path tests/foo");
    }

    // 5. Nested `.cargo/config.toml`, `rust-toolchain.toml`, and `.gitmodules`
    // under `trusted/` and `tests/` fail closed.
    for (zone, rel) in [
        ("trusted", "trusted/cargo-anneal/.cargo/config.toml"),
        ("trusted", "trusted/cargo-anneal/rust-toolchain.toml"),
        ("trusted", "trusted/cargo-anneal/.gitmodules"),
        ("tests", "tests/audit/.cargo/config.toml"),
    ] {
        let dir = make_ws();
        let path = dir.path().join(rel);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, b"# override\n").unwrap();
        assert_cargo_boundary_rejects(
            dir.path(),
            &format!("forbidden Cargo/toolchain override under {zone}/"),
        );
    }

    // 6. Unregistered `Cargo.toml` and `Cargo.lock` under `trusted/` and
    // `tests/` fail closed.
    for (rel, expected) in [
        ("trusted/rogue/Cargo.toml", "unregistered Cargo manifest under trusted/"),
        ("tests/rogue/Cargo.toml", "unregistered Cargo manifest under tests/"),
        ("trusted/audit/Cargo.lock", "unregistered Cargo.lock under trusted/"),
        ("tests/audit/Cargo.lock", "unregistered Cargo.lock under tests/"),
    ] {
        let dir = make_ws();
        let path = dir.path().join(rel);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, b"version = 4\n").unwrap();
        assert_cargo_boundary_rejects(dir.path(), expected);
    }
}

/// Verifies that Cargo workspace member glob metacharacters (`*`, `?`, `[`,
/// `]`, `{`, `}`) are rejected in both the root workspace and excluded `tools/`
/// sub-workspaces, blocking character-class decoy bypasses such as
/// `trusted/a[b]` paired with `trusted/ab`.
#[test]
fn workspace_member_glob_metacharacters_fail_closed() {
    let dir = tempfile::tempdir().unwrap();
    let write = |rel: &str, body: &[u8]| {
        let path = dir.path().join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(path, body).unwrap();
    };
    write(
        "Cargo.toml",
        b"[workspace]\nresolver = \"2\"\nmembers = [\n    \"trusted/rustc-capture\",\n    \"trusted/a[b]\",\n]\n",
    );
    write(
        "Cargo.lock",
        b"version = 4\n\
[[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"decoy\"\nversion = \"0.1.0\"\n",
    );
    write(
        "trusted/rustc-capture/Cargo.toml",
        b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    // Benign literal decoy directory matching the literal text `trusted/a[b]`.
    write(
        "trusted/a[b]/Cargo.toml",
        b"[package]\nname = \"decoy\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    // Malicious crate that Cargo's glob expansion of `trusted/a[b]` would load.
    write(
        "trusted/ab/Cargo.toml",
        b"[package]\nname = \"decoy\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\nproc-macro = true\n",
    );
    write("trusted/ab/build.rs", b"fn main() {}\n");

    assert_cargo_boundary_rejects(dir.path(), "glob metacharacters are disallowed");

    for glob_member in ["trusted/*", "trusted/?", "trusted/{a,b}"] {
        write(
            "Cargo.toml",
            format!(
                "[workspace]\nresolver = \"2\"\nmembers = [\"trusted/rustc-capture\", \"{glob_member}\"]\n"
            )
            .as_bytes(),
        );
        assert_cargo_boundary_rejects(dir.path(), "glob metacharacters are disallowed");
    }

    // Excluded `tools/` sub-workspace member globs are also rejected.
    fs::remove_dir_all(dir.path().join("trusted/a[b]")).unwrap();
    fs::remove_dir_all(dir.path().join("trusted/ab")).unwrap();
    write(
        "Cargo.toml",
        b"[workspace]\nresolver = \"2\"\nmembers = [\"trusted/rustc-capture\"]\nexclude = [\"tools/sub\"]\n",
    );
    write(
        "Cargo.lock",
        b"version = 4\n[[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n",
    );
    for sub_glob in ["a[b]", "*", "?", "{a,b}"] {
        write(
            "tools/sub/Cargo.toml",
            format!("[workspace]\nresolver = \"2\"\nmembers = [\"{sub_glob}\"]\n").as_bytes(),
        );
        write("tools/sub/Cargo.lock", b"version = 4\n");
        assert_cargo_boundary_rejects(dir.path(), "glob metacharacters are disallowed");
    }
}

/// Verifies that `validate_dep_table` rejects `registry-index` and other
/// non-allowlisted dependency keys, and that `check_cargo_boundary` requires
/// `Cargo.lock` for both the root workspace and excluded `tests/` / `trusted/`
/// crates.
#[test]
fn dependency_provenance_keys_and_excluded_zone_lockfiles_fail_closed() {
    let dir = tempfile::tempdir().unwrap();
    let write = |rel: &str, body: &[u8]| {
        let path = dir.path().join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(path, body).unwrap();
    };
    let write_valid = || {
        write(
            "Cargo.toml",
            b"[workspace]\nresolver = \"2\"\nmembers = [\"trusted/rustc-capture\"]\nexclude = [\"tests/excl\", \"trusted/excl\"]\n",
        );
        write(
            "Cargo.lock",
            b"version = 4\n[[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n",
        );
        write(
            "trusted/rustc-capture/Cargo.toml",
            b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        );
        write(
            "tests/excl/Cargo.toml",
            b"[package]\nname = \"tests-excl\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
        );
        write(
            "tests/excl/Cargo.lock",
            b"version = 4\n[[package]]\nname = \"tests-excl\"\nversion = \"0.1.0\"\n",
        );
        write(
            "trusted/excl/Cargo.toml",
            b"[package]\nname = \"trusted-excl\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        );
        write(
            "trusted/excl/Cargo.lock",
            b"version = 4\n[[package]]\nname = \"trusted-excl\"\nversion = \"0.1.0\"\n",
        );
    };

    write_valid();
    check_cargo_boundary(dir.path()).unwrap();

    // `registry-index`, `registry_index`, `branch`, `tag`, `rev`, `workspace`,
    // and unlisted keys such as `artifact` are rejected.
    for (dep_line, expected) in [
        (
            r#"evil = { version = "0.1", registry-index = "https://example.invalid/index" }"#,
            "disallowed git or custom-registry",
        ),
        (
            r#"evil = { version = "0.1", registry_index = "https://example.invalid/index" }"#,
            "disallowed git or custom-registry",
        ),
        (r#"evil = { branch = "main" }"#, "disallowed git or custom-registry"),
        (r#"evil = { tag = "v1.0" }"#, "disallowed git or custom-registry"),
        (r#"evil = { rev = "deadbeef" }"#, "disallowed git or custom-registry"),
        (r#"evil = { workspace = true }"#, "disallowed workspace-inherited"),
        (r#"evil = { version = "0.1", artifact = "bin" }"#, "disallowed dependency key"),
    ] {
        write_valid();
        write(
            "trusted/rustc-capture/Cargo.toml",
            format!(
                "[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\n{dep_line}\n"
            )
            .as_bytes(),
        );
        assert_cargo_boundary_rejects(dir.path(), expected);
    }

    // Lockfile-less excluded `tests/excl` fails closed.
    write_valid();
    fs::remove_file(dir.path().join("tests/excl/Cargo.lock")).unwrap();
    assert_cargo_boundary_rejects(dir.path(), "missing required Cargo.lock");

    // Lockfile-less excluded `trusted/excl` fails closed.
    write_valid();
    fs::remove_file(dir.path().join("trusted/excl/Cargo.lock")).unwrap();
    assert_cargo_boundary_rejects(dir.path(), "missing required Cargo.lock");

    // Stray unregistered `Cargo.lock` inside a root `trusted/` member fails
    // closed even while excluded `trusted/excl/Cargo.lock` is registered.
    write_valid();
    write(
        "trusted/rustc-capture/Cargo.lock",
        b"version = 4\n[[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n",
    );
    assert_cargo_boundary_rejects(dir.path(), "unregistered Cargo.lock under trusted/");
    fs::remove_file(dir.path().join("trusted/rustc-capture/Cargo.lock")).unwrap();

    // Lockfile-less root workspace fails closed.
    write_valid();
    fs::remove_file(dir.path().join("Cargo.lock")).unwrap();
    assert_cargo_boundary_rejects(dir.path(), "missing required Cargo.lock");
}

/// Verifies end-to-end probe failure handling in `Checker::run` and
/// `check_cargo_boundary`: a non-directory `vendor` fails closed with policy
/// code 1 via `verify_upstream_pin`, `ENOTDIR` and `EACCES` on `trusted/` fail
/// closed with operational code 2 at `trusted/root-manifest.sha256`, and an
/// unsearchable member directory fails closed with operational code 2 at its
/// `Cargo.toml` probe. Direct unit coverage for `build.rs`, `theory/`, and
/// `run_correspondence` metadata probes lives in `cargo_boundary.rs` and
/// `repo_audit.rs`.
#[test]
fn operational_probe_errors_on_trusted_and_member_dirs_fail_closed() {
    // 1. Regular file at `vendor` fails closed (`verify_upstream_pin` rejects
    // non-directory `vendor` as policy code 1) instead of silently skipping
    // Pass 2.
    {
        let fix = TempFixture::new(None);
        copy_cargo_workspace(&fix.root);
        fs::write(fix.root.join("vendor"), b"not-a-directory").unwrap();
        let mut checker = fix.checker();
        checker.set_require_mir_wp(false);
        let err = checker.run().unwrap_err();
        assert_eq!(err.code, 1, "expected policy error on non-dir vendor: {err}");
        assert!(
            err.message.contains("expected regular vendor directory"),
            "unexpected error: {err}"
        );
    }

    // 2. Regular file at `trusted` causes `ENOTDIR` when
    // `check_checkout_cargo_hygiene` probes `trusted/root-manifest.sha256` and
    // fails closed with operational code 2 instead of skipping cargo hygiene.
    {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("trusted"), b"not-a-directory").unwrap();
        let mut checker = Checker::new(dir.path(), None).unwrap();
        checker.set_require_mir_wp(false);
        let err = checker.run().unwrap_err();
        assert_eq!(err.code, 2, "expected operational error on ENOTDIR trusted: {err}");
        assert_eq!(err.phase, "cargo-boundary");
        assert!(
            err.message.contains("cannot inspect")
                && err.message.contains("trusted/root-manifest.sha256"),
            "unexpected ENOTDIR message: {err}"
        );
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;

        struct RestoreMode(PathBuf);
        impl Drop for RestoreMode {
            fn drop(&mut self) {
                let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o755));
            }
        }

        // Check whether DAC mode 0o000 is enforced in this environment.
        let probe_tmp = tempfile::tempdir().unwrap();
        let probe_dir = probe_tmp.path().join("locked");
        fs::create_dir_all(&probe_dir).unwrap();
        let _probe_guard = RestoreMode(probe_dir.clone());
        fs::set_permissions(&probe_dir, fs::Permissions::from_mode(0o000)).unwrap();
        if !matches!(
            fs::symlink_metadata(probe_dir.join("child")),
            Err(ref e) if e.kind() == std::io::ErrorKind::PermissionDenied
        ) {
            return;
        }

        // 3. Unsearchable `trusted/` directory in a Lean-only checkout fails
        // `check_checkout_cargo_hygiene` with operational code 2 when probing
        // `trusted/root-manifest.sha256`.
        {
            let fix = TempFixture::new(None);
            let trusted_dir = fix.root.join("trusted");
            let _guard = RestoreMode(trusted_dir.clone());
            fs::set_permissions(&trusted_dir, fs::Permissions::from_mode(0o000)).unwrap();
            let mut checker = fix.checker();
            checker.set_require_mir_wp(false);
            let err = checker.run().unwrap_err();
            assert_eq!(err.code, 2, "expected operational error on 0o000 trusted/: {err}");
            assert_eq!(err.phase, "cargo-boundary");
            assert!(
                err.message.contains("cannot inspect")
                    && err.message.contains("trusted/root-manifest.sha256"),
                "unexpected 0o000 trusted/ message: {err}"
            );
        }

        // 4. Unsearchable member directory (blocking manifest/`build.rs`
        // inspection) returns operational code 2 from `check_cargo_boundary`.
        {
            let fix = TempFixture::new(None);
            copy_cargo_workspace(&fix.root);
            let member_dir = fix.root.join("trusted/audit");
            let _guard = RestoreMode(member_dir.clone());
            fs::set_permissions(&member_dir, fs::Permissions::from_mode(0o000)).unwrap();
            let err = check_cargo_boundary(&fix.root).unwrap_err();
            assert_eq!(err.code, 2, "expected operational error on 0o000 member dir: {err}");
            assert_eq!(err.phase, "cargo-boundary");
            assert!(
                err.message.contains("cannot inspect")
                    && err.message.contains("trusted/audit/Cargo.toml"),
                "unexpected 0o000 member message: {err}"
            );
        }
    }
}

/// Verifies strict Ring-0 -> Ring-1 Cargo monotonicity:
/// - `TrustedRing0` (`trusted/audit`, `trusted/cargo-anneal`,
///   `trusted/core-verified`, and any new unlisted `trusted/*` crate) must
///   NEVER path-depend on `TrustedRing1` (`trusted/mir-ir`,
///   `trusted/rustc-capture`) across `[dependencies]`, `[dev-dependencies]`,
///   `[build-dependencies]`, or `[target.<cfg>.*]`.
/// - `TrustedRing1 -> TrustedRing0` (`trusted/mir-ir -> trusted/core-verified`)
///   and `TrustedRing1 -> TrustedRing1`
///   (`trusted/rustc-capture -> trusted/mir-ir`) pass cleanly.
#[test]
fn enforces_ring0_to_ring1_monotonic_cargo_boundary() {
    use std::time::Duration;

    let checkout = repo_root();
    let mut ws =
        anneal_testkit::WorkspaceBuilder::new("anneal-ring0-ring1-audit-", Duration::from_secs(10))
            .unwrap();
    ws.seed_minimal_audit_locks(&checkout).unwrap();

    let reset = |ws: &mut anneal_testkit::WorkspaceBuilder| {
        ws.write_work_file(
            "Cargo.toml",
            b"[workspace]\nresolver = \"2\"\nmembers = [\n    \"trusted/audit\",\n    \"trusted/cargo-anneal\",\n    \"trusted/core-verified\",\n    \"trusted/mir-ir\",\n    \"trusted/rustc-capture\",\n]\n",
        )
        .unwrap();
        ws.write_work_file(
            "trusted/audit/Cargo.toml",
            b"[package]\nname = \"anneal-audit\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\ncargo-anneal = { path = \"../cargo-anneal\", default-features = false }\n",
        )
        .unwrap();
        ws.write_work_file(
            "trusted/cargo-anneal/Cargo.toml",
            b"[package]\nname = \"cargo-anneal\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        ws.write_work_file("trusted/cargo-anneal/build.rs", b"fn main() {}\n").unwrap();
        ws.write_work_file(
            "trusted/core-verified/Cargo.toml",
            b"[package]\nname = \"anneal-core-verified\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        ws.write_work_file(
            "trusted/mir-ir/Cargo.toml",
            b"[package]\nname = \"anneal-mir-ir\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\nanneal-core-verified = { path = \"../core-verified\" }\n",
        )
        .unwrap();
        ws.write_work_file(
            "trusted/rustc-capture/Cargo.toml",
            b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\nanneal-mir-ir = { path = \"../mir-ir\" }\n",
        )
        .unwrap();
        ws.write_work_file(
            "Cargo.lock",
            b"version = 4\n\
[[package]]\nname = \"anneal-audit\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"cargo-anneal\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"anneal-core-verified\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"anneal-mir-ir\"\nversion = \"0.1.0\"\n\
[[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
    };

    // Baseline: Ring-1 -> Ring-0 (`trusted/mir-ir -> trusted/core-verified`),
    // Ring-1 -> Ring-1 (`trusted/rustc-capture -> trusted/mir-ir`), and
    // Ring-0 -> Ring-0 (`trusted/audit -> trusted/cargo-anneal`) all pass.
    reset(&mut ws);
    check_cargo_boundary(ws.work_dir()).unwrap();

    // Negative cases: Ring-0 -> Ring-1 rejected across every dependency table.
    for (ring0_member, ring0_name) in [
        ("trusted/audit", "anneal-audit"),
        ("trusted/cargo-anneal", "cargo-anneal"),
    ] {
        for section in [
            "dependencies",
            "dev-dependencies",
            "build-dependencies",
            "target.'cfg(unix)'.dependencies",
        ] {
            for (ring1_rel, ring1_path, ring1_pkg) in [
                ("trusted/mir-ir", "../mir-ir", "anneal-mir-ir"),
                ("trusted/rustc-capture", "../rustc-capture", "anneal-rustc-capture"),
            ] {
                reset(&mut ws);
                ws.write_work_file(
                    format!("{ring0_member}/Cargo.toml"),
                    format!(
                        "[package]\nname = \"{ring0_name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[{section}]\n{ring1_pkg} = {{ path = \"{ring1_path}\" }}\n"
                    )
                    .as_bytes(),
                )
                .unwrap();
                let err = check_cargo_boundary(ws.work_dir()).unwrap_err();
                assert_eq!(err.code, 1, "{ring0_member} [{section}] -> {ring1_rel}: {err}");
                assert_eq!(err.phase, "cargo-boundary");
                assert!(
                    err.message.contains(&format!(
                        "{ring0_member} (TrustedRing0) path dependency violates monotonic boundary targeting {ring1_rel} (TrustedRing1)"
                    )),
                    "{ring0_member} [{section}] -> {ring1_rel}: {err}"
                );
            }
        }
    }

    ws.stage().unwrap().finish(Ok(())).unwrap();
}

/// Static 2-layer import guard enforcing the logical host/CLI boundary within
/// the consolidated `cargo-anneal` crate and across `trusted/audit`:
/// 1. Zero files under `trusted/audit/src/**/*.rs` may reference `cargo_anneal`
///    CLI modules or symbols (`cli`, `verify`, `init`, `inspect`, `output`,
///    `diagnostics`, `setup`, `shard`, `cargo_config`, `unstable`,
///    `check_bundled_model_audit`) or `exocrate`.
/// 2. Zero files under the 11 host modules in `trusted/cargo-anneal/src/`
///    (`bundle.rs`, `core/**`, `ndjson_comparator.rs`, `olean_cache.rs`,
///    `sandbox.rs`, `stage.rs`, `sys_util.rs`, `target.rs`, `theory_bundle.rs`,
///    `toolchain.rs`, `trusted_bundle.rs`) may import CLI modules, `clap`, or
///    `exocrate`.
#[test]
fn enforces_static_two_layer_host_and_audit_cli_import_guard() {
    const CLI_ITEMS: &[&str] = &[
        "cli",
        "verify",
        "init",
        "inspect",
        "output",
        "diagnostics",
        "setup",
        "shard",
        "cargo_config",
        "unstable",
        "check_bundled_model_audit",
    ];

    #[derive(Debug, PartialEq, Eq)]
    enum Tok<'a> {
        Ident(&'a str),
        ColonColon,
        LBrace,
        RBrace,
        Comma,
        Other,
    }

    fn tokenize_rust(src: &str) -> Vec<Tok<'_>> {
        let b = src.as_bytes();
        let mut i = 0;
        let mut out = Vec::new();
        while i < b.len() {
            // Line comments.
            if b[i] == b'/' && b.get(i + 1) == Some(&b'/') {
                i += 2;
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            // Nested block comments.
            if b[i] == b'/' && b.get(i + 1) == Some(&b'*') {
                i += 2;
                let mut depth = 1usize;
                while i < b.len() && depth > 0 {
                    if b[i] == b'/' && b.get(i + 1) == Some(&b'*') {
                        depth += 1;
                        i += 2;
                    } else if b[i] == b'*' && b.get(i + 1) == Some(&b'/') {
                        depth -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                continue;
            }
            // Raw strings (`r#"..."#`, `br#"..."#`, `cr#"..."#`).
            let raw_prefix = if b[i] == b'r' {
                Some(1)
            } else if matches!(b[i], b'b' | b'c') && b.get(i + 1) == Some(&b'r') {
                Some(2)
            } else {
                None
            };
            if let Some(off) = raw_prefix {
                let mut j = i + off;
                while j < b.len() && b[j] == b'#' {
                    j += 1;
                }
                if b.get(j) == Some(&b'"') {
                    let hashes = j - (i + off);
                    i = j + 1;
                    while i < b.len() {
                        if b[i] == b'"'
                            && i + 1 + hashes <= b.len()
                            && b[i + 1..i + 1 + hashes].iter().all(|&c| c == b'#')
                        {
                            i += 1 + hashes;
                            break;
                        }
                        i += 1;
                    }
                    out.push(Tok::Other);
                    continue;
                }
            }
            // Normal / byte / c strings.
            let str_start = if b[i] == b'"' {
                Some(i + 1)
            } else if matches!(b[i], b'b' | b'c') && b.get(i + 1) == Some(&b'"') {
                Some(i + 2)
            } else {
                None
            };
            if let Some(mut j) = str_start {
                while j < b.len() {
                    if b[j] == b'\\' {
                        j += 2;
                    } else if b[j] == b'"' {
                        j += 1;
                        break;
                    } else {
                        j += 1;
                    }
                }
                i = j;
                out.push(Tok::Other);
                continue;
            }
            // Char / byte char literals (skip lifetimes like `'a`).
            if b[i] == b'\'' || (b[i] == b'b' && b.get(i + 1) == Some(&b'\'')) {
                let start = if b[i] == b'b' { i + 2 } else { i + 1 };
                if start < b.len() && b[start] == b'\\' {
                    let mut j = start + 2;
                    while j < b.len() && b[j] != b'\'' {
                        j += 1;
                    }
                    if j < b.len() {
                        i = j + 1;
                        out.push(Tok::Other);
                        continue;
                    }
                } else if start + 1 < b.len() && b[start + 1] == b'\'' {
                    i = start + 2;
                    out.push(Tok::Other);
                    continue;
                }
            }
            if b[i] == b':' && b.get(i + 1) == Some(&b':') {
                out.push(Tok::ColonColon);
                i += 2;
            } else if b[i] == b'{' {
                out.push(Tok::LBrace);
                i += 1;
            } else if b[i] == b'}' {
                out.push(Tok::RBrace);
                i += 1;
            } else if b[i] == b',' {
                out.push(Tok::Comma);
                i += 1;
            } else if b[i].is_ascii_alphabetic() || b[i] == b'_' {
                let start = i;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                    i += 1;
                }
                out.push(Tok::Ident(&src[start..i]));
            } else if b[i].is_ascii_whitespace() {
                i += 1;
            } else {
                out.push(Tok::Other);
                i += 1;
            }
        }
        out
    }

    fn check_grouped_members(
        toks: &[Tok<'_>],
        mut idx: usize,
        forbidden: &[&str],
        label: &str,
        root_desc: &str,
    ) -> Result<usize, String> {
        // Expects `toks[idx]` just after `{`. Checks each top-level entry in
        // the brace group for a forbidden leading identifier.
        let mut depth = 1usize;
        let mut at_entry_start = true;
        while idx < toks.len() && depth > 0 {
            match toks[idx] {
                Tok::LBrace => {
                    depth += 1;
                    at_entry_start = false;
                }
                Tok::RBrace => {
                    depth -= 1;
                    at_entry_start = false;
                }
                Tok::Comma if depth == 1 => {
                    at_entry_start = true;
                }
                Tok::Ident(name) if depth == 1 && at_entry_start => {
                    if forbidden.contains(&name) {
                        return Err(format!("{label}: forbidden import `{root_desc}::{name}`"));
                    }
                    at_entry_start = false;
                }
                _ => {
                    if depth == 1 {
                        at_entry_start = false;
                    }
                }
            }
            idx += 1;
        }
        Ok(idx)
    }

    fn check_source(
        src: &str,
        label: &str,
        root_ident: &str,
        super_depth_to_crate: Option<usize>,
        forbidden_crates: &[&str],
    ) -> Result<(), String> {
        let toks = tokenize_rust(src);
        let mut i = 0;
        while i < toks.len() {
            // Check bare crate imports/paths (`use clap`, `extern crate clap`,
            // `clap::...`).
            if let Tok::Ident(name) = toks[i]
                && forbidden_crates.contains(&name)
            {
                let prev_is_use_or_crate = matches!(
                    toks.get(i.wrapping_sub(1)),
                    Some(Tok::Ident("use" | "crate"))
                );
                let prev_is_colon = matches!(toks.get(i.wrapping_sub(1)), Some(Tok::ColonColon));
                let next_is_colon = matches!(toks.get(i + 1), Some(Tok::ColonColon));
                let prev_is_root_colon = prev_is_colon
                    && !matches!(toks.get(i.wrapping_sub(2)), Some(Tok::Ident(_)));
                if prev_is_use_or_crate || prev_is_root_colon || (next_is_colon && !prev_is_colon) {
                    return Err(format!("{label}: forbidden crate reference `{name}`"));
                }
            }

            // Check `<root_ident>::<item>` and `<root_ident>::{<item>, ...}`.
            if toks[i] == Tok::Ident(root_ident) && toks.get(i + 1) == Some(&Tok::ColonColon) {
                match toks.get(i + 2) {
                    Some(Tok::Ident(item)) if CLI_ITEMS.contains(item) => {
                        return Err(format!("{label}: forbidden import `{root_ident}::{item}`"));
                    }
                    Some(Tok::LBrace) => {
                        check_grouped_members(&toks, i + 3, CLI_ITEMS, label, root_ident)?;
                    }
                    _ => {}
                }
            }

            // For host modules, also check `super::...` chains reaching the
            // crate root.
            if let Some(depth) = super_depth_to_crate
                && toks[i] == Tok::Ident("super")
                && !matches!(toks.get(i.wrapping_sub(1)), Some(Tok::ColonColon))
            {
                let mut k = i;
                let mut supers = 0usize;
                while toks.get(k) == Some(&Tok::Ident("super"))
                    && toks.get(k + 1) == Some(&Tok::ColonColon)
                {
                    supers += 1;
                    k += 2;
                }
                if supers == depth {
                    match toks.get(k) {
                        Some(Tok::Ident(item)) if CLI_ITEMS.contains(item) => {
                            return Err(format!("{label}: forbidden `super` import of `{item}`"));
                        }
                        Some(Tok::LBrace) => {
                            check_grouped_members(&toks, k + 1, CLI_ITEMS, label, "super")?;
                        }
                        _ => {}
                    }
                }
            }

            i += 1;
        }
        Ok(())
    }

    let checkout = repo_root();

    // Layer 1: `trusted/audit/src/**/*.rs` must never reference `cargo_anneal`
    // CLI modules or `exocrate`.
    let mut audit_files = 0usize;
    for entry in walkdir::WalkDir::new(checkout.join("trusted/audit/src")) {
        let entry = entry.unwrap();
        if entry.file_type().is_file() && entry.path().extension().is_some_and(|e| e == "rs") {
            let src = fs::read_to_string(entry.path()).unwrap();
            let rel = entry.path().strip_prefix(&checkout).unwrap().display().to_string();
            check_source(&src, &rel, "cargo_anneal", None, &["exocrate"]).unwrap_or_else(|e| {
                panic!("Layer-1 audit CLI-isolation guard violated: {e}");
            });
            audit_files += 1;
        }
    }
    assert!(audit_files >= 4, "expected trusted/audit/src Rust files, got {audit_files}");

    // Layer 2: the 11 host modules in `trusted/cargo-anneal/src/` must never
    // import CLI modules, `clap`, or `exocrate`.
    let host_root = checkout.join("trusted/cargo-anneal/src");
    let host_single_files = [
        "bundle.rs",
        "ndjson_comparator.rs",
        "olean_cache.rs",
        "sandbox.rs",
        "stage.rs",
        "sys_util.rs",
        "target.rs",
        "theory_bundle.rs",
        "toolchain.rs",
        "trusted_bundle.rs",
    ];
    let mut host_files = 0usize;
    for rel_file in host_single_files {
        let path = host_root.join(rel_file);
        let src = fs::read_to_string(&path).unwrap();
        check_source(
            &src,
            &format!("trusted/cargo-anneal/src/{rel_file}"),
            "crate",
            Some(1),
            &["clap", "exocrate"],
        )
        .unwrap_or_else(|e| panic!("Layer-2 host CLI-isolation guard violated: {e}"));
        host_files += 1;
    }
    for entry in walkdir::WalkDir::new(host_root.join("core")) {
        let entry = entry.unwrap();
        if entry.file_type().is_file() && entry.path().extension().is_some_and(|e| e == "rs") {
            let src = fs::read_to_string(entry.path()).unwrap();
            let rel_in_src = entry.path().strip_prefix(&host_root).unwrap();
            let depth = if rel_in_src.file_name().is_some_and(|n| n == "mod.rs") {
                rel_in_src.components().count() - 1
            } else {
                rel_in_src.components().count()
            };
            let rel = entry.path().strip_prefix(&checkout).unwrap().display().to_string();
            check_source(&src, &rel, "crate", Some(depth), &["clap", "exocrate"]).unwrap_or_else(
                |e| panic!("Layer-2 host CLI-isolation guard violated: {e}"),
            );
            host_files += 1;
        }
    }
    assert!(host_files >= 15, "expected 11 host modules (+ core submodules), got {host_files}");

    // Negative controls: verify the guard rejects direct, grouped, `super::`,
    // and crate-level CLI / `clap` / `exocrate` imports, while allowing
    // `crate::core::inspect` and comments/strings.
    for bad_audit in [
        "use cargo_anneal::cli::Args;",
        "use cargo_anneal::{Checker, verify};",
        "fn f() { let _ = cargo_anneal::check_bundled_model_audit; }",
        "use exocrate::Archive;",
    ] {
        assert!(
            check_source(bad_audit, "neg_audit.rs", "cargo_anneal", None, &["exocrate"]).is_err(),
            "Layer-1 guard failed to reject `{bad_audit}`"
        );
    }
    for bad_host in [
        "use crate::cli::Args;",
        "use crate::{bundle, output};",
        "use super::verify::run;",
        "use clap::Parser;",
        "fn f() { let _ = clap::Command::new(\"x\"); }",
        "use exocrate::Error;",
    ] {
        assert!(
            check_source(bad_host, "neg_host.rs", "crate", Some(1), &["clap", "exocrate"]).is_err(),
            "Layer-2 guard failed to reject `{bad_host}`"
        );
    }
    assert!(
        check_source(
            "use crate::core::inspect::schema; // use crate::cli::Args; clap::Parser\n\
             const S: &str = \"use exocrate::X;\";",
            "clean_host.rs",
            "crate",
            Some(1),
            &["clap", "exocrate"],
        )
        .is_ok()
    );
}
