// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for Pass 1 v2 Merkle `.olean` cache reuse
//! (`--prebuilt-dir` / `--no-olean-cache`) and
//! `--pass1-scope=full|trusted-and-canary` with repeatable `--changed-file`.

use std::os::unix::fs::PermissionsExt;

use super::*;

#[test]
fn cli_rejects_invalid_and_conflicting_pass1_scope_and_cache_flags() {
    let bin = env!("CARGO_BIN_EXE_anneal-audit-test-bin");

    for bad_scope in ["", "Full", "FULL", "canary", "trusted_and_canary", " full"] {
        let out = Command::new(bin)
            .args(["--pass1-scope", bad_scope])
            .output()
            .expect("spawn anneal-audit-test-bin");
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit 2 for --pass1-scope {bad_scope:?}, got {:?}: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr),
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("invalid --pass1-scope"),
            "missing diagnostic for {bad_scope:?}: {stderr}",
        );
    }

    for conflicting_args in [
        &["--pass1-scope=trusted-and-canary", "--require-correspondence"][..],
        &["--pass1-scope=trusted-and-canary", "--miri-cache-dir", "/tmp/miri"][..],
        &["--pass1-scope=trusted-and-canary", "--pass1-theory-shard", "1/2"][..],
        &["--pass1-scope=trusted-and-canary", "--correspondence-only"][..],
        &["--pass1-scope=trusted-and-canary", "--cargo-boundary-only"][..],
        &["--pass1-scope=full", "--pass1-theory-shard", "1/2"][..],
        &["--changed-file", "theory/Anneal/Foo.lean", "--cargo-boundary-only"][..],
        &["--changed-file", "theory/Anneal/Foo.lean", "--pass1-theory-shard", "1/2"][..],
        &["--changed-file", "theory/Anneal/Foo.lean", "--correspondence-only"][..],
        &["--prebuilt-dir", "/tmp/pb", "--no-olean-cache"][..],
        &["--prebuilt-dir", "/tmp/pb", "--cargo-boundary-only"][..],
        &["--no-olean-cache", "--cargo-boundary-only"][..],
    ] {
        let out =
            Command::new(bin).args(conflicting_args).output().expect("spawn anneal-audit-test-bin");
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit 2 for conflicting args {conflicting_args:?}, got {:?}: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr),
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("cannot be used with"),
            "expected conflict diagnostic for {conflicting_args:?}, got: {stderr}",
        );
    }
}

/// Compute `anneal-olean-transitive-v1` Merkle digest matching
/// `cargo_anneal::olean_cache::compute_direct_transitive_sha256`.
fn merkle_transitive_sha256(
    part_shas: &[&str],
    imports: &[(&str, bool, bool, bool, &str)],
) -> String {
    let mut sorted: Vec<(&str, bool, bool, bool, &str)> = imports.to_vec();
    sorted.sort_by(|a, b| a.0.cmp(b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)).then(a.3.cmp(&b.3)));
    let mut buf = Vec::new();
    buf.extend_from_slice(b"anneal-olean-transitive-v1\0");
    buf.extend_from_slice(&(part_shas.len() as u64).to_le_bytes());
    for sha in part_shas {
        let lower = sha.to_ascii_lowercase();
        buf.extend_from_slice(&(lower.len() as u64).to_le_bytes());
        buf.extend_from_slice(lower.as_bytes());
    }
    buf.extend_from_slice(&(sorted.len() as u64).to_le_bytes());
    for (module, is_exported, import_all, is_meta, trans_sha) in sorted {
        buf.extend_from_slice(&(module.len() as u64).to_le_bytes());
        buf.extend_from_slice(module.as_bytes());
        buf.push(u8::from(is_exported));
        buf.push(u8::from(import_all));
        buf.push(u8::from(is_meta));
        let lower = trans_sha.to_ascii_lowercase();
        buf.extend_from_slice(&(lower.len() as u64).to_le_bytes());
        buf.extend_from_slice(lower.as_bytes());
    }
    sha256_bytes(&buf)
}

#[test]
fn pass1_v2_merkle_prebuilt_cache_hit_miss_and_tamper_fail_closed() {
    let fix = TempFixture::isolated(Some(
        "-- anneal-trust-tier: vetted\nprelude\nnamespace Trusted\ninductive T : Type where | mk : T\nend Trusted\n",
    ));
    fs::create_dir_all(fix.root.join("trusted/lean/Trusted")).unwrap();
    fs::create_dir_all(fix.root.join("theory/Anneal/Alpha")).unwrap();
    fs::write(
        fix.root.join("trusted/lean/Trusted/Sub.lean"),
        b"-- anneal-trust-tier: vetted\nprelude\nimport Trusted\nnamespace Trusted.Sub\ndef v : Trusted.T := Trusted.T.mk\nend Trusted.Sub\n",
    )
    .unwrap();
    fs::write(
        fix.root.join("theory/Anneal/Alpha/Base.lean"),
        b"prelude\nimport Trusted.Sub\nnamespace Anneal.Alpha.Base\ndef b : Trusted.T := Trusted.Sub.v\nend Anneal.Alpha.Base\n",
    )
    .unwrap();
    fs::write(
        fix.root.join("theory/Anneal/Alpha/Leaf.lean"),
        b"prelude\nimport Anneal.Alpha.Base\nnamespace Anneal.Alpha.Leaf\ndef l : Trusted.T := Anneal.Alpha.Base.b\nend Anneal.Alpha.Leaf\n",
    )
    .unwrap();

    // 1. Cold run compiles all four modules with default
    // `use_olean_cache = true` (no prebuilt dir configured -> 0 hits, 4 module
    // misses + inspector misses) and produces real `.olean` files in
    // `cold.stage()`.
    let mut cold = fix.checker();
    cold.set_require_mir_wp(false);
    let cold_report = cold.run().expect("cold Pass 1 audit should succeed");
    assert_eq!(cold_report["replay"].as_bool(), Some(true));
    let (cold_hits, cold_misses) = cold.olean_cache_stats();
    assert_eq!(cold_hits, 0, "cold run without prebuilt dir must have 0 hits");
    assert!(cold_misses >= 4, "expected misses for all 4 Pass 1 modules, got {cold_misses}");

    let lean_path = default_lean_path();
    let lean_sha = sha256_file(&lean_path, "test").unwrap();
    let sysroot_sha = anneal_audit::LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256;

    // 2. Construct an outside-checkout read-only v2 Merkle prebuilt bundle
    // containing all four freshly compiled `.olean` artifacts.
    let prebuilt_tmp = tempfile::Builder::new().prefix("anneal-audit-pb-").tempdir().unwrap();
    let prebuilt_dir = fs::canonicalize(prebuilt_tmp.path()).unwrap().join("bundle");
    fs::create_dir_all(prebuilt_dir.join("lib/Trusted")).unwrap();
    fs::create_dir_all(prebuilt_dir.join("theory-lib/Anneal/Alpha")).unwrap();
    fs::set_permissions(&prebuilt_dir, fs::Permissions::from_mode(0o700)).unwrap();

    let copy_part = |src: PathBuf, rel: &str| -> String {
        let dst = prebuilt_dir.join(rel);
        fs::copy(&src, &dst).expect("copy compiled olean into prebuilt bundle");
        fs::set_permissions(&dst, fs::Permissions::from_mode(0o444)).unwrap();
        sha256_file(&dst, "test").unwrap()
    };

    let trusted_ol_sha = copy_part(cold.stage().join("lib/Trusted.olean"), "lib/Trusted.olean");
    let sub_ol_sha = copy_part(cold.stage().join("lib/Trusted/Sub.olean"), "lib/Trusted/Sub.olean");
    let base_ol_sha = copy_part(
        cold.stage().join("theory-lib/Anneal/Alpha/Base.olean"),
        "theory-lib/Anneal/Alpha/Base.olean",
    );
    let leaf_ol_sha = copy_part(
        cold.stage().join("theory-lib/Anneal/Alpha/Leaf.olean"),
        "theory-lib/Anneal/Alpha/Leaf.olean",
    );

    let trusted_trans = merkle_transitive_sha256(&[&trusted_ol_sha], &[]);
    let sub_trans = merkle_transitive_sha256(
        &[&sub_ol_sha],
        &[("Trusted", true, false, false, &trusted_trans)],
    );
    let base_trans = merkle_transitive_sha256(
        &[&base_ol_sha],
        &[("Trusted.Sub", true, false, false, &sub_trans)],
    );

    let trusted_flags = json!(["-j1", "-t0", "-DElab.async=false", "-Ddebug.skipKernelTC=false"]);
    let theory_flags = json!([
        "-j1",
        "-t0",
        "-DElab.async=false",
        "-Ddebug.skipKernelTC=false",
        "-DwarningAsError=true"
    ]);

    let manifest = json!({
        "schema_version": 2,
        "entries": [
            {
                "kind": "module",
                "module": "Trusted",
                "lean_sha256": lean_sha,
                "sysroot_manifest_sha256": sysroot_sha,
                "source_sha256": sha256_file(&fix.root.join("trusted/lean/Trusted.lean"), "test").unwrap(),
                "is_module": false,
                "flags": trusted_flags,
                "imports": [],
                "parts": [{ "suffix": "olean", "path": "lib/Trusted.olean", "sha256": trusted_ol_sha }],
            },
            {
                "kind": "module",
                "module": "Trusted.Sub",
                "lean_sha256": lean_sha,
                "sysroot_manifest_sha256": sysroot_sha,
                "source_sha256": sha256_file(&fix.root.join("trusted/lean/Trusted/Sub.lean"), "test").unwrap(),
                "is_module": false,
                "flags": trusted_flags,
                "imports": [{
                    "module": "Trusted",
                    "is_exported": true,
                    "import_all": false,
                    "is_meta": false,
                    "part_sha256s": [trusted_ol_sha],
                    "transitive_sha256": trusted_trans,
                }],
                "parts": [{ "suffix": "olean", "path": "lib/Trusted/Sub.olean", "sha256": sub_ol_sha }],
            },
            {
                "kind": "module",
                "module": "Anneal.Alpha.Base",
                "lean_sha256": lean_sha,
                "sysroot_manifest_sha256": sysroot_sha,
                "source_sha256": sha256_file(&fix.root.join("theory/Anneal/Alpha/Base.lean"), "test").unwrap(),
                "is_module": false,
                "flags": theory_flags,
                "imports": [{
                    "module": "Trusted.Sub",
                    "is_exported": true,
                    "import_all": false,
                    "is_meta": false,
                    "part_sha256s": [sub_ol_sha],
                    "transitive_sha256": sub_trans,
                }],
                "parts": [{ "suffix": "olean", "path": "theory-lib/Anneal/Alpha/Base.olean", "sha256": base_ol_sha }],
            },
            {
                "kind": "module",
                "module": "Anneal.Alpha.Leaf",
                "lean_sha256": lean_sha,
                "sysroot_manifest_sha256": sysroot_sha,
                "source_sha256": sha256_file(&fix.root.join("theory/Anneal/Alpha/Leaf.lean"), "test").unwrap(),
                "is_module": false,
                "flags": theory_flags,
                "imports": [{
                    "module": "Anneal.Alpha.Base",
                    "is_exported": true,
                    "import_all": false,
                    "is_meta": false,
                    "part_sha256s": [base_ol_sha],
                    "transitive_sha256": base_trans,
                }],
                "parts": [{ "suffix": "olean", "path": "theory-lib/Anneal/Alpha/Leaf.olean", "sha256": leaf_ol_sha }],
            },
        ],
    });
    let manifest_path = prebuilt_dir.join("manifest.json");
    fs::write(&manifest_path, serde_json::to_vec_pretty(&manifest).unwrap()).unwrap();
    fs::set_permissions(&manifest_path, fs::Permissions::from_mode(0o444)).unwrap();

    // 3. Warm run using default `Checker::new_with_env` (no explicit
    // `set_use_olean_cache(true)` needed!) hits all 4 verified v2 Merkle
    // entries AND still executes full `TrustedBoundary.lean` kernel replay.
    let mut warm = fix.checker();
    warm.set_require_mir_wp(false);
    warm.set_prebuilt_olean_dir(Some(prebuilt_dir.clone()));
    let warm_report = warm.run().expect("warm Pass 1 audit should hit v2 Merkle cache");
    assert_eq!(warm_report["replay"].as_bool(), Some(true));
    assert_eq!(
        warm_report["replayedDeclarations"], cold_report["replayedDeclarations"],
        "warm cache hit must replay identical declaration count"
    );
    let (warm_hits, _) = warm.olean_cache_stats();
    assert_eq!(warm_hits, 4, "expected all 4 Pass 1 modules to hit v2 Merkle cache");

    // 4. Explicit opt-out (`set_use_olean_cache(false)`) bypasses the prebuilt
    // bundle completely (`0` hits) while still passing fresh replay.
    let mut nocache = fix.checker();
    nocache.set_require_mir_wp(false);
    nocache.set_prebuilt_olean_dir(Some(prebuilt_dir.clone()));
    nocache.set_use_olean_cache(false);
    let nocache_report = nocache.run().expect("no-cache audit should succeed");
    assert_eq!(nocache_report["replay"].as_bool(), Some(true));
    assert_eq!(nocache.olean_cache_stats(), (0, 0));

    // 5. Editing `Anneal.Alpha.Leaf` misses the cache for `Leaf` (recompiling
    // fresh) while still hitting the 3 unchanged ancestors (`Trusted`,
    // `Trusted.Sub`, `Anneal.Alpha.Base`) and replaying everything fresh.
    let orig_leaf = fs::read_to_string(fix.root.join("theory/Anneal/Alpha/Leaf.lean")).unwrap();
    fs::write(
        fix.root.join("theory/Anneal/Alpha/Leaf.lean"),
        format!("{orig_leaf}\n-- source change triggers v2 Merkle miss\n"),
    )
    .unwrap();
    let mut partial = fix.checker();
    partial.set_require_mir_wp(false);
    partial.set_prebuilt_olean_dir(Some(prebuilt_dir.clone()));
    let partial_report = partial.run().expect("partial cache miss should compile fresh and pass");
    assert_eq!(partial_report["replay"].as_bool(), Some(true));
    let (partial_hits, partial_misses) = partial.olean_cache_stats();
    assert_eq!(partial_hits, 3, "expected 3 unchanged ancestors to hit v2 Merkle cache");
    assert!(partial_misses >= 1, "expected edited Leaf to miss v2 Merkle cache");
    fs::write(fix.root.join("theory/Anneal/Alpha/Leaf.lean"), orig_leaf).unwrap();

    // 6. Prebuilt directory inside checkout fails closed (`code == 1`, phase
    // `"olean-cache"`).
    let in_checkout_pb = fix.root.join("in-checkout-prebuilt");
    fs::create_dir_all(&in_checkout_pb).unwrap();
    let mut bad_loc = fix.checker();
    bad_loc.set_require_mir_wp(false);
    bad_loc.set_prebuilt_olean_dir(Some(in_checkout_pb));
    let err_loc = bad_loc.run().unwrap_err();
    assert_eq!(err_loc.code, 1, "expected policy error for in-checkout prebuilt dir: {err_loc}");
    assert_eq!(err_loc.phase, "olean-cache");

    // 7. Tampering with a cached `.olean` file in the prebuilt bundle fails
    // closed (`code == 2`, phase `"olean-cache"`, SHA-256 mismatch) instead of
    // trusting unverified bytes.
    let leaf_pb_path = prebuilt_dir.join("theory-lib/Anneal/Alpha/Leaf.olean");
    fs::set_permissions(&leaf_pb_path, fs::Permissions::from_mode(0o600)).unwrap();
    let mut tampered = fs::read(&leaf_pb_path).unwrap();
    let last = tampered.last_mut().expect("non-empty olean");
    *last ^= 0xff;
    fs::write(&leaf_pb_path, &tampered).unwrap();
    fs::set_permissions(&leaf_pb_path, fs::Permissions::from_mode(0o444)).unwrap();

    let mut tamper_chk = fix.checker();
    tamper_chk.set_require_mir_wp(false);
    tamper_chk.set_prebuilt_olean_dir(Some(prebuilt_dir));
    let err_tamper = tamper_chk.run().unwrap_err();
    assert_eq!(err_tamper.code, 2, "expected operational error on tampered olean: {err_tamper}");
    assert_eq!(err_tamper.phase, "olean-cache");
    assert!(
        err_tamper.message.contains("SHA-256 mismatch"),
        "expected SHA-256 mismatch diagnostic, got: {err_tamper}"
    );
}

fn setup_pass1_scope_fixture() -> TempFixture {
    let fix = materialize_mir_wp(&MirWpFixtureSpec::valid());

    // Add an extra Trusted module, the remaining pinned Pass 1 canary modules,
    // a changed-file dependency chain, and an unrelated theory module.
    fs::write(
        fix.root.join("trusted/lean/Trusted/Extra.lean"),
        b"-- anneal-trust-tier: vetted\nprelude\nimport Trusted\nnamespace Trusted.Extra\ndef extraVal : Nat := 7\nend Trusted.Extra\n",
    )
    .unwrap();
    for (rel, ns, def_name) in [
        ("theory/Anneal/MirWp/CanariesV2.lean", "Anneal.MirWp", "canaryV2Ok"),
        ("theory/Anneal/MirWp/MarkerCrateCanaries.lean", "Anneal.MirWp", "markerCanaryOk"),
        ("theory/Anneal/MirWp/ProofErgonomicsCanaries.lean", "Anneal.MirWp", "ergoCanaryOk"),
    ] {
        fs::write(
            fix.root.join(rel),
            format!(
                "prelude\nimport Trusted\nimport Anneal.MirWp\nnamespace {ns}\ndef {def_name} : Nat := 1\nend {ns}\n"
            ),
        )
        .unwrap();
    }
    fs::create_dir_all(fix.root.join("theory/Anneal/Changed")).unwrap();
    fs::create_dir_all(fix.root.join("theory/Anneal/Unrelated")).unwrap();
    fs::write(
        fix.root.join("theory/Anneal/Changed/Dep.lean"),
        b"prelude\nimport Trusted\nnamespace Anneal.Changed.Dep\ndef depVal : Nat := 3\nend Anneal.Changed.Dep\n",
    )
    .unwrap();
    fs::write(
        fix.root.join("theory/Anneal/Changed/Leaf.lean"),
        b"prelude\nimport Anneal.Changed.Dep\nnamespace Anneal.Changed.Leaf\ndef leafVal : Nat := Anneal.Changed.Dep.depVal\nend Anneal.Changed.Leaf\n",
    )
    .unwrap();
    fs::write(
        fix.root.join("theory/Anneal/Unrelated/Mod.lean"),
        b"prelude\nimport Trusted\nnamespace Anneal.Unrelated.Mod\ndef unrelatedVal : Nat := 9\nend Anneal.Unrelated.Mod\n",
    )
    .unwrap();
    fix
}

fn audit_cli_command(root: &Path, lean: &Path, use_prebuilt: bool) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_anneal-audit-test-bin"));
    cmd.arg("--lean").arg(lean).arg("--anneal-root").arg(root);
    if use_prebuilt && let Some(pb) = anneal_testkit::default_prebuilt_dir_for_lean(lean) {
        cmd.arg("--prebuilt-dir").arg(pb);
    }
    cmd
}

#[test]
fn pass1_scope_trusted_and_canary_and_changed_files() {
    let fix = setup_pass1_scope_fixture();
    let lean = default_lean_path();

    // 1. `--pass1-scope=trusted-and-canary` audits 100% of `trusted/lean/**`
    // plus only the 5 pinned canary modules (skipping `Anneal.Wp`,
    // `Anneal.Changed.*`, and `Anneal.Unrelated.Mod`).
    let out_base = audit_cli_command(&fix.root, &lean, true)
        .arg("--pass1-scope=trusted-and-canary")
        .arg("--json")
        .output()
        .expect("spawn anneal-audit-test-bin");
    assert_eq!(
        out_base.status.code(),
        Some(0),
        "expected exit 0 for trusted-and-canary, got {:?}: {}",
        out_base.status,
        String::from_utf8_lossy(&out_base.stderr),
    );
    let parsed_base = anneal_testkit::AuditReport::from_json_slice(&out_base.stdout)
        .expect("strict AuditReport parse for trusted-and-canary");
    assert_eq!(parsed_base.audit_scope.as_deref(), Some("trusted-and-canary"));
    assert_eq!(
        parsed_base.compiled_theory_modules,
        Some(anneal_audit::PASS1_CANARY_MODULES.len() as u64),
        "expected only the 5 pinned canary modules to be compiled"
    );
    assert_eq!(parsed_base.total_theory_modules, Some(9));
    assert!(
        parsed_base.vetted_modules.contains(&"Trusted.Extra".to_string()),
        "all trusted/lean/** modules must be audited: {:?}",
        parsed_base.vetted_modules
    );

    // 2. Adding `--changed-file theory/Anneal/Changed/Leaf.lean` (plus an
    // ignored non-theory file `README.md`) expands the compiled theory slice by
    // `Anneal.Changed.Leaf` AND its transitive import `Anneal.Changed.Dep`
    // while still excluding `Anneal.Unrelated.Mod` and `Anneal.Wp`.
    let out_changed = audit_cli_command(&fix.root, &lean, true)
        .arg("--pass1-scope=trusted-and-canary")
        .arg("--changed-file")
        .arg("theory/Anneal/Changed/Leaf.lean")
        .arg("--changed-file")
        .arg("README.md")
        .arg("--json")
        .output()
        .expect("spawn anneal-audit-test-bin");
    assert_eq!(
        out_changed.status.code(),
        Some(0),
        "expected exit 0 with --changed-file, got {:?}: {}",
        out_changed.status,
        String::from_utf8_lossy(&out_changed.stderr),
    );
    let parsed_changed = anneal_testkit::AuditReport::from_json_slice(&out_changed.stdout)
        .expect("strict AuditReport parse with --changed-file");
    assert_eq!(parsed_changed.audit_scope.as_deref(), Some("trusted-and-canary"));
    assert_eq!(
        parsed_changed.compiled_theory_modules,
        Some((anneal_audit::PASS1_CANARY_MODULES.len() + 2) as u64),
        "expected pinned canaries + Changed.Dep + Changed.Leaf"
    );
    assert_eq!(parsed_changed.total_theory_modules, Some(9));
}

#[test]
fn pass1_scope_full_no_olean_cache_and_correspondence_conflict() {
    let fix = setup_pass1_scope_fixture();
    let lean = default_lean_path();

    // 3. Explicit `--pass1-scope=full --no-olean-cache` audits 100% of
    // `trusted/lean/**` + `theory/**` and omits sharding-only JSON keys
    // identically to default.
    let out_full = audit_cli_command(&fix.root, &lean, false)
        .arg("--pass1-scope=full")
        .arg("--no-olean-cache")
        .arg("--json")
        .output()
        .expect("spawn anneal-audit-test-bin");
    assert_eq!(
        out_full.status.code(),
        Some(0),
        "expected exit 0 for --pass1-scope=full, got {:?}: {}",
        out_full.status,
        String::from_utf8_lossy(&out_full.stderr),
    );
    let parsed_full = anneal_testkit::AuditReport::from_json_slice(&out_full.stdout)
        .expect("strict AuditReport parse for --pass1-scope=full");
    assert_eq!(parsed_full.audit_scope, None);
    assert_eq!(parsed_full.compiled_theory_modules, None);
    assert_eq!(parsed_full.total_theory_modules, None);

    // 9. Negative control: `Checker` API rejects combining
    // `AuditScope::TrustedAndCanary` with `require_correspondence = true`.
    let mut checker_conflict = fix.checker();
    checker_conflict.set_require_correspondence(true);
    checker_conflict.set_audit_scope(AuditScope::TrustedAndCanary);
    let err_conflict = checker_conflict.run().unwrap_err();
    assert_eq!(err_conflict.code, 1);
    assert!(
        err_conflict.message.contains("--pass1-scope=trusted-and-canary"),
        "unexpected conflict error: {err_conflict}",
    );
}

#[test]
fn pass1_scope_rejects_poisoned_canary_and_trusted_axiom() {
    let fix = setup_pass1_scope_fixture();
    let lean = default_lean_path();

    // 4. Negative control: poisoning a pinned canary module with `sorry` fails
    // closed with exit code 1.
    let canary_path = fix.root.join("theory/Anneal/MirWp/CanariesV2.lean");
    let orig_canary = fs::read_to_string(&canary_path).unwrap();
    fs::write(&canary_path, format!("{orig_canary}\ntheorem poisonedCanary : False := sorry\n"))
        .unwrap();
    let out_bad_canary = audit_cli_command(&fix.root, &lean, true)
        .arg("--pass1-scope=trusted-and-canary")
        .output()
        .expect("spawn anneal-audit-test-bin");
    assert_eq!(
        out_bad_canary.status.code(),
        Some(1),
        "poisoned canary must fail closed with exit 1, got {:?}: {}",
        out_bad_canary.status,
        String::from_utf8_lossy(&out_bad_canary.stderr),
    );
    fs::write(&canary_path, &orig_canary).unwrap();

    // 5. Negative control: poisoning a `trusted/lean/` module with a custom
    // axiom fails closed with exit code 1.
    let extra_trusted = fix.root.join("trusted/lean/Trusted/Extra.lean");
    let orig_extra = fs::read_to_string(&extra_trusted).unwrap();
    fs::write(&extra_trusted, format!("{orig_extra}\naxiom poisonedTrustedAxiom : False\n"))
        .unwrap();
    let out_bad_trusted = audit_cli_command(&fix.root, &lean, true)
        .arg("--pass1-scope=trusted-and-canary")
        .output()
        .expect("spawn anneal-audit-test-bin");
    assert_eq!(
        out_bad_trusted.status.code(),
        Some(1),
        "poisoned trusted module must fail closed with exit 1, got {:?}: {}",
        out_bad_trusted.status,
        String::from_utf8_lossy(&out_bad_trusted.stderr),
    );
    fs::write(&extra_trusted, &orig_extra).unwrap();
}

#[test]
fn pass1_scope_rejects_broken_or_missing_changed_and_canary() {
    let fix = setup_pass1_scope_fixture();
    let lean = default_lean_path();

    // 6. Negative control: a type error in a `--changed-file` theory module
    // fails closed with non-zero exit (compile exit code 2).
    let leaf_path = fix.root.join("theory/Anneal/Changed/Leaf.lean");
    let orig_leaf = fs::read_to_string(&leaf_path).unwrap();
    fs::write(
        &leaf_path,
        "prelude\nimport Anneal.Changed.Dep\nnamespace Anneal.Changed.Leaf\ndef broken : Nat := \"not a nat\"\nend Anneal.Changed.Leaf\n",
    )
    .unwrap();
    let out_bad_changed = audit_cli_command(&fix.root, &lean, true)
        .arg("--pass1-scope=trusted-and-canary")
        .arg("--changed-file")
        .arg("theory/Anneal/Changed/Leaf.lean")
        .output()
        .expect("spawn anneal-audit-test-bin");
    assert_eq!(
        out_bad_changed.status.code(),
        Some(2),
        "broken --changed-file module must fail closed with exit 2, got {:?}: {}",
        out_bad_changed.status,
        String::from_utf8_lossy(&out_bad_changed.stderr),
    );
    fs::write(&leaf_path, &orig_leaf).unwrap();

    // 7. Negative control: missing `--changed-file` theory module fails closed
    // with exit code 1.
    let out_missing_changed = audit_cli_command(&fix.root, &lean, true)
        .arg("--pass1-scope=trusted-and-canary")
        .arg("--changed-file")
        .arg("theory/Anneal/DoesNotExist.lean")
        .output()
        .expect("spawn anneal-audit-test-bin");
    assert_eq!(
        out_missing_changed.status.code(),
        Some(1),
        "nonexistent --changed-file must fail closed with exit 1, got {:?}: {}",
        out_missing_changed.status,
        String::from_utf8_lossy(&out_missing_changed.stderr),
    );

    // 8. Negative control: deleting a pinned canary fails closed with exit 1.
    let canary_path = fix.root.join("theory/Anneal/MirWp/CanariesV2.lean");
    let orig_canary = fs::read_to_string(&canary_path).unwrap();
    fs::remove_file(&canary_path).unwrap();
    let out_missing_canary = audit_cli_command(&fix.root, &lean, true)
        .arg("--pass1-scope=trusted-and-canary")
        .output()
        .expect("spawn anneal-audit-test-bin");
    assert_eq!(
        out_missing_canary.status.code(),
        Some(1),
        "missing pinned canary must fail closed with exit 1, got {:?}: {}",
        out_missing_canary.status,
        String::from_utf8_lossy(&out_missing_canary.stderr),
    );
    assert!(
        String::from_utf8_lossy(&out_missing_canary.stderr)
            .contains("missing pinned Pass 1 canary module Anneal.MirWp.CanariesV2"),
        "expected missing canary diagnostic, got: {}",
        String::from_utf8_lossy(&out_missing_canary.stderr),
    );
    fs::write(&canary_path, &orig_canary).unwrap();
}
