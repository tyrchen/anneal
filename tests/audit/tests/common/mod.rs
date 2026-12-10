// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Shared fixtures and Lean correspondence DSL for `anneal-audit-tests`.

#![allow(dead_code)]

pub mod correspondence_dsl;

use std::{
    collections::BTreeMap,
    fs, io,
    path::{Path, PathBuf},
};

use anneal_audit::{Checker, Failure, ImportEdge, Json, ModuleArtifacts, is_clean_relative_path};
use anneal_testkit::{LeanAuditFixture, OleanCachePolicy};

pub const HEADER: &str = "-- anneal-trust-tier: vetted\nprelude\nimport Init.NotationExtra\n";

pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap().to_path_buf()
}

pub fn copy_dir_all(src: &Path, dst: &Path) -> io::Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let ty = entry.file_type()?;
        if ty.is_dir() {
            copy_dir_all(&entry.path(), &dst.join(entry.file_name()))?;
        } else {
            fs::copy(entry.path(), dst.join(entry.file_name()))?;
        }
    }
    Ok(())
}

fn copy_file(src: &Path, dest: &Path) {
    if let Some(parent) = dest.parent() {
        fs::create_dir_all(parent)
            .unwrap_or_else(|e| panic!("failed to create {}: {e}", parent.display()));
    }
    fs::copy(src, dest)
        .unwrap_or_else(|e| panic!("failed to copy {} -> {}: {e}", src.display(), dest.display()));
}

fn parse_toml_table(path: &Path) -> toml::Table {
    let text = fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    toml::from_str(&text).unwrap_or_else(|e| panic!("failed to parse {}: {e}", path.display()))
}

fn workspace_string_array(
    table: &toml::Table,
    key: &str,
    path: &Path,
    required: bool,
) -> Vec<String> {
    let ws = table
        .get("workspace")
        .and_then(toml::Value::as_table)
        .unwrap_or_else(|| panic!("expected [workspace] table in {}", path.display()));
    let Some(val) = ws.get(key) else {
        assert!(!required, "missing [workspace].{key} in {}", path.display());
        return Vec::new();
    };
    let arr = val
        .as_array()
        .unwrap_or_else(|| panic!("expected [workspace].{key} array in {}", path.display()));
    arr.iter()
        .map(|item| {
            let entry = item.as_str().unwrap_or_else(|| {
                panic!("expected string entry in [workspace].{key} of {}", path.display())
            });
            assert!(
                is_clean_relative_path(entry),
                "unclean [workspace].{key} entry {entry:?} in {}",
                path.display()
            );
            entry.to_string()
        })
        .collect()
}

/// Copies `Cargo.toml` and `Cargo.lock` for every excluded crate and standalone
/// tool workspace listed in `[workspace].exclude` of `checkout/Cargo.toml`,
/// plus `<ws>/<member>/Cargo.toml` for every member declared in each excluded
/// `[workspace]`.
///
/// Panics if any listed excluded crate, required `Cargo.lock`, or sub-workspace
/// member manifest is missing.
pub fn copy_excluded_workspace_manifests(checkout: &Path, dest_root: &Path) {
    let root_toml_src = checkout.join("Cargo.toml");
    let root_table = parse_toml_table(&root_toml_src);
    for excl in workspace_string_array(&root_table, "exclude", &root_toml_src, false) {
        if excl == "experimental" {
            // `experimental` is an incubator container directory rather than a
            // Cargo package or workspace (it has no top-level Cargo.toml).
            let exp_dir = dest_root.join(&excl);
            fs::create_dir_all(&exp_dir)
                .unwrap_or_else(|e| panic!("failed to create {}: {e}", exp_dir.display()));
            continue;
        }
        let excl_toml_rel = format!("{excl}/Cargo.toml");
        let excl_toml_src = checkout.join(&excl_toml_rel);
        copy_file(&excl_toml_src, &dest_root.join(&excl_toml_rel));

        let excl_lock_rel = format!("{excl}/Cargo.lock");
        let excl_lock_src = checkout.join(&excl_lock_rel);
        if excl.starts_with("crates/") || excl.starts_with("tools/") || excl_lock_src.exists() {
            copy_file(&excl_lock_src, &dest_root.join(&excl_lock_rel));
        }

        let excl_table = parse_toml_table(&excl_toml_src);
        if excl_table.contains_key("workspace") {
            for member in workspace_string_array(&excl_table, "members", &excl_toml_src, true) {
                let member_toml_rel = format!("{excl}/{member}/Cargo.toml");
                copy_file(&checkout.join(&member_toml_rel), &dest_root.join(&member_toml_rel));
            }
        }
    }
}

/// Copies root `Cargo.toml`, every root `[workspace].members` manifest, every
/// excluded crate/tool manifest and lockfile (including sub-workspace member
/// manifests), and the full `trusted/rustc-capture` and `trusted/cargo-anneal`
/// trees from `checkout` into `root`, omitting root `Cargo.lock`, `flake.nix`,
/// `flake.lock`, and `trusted/root-manifest.sha256`.
pub fn copy_cargo_workspace_manifests(checkout: &Path, root: &Path) {
    let root_toml_src = checkout.join("Cargo.toml");
    copy_file(&root_toml_src, &root.join("Cargo.toml"));
    let root_table = parse_toml_table(&root_toml_src);
    for member in workspace_string_array(&root_table, "members", &root_toml_src, true) {
        let rel = format!("{member}/Cargo.toml");
        copy_file(&checkout.join(&rel), &root.join(&rel));
    }
    copy_excluded_workspace_manifests(checkout, root);
    for rel in ["trusted/rustc-capture", "trusted/cargo-anneal"] {
        copy_dir_all(&checkout.join(rel), &root.join(rel)).unwrap();
    }
}

/// Copies the root build files, `trusted/root-manifest.sha256`, and the Cargo
/// workspace member crates that `check_cargo_boundary` inspects from the real
/// checkout into `root`.
pub fn copy_cargo_workspace(root: &Path) {
    let checkout = repo_root();
    copy_cargo_workspace_manifests(&checkout, root);
    for rel in ["Cargo.lock", "flake.nix", "flake.lock", "trusted/root-manifest.sha256"] {
        copy_file(&checkout.join(rel), &root.join(rel));
    }
}

pub struct TempFixture {
    pub inner: LeanAuditFixture,
    pub root: PathBuf,
}

impl TempFixture {
    pub fn new(source: Option<&str>) -> Self {
        Self::with_cache_policy(source, OleanCachePolicy::Shared)
    }

    pub fn isolated(source: Option<&str>) -> Self {
        Self::with_cache_policy(source, OleanCachePolicy::Isolated)
    }

    pub fn with_cache_policy(source: Option<&str>, cache_policy: OleanCachePolicy) -> Self {
        let inner = LeanAuditFixture::with_cache_policy(
            &repo_root(),
            "anneal-boundary-test-",
            source,
            false,
            cache_policy,
        )
        .unwrap();
        let root = inner.root().to_path_buf();
        Self { inner, root }
    }

    pub fn checker(&self) -> Checker {
        self.checker_with_lean(None)
    }

    pub fn checker_with_lean(&self, lean: Option<&Path>) -> Checker {
        let env = self.inner.checker_env().unwrap();
        let mut checker = Checker::new_with_env(&self.root, lean, env).unwrap();
        if self.inner.cache_policy() == OleanCachePolicy::Shared {
            checker.set_use_olean_cache(true);
            let prebuilt = match lean {
                Some(p) => anneal_testkit::default_prebuilt_dir_for_lean(p),
                None => anneal_testkit::default_prebuilt_dir(),
            };
            if let Some(pb) = prebuilt {
                checker.set_prebuilt_olean_dir(Some(pb));
            }
        }
        checker
    }

    pub fn check_expected(
        &mut self,
        expected_code: Option<i32>,
        expected_phase: Option<&str>,
        expected_executed: Option<bool>,
    ) -> Result<Json, Failure> {
        let mut checker = self.checker();
        checker.set_require_mir_wp(false);
        let outcome = checker.run();
        match &outcome {
            Err(err) => {
                assert_eq!(
                    Some(err.code),
                    expected_code,
                    "unexpected error code for {}: {err}",
                    err.phase
                );
                if let Some(phase) = expected_phase {
                    assert_eq!(err.phase, phase, "unexpected phase: {err}");
                }
                if let Some(exp_exec) = expected_executed {
                    assert_eq!(
                        checker.execution_began(),
                        exp_exec,
                        "unexpected execution_began for {err}"
                    );
                }
            }
            Ok(_) => {
                assert!(
                    expected_code.is_none(),
                    "expected rejection {:?}, got success",
                    expected_phase
                );
            }
        }
        outcome
    }
}

/// Compiles `body` as `module` into `out_dir` directly with `lean --setup`,
/// bypassing repository `"preflight"`, and registers the compiled `.olean` and
/// its import edges with the checker's admitted toolchain so later forged
/// modules and inspector requests can import it.
///
/// The setup descriptor lists `Init.Core` and every module in `imports`.
pub fn compile_forged_module(
    checker: &mut Checker,
    src_root: &Path,
    out_dir: &Path,
    imports: &[&str],
    module: &str,
    body: &str,
) {
    let rel = module.replace('.', "/");
    let src = src_root.join(format!("{rel}.lean"));
    fs::create_dir_all(src.parent().unwrap()).unwrap();
    fs::write(&src, body).unwrap();
    let out = out_dir.join(format!("{rel}.olean"));
    fs::create_dir_all(out.parent().unwrap()).unwrap();
    let edges: Vec<ImportEdge> = ["Init.Core"]
        .iter()
        .chain(imports)
        .map(|imp| ImportEdge {
            module: (*imp).to_string(),
            import_all: false,
            is_exported: true,
            is_meta: false,
        })
        .collect();
    let setup_path = checker.write_setup_json(module, &edges).unwrap();
    checker
        .process(
            &format!("compile-{module}"),
            &[
                "-j1".to_string(),
                "-M2048".to_string(),
                "-t0".to_string(),
                "--setup".to_string(),
                setup_path.to_string_lossy().into_owned(),
                "-o".to_string(),
                out.to_string_lossy().into_owned(),
                src.to_string_lossy().into_owned(),
            ],
        )
        .unwrap();
    let available = BTreeMap::from([("olean", out.to_string_lossy().into_owned())]);
    let arts = ModuleArtifacts::from_available(&available, "test", String::new).unwrap();
    let adm = checker.admitted_mut().unwrap();
    adm.artifacts.insert(module.to_string(), arts);
    adm.graph.insert(module.to_string(), edges);
}

/// Writes `source` to `script` and runs it with `lean --run`.
pub fn run_lean_script(checker: &mut Checker, label: &str, script: &Path, source: &str) {
    fs::write(script, source).unwrap();
    checker
        .process(
            label,
            &[
                "-j1".to_string(),
                "-M4096".to_string(),
                "--run".to_string(),
                script.to_string_lossy().into_owned(),
            ],
        )
        .unwrap();
}
