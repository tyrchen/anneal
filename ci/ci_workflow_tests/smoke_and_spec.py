# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Static check, installed smoke, and `tools/anneal-spec` check modes."""

from .support import (
    Path,
    REPO_ROOT,
    subprocess,
    tempfile,
)


class SmokeAndSpecCases:
    """Check-mode tests of `CiWorkflowManifestGuardTests`."""

    def _runner_mode(self, mode):
        idx = self.runner_script.index(f"  {mode})\n")
        end = self.runner_script.index("\n    ;;", idx)
        return self.runner_script[idx:end]

    def test_static_checks_enforce_wasm32_core_and_offline_inspect(self):
        # `#4220`: the pure `cargo_anneal::core` must keep building for
        # `wasm32-unknown-unknown` with `-D warnings`, and the offline
        # `inspect` CLI must be linted and tested without default features.
        clippy = self._runner_mode("clippy")
        self.assertIn(
            'RUSTFLAGS="-D warnings" cargo check --locked --offline', clippy
        )
        self.assertIn("--lib --target wasm32-unknown-unknown", clippy)
        self.assertIn("--test cli --test inspect", clippy)
        ws_meta = self._runner_mode("ws-meta")
        self.assertIn("--test cli --test inspect", ws_meta)

    def test_installed_smoke_package_stages_generated_bundle_in_scratch(self):
        # `#4244` and `#4341` generate `bundled_resources.rs` and
        # `bundled_theory.json` in `build.rs`, so `cargo package` needs both
        # staged under `packaged/`. The read-only checkout must stay
        # untouched: staging happens only in a scratch copy, must stage
        # exactly those two files, and must use the same optimization flags
        # as the other Cargo invocations.
        idx = self.runner_script.index("  installed-smoke)\n")
        end = self.runner_script.index("\n    ;;", idx)
        window = self.runner_script[idx:end]
        stage_start = window.index('PKG_SRC="${SCRATCH_ROOT}/package-src"')
        stage_end = window.index('rm -rf "$PKG_SRC"\n    PREPARED_MANIFEST=')
        stage = window[stage_start:stage_end]
        self.assertIn('cp -a . "$PKG_SRC/anneal"', stage)
        self.assertIn('cd "$PKG_SRC/anneal"', stage)
        self.assertIn("test ! -e trusted/cargo-anneal/packaged", stage)
        self.assertIn("-- --root . --stage-package", stage)
        self.assertIn(
            'staged="$(cd trusted/cargo-anneal/packaged && '
            'find . -mindepth 1 | LC_ALL=C sort)"',
            stage,
        )
        self.assertIn(
            "expected_staged=\"$(printf './bundled_resources.rs\\n"
            "./bundled_theory.json')\"",
            stage,
        )
        self.assertIn('test "$staged" = "$expected_staged"', stage)
        self.assertLess(
            stage.index("--stage-package"),
            stage.index("cargo package --allow-dirty"),
        )
        self.assertEqual(stage.count('"${FULL_OPT_ARGS[@]}"'), 2)
        # The checked-in generated file is gone; provenance comes from the
        # shared renderer invoked via `pack_omnibus_archive.sh` instead of
        # scraping Rust source.
        self.assertIn("build_omnibus_archive", window)
        self.assertIn("ci/pack_omnibus_archive.sh", self.runner_script)
        self.assertNotIn("src/bundled_resources.rs", self.runner_script)
        self.assertNotIn("src/bundled_resources.rs", self.pack_script)
        self.assertIn("ci/render_correspondence_provenance.py", self.pack_script)


    def test_installed_smoke_verifies_anneal_spec_units_in_bwrap(self):
        # The untrusted `tools/anneal-spec` lowering is built from its own
        # locked workspace and run against the installed toolchain inside a
        # fresh sandbox that sees the checkout read-only, gated on
        # `pull_request`/`merge_group`/`push` in `dogfood-full`, while
        # `installed-smoke` runs a fast 2-unit `zerocopy` canary on every pull
        # request.
        smoke = self._runner_mode("installed-smoke")
        self.assertIn("ci/verify_zerocopy.py", smoke)
        self.assertIn("--unit 01_usize_pointer_metadata", smoke)
        self.assertIn("--unit 08_byte_slice_split_at_unchecked", smoke)

        dogfood = self._runner_mode("dogfood-full")
        start = dogfood.index('SPEC_TARGET="${SCRATCH_ROOT}/anneal-spec-target"')
        end = dogfood.rindex('rm -rf "$SPEC_TARGET" "$SPEC_CARGO_HOME"')
        window = dogfood[start:end]
        self.assertLess(dogfood.index("ci/verify_zerocopy.py"), start)
        # The build itself runs in its own sandbox, before the verifier's,
        # with no access to the installed tools or the rest of the scratch
        # root.
        build_end = window.index(
            '"$SPEC_CARGO" build --locked --offline -p anneal-spec-lower'
        )
        build = window[window.index("bwrap --unshare-all"):build_end]
        self.assertIn("--clearenv --cap-drop ALL", build)
        # `apply_bundle_env` points `RUSTC` into the unmounted installed
        # bundle, so the build must name the image's toolchain explicitly.
        self.assertIn("SPEC_RUSTC=/opt/anneal-nix/build-rustc\n", window)
        self.assertIn(
            "SPEC_CARGO=/opt/anneal-nix/rust-toolchain/bin/cargo\n", window
        )
        self.assertIn('--setenv RUSTC "$SPEC_RUSTC"', build)
        self.assertIn("--ro-bind /opt/anneal-nix /opt/anneal-nix", build)
        self.assertNotIn("${RUSTC", build)
        self.assertNotIn("command -v", window)
        self.assertIn('--chdir "$PWD/tools/anneal-spec"', build)
        self.assertIn('--bind "$SPEC_TARGET" /target', build)
        self.assertIn("--ro-bind /opt/anneal-cargo-vendor", build)
        self.assertNotIn("ANNEAL_TEST_", build)
        self.assertNotIn("SCRATCH_ROOT", build)
        self.assertLess(
            build_end, window.index("ci/verify_anneal_spec_zerocopy.py")
        )
        self.assertIn("bwrap --unshare-all --die-with-parent", window)
        self.assertIn("--clearenv --cap-drop ALL", window)
        self.assertIn('--ro-bind "$REPO_ROOT" "$REPO_ROOT"', window)
        self.assertIn('--ro-bind "$SPEC_TARGET" "$SPEC_TARGET"', window)
        self.assertIn("ci/verify_anneal_spec_zerocopy.py", window)
        self.assertIn('--lower "$SPEC_TARGET/debug/anneal-spec-lower"', window)
        self.assertIn('--jobs "$ANNEAL_TEST_JOBS"', window)

    def test_tools_anneal_spec_check_is_scoped_and_offline(self):
        checks = {c["id"]: c for c in self.checks_cfg["checks"]}
        check = checks["tools-anneal-spec"]
        self.assertEqual(
            check["command"], ["./ci/scripts/run_anneal_spec_check.sh"]
        )
        self.assertEqual(check["caches"], ["anneal-spec-cargo-v1"])
        self.assertEqual(
            self.checks_cfg["caches"]["anneal-spec-cargo-v1"]["cargo_locked"],
            {"workspace": "tools/anneal-spec/Cargo.toml"},
        )
        self.assertIn(
            {
                "kind": "cargo_workspace",
                "manifest_path": "tools/anneal-spec/Cargo.toml",
            },
            check["inputs"],
        )
        ci_test_globs = [
            glob
            for entry in checks["anneal-ci-tests"]["inputs"]
            for glob in entry.get("include", [])
        ]
        self.assertIn("ci/**", ci_test_globs)
        script = (REPO_ROOT / "ci/scripts/run_anneal_spec_check.sh").read_text()
        self.assertIn("export CARGO_NET_OFFLINE=true", script)
        for needle in (
            "clippy --locked --offline --workspace --all-targets",
            "test --locked --offline --workspace",
            '--src-root . --check "$unit" "$unit/spec.rs"',
        ):
            self.assertIn(needle, script)
        # Inline specifications live in the pinned zerocopy dogfood checkout
        # baked into the image, so both checks must rerun when its pin changes.
        for check_id in (
            "anneal-zerocopy-smoke",
            "anneal-installed-smoke",
            "anneal-dogfood-full",
            "tools-anneal-spec",
        ):
            globs = [
                glob
                for entry in checks[check_id]["inputs"]
                for glob in entry.get("include", [])
            ]
            self.assertIn("ci/pins/zerocopy-dogfood.json", globs, check_id)

    def test_tools_anneal_scaffold_check_is_scoped_and_offline(self):
        checks = {c["id"]: c for c in self.checks_cfg["checks"]}
        check = checks["tools-anneal-scaffold"]
        self.assertEqual(
            check["command"], ["./ci/scripts/run_anneal_scaffold_check.sh"]
        )
        self.assertEqual(check["caches"], ["anneal-scaffold-cargo-v1"])
        self.assertEqual(
            self.checks_cfg["caches"]["anneal-scaffold-cargo-v1"]["cargo_locked"],
            {"workspace": "tools/anneal-scaffold/Cargo.toml"},
        )
        self.assertIn(
            {
                "kind": "cargo_workspace",
                "manifest_path": "tools/anneal-scaffold/Cargo.toml",
            },
            check["inputs"],
        )
        globs = [
            glob for entry in check["inputs"] for glob in entry.get("include", [])
        ]
        # The unit tests read these trusted sources to catch drift.
        for path in (
            "trusted/rustc-capture/src/ir/types.rs",
            "trusted/rustc-capture/src/ir/terminators.rs",
            "trusted/rustc-capture/src/lean.rs",
            "trusted/cargo-anneal/src/verify.rs",
        ):
            self.assertIn(path, globs)
        ci_test_globs = [
            glob
            for entry in checks["anneal-ci-tests"]["inputs"]
            for glob in entry.get("include", [])
        ]
        self.assertIn("ci/**", ci_test_globs)
        script = (REPO_ROOT / "ci/scripts/run_anneal_scaffold_check.sh").read_text()
        self.assertIn("export CARGO_NET_OFFLINE=true", script)
        for needle in (
            "clippy --locked --offline --workspace --all-targets",
            "test --locked --offline --workspace",
        ):
            self.assertIn(needle, script)

    def test_tools_anneal_corpus_scan_check_is_scoped_and_offline(self):
        checks = {c["id"]: c for c in self.checks_cfg["checks"]}
        check = checks["tools-anneal-corpus-scan"]
        self.assertEqual(
            check["command"], ["./ci/scripts/run_anneal_corpus_scan_check.sh"]
        )
        self.assertEqual(check["caches"], ["anneal-corpus-scan-cargo-v1"])
        self.assertEqual(
            self.checks_cfg["caches"]["anneal-corpus-scan-cargo-v1"][
                "cargo_locked"
            ],
            {"workspace": "tools/anneal-corpus-scan/Cargo.toml"},
        )
        self.assertIn(
            {
                "kind": "cargo_workspace",
                "manifest_path": "tools/anneal-corpus-scan/Cargo.toml",
            },
            check["inputs"],
        )
        globs = [g for e in check["inputs"] for g in e.get("include", [])]
        self.assertIn("tools/anneal-corpus-scan/canonical_taxonomy_v1.json", globs)
        self.assertIn("ci/scripts/run_anneal_corpus_scan_check.sh", globs)
        self.assertIn(
            "tools/anneal-corpus-scan/Cargo.toml",
            (REPO_ROOT / "ci/scripts/run_fmt_domain.sh").read_text(),
        )
        script = (
            REPO_ROOT / "ci/scripts/run_anneal_corpus_scan_check.sh"
        ).read_text()
        for needle in (
            "export CARGO_NET_OFFLINE=true",
            "clippy --locked --offline",
            "--target wasm32-unknown-unknown",
            "test --locked --offline",
        ):
            self.assertIn(needle, script)

    def test_tools_anneal_spec_freshness_skips_spec_sources_units(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            units = root / "tools/anneal-spec/tests/zerocopy"
            for name in ("01_companion", "02_inline", "03_inline_link"):
                (units / name).mkdir(parents=True)
            (units / "01_companion/spec.rs").write_text("")
            (units / "02_inline/spec_sources.json").write_text(
                '{"files": ["--help"]}'
            )
            (units / "03_inline_link/spec_sources.json").symlink_to(
                root / "missing.json"
            )
            log = root / "cargo.log"
            stub = root / "bin/cargo"
            stub.parent.mkdir()
            stub.write_text(
                '#!/usr/bin/env bash\nprintf \'%s\\n\' "$*" >> "$CARGO_LOG"\n'
            )
            stub.chmod(0o755)
            script = REPO_ROOT / "ci/scripts/run_anneal_spec_check.sh"
            res = subprocess.run(
                ["/bin/bash", str(script)],
                cwd=root,
                env={
                    "PATH": f"{stub.parent}:/usr/bin:/bin",
                    "HOME": str(root),
                    "CARGO_LOG": str(log),
                    "PIN_RUST_TOOLCHAINS__STABLE": "1.0.0",
                },
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            runs = [
                line
                for line in log.read_text().splitlines()
                if line.startswith("+1.0.0 run ")
            ]
            self.assertEqual(
                runs,
                [
                    "+1.0.0 run --locked --offline -q -p anneal-spec-lower -- "
                    "--src-root . --check tests/zerocopy/01_companion "
                    "tests/zerocopy/01_companion/spec.rs"
                ],
            )


    def test_tools_anneal_spec_freshness_allows_no_companion_units(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "tools/anneal-spec").mkdir(parents=True)
            log = root / "cargo.log"
            stub = root / "bin/cargo"
            stub.parent.mkdir()
            stub.write_text(
                '#!/usr/bin/env bash\nprintf \'%s\\n\' "$*" >> "$CARGO_LOG"\n'
            )
            stub.chmod(0o755)
            script = REPO_ROOT / "ci/scripts/run_anneal_spec_check.sh"
            res = subprocess.run(
                ["/bin/bash", str(script)],
                cwd=root,
                env={
                    "PATH": f"{stub.parent}:/usr/bin:/bin",
                    "HOME": str(root),
                    "CARGO_LOG": str(log),
                    "PIN_RUST_TOOLCHAINS__STABLE": "1.0.0",
                },
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertFalse(
                [l for l in log.read_text().splitlines() if l.startswith("+1.0.0 run ")]
            )

    def test_fetch_zerocopy_dogfood_extracts_only_src_proofs_and_cargo_toml(self):
        import importlib.util
        import io
        import tarfile

        script_path = REPO_ROOT / "ci/scripts/fetch_zerocopy_dogfood.py"
        spec = importlib.util.spec_from_file_location(
            "fetch_zerocopy_dogfood", script_path
        )
        self.assertIsNotNone(spec)
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)

        rev = "deadbeef"

        def make_tarball(path: Path, entries: dict[str, bytes]) -> None:
            with tarfile.open(path, "w:gz") as tf:
                for name, body in entries.items():
                    info = tarfile.TarInfo(f"zerocopy-{rev}/{name}")
                    info.size = len(body)
                    tf.addfile(info, io.BytesIO(body))

        def _make_reg_member(name: str, body: bytes) -> tarfile.TarInfo:
            info = tarfile.TarInfo(name)
            info.size = len(body)
            return info

        def _make_special_member(
            name: str, mtype: bytes, linkname: str
        ) -> tarfile.TarInfo:
            info = tarfile.TarInfo(name)
            info.type = mtype
            info.linkname = linkname
            return info

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            good_tgz = root / "good.tar.gz"
            make_tarball(
                good_tgz,
                {
                    "zerocopy/Cargo.toml": b'[package]\nname = "zerocopy"\nversion = "0.8.64"\n',
                    "zerocopy/src/lib.rs": b"pub fn ok() {}\n",
                    "zerocopy/proofs/01_demo/request.json": b"{}\n",
                    "zerocopy/vendor/huge/lib.rs": b"// should be omitted\n",
                    "zerocopy/zerocopy-derive/src/lib.rs": b"// omitted\n",
                    "zerocopy/benches/bench.rs": b"// omitted\n",
                    "README.md": b"outside zerocopy/\n",
                },
            )
            dst = root / "out"
            mod.extract_verified_zerocopy_tarball(good_tgz, rev, dst)
            self.assertTrue((dst / "zerocopy/Cargo.toml").is_file())
            self.assertTrue((dst / "zerocopy/src/lib.rs").is_file())
            self.assertTrue((dst / "zerocopy/proofs/01_demo/request.json").is_file())
            self.assertFalse((dst / "zerocopy/vendor").exists())
            self.assertFalse((dst / "zerocopy/zerocopy-derive").exists())
            self.assertFalse((dst / "zerocopy/benches").exists())
            self.assertFalse((dst / "README.md").exists())

            for missing_label, entries in (
                (
                    "missing_cargo_toml",
                    {
                        "zerocopy/src/lib.rs": b"pub fn ok() {}\n",
                        "zerocopy/proofs/01_demo/request.json": b"{}\n",
                    },
                ),
                (
                    "missing_lib_rs",
                    {
                        "zerocopy/Cargo.toml": b"[package]\n",
                        "zerocopy/proofs/01_demo/request.json": b"{}\n",
                    },
                ),
                (
                    "missing_proofs",
                    {
                        "zerocopy/Cargo.toml": b"[package]\n",
                        "zerocopy/src/lib.rs": b"pub fn ok() {}\n",
                    },
                ),
            ):
                with self.subTest(case=missing_label):
                    bad_tgz = root / f"{missing_label}.tar.gz"
                    make_tarball(bad_tgz, entries)
                    with self.assertRaises(RuntimeError):
                        mod.extract_verified_zerocopy_tarball(
                            bad_tgz, rev, root / f"out-{missing_label}"
                        )

            for bad_label, mutator in (
                (
                    "symlink",
                    lambda tf: tf.addfile(
                        _make_special_member(
                            f"zerocopy-{rev}/zerocopy/src/evil.rs",
                            tarfile.SYMTYPE,
                            "/etc/passwd",
                        )
                    ),
                ),
                (
                    "hardlink",
                    lambda tf: tf.addfile(
                        _make_special_member(
                            f"zerocopy-{rev}/zerocopy/src/hard.rs",
                            tarfile.LNKTYPE,
                            f"zerocopy-{rev}/zerocopy/src/lib.rs",
                        )
                    ),
                ),
                (
                    "fifo",
                    lambda tf: tf.addfile(
                        _make_special_member(
                            f"zerocopy-{rev}/zerocopy/src/pipe",
                            tarfile.FIFOTYPE,
                            "",
                        )
                    ),
                ),
                (
                    "dotdot_escape",
                    lambda tf: tf.addfile(
                        _make_reg_member(
                            f"zerocopy-{rev}/zerocopy/src/../vendor/escaped.rs",
                            b"// escape\n",
                        ),
                        io.BytesIO(b"// escape\n"),
                    ),
                ),
                (
                    "dot_segment",
                    lambda tf: tf.addfile(
                        _make_reg_member(
                            f"zerocopy-{rev}/zerocopy/src/./dot.rs",
                            b"// dot\n",
                        ),
                        io.BytesIO(b"// dot\n"),
                    ),
                ),
                (
                    "empty_segment",
                    lambda tf: tf.addfile(
                        _make_reg_member(
                            f"zerocopy-{rev}/zerocopy/src//dup.rs",
                            b"// dup\n",
                        ),
                        io.BytesIO(b"// dup\n"),
                    ),
                ),
                (
                    "backslash",
                    lambda tf: tf.addfile(
                        _make_reg_member(
                            f"zerocopy-{rev}/zerocopy/src\\evil.rs",
                            b"// bs\n",
                        ),
                        io.BytesIO(b"// bs\n"),
                    ),
                ),
            ):
                with self.subTest(case=bad_label):
                    bad_tgz = root / f"{bad_label}.tar.gz"
                    with tarfile.open(bad_tgz, "w:gz") as tf:
                        for name, body in (
                            ("zerocopy/Cargo.toml", b"[package]\n"),
                            ("zerocopy/src/lib.rs", b"pub fn ok() {}\n"),
                            ("zerocopy/proofs/01/request.json", b"{}\n"),
                        ):
                            info = tarfile.TarInfo(f"zerocopy-{rev}/{name}")
                            info.size = len(body)
                            tf.addfile(info, io.BytesIO(body))
                        mutator(tf)
                    with self.assertRaises(RuntimeError):
                        mod.extract_verified_zerocopy_tarball(
                            bad_tgz, rev, root / f"out-{bad_label}"
                        )
