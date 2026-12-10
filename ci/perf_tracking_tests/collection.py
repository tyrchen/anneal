# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Metric collection tests for `perf_tracking.py`, run against the
synthetic repository and fake tools of `SyntheticRepoFixture`."""

from __future__ import annotations

import json
from pathlib import Path
import tempfile
from unittest import mock

import perf_tracking
from perf_tracking_tests.support import _make_record


class MockCollectionCases:
    def test_end_to_end_collect_all_five_categories(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "auditor": paths["auditor"],
            }
            self.assertEqual(len(perf_tracking.COLLECTABLE_CATEGORIES), 5)
            self.assertNotIn(
                "differential_oracle", perf_tracking.COLLECTABLE_CATEGORIES
            )
            record = perf_tracking.collect_record(
                anneal_root=paths["anneal"],
                git_repo=paths["repo"],
                target_crates={"zerocopy": paths["repo"] / "zerocopy"},
                profile="linux-x86_64",
                categories=set(perf_tracking.COLLECTABLE_CATEGORIES),
                modules=None,
                verify_repeats=2,
                cold_no_cache_repeats=1,
                tools=tools,
                omnibus_archive=paths["archive"],
                branch_override="main",
                timeout=30.0,
                time_bin=paths["time_bin"],
            )
            perf_tracking.validate_record(record)
            m = record["metrics"]
            self.assertEqual(m["verify.scalar.cold_no_cache_total_ms"], 140.0)
            self.assertEqual(m["verify.scalar.cold_prebuilt_total_ms"], 55.0)
            self.assertEqual(m["verify.scalar.warm_disk_total_ms"], 55.0)
            self.assertEqual(m["verify.scalar.f1_total_ms"], 55.0)
            self.assertEqual(m["verify.scalar.t_incr_ms"], 55.0)
            self.assertEqual(m["verify.scalar.cold_prebuilt_audit_con_ron_ms"], 11.5)
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_export_expected_ms"], 7.0
            )
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_export_proof_ms"], 9.25
            )
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_init_primitives_ms"], 4.0
            )
            self.assertEqual(m["verify.scalar.cold_prebuilt_audit_nanoda_ms"], 1.25)
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_paranoid_quorum_ms"], 0.0
            )
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_rust_compare_ms"], 2.5
            )
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_sysroot_pins_ms"], 3.0
            )
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_target_consts_ms"], 5.75
            )
            self.assertEqual(m["verify.scalar.cold_prebuilt_audit_total_ms"], 44.25)
            self.assertEqual(m["verify.scalar.proof_lines_count"], 1)
            self.assertEqual(m["verify.scalar.spec_lines_count"], 1)
            self.assertEqual(m["verify.scalar.rust_lines_count"], 3)
            self.assertAlmostEqual(m["verify.scalar.proof_to_rust_ratio"], 0.3333)
            self.assertAlmostEqual(m["verify.scalar.spec_to_rust_ratio"], 0.3333)
            self.assertIn("theory_elab.trusted_mirast.cold_j1_ms", m)
            self.assertIn("theory_elab.anneal_mirwp.cold_j1_ms", m)
            self.assertIn("theory_elab.trustedboundary.cold_j1_ms", m)
            self.assertIn("theory_elab.summary.critical_path_ms", m)
            self.assertIn("artifact_size.bundled_olean.total_bytes", m)
            self.assertEqual(
                m["artifact_size.archive.omnibus_tar_zst_bytes"],
                len(b"zstd-archive-payload"),
            )
            self.assertEqual(m["zerocopy_proofs.suite.verified_units_count"], 1)
            self.assertEqual(m["zerocopy_proofs.suite.verified_functions_count"], 1)
            self.assertEqual(m["zerocopy_proofs.01_demo.total_ms"], 55.0)
            self.assertEqual(m["zerocopy_proofs.01_demo.verified_functions_count"], 1)
            self.assertEqual(m["zerocopy_proofs.suite.t_batch_ms_per_fn"], 55.0)
            self.assertEqual(m["zerocopy_proofs.suite.t_proof_ms_per_fn"], 40.0)
            self.assertEqual(m["zerocopy_proofs.suite.t_incr_ms"], 55.0)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_con_ron_ms"], 11.5)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_export_expected_ms"], 7.0)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_export_proof_ms"], 9.25)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_init_primitives_ms"], 4.0)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_nanoda_ms"], 1.25)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_paranoid_quorum_ms"], 0.0)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_rust_compare_ms"], 2.5)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_sysroot_pins_ms"], 3.0)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_target_consts_ms"], 5.75)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_total_ms"], 44.25)
            self.assertEqual(m["zerocopy_proofs.suite.audit_con_ron_ms"], 11.5)
            self.assertEqual(m["zerocopy_proofs.suite.audit_nanoda_ms"], 1.25)
            self.assertEqual(m["zerocopy_proofs.suite.audit_paranoid_quorum_ms"], 0.0)
            self.assertEqual(m["zerocopy_proofs.suite.audit_target_consts_ms"], 5.75)
            self.assertEqual(m["zerocopy_proofs.suite.audit_total_ms"], 44.25)
            self.assertEqual(m["zerocopy_proofs.01_demo.proof_lines_count"], 1)
            self.assertEqual(m["zerocopy_proofs.01_demo.spec_lines_count"], 1)
            self.assertEqual(m["zerocopy_proofs.suite.proof_lines_count"], 1)
            self.assertEqual(m["zerocopy_proofs.suite.spec_lines_count"], 1)

            # Verify `-DwarningAsError=true` is enabled ONLY for Anneal.* theory
            # modules and omitted for TrustedBoundary and Trusted.* modules.
            invocations = [
                json.loads(line)
                for line in paths["lean_log"].read_text(encoding="utf-8").splitlines()
            ]
            by_name = {Path(item["src"]).name: item["args"] for item in invocations}
            self.assertNotIn("-DwarningAsError=true", by_name["TrustedBoundary.lean"])
            self.assertNotIn("-DwarningAsError=true", by_name["Trusted.lean"])
            self.assertNotIn("-DwarningAsError=true", by_name["MirAst.lean"])
            self.assertIn("-DwarningAsError=true", by_name["MirWp.lean"])

            # Verify every CLI invocation (including zerocopy_proofs) passes
            # `--format json` explicitly under the human-default CLI contract.
            cli_runs = [
                json.loads(line)
                for line in paths["cli_log"].read_text(encoding="utf-8").splitlines()
            ]
            self.assertGreaterEqual(len(cli_runs), 4)
            for run in cli_runs:
                self.assertIn("--format", run["args"])
                fmt_idx = run["args"].index("--format")
                self.assertEqual(run["args"][fmt_idx + 1], "json")
            expected_prebuilt = str(
                (paths["bundle"] / "share/anneal/prebuilt").resolve()
            )
            cold_prebuilt_runs = [
                c
                for c in cli_runs
                if "--no-rebuild-bundled" in c["args"] and c["has_prebuilt"]
            ]
            self.assertEqual(len(cold_prebuilt_runs), 2)
            for run in cold_prebuilt_runs:
                self.assertIn("--prebuilt-dir", run["args"])
                pb_idx = run["args"].index("--prebuilt-dir")
                self.assertEqual(run["args"][pb_idx + 1], expected_prebuilt)
            warm_runs = [
                c
                for c in cli_runs
                if "--no-rebuild-bundled" in c["args"] and not c["has_prebuilt"]
            ]
            self.assertEqual(len(warm_runs), 2)
            self.assertTrue(all("--prebuilt-dir" not in c["args"] for c in warm_runs))
            self.assertTrue(all(c["has_marker"] for c in warm_runs))

    def test_collect_zerocopy_proofs_forwards_instantiations(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            base_req = json.loads(
                (
                    paths["repo"] / "zerocopy/proofs/01_demo/request.json"
                ).read_text(encoding="utf-8")
            )
            mono_dir = paths["repo"] / "zerocopy/proofs/02_mono"
            mono_dir.mkdir(parents=True)
            (mono_dir / "Spec.lean").write_text(
                "prelude\ndef specs : Specs := ⟨(), ()⟩\n", encoding="utf-8"
            )
            (mono_dir / "Proof.lean").write_text("prelude\n", encoding="utf-8")
            mono_scope = {
                "kind": "selected_unit",
                "roots": [],
                "instantiations": [{"path": "core::id", "args": ["u32"]}],
            }
            (mono_dir / "request.json").write_text(
                json.dumps(dict(base_req, scope=mono_scope)),
                encoding="utf-8",
            )
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "time_bin": paths["time_bin"],
            }
            metrics, rss_methods = perf_tracking.collect_zerocopy_proofs(
                target_crate_root=paths["repo"] / "zerocopy",
                tools=tools,
                timeout=30,
                time_bin=paths["time_bin"],
            )
            self.assertEqual(rss_methods, {"usr_bin_time"})
            self.assertEqual(metrics["zerocopy_proofs.suite.verified_units_count"], 2)
            self.assertEqual(metrics["zerocopy_proofs.02_mono.total_ms"], 55.0)

            # 1. Fail closed on instantiation-only unit when receipt emits
            # a different valid instantiation (intrinsically non-empty scope).
            cli_text = paths["cli"].read_text(encoding="utf-8")
            paths["cli"].write_text(
                cli_text.replace(
                    '"instantiations": instantiations',
                    '"instantiations": [{"path": "core::id", "args": ["u8"]}]',
                ),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, "scope mismatch"):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

            # 2. Fail closed on mixed unit (`roots` + `instantiations`)
            # when receipt omits `instantiations`.
            mixed_scope = {
                "kind": "selected_unit",
                "roots": ["id"],
                "instantiations": [{"path": "core::id", "args": ["u32"]}],
            }
            (mono_dir / "request.json").write_text(
                json.dumps(dict(base_req, scope=mixed_scope)),
                encoding="utf-8",
            )
            paths["cli"].write_text(
                cli_text.replace(
                    '**({"instantiations": instantiations} if instantiations else {})',
                    "**{}",
                ),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, "scope mismatch"):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

            # 3. Fail closed when receipt `audit.specification` drifts from
            # `request.json`.
            paths["cli"].write_text(
                cli_text.replace('"Spec.specs"', '"WeakSpec.specs"'),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, "audit\\.specification"):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

            # 4. Fail closed when receipt embeds `configuration.stdlib_crate`.
            paths["cli"].write_text(
                cli_text.replace(
                    '"endian": "little",',
                    '"endian": "little", "stdlib_crate": {"crate_type": "core"},',
                ),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(
                RuntimeError, "unexpected configuration keys=\\['stdlib_crate'\\]"
            ):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

    def test_collect_zerocopy_proofs_rejects_profile_and_config_mismatch(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            base_req = json.loads(
                (
                    paths["repo"] / "zerocopy/proofs/01_demo/request.json"
                ).read_text(encoding="utf-8")
            )
            v2_dir = paths["repo"] / "zerocopy/proofs/02_v2"
            v2_dir.mkdir(parents=True)
            (v2_dir / "Spec.lean").write_text(
                "prelude\ndef specs : SpecsV2 := ⟨(), ()⟩\n", encoding="utf-8"
            )
            (v2_dir / "Proof.lean").write_text("prelude\n", encoding="utf-8")
            v2_req = dict(
                base_req,
                scope={
                    "kind": "selected_unit",
                    "roots": ["byte_slice::split"],
                },
            )
            (v2_dir / "request.json").write_text(
                json.dumps(v2_req),
                encoding="utf-8",
            )
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
            }
            # `Spec.lean` is Profile v2, while mock CLI emits Profile v1
            # (`UnitTheorem`) -> fails closed on Profile v2 mismatch.
            with self.assertRaisesRegex(RuntimeError, "does not match Profile v2"):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

            # Divergent `compilation` config across units fails closed at
            # discovery.
            bad_comp = dict(base_req["compilation"], cfg=["kani"])
            (v2_dir / "request.json").write_text(
                json.dumps(dict(v2_req, compilation=bad_comp)),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(
                RuntimeError, "compilation config inconsistent with 01_demo"
            ):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

    def test_collect_zerocopy_proofs_rejects_symlinks(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "time_bin": paths["time_bin"],
            }
            proofs_dir = paths["repo"] / "zerocopy/proofs"
            real_proofs = paths["repo"] / "real_proofs"
            proofs_dir.rename(real_proofs)
            proofs_dir.symlink_to(real_proofs)
            with self.assertRaisesRegex(
                RuntimeError, "symlink disallowed in proofs"
            ):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )
            proofs_dir.unlink()
            real_proofs.rename(proofs_dir)

            zc_dir = paths["repo"] / "zerocopy"
            real_zc = paths["repo"] / "real_zc"
            zc_dir.rename(real_zc)
            zc_dir.symlink_to(real_zc)
            with self.assertRaisesRegex(
                RuntimeError, "symlink disallowed in proofs"
            ):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

    def test_verify_scalar_skips_cold_prebuilt_when_manifest_absent(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            (paths["bundle"] / "share/anneal/prebuilt/manifest.json").unlink()
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "auditor": paths["auditor"],
            }
            metrics, _ = perf_tracking.collect_verify_scalar(
                anneal_root=paths["anneal"],
                tools=tools,
                verify_repeats=2,
                cold_no_cache_repeats=1,
                timeout=30.0,
                time_bin=paths["time_bin"],
            )
            self.assertIn("verify.scalar.cold_no_cache_total_ms", metrics)
            self.assertNotIn("verify.scalar.cold_prebuilt_total_ms", metrics)
            self.assertIn("verify.scalar.warm_disk_total_ms", metrics)
            self.assertEqual(
                metrics["verify.scalar.f1_total_ms"],
                metrics["verify.scalar.warm_disk_total_ms"],
            )
            self.assertEqual(
                metrics["verify.scalar.t_incr_ms"],
                metrics["verify.scalar.warm_disk_total_ms"],
            )

    def test_collect_zerocopy_proofs_amortized_metrics_and_proof_ratio(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            unit_dir = paths["repo"] / "zerocopy/proofs/01_demo"
            (unit_dir / "Proof.lean").write_text(
                "-- header comment\n"
                "/- nested /- block -/ comment -/\n"
                "prelude\n"
                "theorem verify : True := trivial -- trailing comment\n"
                "\n"
                "def helper : String := \"-- not a comment\"\n",
                encoding="utf-8",
            )
            (unit_dir / "ProofAuto.lean").write_text(
                "theorem generated : True := trivial\n",
                encoding="utf-8",
            )
            req = json.loads((unit_dir / "request.json").read_text(encoding="utf-8"))
            req["scope"]["roots"] = ["id", "id2"]
            req["proof"]["sources"].append(
                {
                    "module": "Proof.Auto",
                    "path": "ProofAuto.lean",
                    "role": "proof",
                }
            )
            (unit_dir / "request.json").write_text(json.dumps(req), encoding="utf-8")
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
            }
            metrics, _ = perf_tracking.collect_zerocopy_proofs(
                target_crate_root=paths["repo"] / "zerocopy",
                tools=tools,
                timeout=30.0,
                time_bin=paths["time_bin"],
                generated_paths={unit_dir / "ProofAuto.lean"},
                rust_lines_by_unit={"01_demo": 2},
            )
            # 2 verified functions -> T_batch = 55/2 = 27.5,
            # T_proof = 40/2 = 20.0.
            self.assertEqual(metrics["zerocopy_proofs.suite.verified_functions_count"], 2)
            self.assertEqual(metrics["zerocopy_proofs.suite.t_batch_ms_per_fn"], 27.5)
            self.assertEqual(metrics["zerocopy_proofs.suite.t_proof_ms_per_fn"], 20.0)
            self.assertEqual(metrics["zerocopy_proofs.suite.t_incr_ms"], 55.0)
            # Generated ProofAuto.lean is excluded; 3 authored proof lines
            # over 2 Rust lines yields 1.5x.
            self.assertEqual(metrics["zerocopy_proofs.01_demo.proof_lines_count"], 3)
            self.assertEqual(metrics["zerocopy_proofs.01_demo.spec_lines_count"], 1)
            self.assertEqual(metrics["zerocopy_proofs.01_demo.proof_to_rust_ratio"], 1.5)
            self.assertEqual(metrics["zerocopy_proofs.01_demo.spec_to_rust_ratio"], 0.5)
            self.assertEqual(metrics["zerocopy_proofs.suite.proof_to_rust_ratio"], 1.5)
            self.assertEqual(metrics["zerocopy_proofs.suite.spec_to_rust_ratio"], 0.5)

    def test_collect_modules_subset_filter(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "auditor": paths["auditor"],
            }
            record = perf_tracking.collect_record(
                anneal_root=paths["anneal"],
                git_repo=paths["repo"],
                target_crates={"zerocopy": paths["repo"] / "zerocopy"},
                profile="linux-x86_64",
                categories={"theory_elab", "memory_rss", "artifact_size"},
                modules=["Trusted.MirAst"],
                verify_repeats=1,
                cold_no_cache_repeats=1,
                tools=tools,
                omnibus_archive=None,
                branch_override=None,
                timeout=30.0,
                time_bin=paths["time_bin"],
            )
            m = record["metrics"]
            self.assertIn("theory_elab.trusted_mirast.cold_j1_ms", m)
            self.assertNotIn("theory_elab.anneal_mirwp.cold_j1_ms", m)
            self.assertNotIn("theory_elab.trustedboundary.cold_j1_ms", m)

    def test_collect_excludes_differential_oracle_by_default_and_rejects_explicit(
        self,
    ):
        # (i) Default category resolution excludes `differential_oracle`.
        default_cats = perf_tracking._parse_categories(None)
        self.assertEqual(default_cats, set(perf_tracking.COLLECTABLE_CATEGORIES))
        self.assertNotIn("differential_oracle", default_cats)
        self.assertEqual(
            perf_tracking._parse_categories(""),
            set(perf_tracking.COLLECTABLE_CATEGORIES),
        )
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking._parse_categories(" , ")

        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            out_default = Path(tmp) / "default-collect.json"
            rc = perf_tracking.main(
                [
                    "collect",
                    "--anneal-root",
                    str(paths["anneal"]),
                    "--git-repo",
                    str(paths["repo"]),
                    "--target-crate",
                    f"zerocopy={paths['repo'] / 'zerocopy'}",
                    "--profile",
                    "linux-x86_64",
                    "--cli",
                    str(paths["cli"]),
                    "--capture",
                    str(paths["capture"]),
                    "--sysroot",
                    str(paths["sysroot"]),
                    "--lean",
                    str(paths["lean"]),
                    "--auditor",
                    str(paths["auditor"]),
                    "--omnibus-archive",
                    str(paths["archive"]),
                    "--verify-repeats",
                    "1",
                    "--cold-no-cache-repeats",
                    "1",
                    "--time-bin",
                    str(paths["time_bin"]),
                    "--output",
                    str(out_default),
                ]
            )
            self.assertEqual(rc, 0)
            collected = perf_tracking.load_record(out_default)
            self.assertFalse(
                any(
                    k.startswith("differential_oracle.")
                    for k in collected["metrics"]
                )
            )

            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "auditor": paths["auditor"],
            }

            # (ii) & (iii) Both solo and mixed `differential_oracle` selections
            # fail closed immediately before any collector or tool lookup runs.
            for bad_raw, bad_set in (
                ("differential_oracle", {"differential_oracle"}),
                (
                    "verify,differential_oracle",
                    {"verify", "differential_oracle"},
                ),
            ):
                with self.subTest(selection=bad_raw):
                    with self.assertRaises(perf_tracking.ValidationError):
                        perf_tracking._parse_categories(bad_raw)
                    with (
                        mock.patch.object(
                            perf_tracking, "collect_verify_scalar"
                        ) as verify_mock,
                        mock.patch.object(
                            perf_tracking, "_discover_tools"
                        ) as discover_mock,
                    ):
                        with self.assertRaises(perf_tracking.ValidationError):
                            perf_tracking.collect_record(
                                anneal_root=paths["anneal"],
                                git_repo=paths["repo"],
                                target_crates={
                                    "zerocopy": paths["repo"] / "zerocopy"
                                },
                                profile="linux-x86_64",
                                categories=bad_set,
                                modules=None,
                                verify_repeats=1,
                                cold_no_cache_repeats=1,
                                tools=tools,
                                omnibus_archive=None,
                                branch_override=None,
                                timeout=30.0,
                                time_bin=paths["time_bin"],
                            )
                        verify_mock.assert_not_called()
                        with self.assertRaises(perf_tracking.ValidationError):
                            perf_tracking.main(
                                [
                                    "collect",
                                    "--anneal-root",
                                    str(paths["anneal"]),
                                    "--categories",
                                    bad_raw,
                                ]
                            )
                        discover_mock.assert_not_called()
                        verify_mock.assert_not_called()

        # (iv) `validate_record` and `describe_metric` still accept
        # `differential_oracle` telemetry records emitted by
        # `ci/check_mir_differential.py`.
        diff_rec = _make_record(
            metrics={
                "differential_oracle.litmus.compared_count": 39,
                "differential_oracle.litmus.unsound_missed_fault_count": 0,
                "differential_oracle.mutants.killed_pct": 100.0,
            }
        )
        self.assertEqual(perf_tracking.validate_record(diff_rec), diff_rec)
        self.assertEqual(
            perf_tracking.describe_metric(
                "differential_oracle.litmus.compared_count"
            )["direction"],
            "higher_is_better",
        )
        self.assertEqual(
            perf_tracking.describe_metric(
                "differential_oracle.litmus.unsound_missed_fault_count"
            )["direction"],
            "lower_is_better",
        )
        self.assertEqual(
            perf_tracking.describe_metric(
                "differential_oracle.mutants.killed_pct"
            )["unit"],
            "%",
        )
        import render_perf_dashboard

        html = render_perf_dashboard.render_html(
            render_perf_dashboard.build_dashboard_bundle(
                [
                    _make_record(
                        sha_idx=1,
                        unix_ts=100,
                        metrics={"differential_oracle.mutants.killed_pct": 100.0},
                    )
                ]
            )
        )
        self.assertIn('if (unit === "%")', html)
        self.assertIn('+ "%"', html)

    def test_resolve_target_crate_forbids_ambient_sibling_and_honors_flag(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            good_zc = paths["repo"] / "zerocopy"
            # Even with sibling `../zerocopy` beside `anneal_root`, missing
            # explicit flag and env raises actionable TargetCrateMissingError
            # pointing to the unpacked `<dst>/zerocopy` subdirectory.
            with self.assertRaisesRegex(
                perf_tracking.TargetCrateMissingError,
                r"fetch_zerocopy_dogfood\.py.*<dst>/zerocopy",
            ):
                perf_tracking.resolve_target_crate("zerocopy", {}, env={})

            # Missing `src/lib.rs` / `proofs/` fails closed and beats env.
            incomplete = Path(tmp) / "incomplete_zc"
            incomplete.mkdir()
            with self.assertRaisesRegex(
                perf_tracking.TargetCrateMissingError,
                r"missing.*proofs.*<dst>/zerocopy",
            ):
                perf_tracking.resolve_target_crate(
                    "zerocopy",
                    {"zerocopy": str(incomplete)},
                    env={"ANNEAL_ZEROCOPY_ROOT": str(good_zc)},
                )

            # Symlinked target crate directories are rejected fail-closed.
            sym_zc = Path(tmp) / "sym_zc"
            sym_zc.symlink_to(good_zc)
            with self.assertRaisesRegex(
                perf_tracking.TargetCrateMissingError,
                "symlink disallowed",
            ):
                perf_tracking.resolve_target_crate(
                    "zerocopy",
                    {"zerocopy": str(sym_zc)},
                    env={},
                )

            # Env fallback applies only when explicit `--target-crate` is empty.
            resolved_env = perf_tracking.resolve_target_crate(
                "zerocopy",
                {},
                env={"ANNEAL_ZEROCOPY_ROOT": str(good_zc)},
            )
            self.assertEqual(resolved_env, good_zc.resolve())

            # Explicit flag succeeds and feeds CLI `collect` cleanly.
            resolved_flag = perf_tracking.resolve_target_crate(
                "zerocopy",
                {"zerocopy": str(good_zc)},
                env={},
            )
            self.assertEqual(resolved_flag, good_zc.resolve())

    def test_collect_theory_partial_trusted_boundary_module_subset(self) -> None:
        """`--modules TrustedBoundary` succeeds without KeyError when submodules exist."""
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            anneal = paths["anneal"]
            tb_sub = anneal / "trusted/audit/TrustedBoundary"
            tb_sub.mkdir(parents=True)
            (tb_sub / "Types.lean").write_text("import Lean\n")
            (anneal / "trusted/audit/TrustedBoundary.lean").write_text(
                "import TrustedBoundary.Types\n"
            )
            (anneal / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
                'pub const TRUSTED_BOUNDARY_SUBMODULES: &[&str] = &[\n'
                '    "trusted/audit/TrustedBoundary/Types.lean",\n'
                '];\n'
                'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[\n'
                '    "trusted/lean/Trusted.lean",\n'
                '    "trusted/lean/Trusted/MirAst.lean",\n'
                '];\n'
            )

            # Partial selection (`--modules TrustedBoundary`) must filter
            # `mod_deps["TrustedBoundary"]` to `record_set` instead of crashing
            # with KeyError in `_finish()`.
            metrics, _rss = perf_tracking.collect_theory_and_oleans(
                anneal_root=anneal,
                lean_bin=paths["lean"],
                selected_modules=["TrustedBoundary"],
                timeout=30,
                time_bin=None,
            )
            self.assertIn("artifact_size.module.trustedboundary.olean_bytes", metrics)
            self.assertNotIn(
                "artifact_size.module.trustedboundary_types.olean_bytes", metrics
            )

            # Full selection records both facade and submodule `.olean` bytes.
            full_metrics, _rss2 = perf_tracking.collect_theory_and_oleans(
                anneal_root=anneal,
                lean_bin=paths["lean"],
                selected_modules=None,
                timeout=30,
                time_bin=None,
            )
            self.assertIn(
                "artifact_size.module.trustedboundary.olean_bytes", full_metrics
            )
            self.assertIn(
                "artifact_size.module.trustedboundary_types.olean_bytes", full_metrics
            )
