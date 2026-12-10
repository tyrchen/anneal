#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/check_fixtures_lean.py`."""

from __future__ import annotations

import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import check_fixtures_lean as cfl  # noqa: E402
import prebuild_bundled_oleans as pbo  # noqa: E402


class TestCheckFixturesLean(unittest.TestCase):
    def test_discover_fixtures_on_live_repo(self) -> None:
        repo_root = _CI_DIR.parent
        specs = cfl.discover_fixtures(repo_root)
        by_id = {s.fixture_id: s for s in specs}

        self.assertGreaterEqual(len(specs), 28)
        self.assertEqual(by_id["mir_wp_stability_api/v1_sysroot"].panic, "unwind")
        self.assertEqual(by_id["mir_wp_stability_api/v2_calls"].panic, "abort")
        self.assertEqual(by_id["profile_v2_core_contracts"].edition, "2024")
        self.assertTrue(
            by_id["profile_v2_overflow/GuardedProof"].overflow_checks
        )
        self.assertFalse(
            by_id["profile_v2_overflow/WrappingProof"].overflow_checks
        )
        self.assertEqual(
            by_id["profile_v2_structs_index_drop/DropProof"].crate_root,
            "drop.rs",
        )
        self.assertEqual(by_id["profile_v2_zerocopy"].source_kind, "zerocopy")
        self.assertEqual(by_id["starnix/proof"].source_kind, "starnix")
        self.assertEqual(
            by_id["starnix/proof/ExecutionProof"].spec_decl,
            "ExecutionSpec.specs",
        )

    def test_render_expected_lean_module_vs_prelude(self) -> None:
        mod_cap = b"-- comment\nmodule\nprelude\n"
        mod_spec = b"module\nprelude\n"
        prelude_spec = b"-- comment\nprelude\nimport Trusted.MirSemantics\n"

        out_mod = cfl.render_expected_lean(
            profile_version=1,
            scope_kind="crate",
            spec_module="Spec",
            spec_decl="Spec.specs",
            captured_bytes=mod_cap,
            spec_bytes=mod_spec,
        )
        self.assertIn(
            "module\nprelude\npublic import Trusted.MirSemantics\n"
            "public import Captured\npublic import Spec\n",
            out_mod,
        )
        self.assertIn("Trusted.MirSemantics.CrateTheorem", out_mod)

        out_v2 = cfl.render_expected_lean(
            profile_version=2,
            scope_kind="selected_unit",
            spec_module="Spec",
            spec_decl="Spec.specs",
            captured_bytes=mod_cap,
            spec_bytes=prelude_spec,
        )
        self.assertNotIn("\nmodule\n", out_v2)
        self.assertIn("Trusted.MirSemantics.UnitTheoremV2", out_v2)
        self.assertIn("Trusted.MirSemantics.CrateV2.mk", out_v2)

    def test_compile_lean_module_enforces_canonical_flags(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            src = root / "Spec.lean"
            src.write_text("prelude\n", encoding="utf-8")
            out = root / "Spec.olean"
            calls: list[tuple[list[str], dict[str, str]]] = []

            def fake_run(cmd, **kwargs):
                calls.append((list(cmd), dict(kwargs["env"])))
                out.write_bytes(b"olean")
                return subprocess.CompletedProcess(cmd, 0, "", "")

            with mock.patch.object(cfl.subprocess, "run", side_effect=fake_run):
                cfl.compile_lean_module(
                    lean_bin=Path("/opt/lean"),
                    lean_root=root,
                    src_path=src,
                    out_olean=out,
                    lean_path="/tmp/a:/tmp/b",
                    mem_mb=1024,
                )

            self.assertEqual(len(calls), 1)
            cmd, env = calls[0]
            for flag in cfl.LEAN_COMPILE_FLAGS:
                self.assertIn(flag, cmd)
            self.assertIn("-M1024", cmd)
            self.assertEqual(env["LEAN_PATH"], "/tmp/a:/tmp/b")

    def _build_synthetic_repo(self, base: Path) -> dict[str, Path]:
        repo = base / "repo"
        (repo / "trusted/lean/Trusted").mkdir(parents=True)
        (repo / "trusted/audit").mkdir(parents=True)
        (repo / "trusted/cargo-anneal/src").mkdir(parents=True)
        (repo / "theory/Anneal").mkdir(parents=True)
        (repo / "trusted/lean/lean-toolchain").write_text(
            "leanprover/lean4:v4.35.0\n", encoding="utf-8"
        )
        (repo / "trusted/audit/TrustedBoundary").mkdir(parents=True)
        (repo / "trusted/audit/TrustedBoundary/Types.lean").write_text(
            "-- inspector types\n", encoding="utf-8"
        )
        (repo / "trusted/audit/TrustedBoundary/Preflight.lean").write_text(
            "import TrustedBoundary.Types\n-- inspector preflight\n",
            encoding="utf-8",
        )
        (repo / "trusted/audit/TrustedBoundary.lean").write_text(
            "import TrustedBoundary.Types\n"
            "import TrustedBoundary.Preflight\n"
            "-- inspector\n",
            encoding="utf-8",
        )
        (repo / "trusted/audit/SpecPreflight.lean").write_text(
            "-- spec preflight\n", encoding="utf-8"
        )
        (repo / "trusted/lean/foundation-lock.json").write_text(
            json.dumps({
                "modules": {"Init.Core": {}},
                "graph": {"Init.Core": []},
            }),
            encoding="utf-8",
        )
        mir_ast = repo / "trusted/lean/Trusted/MirAst.lean"
        mir_ast.write_text(
            "module\nprelude\npublic import Init.Core\n", encoding="utf-8"
        )
        (repo / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
            'pub const TRUSTED_BOUNDARY_SUBMODULES: &[&str] = &[\n'
            '    "trusted/audit/TrustedBoundary/Types.lean",\n'
            '    "trusted/audit/TrustedBoundary/Preflight.lean",\n'
            '];\n'
            'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[\n'
            '    "trusted/lean/Trusted/MirAst.lean",\n'
            '];\n',
            encoding="utf-8",
        )
        mir_wp = repo / "theory/Anneal/MirWp.lean"
        mir_wp.write_text(
            "module\nprelude\npublic import Trusted.MirAst\n", encoding="utf-8"
        )
        (repo / "theory/bundle-manifest.json").write_text(
            json.dumps({
                "schema_version": 2,
                "modules": [
                    {
                        "path": "theory/Anneal/MirWp.lean",
                    }
                ],
            }),
            encoding="utf-8",
        )

        fix_a = repo / cfl.FIXTURES_REL / "profile_v2_alpha"
        fix_b = repo / cfl.FIXTURES_REL / "profile_v2_beta"
        fix_zc = repo / cfl.FIXTURES_REL / "profile_v2_zerocopy"
        fix_st = repo / cfl.FIXTURES_REL / "starnix" / "proof"
        for d in (fix_a, fix_b, fix_zc, fix_st):
            d.mkdir(parents=True)
        (fix_a / "lib.rs").write_text("pub fn a() {}\n", encoding="utf-8")
        (fix_a / "Spec.lean").write_text("prelude\n", encoding="utf-8")
        (fix_a / "Proof.lean").write_text(
            "prelude\nimport Spec\nimport Expected\n", encoding="utf-8"
        )
        (fix_b / "lib.rs").write_text("pub fn b() {}\n", encoding="utf-8")
        (fix_b / "Spec.lean").write_text("prelude\n", encoding="utf-8")
        (fix_b / "Proof.lean").write_text(
            "prelude\nimport Spec\nimport Expected\n-- FAIL_BETA\n",
            encoding="utf-8",
        )
        (fix_zc / "Spec.lean").write_text("prelude\n", encoding="utf-8")
        (fix_zc / "Proof.lean").write_text(
            "prelude\nimport Expected\n", encoding="utf-8"
        )
        (fix_st.parent / "request.json").write_text(
            json.dumps({
                "compilation": {
                    "crate_name": "ebpf_core",
                    "crate_root": "lib.rs",
                    "source_files": ["lib.rs"],
                    "edition": "2024",
                },
                "scope": {"kind": "crate"},
            }),
            encoding="utf-8",
        )
        (fix_st.parent / "source.json").write_text(
            json.dumps({"files": {"lib.rs": "0" * 64}}), encoding="utf-8"
        )
        (fix_st / "Spec.lean").write_text("prelude\n", encoding="utf-8")
        (fix_st / "Proof.lean").write_text(
            "prelude\nimport Expected\n", encoding="utf-8"
        )

        # Executable stubs for `lean`, `anneal-rustc-capture`, and `--sysroot`.
        sysroot = base / "sysroot"
        (sysroot / "lib").mkdir(parents=True)
        lean_prefix = base / "lean_prefix"
        for rel in (
            "lib/lean/Init",
            "lib/lean/Std",
            "src/lean/Init",
            "src/lean/Std",
        ):
            (lean_prefix / rel).mkdir(parents=True)
        (lean_prefix / "lib/lean/Init/Core.olean").write_bytes(
            b"olean\x02synthetic-core"
        )
        (lean_prefix / "lib/lean/Std/Basic.olean").write_bytes(
            b"olean\x02synthetic-std"
        )
        (lean_prefix / "src/lean/Init/Core.lean").write_text(
            "-- core\n", encoding="utf-8"
        )
        (lean_prefix / "src/lean/Std/Basic.lean").write_text(
            "-- std\n", encoding="utf-8"
        )
        (repo / "trusted/audit/library-lock.json").write_text(
            pbo.render_library_lock_for_prefix(lean_prefix), encoding="utf-8"
        )

        lean_bin = base / "lean.py"
        lean_bin.write_text(
            "#!/usr/bin/env python3\n"
            "import json, sys\n"
            "from pathlib import Path\n"
            "args = sys.argv[1:]\n"
            "if args == ['--version']:\n"
            "    print('Lean (version 4.35.0, x86_64)')\n"
            "    sys.exit(0)\n"
            "if args == ['--print-prefix']:\n"
            f"    print({str(lean_prefix)!r})\n"
            "    sys.exit(0)\n"
            "if '--run' in args:\n"
            "    req = json.loads(Path(args[-2]).read_text())\n"
            "    if req.get('mode') == 'resolve-imports':\n"
            "        res = {'ok': True, 'result': {'graph': {\n"
            "            'Init.Core': [],\n"
            "            'Std.Basic': [{'module': 'Init.Core', 'isExported': True, 'importAll': False, 'isMeta': False}],\n"
            "        }}}\n"
            "    else:\n"
            "        res = {'ok': True, 'result': {'headers': [\n"
            "            {'module': 'Trusted.MirAst', 'isModule': True, 'imports': [{'module': 'Init.Core', 'isExported': True, 'importAll': False, 'isMeta': False}]},\n"
            "            {'module': 'Anneal.MirWp', 'isModule': True, 'imports': [{'module': 'Trusted.MirAst', 'isExported': True, 'importAll': False, 'isMeta': False}]},\n"
            "        ]}}\n"
            "    Path(args[-1]).write_text(json.dumps(res))\n"
            "    sys.exit(0)\n"
            "src = Path(args[-1])\n"
            "txt = src.read_text()\n"
            "if 'FAIL_BETA' in txt:\n"
            "    print('error: intentional test failure', file=sys.stderr)\n"
            "    sys.exit(1)\n"
            "out = Path(args[args.index('-o') + 1])\n"
            "out.parent.mkdir(parents=True, exist_ok=True)\n"
            "out.write_bytes(b'olean\\x024.35.0\\x00' + out.name.encode())\n"
            "if '--setup' in args:\n"
            "    out.with_suffix('.olean.server').write_bytes(b'olean\\x024.35.0\\x00srv')\n"
            "    out.with_suffix('.olean.private').write_bytes(b'olean\\x024.35.0\\x00prv')\n",
            encoding="utf-8",
        )
        lean_bin.chmod(0o755)

        prebuilt = base / "prebuilt"
        pbo.prebuild(
            anneal_root=repo,
            lean_bin=lean_bin,
            lean_exec=lean_bin,
            lean_prefix=lean_prefix,
            output_dir=prebuilt,
            jobs=2,
        )

        cap_bin = base / "capture.py"
        cap_bin.write_text(
            "#!/usr/bin/env python3\n"
            "import json, sys\n"
            "from pathlib import Path\n"
            "args = sys.argv[1:]\n"
            "out = Path(args[args.index('--out-dir') + 1])\n"
            "out.mkdir(parents=True, exist_ok=False)\n"
            "(out / 'Captured.lean').write_text('module\\nprelude\\n')\n"
            "(out / 'capture.json').write_text("
            "json.dumps({'program': {'mir_profile_version': 2}}))\n",
            encoding="utf-8",
        )
        cap_bin.chmod(0o755)

        return {
            "repo": repo,
            "lean": lean_bin,
            "capture": cap_bin,
            "sysroot": sysroot,
            "prebuilt": prebuilt,
        }

    def test_run_fixtures_prebuilt_cache_and_failures(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            paths = self._build_synthetic_repo(Path(td))
            cap_cache = Path(td) / "cap_cache"

            # Isolate from host ANNEAL_ZEROCOPY_ROOT / /opt/zerocopy-dogfood.
            with mock.patch.object(
                cfl, "_resolve_zerocopy_src", return_value=None
            ), mock.patch.object(
                cfl, "_resolve_starnix_src", return_value=None
            ):
                # 1. Run all fixtures: alpha passes, beta fails, external skip.
                rc, rep = cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=paths["prebuilt"],
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    capture_cache_dir=cap_cache,
                    jobs=2,
                )
                self.assertEqual(rc, 1, rep)
                self.assertEqual(rep["counts"]["passed"], 1)
                self.assertEqual(rep["counts"]["failed"], 1)
                self.assertEqual(rep["counts"]["skipped"], 2)
                self.assertTrue(rep["prebuilt_reused"])

                # 2. Re-run filtered to alpha with `--no-capture` (cap cache).
                rc_ok, rep_ok = cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=paths["prebuilt"],
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    capture_cache_dir=cap_cache,
                    filters=("profile_v2_alpha",),
                    no_capture=True,
                    jobs=1,
                )
                self.assertEqual(rc_ok, 0, rep_ok)
                self.assertTrue(rep_ok["results"][0]["capture_cached"])

                # 2b. Re-run with `--no-capture` AND no capture/sysroot tools
                # (simulating CI/remote cache consumer without rustc-capture).
                with mock.patch.object(
                    cfl,
                    "discover_tools",
                    return_value={
                        "lean": paths["lean"],
                        "capture": None,
                        "sysroot": None,
                    },
                ):
                    rc_nt, rep_nt = cfl.run_fixtures(
                        repo_root=paths["repo"],
                        prebuilt_dir=paths["prebuilt"],
                        lean_bin=paths["lean"],
                        capture_bin=None,
                        sysroot=None,
                        capture_cache_dir=cap_cache,
                        filters=("profile_v2_alpha",),
                        no_capture=True,
                        jobs=1,
                    )
                self.assertEqual(rc_nt, 0, rep_nt)
                self.assertTrue(rep_nt["results"][0]["capture_cached"])

                # 2c. Modifying capture_bin invalidates tool identity and
                # triggers a fresh capture.
                paths["capture"].write_text(
                    paths["capture"].read_text(encoding="utf-8") + "# rebuilt\n",
                    encoding="utf-8",
                )
                rc_re, rep_re = cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=paths["prebuilt"],
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    capture_cache_dir=cap_cache,
                    filters=("profile_v2_alpha",),
                    jobs=1,
                )
                self.assertEqual(rc_re, 0, rep_re)
                self.assertFalse(rep_re["results"][0]["capture_cached"])

                # 3. `--strict-external` fails on missing external roots.
                rc_ext, rep_ext = cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=paths["prebuilt"],
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    filters=("profile_v2_zerocopy",),
                    strict_external=True,
                    jobs=1,
                )
                self.assertEqual(rc_ext, 1, rep_ext)
                self.assertEqual(rep_ext["results"][0]["status"], "FAIL")

    def test_run_fixtures_auto_prebuild_when_prebuilt_omitted(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            paths = self._build_synthetic_repo(Path(td))

            def fake_prebuild(*, output_dir: Path, **_kwargs):
                (output_dir / "lib").mkdir(parents=True, exist_ok=True)
                (output_dir / "manifest.json").write_text(
                    "{}", encoding="utf-8"
                )
                return {"schema_version": 2, "entries": []}

            with mock.patch.object(cfl, "prebuild", side_effect=fake_prebuild):
                rc, rep = cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=None,
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    filters=("profile_v2_alpha",),
                    jobs=2,
                )
            self.assertEqual(rc, 0, rep)
            self.assertFalse(rep["prebuilt_reused"])
            self.assertEqual(rep["counts"]["passed"], 1)

    def test_unpinned_lean_version_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            paths = self._build_synthetic_repo(Path(td))
            for bad_ver in (
                "Lean (version 4.10.0, x86_64)",
                "Lean (version 4.35.0-rc1, x86_64)",
                "Lean (version 4.35.0.1, x86_64)",
            ):
                bad_lean = Path(td) / "bad_lean.py"
                bad_lean.write_text(
                    "#!/usr/bin/env python3\n"
                    "import sys\n"
                    f"if sys.argv[1:] == ['--version']: print({bad_ver!r}); sys.exit(0)\n"
                    f"if sys.argv[1:] == ['--print-prefix']: print({str(Path(td) / 'lean_prefix')!r}); sys.exit(0)\n",
                    encoding="utf-8",
                )
                bad_lean.chmod(0o755)
                with self.assertRaisesRegex(RuntimeError, "Lean version mismatch"):
                    cfl.run_fixtures(
                        repo_root=paths["repo"],
                        prebuilt_dir=paths["prebuilt"],
                        lean_bin=bad_lean,
                        capture_bin=paths["capture"],
                        sysroot=paths["sysroot"],
                        filters=("profile_v2_alpha",),
                    )

    def test_prebuilt_dir_rejects_symlinks_and_unmanifested_files(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            paths = self._build_synthetic_repo(Path(td))
            pb = paths["prebuilt"]

            # 1. Symlinked `--prebuilt-dir` itself is rejected.
            sym_pb = Path(td) / "prebuilt_sym"
            sym_pb.symlink_to(pb)
            with self.assertRaisesRegex(RuntimeError, "non-symlink directory"):
                cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=sym_pb,
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    filters=("profile_v2_alpha",),
                )

            # 2. Symlinked `.olean` inside `lib/` is rejected.
            pb_sym_ol = Path(td) / "pb_sym_ol"
            shutil.copytree(pb, pb_sym_ol)
            target_ol = pb_sym_ol / "lib/Trusted/MirAst.olean"
            real_copy = Path(td) / "outside.olean"
            real_copy.write_bytes(target_ol.read_bytes())
            target_ol.unlink()
            target_ol.symlink_to(real_copy)
            with self.assertRaisesRegex(RuntimeError, "symlink"):
                cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=pb_sym_ol,
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    filters=("profile_v2_alpha",),
                )

            # 3. Symlinked `manifest.json` is rejected.
            pb_sym_man = Path(td) / "pb_sym_man"
            shutil.copytree(pb, pb_sym_man)
            man_copy = Path(td) / "manifest_outside.json"
            man_copy.write_bytes((pb_sym_man / "manifest.json").read_bytes())
            (pb_sym_man / "manifest.json").unlink()
            (pb_sym_man / "manifest.json").symlink_to(man_copy)
            with self.assertRaisesRegex(RuntimeError, "manifest.json"):
                cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=pb_sym_man,
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    filters=("profile_v2_alpha",),
                )

            # 4. Extra unmanifested `.olean` inside `lib/` is rejected.
            pb_extra = Path(td) / "pb_extra"
            shutil.copytree(pb, pb_extra)
            (pb_extra / "lib/Trusted/Shadow.olean").write_bytes(
                b"olean\x02shadow"
            )
            with self.assertRaisesRegex(RuntimeError, "unmanifested artifact"):
                cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=pb_extra,
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    filters=("profile_v2_alpha",),
                )

    def test_prebuilt_dir_rejects_stale_source_and_toolchain_digests(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            paths = self._build_synthetic_repo(Path(td))
            pb = paths["prebuilt"]

            # 1. Empty `{}` manifest.json is rejected fail-closed.
            pb_empty = Path(td) / "pb_empty"
            shutil.copytree(pb, pb_empty)
            (pb_empty / "manifest.json").write_text("{}", encoding="utf-8")
            with self.assertRaisesRegex(
                RuntimeError, "unsupported manifest schema"
            ):
                cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=pb_empty,
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    filters=("profile_v2_alpha",),
                )

            # 2. Tampered `lean_sha256` in manifest.json is rejected.
            pb_bad_lean = Path(td) / "pb_bad_lean"
            shutil.copytree(pb, pb_bad_lean)
            man_bad_lean = json.loads(
                (pb_bad_lean / "manifest.json").read_text(encoding="utf-8")
            )
            man_bad_lean["entries"][0]["lean_sha256"] = "0" * 64
            (pb_bad_lean / "manifest.json").write_text(
                json.dumps(man_bad_lean), encoding="utf-8"
            )
            with self.assertRaisesRegex(
                RuntimeError, "Lean/sysroot/flag mismatch"
            ):
                cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=pb_bad_lean,
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    filters=("profile_v2_alpha",),
                )

            # 3. Editing `trusted/lean/Trusted/MirAst.lean` invalidates cache.
            mir_ast = paths["repo"] / "trusted/lean/Trusted/MirAst.lean"
            orig_mir_ast = mir_ast.read_text(encoding="utf-8")
            mir_ast.write_text(orig_mir_ast + "-- local edit\n", encoding="utf-8")
            try:
                with self.assertRaisesRegex(
                    RuntimeError, "stale or mismatched source digest"
                ):
                    cfl.run_fixtures(
                        repo_root=paths["repo"],
                        prebuilt_dir=pb,
                        lean_bin=paths["lean"],
                        capture_bin=paths["capture"],
                        sysroot=paths["sysroot"],
                        filters=("profile_v2_alpha",),
                    )
            finally:
                mir_ast.write_text(orig_mir_ast, encoding="utf-8")

            # 4. Updating a bundled `theory/` module without modifying
            # `theory/bundle-manifest.json` invalidates stale `--prebuilt-dir`.
            mir_wp = paths["repo"] / "theory/Anneal/MirWp.lean"
            orig_wp = mir_wp.read_text(encoding="utf-8")
            mir_wp.write_text(orig_wp + "-- edited\n", encoding="utf-8")
            with self.assertRaisesRegex(
                RuntimeError, "stale or mismatched source digest"
            ):
                cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=pb,
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    filters=("profile_v2_alpha",),
                )

    def test_resolve_zerocopy_src_env_and_fallback_hermetic(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            zc_repo = Path(td) / "zc_checkout"
            (zc_repo / "src").mkdir(parents=True)
            (zc_repo / "src/lib.rs").write_text("", encoding="utf-8")
            (zc_repo / "src/byte_slice.rs").write_text("", encoding="utf-8")
            with mock.patch.dict(
                os.environ, {"ANNEAL_ZEROCOPY_ROOT": str(zc_repo)}
            ):
                resolved = cfl._resolve_zerocopy_src(Path(td) / "repo", None)
            self.assertEqual(resolved, (zc_repo / "src").resolve())

    def test_parallel_cold_cache_same_input_key_no_race(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            paths = self._build_synthetic_repo(Path(td))
            fix_alpha = paths["repo"] / cfl.FIXTURES_REL / "profile_v2_alpha"
            # Add a second proof sharing the exact same crate inputs.
            (fix_alpha / "ExecutionSpec.lean").write_text(
                "prelude\n", encoding="utf-8"
            )
            (fix_alpha / "ExecutionProof.lean").write_text(
                "prelude\nimport Spec\nimport Expected\n", encoding="utf-8"
            )
            cap_cache = Path(td) / "cold_cap_cache"
            rc, rep = cfl.run_fixtures(
                repo_root=paths["repo"],
                prebuilt_dir=paths["prebuilt"],
                lean_bin=paths["lean"],
                capture_bin=paths["capture"],
                sysroot=paths["sysroot"],
                capture_cache_dir=cap_cache,
                filters=("profile_v2_alpha",),
                jobs=4,
            )
            self.assertEqual(rc, 0, rep)
            self.assertEqual(rep["counts"]["passed"], 2)
            leftovers = [
                p.name for p in cap_cache.iterdir() if p.name.startswith(".")
            ]
            self.assertEqual(leftovers, [])

    def test_explicit_external_roots_fail_closed_and_stdout_diagnostics(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            paths = self._build_synthetic_repo(Path(td))
            with self.assertRaisesRegex(RuntimeError, "invalid --zerocopy-root"):
                cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=paths["prebuilt"],
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    zerocopy_root=Path(td) / "missing_zc",
                    filters=("profile_v2_alpha",),
                )
            with self.assertRaisesRegex(
                RuntimeError, "invalid --starnix-source-dir"
            ):
                cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=paths["prebuilt"],
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    starnix_source_dir=Path(td) / "missing_st",
                    filters=("profile_v2_alpha",),
                )
            with self.assertRaisesRegex(RuntimeError, "--no-capture requires"):
                cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=paths["prebuilt"],
                    lean_bin=paths["lean"],
                    capture_bin=None,
                    sysroot=None,
                    no_capture=True,
                    filters=("profile_v2_alpha",),
                )

            # Lean prints errors to stdout: verify message preserves stdout.
            src = Path(td) / "OutErr.lean"
            src.write_text("prelude\n", encoding="utf-8")
            with mock.patch.object(
                cfl.subprocess,
                "run",
                return_value=subprocess.CompletedProcess(
                    ["lean"], 1, "OutErr.lean:1:0: unknown identifier", ""
                ),
            ):
                with self.assertRaisesRegex(
                    RuntimeError, "unknown identifier"
                ):
                    cfl.compile_lean_module(
                        lean_bin=Path("/opt/lean"),
                        lean_root=Path(td),
                        src_path=src,
                        out_olean=Path(td) / "OutErr.olean",
                        lean_path="/tmp/x",
                        mem_mb=512,
                    )

    def test_cache_dir_and_capture_cache_dir_reject_symlinks(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            paths = self._build_synthetic_repo(Path(td))
            real_dir = Path(td) / "real_cache"
            real_dir.mkdir()
            sym_cache = Path(td) / "sym_cache"
            sym_cache.symlink_to(real_dir)

            with self.assertRaisesRegex(RuntimeError, "invalid --cache-dir"):
                cfl.run_fixtures(
                    repo_root=paths["repo"],
                    cache_dir=sym_cache,
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    filters=("profile_v2_alpha",),
                )

            with self.assertRaisesRegex(
                RuntimeError, "invalid --capture-cache-dir"
            ):
                cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=paths["prebuilt"],
                    capture_cache_dir=sym_cache,
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    filters=("profile_v2_alpha",),
                )

            # Populate capture cache, then replace `Captured.lean` with a
            # symlink and verify `--no-capture` rejects it fail-closed.
            cap_cache = Path(td) / "cap_cache"
            rc_p, rep_p = cfl.run_fixtures(
                repo_root=paths["repo"],
                prebuilt_dir=paths["prebuilt"],
                lean_bin=paths["lean"],
                capture_bin=paths["capture"],
                sysroot=paths["sysroot"],
                capture_cache_dir=cap_cache,
                filters=("profile_v2_alpha",),
                jobs=1,
            )
            self.assertEqual(rc_p, 0, rep_p)
            entry_dirs = [p for p in cap_cache.iterdir() if p.is_dir()]
            self.assertEqual(len(entry_dirs), 1)
            entry_dir = entry_dirs[0]
            outside = Path(td) / "outside_captured.lean"
            outside.write_text("module\nprelude\n", encoding="utf-8")
            (entry_dir / "Captured.lean").unlink()
            (entry_dir / "Captured.lean").symlink_to(outside)

            rc_f, rep_f = cfl.run_fixtures(
                repo_root=paths["repo"],
                prebuilt_dir=paths["prebuilt"],
                lean_bin=paths["lean"],
                capture_bin=paths["capture"],
                sysroot=paths["sysroot"],
                capture_cache_dir=cap_cache,
                filters=("profile_v2_alpha",),
                no_capture=True,
                jobs=1,
            )
            self.assertEqual(rc_f, 1, rep_f)
            self.assertEqual(rep_f["results"][0]["status"], "FAIL")

    def test_spec_modules_disable_auto_implicit_and_commented_imports(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            paths = self._build_synthetic_repo(Path(td))
            recorded: list[tuple[str, list[str]]] = []
            orig_compile = cfl.compile_lean_module

            def spy_compile(*, src_path: Path, **kwargs):
                disable = bool(kwargs.get("disable_auto_implicit", False))
                recorded.append((
                    src_path.name,
                    ["-DautoImplicit=false"] if disable else [],
                ))
                return orig_compile(src_path=src_path, **kwargs)

            with mock.patch.object(
                cfl, "compile_lean_module", side_effect=spy_compile
            ):
                rc, rep = cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=paths["prebuilt"],
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    filters=("profile_v2_alpha",),
                    jobs=1,
                )
            self.assertEqual(rc, 0, rep)
            by_name = dict(recorded)
            self.assertEqual(by_name["Spec.lean"], ["-DautoImplicit=false"])
            self.assertEqual(by_name["Proof.lean"], [])
            self.assertEqual(by_name["Expected.lean"], [])
            self.assertEqual(by_name["Captured.lean"], [])

            # Verify Starnix specification role modules include Endianness.
            st_specs = cfl.discover_fixtures(
                _CI_DIR.parent, filters=("starnix/proof",)
            )
            self.assertEqual(len(st_specs), 2)
            for s in st_specs:
                self.assertIn("Endianness", s.spec_modules)
                self.assertIn(s.spec_module, s.spec_modules)

            # Verify `_parse_local_imports` skips comments and parses
            # two-modifier `public meta import`.
            deps = cfl._parse_local_imports(
                "-- import IgnoredOne\n"
                "/- import IgnoredTwo -/\n"
                "public meta import Spec\n"
                "import Expected\n",
                {"IgnoredOne", "IgnoredTwo", "Spec", "Expected"},
            )
            self.assertEqual(deps, ["Spec", "Expected"])

    def test_prebuilt_dir_inspector_submodule_merkle_dag_validation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            paths = self._build_synthetic_repo(Path(td))
            pb = paths["prebuilt"]

            # 1. Valid prebuilt dir with `TRUSTED_BOUNDARY_SUBMODULES` passes.
            man = json.loads((pb / "manifest.json").read_text(encoding="utf-8"))
            ins_mods = {
                e["module"] for e in man["entries"] if e["kind"] == "inspector"
            }
            self.assertEqual(
                ins_mods,
                {
                    "TrustedBoundary.Types",
                    "TrustedBoundary.Preflight",
                    "TrustedBoundary",
                    "SpecPreflight",
                },
            )
            rc, rep = cfl.run_fixtures(
                repo_root=paths["repo"],
                prebuilt_dir=pb,
                lean_bin=paths["lean"],
                capture_bin=paths["capture"],
                sysroot=paths["sysroot"],
                filters=("profile_v2_alpha",),
                jobs=1,
            )
            self.assertEqual(rc, 0, rep)
            self.assertTrue(rep["prebuilt_reused"])

            def run_with_pb(pb_dir: Path) -> None:
                cfl.run_fixtures(
                    repo_root=paths["repo"],
                    prebuilt_dir=pb_dir,
                    lean_bin=paths["lean"],
                    capture_bin=paths["capture"],
                    sysroot=paths["sysroot"],
                    filters=("profile_v2_alpha",),
                    jobs=1,
                )

            # 2. Tampered submodule `.olean` bytes rejected fail-closed.
            pb_tampered = Path(td) / "pb_tampered_sub"
            shutil.copytree(pb, pb_tampered)
            (pb_tampered / "TrustedBoundary/Types.olean").write_bytes(
                b"olean\x02tampered-types"
            )
            with self.assertRaisesRegex(
                RuntimeError, "SHA-256 mismatch for TrustedBoundary/Types.olean"
            ):
                run_with_pb(pb_tampered)

            # 3. Symlinked submodule `.olean` rejected fail-closed.
            pb_sym = Path(td) / "pb_sym_sub"
            shutil.copytree(pb, pb_sym)
            sub_ol = pb_sym / "TrustedBoundary/Preflight.olean"
            ext_copy = Path(td) / "ext_preflight.olean"
            ext_copy.write_bytes(sub_ol.read_bytes())
            sub_ol.unlink()
            sub_ol.symlink_to(ext_copy)
            with self.assertRaisesRegex(
                RuntimeError, "symlink.*TrustedBoundary/Preflight.olean"
            ):
                run_with_pb(pb_sym)

            # 4. Missing submodule `.olean` file rejected fail-closed.
            pb_missing_file = Path(td) / "pb_missing_sub_file"
            shutil.copytree(pb, pb_missing_file)
            (pb_missing_file / "TrustedBoundary/Preflight.olean").unlink()
            with self.assertRaisesRegex(
                RuntimeError, "TrustedBoundary/Preflight.olean"
            ):
                run_with_pb(pb_missing_file)

            # 5. Missing submodule manifest entry rejected fail-closed.
            pb_missing_entry = Path(td) / "pb_missing_sub_entry"
            shutil.copytree(pb, pb_missing_entry)
            m_drop = json.loads(
                (pb_missing_entry / "manifest.json").read_text(encoding="utf-8")
            )
            m_drop["entries"] = [
                e for e in m_drop["entries"] if e["module"] != "TrustedBoundary.Preflight"
            ]
            (pb_missing_entry / "manifest.json").write_text(
                json.dumps(m_drop), encoding="utf-8"
            )
            with self.assertRaisesRegex(RuntimeError, "missing manifest entries"):
                run_with_pb(pb_missing_entry)

            # 6. Extra/unexpected inspector submodule manifest entry rejected.
            pb_extra_entry = Path(td) / "pb_extra_sub_entry"
            shutil.copytree(pb, pb_extra_entry)
            m_extra = json.loads(
                (pb_extra_entry / "manifest.json").read_text(encoding="utf-8")
            )
            types_entry = next(
                e for e in m_extra["entries"] if e["module"] == "TrustedBoundary.Types"
            )
            shadow_entry = json.loads(json.dumps(types_entry))
            shadow_entry["module"] = "TrustedBoundary.Shadow"
            shadow_entry["parts"][0]["path"] = "TrustedBoundary/Shadow.olean"
            (pb_extra_entry / "TrustedBoundary/Shadow.olean").write_bytes(
                (pb_extra_entry / "TrustedBoundary/Types.olean").read_bytes()
            )
            m_extra["entries"].append(shadow_entry)
            (pb_extra_entry / "manifest.json").write_text(
                json.dumps(m_extra), encoding="utf-8"
            )
            with self.assertRaisesRegex(
                RuntimeError, "unexpected or duplicate inspector TrustedBoundary.Shadow"
            ):
                run_with_pb(pb_extra_entry)

            # 7. Mismatched inspector Merkle `transitive_sha256` rejected.
            pb_bad_merkle = Path(td) / "pb_bad_merkle"
            shutil.copytree(pb, pb_bad_merkle)
            m_merkle = json.loads(
                (pb_bad_merkle / "manifest.json").read_text(encoding="utf-8")
            )
            for e in m_merkle["entries"]:
                if e["module"] == "TrustedBoundary.Preflight":
                    e["imports"][0]["transitive_sha256"] = "0" * 64
            (pb_bad_merkle / "manifest.json").write_text(
                json.dumps(m_merkle), encoding="utf-8"
            )
            with self.assertRaisesRegex(
                RuntimeError, "inspector Merkle digest mismatch"
            ):
                run_with_pb(pb_bad_merkle)

            # 8. Mismatched inspector import list (missing edge) rejected.
            pb_bad_edge = Path(td) / "pb_bad_edge"
            shutil.copytree(pb, pb_bad_edge)
            m_edge = json.loads(
                (pb_bad_edge / "manifest.json").read_text(encoding="utf-8")
            )
            for e in m_edge["entries"]:
                if e["module"] == "TrustedBoundary.Preflight":
                    e["imports"] = []
            (pb_bad_edge / "manifest.json").write_text(
                json.dumps(m_edge), encoding="utf-8"
            )
            with self.assertRaisesRegex(
                RuntimeError, "inspector import mismatch for TrustedBoundary.Preflight"
            ):
                run_with_pb(pb_bad_edge)

            # 9. Editing a submodule source invalidates stale prebuilt dir.
            types_src = paths["repo"] / "trusted/audit/TrustedBoundary/Types.lean"
            orig_types = types_src.read_text(encoding="utf-8")
            types_src.write_text(orig_types + "-- edited\n", encoding="utf-8")
            try:
                with self.assertRaisesRegex(
                    RuntimeError,
                    "inspector source digest mismatch for TrustedBoundary.Types",
                ):
                    run_with_pb(pb)
            finally:
                types_src.write_text(orig_types, encoding="utf-8")


if __name__ == "__main__":
    unittest.main()
