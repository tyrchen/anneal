# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `prebuild_bundled_oleans.py`."""

import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest

import prebuild_bundled_oleans


class PrebuildBundledOleansTests(unittest.TestCase):
    def test_module_keyword_detector_skips_comments(self):
        self.assertFalse(prebuild_bundled_oleans.source_starts_with_module_keyword(b"prelude\n"))
        self.assertTrue(
            prebuild_bundled_oleans.source_starts_with_module_keyword(
                b"-- comment\n/- nested /- block -/ -/\nmodule\nprelude\n"
            )
        )
        self.assertTrue(
            prebuild_bundled_oleans.source_starts_with_module_keyword(
                b"module--inline\nprelude\n"
            )
        )
        self.assertTrue(
            prebuild_bundled_oleans.source_starts_with_module_keyword(
                b"module/-inline-/\nprelude\n"
            )
        )
        self.assertFalse(
            prebuild_bundled_oleans.source_starts_with_module_keyword(b"module_foo\n")
        )
        self.assertFalse(
            prebuild_bundled_oleans.source_starts_with_module_keyword(b"modulefoo\n")
        )

    def test_prebuild_synthetic_pipeline_generates_valid_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "anneal"
            lean_prefix = Path(tmp) / "sysroot"
            out_dir = Path(tmp) / "prebuilt"
            (lean_prefix / "lib/lean/Init").mkdir(parents=True)
            (lean_prefix / "lib/lean/Std").mkdir(parents=True)
            (lean_prefix / "src/lean/Init").mkdir(parents=True)
            (lean_prefix / "src/lean/Std").mkdir(parents=True)
            (lean_prefix / "bin").mkdir(parents=True)
            init_core = lean_prefix / "lib/lean/Init/Core.olean"
            init_core.write_bytes(b"olean\x02synthetic-core")
            (lean_prefix / "lib/lean/Std/Basic.olean").write_bytes(b"olean\x02synthetic-std")
            (lean_prefix / "src/lean/Init/Core.lean").write_text("-- core\n", encoding="utf-8")
            (lean_prefix / "src/lean/Std/Basic.lean").write_text("-- std\n", encoding="utf-8")

            (root / "trusted/audit").mkdir(parents=True)
            (root / "trusted/lean/Trusted").mkdir(parents=True)
            (root / "trusted/cargo-anneal/src").mkdir(parents=True)
            (root / "theory/Anneal").mkdir(parents=True)

            inspector = root / "trusted/audit/TrustedBoundary.lean"
            inspector.write_text("-- inspector\n", encoding="utf-8")
            spec_preflight = root / "trusted/audit/SpecPreflight.lean"
            spec_preflight.write_text("-- spec preflight\n", encoding="utf-8")
            (root / "trusted/lean/foundation-lock.json").write_text(
                json.dumps(
                    {
                        "modules": {"Init.Core": {}},
                        "graph": {"Init.Core": []},
                    }
                ),
                encoding="utf-8",
            )
            (root / "trusted/audit/library-lock.json").write_text(
                prebuild_bundled_oleans.render_library_lock_for_prefix(lean_prefix),
                encoding="utf-8",
            )

            mir_ast = root / "trusted/lean/Trusted/MirAst.lean"
            mir_ast.write_text("module\nprelude\npublic import Init.Core\n", encoding="utf-8")
            (root / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
                'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[\n'
                '    "trusted/lean/Trusted/MirAst.lean",\n'
                '];\n',
                encoding="utf-8",
            )

            wp = root / "theory/Anneal/MirWp.lean"
            wp.write_text("module\nprelude\npublic import Trusted.MirAst\n", encoding="utf-8")
            (root / "theory/bundle-manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 2,
                        "modules": [{"path": "theory/Anneal/MirWp.lean"}],
                    }
                ),
                encoding="utf-8",
            )

            fake_lean = lean_prefix / "bin/lean"
            fake_lean.write_text(
                """#!/usr/bin/env python3
import json, pathlib, sys
args = sys.argv[1:]
if "--run" in args:
    req = json.loads(pathlib.Path(args[-2]).read_text())
    if req.get("mode") == "resolve-imports":
        res = {
            "ok": True,
            "result": {
                "graph": {
                    "Init.Core": [],
                    "Std.Basic": [
                        {"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}
                    ],
                }
            },
        }
        pathlib.Path(args[-1]).write_text(json.dumps(res))
        sys.exit(0)
    res = {
        "ok": True,
        "result": {
            "headers": [
                {
                    "module": "Trusted.MirAst",
                    "isModule": True,
                    "imports": [{"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}],
                },
                {
                    "module": "Anneal.MirWp",
                    "isModule": True,
                    "imports": [
                        {"module": "Trusted.MirAst", "isExported": True, "importAll": False, "isMeta": False},
                        {"module": "Std.Basic", "isExported": True, "importAll": False, "isMeta": False},
                    ],
                },
            ]
        },
    }
    pathlib.Path(args[-1]).write_text(json.dumps(res))
    sys.exit(0)
if "-o" in args:
    out = pathlib.Path(args[args.index("-o") + 1])
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(b"olean\\x024.34.1\\x00" + out.name.encode())
    if "--setup" in args:
        setup = json.loads(pathlib.Path(args[args.index("--setup") + 1]).read_text())
        if not setup.get("isModule"):
            sys.stderr.write("expected isModule=true in setup.json\\n")
            sys.exit(2)
        out.with_suffix(".olean.server").write_bytes(b"olean\\x024.34.1\\x00srv-" + out.name.encode())
        out.with_suffix(".olean.private").write_bytes(b"olean\\x024.34.1\\x00prv-" + out.name.encode())
        out.with_suffix(".ir").write_bytes(b"ir-discard")
    sys.exit(0)
sys.exit(1)
""",
                encoding="utf-8",
            )
            fake_lean.chmod(stat.S_IRWXU)

            manifest = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_dir,
                jobs=2,
            )
            self.assertEqual(manifest["schema_version"], 2)
            by_mod = {(e["kind"], e["module"]): e for e in manifest["entries"]}
            self.assertEqual(
                set(by_mod.keys()),
                {
                    ("inspector", "TrustedBoundary"),
                    ("inspector", "SpecPreflight"),
                    ("module", "Trusted.MirAst"),
                    ("module", "Anneal.MirWp"),
                },
            )
            mir_ast_entry = by_mod[("module", "Trusted.MirAst")]
            mir_wp_entry = by_mod[("module", "Anneal.MirWp")]
            self.assertTrue(mir_ast_entry["is_module"])
            self.assertTrue(mir_wp_entry["is_module"])
            self.assertEqual(
                [p["suffix"] for p in mir_ast_entry["parts"]],
                ["olean", "olean.server", "olean.private"],
            )
            self.assertEqual(
                mir_wp_entry["imports"][0]["part_sha256s"],
                [p["sha256"] for p in mir_ast_entry["parts"]],
            )
            self.assertEqual(
                mir_wp_entry["imports"][1]["part_sha256s"],
                [prebuild_bundled_oleans.sha256_file(lean_prefix / "lib/lean/Std/Basic.olean")],
            )
            self.assertEqual(len(mir_wp_entry["imports"][0]["transitive_sha256"]), 64)
            self.assertEqual(len(prebuild_bundled_oleans.compute_cache_key(mir_wp_entry)), 64)
            self.assertTrue((out_dir / "TrustedBoundary.olean").is_file())
            self.assertTrue((out_dir / "SpecPreflight.olean").is_file())
            self.assertTrue((out_dir / "lib/Trusted/MirAst.olean").is_file())
            self.assertTrue((out_dir / "lib/Trusted/MirAst.olean.server").is_file())
            self.assertTrue((out_dir / "lib/Trusted/MirAst.olean.private").is_file())
            self.assertFalse((out_dir / "lib/Trusted/MirAst.ir").exists())
            self.assertTrue((out_dir / "lib/Anneal/MirWp.olean").is_file())
            self.assertTrue((out_dir / "manifest.json").is_file())

    def test_prebuild_keeps_setup_is_module_consistent_with_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "anneal"
            lean_prefix = Path(tmp) / "sysroot"
            out_dir = Path(tmp) / "prebuilt"
            recorded_setups = Path(tmp) / "recorded_setups.jsonl"
            for rel in ("lib/lean/Init", "lib/lean/Std", "src/lean/Init", "src/lean/Std", "bin"):
                (lean_prefix / rel).mkdir(parents=True)
            (lean_prefix / "lib/lean/Init/Core.olean").write_bytes(
                b"olean\x02synthetic-core"
            )

            (root / "trusted/audit").mkdir(parents=True)
            (root / "trusted/lean/Trusted").mkdir(parents=True)
            (root / "trusted/cargo-anneal/src").mkdir(parents=True)
            (root / "theory/Anneal").mkdir(parents=True)

            (root / "trusted/audit/TrustedBoundary.lean").write_text(
                "-- inspector\n", encoding="utf-8"
            )
            (root / "trusted/audit/SpecPreflight.lean").write_text(
                "-- spec preflight\n", encoding="utf-8"
            )
            (root / "trusted/lean/foundation-lock.json").write_text(
                json.dumps(
                    {
                        "modules": {"Init.Core": {}},
                        "graph": {"Init.Core": []},
                    }
                ),
                encoding="utf-8",
            )
            (root / "trusted/audit/library-lock.json").write_text(
                prebuild_bundled_oleans.render_library_lock_for_prefix(lean_prefix),
                encoding="utf-8",
            )

            (root / "trusted/lean/Trusted/MirAst.lean").write_text(
                "prelude\nimport Init.Core\n", encoding="utf-8"
            )
            (root / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
                'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[\n'
                '    "trusted/lean/Trusted/MirAst.lean",\n'
                '];\n',
                encoding="utf-8",
            )

            wp = root / "theory/Anneal/MirWp.lean"
            wp.write_text(
                "-- leading comment\nmodule\nprelude\nimport Trusted.MirAst\n",
                encoding="utf-8",
            )
            (root / "theory/bundle-manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 2,
                        "modules": [
                            {
                                "path": "theory/Anneal/MirWp.lean",
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )

            fake_lean = lean_prefix / "bin/lean"
            fake_lean.write_text(
                f"""#!/usr/bin/env python3
import json, pathlib, sys
args = sys.argv[1:]
if "--run" in args:
    res = {{
        "ok": True,
        "result": {{
            "headers": [
                {{
                    "module": "Trusted.MirAst",
                    "imports": [{{"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}}],
                }},
                {{
                    "module": "Anneal.MirWp",
                    "imports": [{{"module": "Trusted.MirAst", "isExported": True, "importAll": False, "isMeta": False}}],
                }},
            ]
        }},
    }}
    pathlib.Path(args[-1]).write_text(json.dumps(res))
    sys.exit(0)
if "--setup" in args:
    setup = json.loads(pathlib.Path(args[args.index("--setup") + 1]).read_text())
    with pathlib.Path({str(recorded_setups)!r}).open("a", encoding="utf-8") as f:
        f.write(json.dumps({{"name": setup["name"], "isModule": setup["isModule"]}}) + "\\n")
if "-o" in args:
    out = pathlib.Path(args[args.index("-o") + 1])
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(b"olean\\x024.34.1\\x00" + out.name.encode())
    sys.exit(0)
sys.exit(1)
""",
                encoding="utf-8",
            )
            fake_lean.chmod(stat.S_IRWXU)

            manifest = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_dir,
                jobs=1,
            )
            setup_by_mod = {
                row["name"]: row["isModule"]
                for row in (
                    json.loads(line)
                    for line in recorded_setups.read_text(encoding="utf-8").splitlines()
                )
            }
            by_mod = {
                e["module"]: e
                for e in manifest["entries"]
                if e["kind"] == "module"
            }
            self.assertEqual(
                setup_by_mod,
                {"Trusted.MirAst": False, "Anneal.MirWp": True},
            )
            for mod, expected in (
                ("Trusted.MirAst", False),
                ("Anneal.MirWp", True),
            ):
                self.assertEqual(by_mod[mod]["is_module"], expected)
                self.assertEqual(setup_by_mod[mod], by_mod[mod]["is_module"])

    def test_prebuild_rejects_legacy_or_tampered_library_lock(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "anneal"
            lean_prefix = Path(tmp) / "sysroot"
            out_dir = Path(tmp) / "prebuilt"
            for rel in ("lib/lean/Init", "lib/lean/Std", "src/lean/Init", "src/lean/Std", "bin"):
                (lean_prefix / rel).mkdir(parents=True)
            (lean_prefix / "lib/lean/Init/Core.olean").write_bytes(b"olean\x02synthetic")
            (root / "trusted/audit").mkdir(parents=True)
            (root / "trusted/lean").mkdir(parents=True)
            (root / "trusted/cargo-anneal/src").mkdir(parents=True)
            (root / "theory").mkdir(parents=True)
            (root / "trusted/audit/TrustedBoundary.lean").write_text("-- inspector\n", encoding="utf-8")
            (root / "trusted/audit/SpecPreflight.lean").write_text("-- spec preflight\n", encoding="utf-8")
            (root / "trusted/lean/foundation-lock.json").write_text(
                json.dumps({"modules": {"Init.Core": {}}, "graph": {"Init.Core": []}}),
                encoding="utf-8",
            )
            (root / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
                'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &["trusted/lean/Trusted.lean"];\n',
                encoding="utf-8",
            )
            (root / "trusted/lean/Trusted.lean").write_text("prelude\nimport Init.Core\n", encoding="utf-8")
            theory_mod = root / "theory/Anneal.lean"
            theory_mod.write_text("prelude\nimport Init.Core\n", encoding="utf-8")
            (root / "theory/bundle-manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 2,
                        "modules": [
                            {
                                "path": "theory/Anneal.lean",
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            fake_lean = lean_prefix / "bin/lean"
            fake_lean.write_text("#!/usr/bin/env python3\nimport sys\nsys.exit(1)\n", encoding="utf-8")
            fake_lean.chmod(stat.S_IRWXU)

            lock_path = root / "trusted/audit/library-lock.json"
            lock_path.write_text(json.dumps({"modules": {}, "graph": {}}), encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, "invalid library-lock line"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=out_dir,
                    jobs=1,
                )

            valid_lines = prebuild_bundled_oleans.render_library_lock_for_prefix(lean_prefix).splitlines()
            tampered = [f"{'0' * 64}  lean/lib/lean/Init/**"] + valid_lines[1:]
            lock_path.write_text("\n".join(tampered) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, "SHA-256 mismatch"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=out_dir,
                    jobs=1,
                )

    def test_prebuild_barrel_transitive_sha256_tracks_indirect_leaf_changes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "anneal"
            lean_prefix = Path(tmp) / "sysroot"
            for rel in ("lib/lean/Init", "lib/lean/Std", "src/lean/Init", "src/lean/Std", "bin"):
                (lean_prefix / rel).mkdir(parents=True)
            (lean_prefix / "lib/lean/Init/Core.olean").write_bytes(
                b"olean\x02synthetic-core"
            )

            (root / "trusted/audit").mkdir(parents=True)
            (root / "trusted/lean/Trusted").mkdir(parents=True)
            (root / "trusted/cargo-anneal/src").mkdir(parents=True)
            (root / "theory/Anneal").mkdir(parents=True)
            (root / "trusted/audit/TrustedBoundary.lean").write_text(
                "-- inspector\n", encoding="utf-8"
            )
            (root / "trusted/audit/SpecPreflight.lean").write_text(
                "-- spec preflight\n", encoding="utf-8"
            )
            (root / "trusted/lean/foundation-lock.json").write_text(
                json.dumps({"modules": {"Init.Core": {}}, "graph": {"Init.Core": []}}),
                encoding="utf-8",
            )
            (root / "trusted/audit/library-lock.json").write_text(
                prebuild_bundled_oleans.render_library_lock_for_prefix(lean_prefix),
                encoding="utf-8",
            )

            leaf = root / "trusted/lean/Trusted/Leaf.lean"
            barrel = root / "trusted/lean/Trusted/Barrel.lean"
            downstream = root / "theory/Anneal/Downstream.lean"
            leaf.write_text("prelude\nimport Init.Core\n-- rev 1\n", encoding="utf-8")
            barrel.write_text("prelude\nimport Trusted.Leaf\n", encoding="utf-8")
            downstream.write_text("prelude\nimport Trusted.Barrel\n", encoding="utf-8")

            (root / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
                'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[\n'
                '    "trusted/lean/Trusted/Leaf.lean",\n'
                '    "trusted/lean/Trusted/Barrel.lean",\n'
                '];\n',
                encoding="utf-8",
            )
            (root / "theory/bundle-manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 2,
                        "modules": [
                            {
                                "path": "theory/Anneal/Downstream.lean",
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )

            fake_lean = lean_prefix / "bin/lean"
            fake_lean.write_text(
                """#!/usr/bin/env python3
import json, pathlib, sys
args = sys.argv[1:]
if "--run" in args:
    res = {
        "ok": True,
        "result": {
            "headers": [
                {
                    "module": "Trusted.Leaf",
                    "imports": [{"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}],
                },
                {
                    "module": "Trusted.Barrel",
                    "imports": [{"module": "Trusted.Leaf", "isExported": True, "importAll": False, "isMeta": False}],
                },
                {
                    "module": "Anneal.Downstream",
                    "imports": [{"module": "Trusted.Barrel", "isExported": True, "importAll": False, "isMeta": False}],
                },
            ]
        },
    }
    pathlib.Path(args[-1]).write_text(json.dumps(res))
    sys.exit(0)
if "-o" in args:
    out = pathlib.Path(args[args.index("-o") + 1])
    src_bytes = pathlib.Path(args[-1]).read_bytes()
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.name == "Leaf.olean":
        # Leaf `.olean` changes with source revision.
        out.write_bytes(b"olean\\x024.34.1\\x00" + src_bytes)
    else:
        # Declaration-free Barrel and Downstream keep identical `.olean`s.
        out.write_bytes(b"olean\\x024.34.1\\x00constant-" + out.name.encode())
    sys.exit(0)
sys.exit(1)
""",
                encoding="utf-8",
            )
            fake_lean.chmod(stat.S_IRWXU)

            m1 = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=Path(tmp) / "out1",
                jobs=2,
            )
            leaf.write_text("prelude\nimport Init.Core\n-- rev 2\n", encoding="utf-8")
            m2 = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=Path(tmp) / "out2",
                jobs=2,
            )

            e1 = {e["module"]: e for e in m1["entries"] if e["kind"] == "module"}
            e2 = {e["module"]: e for e in m2["entries"] if e["kind"] == "module"}
            d1 = e1["Anneal.Downstream"]
            d2 = e2["Anneal.Downstream"]

            # Direct barrel artifact digest stays identical across both runs.
            self.assertEqual(
                d1["imports"][0]["part_sha256s"], d2["imports"][0]["part_sha256s"]
            )
            # Transitive Merkle digest and final v2 cache key MUST change.
            self.assertNotEqual(
                d1["imports"][0]["transitive_sha256"],
                d2["imports"][0]["transitive_sha256"],
            )
            self.assertNotEqual(
                prebuild_bundled_oleans.compute_cache_key(d1),
                prebuild_bundled_oleans.compute_cache_key(d2),
            )

            with self.assertRaisesRegex(RuntimeError, "import cycle detected"):
                prebuild_bundled_oleans.compute_transitive_module_sha256(
                    "A",
                    {"A": ["aa" * 32], "B": ["bb" * 32]},
                    {
                        "A": [{"module": "B", "isExported": True, "importAll": False, "isMeta": False}],
                        "B": [{"module": "A", "isExported": True, "importAll": False, "isMeta": False}],
                    },
                    {},
                    set(),
                )
            with self.assertRaisesRegex(RuntimeError, "missing import graph entry for B"):
                prebuild_bundled_oleans.compute_transitive_module_sha256(
                    "A",
                    {"A": ["aa" * 32], "B": ["bb" * 32]},
                    {"A": [{"module": "B", "isExported": True, "importAll": False, "isMeta": False}]},
                    {},
                    set(),
                )
            with self.assertRaisesRegex(RuntimeError, "missing artifact digests for import B"):
                prebuild_bundled_oleans.compute_transitive_module_sha256(
                    "A",
                    {"A": ["aa" * 32]},
                    {
                        "A": [{"module": "B", "isExported": True, "importAll": False, "isMeta": False}],
                        "B": [],
                    },
                    {},
                    set(),
                )

    def test_compute_transitive_and_cache_key_parity_golden_vectors(self):
        # Cross-language parity fixture matched byte-for-byte in
        # `olean_cache::tests`.
        dep_parts = {
            "Init.Core": ["11" * 32],
            "Trusted.Leaf": ["22" * 32, "33" * 32],
            "Trusted.Barrel": ["44" * 32],
        }
        edge_leaf = {
            "module": "Trusted.Leaf",
            "isExported": True,
            "importAll": False,
            "isMeta": False,
        }
        edge_core = {
            "module": "Init.Core",
            "isExported": False,
            "importAll": False,
            "isMeta": True,
        }
        graph = {
            "Init.Core": [],
            "Trusted.Leaf": [
                {"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}
            ],
            "Trusted.Barrel": [edge_leaf, edge_core],
        }
        barrel_digest = prebuild_bundled_oleans.compute_transitive_module_sha256(
            "Trusted.Barrel", dep_parts, graph, {}, set()
        )
        self.assertEqual(
            barrel_digest,
            "a242a0e936fc66db2f2520751fc3ad4e9b29e255d7ea9fbf3d73e49f72bec6bf",
        )
        # Reordered edges must produce the exact same canonical Merkle digest.
        graph_reordered = dict(graph, **{"Trusted.Barrel": [edge_core, edge_leaf]})
        self.assertEqual(
            prebuild_bundled_oleans.compute_transitive_module_sha256(
                "Trusted.Barrel", dep_parts, graph_reordered, {}, set()
            ),
            barrel_digest,
        )
        entry = {
            "kind": "module",
            "module": "Anneal.Downstream",
            "lean_sha256": "AA" * 32,
            "sysroot_manifest_sha256": "BB" * 32,
            "source_sha256": "CC" * 32,
            "is_module": False,
            "flags": list(prebuild_bundled_oleans.CANONICAL_COMPILE_FLAGS),
            "imports": [
                {
                    "module": "Trusted.Barrel",
                    "is_exported": True,
                    "import_all": False,
                    "is_meta": False,
                    "part_sha256s": ["44" * 32],
                    "transitive_sha256": barrel_digest,
                }
            ],
        }
        self.assertEqual(
            prebuild_bundled_oleans.compute_cache_key(entry),
            "c3a4decebcd8ececefe5514fad6d3b409e7f8da2da1496de5310d612a7b89e09",
        )

    def test_loads_real_repo_trusted_and_theory_manifests(self):
        anneal_root = Path(__file__).resolve().parents[1]
        trusted = prebuild_bundled_oleans.load_trusted_module_sources(anneal_root)
        theory = prebuild_bundled_oleans.load_theory_module_sources(anneal_root)
        self.assertIn("Trusted", trusted)
        self.assertIn("Trusted.MirSemantics", trusted)
        self.assertIn("Anneal.MirWp", theory)
        self.assertIn("Anneal.AiPcc", theory)
        self.assertIn("Anneal.AiPcc.MirPcc", theory)
        self.assertIn("Anneal.MirTotal.Ops", theory)
        self.assertNotIn("Anneal.AiPcc.Canaries", theory)

    def test_standalone_single_file_execution_without_anneal_ci_lib(self) -> None:
        source_script = Path(__file__).resolve().parent / "prebuild_bundled_oleans.py"
        with tempfile.TemporaryDirectory() as tmp:
            standalone = Path(tmp) / "prebuild_bundled_oleans.py"
            standalone.write_text(
                source_script.read_text(encoding="utf-8"), encoding="utf-8"
            )
            sample = Path(tmp) / "sample.bin"
            sample.write_bytes(b"nix-standalone-payload\n")
            sample_link = Path(tmp) / "sample.link"
            sample_link.symlink_to(sample)
            manifest_out = Path(tmp) / "out/manifest.json"

            help_proc = subprocess.run(
                [sys.executable, "-I", "-B", str(standalone), "--help"],
                cwd=tmp,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(help_proc.returncode, 0, msg=help_proc.stderr)

            digest_proc = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    "-c",
                    (
                        "import importlib.util, pathlib\n"
                        f"spec = importlib.util.spec_from_file_location('pbo', {str(standalone)!r})\n"
                        "mod = importlib.util.module_from_spec(spec)\n"
                        "spec.loader.exec_module(mod)\n"
                        f"d1 = mod.sha256_file(pathlib.Path({str(sample)!r}))\n"
                        f"d2 = mod.sha256_file(pathlib.Path({str(sample_link)!r}))\n"
                        "assert d1 == d2\n"
                        "try:\n"
                        f"    mod.sha256_raw_file(pathlib.Path({str(sample_link)!r}))\n"
                        "    raise AssertionError('expected symlink error')\n"
                        "except RuntimeError:\n"
                        "    pass\n"
                        f"out = pathlib.Path({str(manifest_out)!r})\n"
                        "mod.atomic_write_text(out, '{}', mode=0o644)\n"
                        "assert (out.stat().st_mode & 0o777) == 0o644\n"
                        "print(d1)\n"
                    ),
                ],
                cwd=tmp,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(digest_proc.returncode, 0, msg=digest_proc.stderr)
            self.assertEqual(len(digest_proc.stdout.strip()), 64)

    def test_sysroot_manifest_includes_ir_and_ir_sig(self):
        with tempfile.TemporaryDirectory() as tmp:
            lib_dir = Path(tmp) / "lib/lean"
            (lib_dir / "Init").mkdir(parents=True)
            (lib_dir / "Init/Core.olean").write_bytes(b"olean\x02core")
            ir_path = lib_dir / "Init/Core.ir"
            ir_sig_path = lib_dir / "Init/Core.ir.sig"
            ir_path.write_bytes(b"ir-v1")
            ir_sig_path.write_bytes(b"ir-sig-v1")

            sha1, _ = prebuild_bundled_oleans.compute_sysroot_manifest(
                lib_dir, jobs=1
            )
            ir_path.write_bytes(b"ir-v2")
            sha2, _ = prebuild_bundled_oleans.compute_sysroot_manifest(
                lib_dir, jobs=1
            )
            self.assertNotEqual(sha1, sha2)

            ir_sig_path.write_bytes(b"ir-sig-v2")
            sha3, _ = prebuild_bundled_oleans.compute_sysroot_manifest(
                lib_dir, jobs=1
            )
            self.assertNotEqual(sha2, sha3)

    def test_sysroot_manifest_rejects_symlinked_top_level_pkg_dir(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            outside = tmp_path / "outside_init"
            outside.mkdir()
            (outside / "Core.olean").write_bytes(b"olean\x02core")
            lib_dir = tmp_path / "lib/lean"
            lib_dir.mkdir(parents=True)
            (lib_dir / "Init").symlink_to(outside, target_is_directory=True)
            with self.assertRaisesRegex(RuntimeError, "symlink forbidden in sysroot"):
                prebuild_bundled_oleans.compute_sysroot_manifest(lib_dir, jobs=1)

    def test_cache_dir_hit_skips_lean_and_rejects_one_byte_tamper_and_symlink(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "anneal"
            lean_prefix = Path(tmp) / "sysroot"
            cache_dir = Path(tmp) / "cache"
            lean_calls = Path(tmp) / "lean_calls.log"
            (lean_prefix / "lib/lean/Init").mkdir(parents=True)
            (lean_prefix / "lib/lean/Std").mkdir(parents=True)
            (lean_prefix / "src/lean/Init").mkdir(parents=True)
            (lean_prefix / "src/lean/Std").mkdir(parents=True)
            (lean_prefix / "bin").mkdir(parents=True)
            (lean_prefix / "lib/lean/Init/Core.olean").write_bytes(b"olean\x02synthetic-core")
            (lean_prefix / "lib/lean/Std/Basic.olean").write_bytes(b"olean\x02synthetic-std")
            (lean_prefix / "src/lean/Init/Core.lean").write_text("-- core\n", encoding="utf-8")
            (lean_prefix / "src/lean/Std/Basic.lean").write_text("-- std\n", encoding="utf-8")

            (root / "trusted/audit").mkdir(parents=True)
            (root / "trusted/lean/Trusted").mkdir(parents=True)
            (root / "trusted/cargo-anneal/src").mkdir(parents=True)
            (root / "theory/Anneal").mkdir(parents=True)
            (root / "trusted/audit/TrustedBoundary.lean").write_text("-- inspector\n", encoding="utf-8")
            (root / "trusted/audit/SpecPreflight.lean").write_text("-- spec preflight\n", encoding="utf-8")
            (root / "trusted/lean/foundation-lock.json").write_text(
                json.dumps({"modules": {"Init.Core": {}}, "graph": {"Init.Core": []}}),
                encoding="utf-8",
            )
            (root / "trusted/audit/library-lock.json").write_text(
                prebuild_bundled_oleans.render_library_lock_for_prefix(lean_prefix),
                encoding="utf-8",
            )
            (root / "trusted/lean/Trusted/MirAst.lean").write_text(
                "module\nprelude\npublic import Init.Core\n", encoding="utf-8"
            )
            (root / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
                'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[\n'
                '    "trusted/lean/Trusted/MirAst.lean",\n'
                '];\n',
                encoding="utf-8",
            )
            wp = root / "theory/Anneal/MirWp.lean"
            wp.write_text("module\nprelude\npublic import Trusted.MirAst\n", encoding="utf-8")
            (root / "theory/bundle-manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 2,
                        "modules": [
                            {
                                "path": "theory/Anneal/MirWp.lean",
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )

            fake_lean = lean_prefix / "bin/lean"
            fake_lean.write_text(
                f"""#!/usr/bin/env python3
import json, pathlib, sys
with open({str(lean_calls)!r}, "a", encoding="utf-8") as fh:
    fh.write(" ".join(sys.argv[1:]) + "\\n")
args = sys.argv[1:]
if "--run" in args:
    req = json.loads(pathlib.Path(args[-2]).read_text())
    if req.get("mode") == "resolve-imports":
        res = {{"ok": True, "result": {{"graph": {{"Init.Core": [], "Std.Basic": []}}}}}}
        pathlib.Path(args[-1]).write_text(json.dumps(res))
        sys.exit(0)
    res = {{
        "ok": True,
        "result": {{
            "headers": [
                {{"module": "Trusted.MirAst", "isModule": True, "imports": [{{"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}}]}},
                {{"module": "Anneal.MirWp", "isModule": True, "imports": [{{"module": "Trusted.MirAst", "isExported": True, "importAll": False, "isMeta": False}}]}},
            ]
        }},
    }}
    pathlib.Path(args[-1]).write_text(json.dumps(res))
    sys.exit(0)
if "-o" in args:
    out = pathlib.Path(args[args.index("-o") + 1])
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(b"olean\\x024.35.0\\x00" + out.name.encode())
    if "--setup" in args:
        out.with_suffix(".olean.server").write_bytes(b"olean\\x024.35.0\\x00srv-" + out.name.encode())
        out.with_suffix(".olean.private").write_bytes(b"olean\\x024.35.0\\x00prv-" + out.name.encode())
    sys.exit(0)
sys.exit(1)
""",
                encoding="utf-8",
            )
            fake_lean.chmod(stat.S_IRWXU)

            # 1. Cold miss compiles and populates cache_dir.
            out_cold = Path(tmp) / "out_cold"
            m_cold = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_cold,
                jobs=2,
                cache_dir=cache_dir,
            )
            self.assertTrue((cache_dir / "manifest.json").is_file())
            self.assertGreater(len(lean_calls.read_text(encoding="utf-8").splitlines()), 0)

            # 2. Warm hit skips Lean (0 calls) with identical manifest.
            lean_calls.unlink()
            out_warm = Path(tmp) / "out_warm"
            m_warm = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_warm,
                jobs=2,
                cache_dir=cache_dir,
            )
            self.assertFalse(lean_calls.exists(), "cache hit must not invoke lean")
            self.assertEqual(m_warm, m_cold)

            # 3. Negative control: 1-byte tamper in payload (past `olean\x02`
            # header) and companion `.olean.server` fail closed on SHA-256.
            tampered = cache_dir / "lib/Anneal/MirWp.olean"
            orig_bytes = tampered.read_bytes()
            flipped = orig_bytes[:-1] + bytes([orig_bytes[-1] ^ 0x01])
            self.assertTrue(flipped.startswith(b"olean\x02"))
            tampered.write_bytes(flipped)
            out_tamper = Path(tmp) / "out_tamper"
            m_tamper = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_tamper,
                jobs=2,
                cache_dir=cache_dir,
            )
            self.assertTrue(lean_calls.exists(), "1-byte tampered .olean payload must force rebuild")
            self.assertEqual((out_tamper / "lib/Anneal/MirWp.olean").read_bytes(), orig_bytes)
            self.assertEqual(m_tamper, m_cold)

            # 3b. Companion `.olean.server` tamper (`require_olean_v2=False`)
            # also fails closed on SHA-256.
            lean_calls.unlink()
            srv_tampered = cache_dir / "lib/Anneal/MirWp.olean.server"
            orig_srv_bytes = srv_tampered.read_bytes()
            srv_tampered.write_bytes(
                orig_srv_bytes[:-1] + bytes([orig_srv_bytes[-1] ^ 0x01])
            )
            out_srv_tamper = Path(tmp) / "out_srv_tamper"
            m_srv_tamper = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_srv_tamper,
                jobs=2,
                cache_dir=cache_dir,
            )
            self.assertTrue(
                lean_calls.exists(),
                "1-byte tampered .olean.server must force rebuild",
            )
            self.assertEqual(
                (out_srv_tamper / "lib/Anneal/MirWp.olean.server").read_bytes(),
                orig_srv_bytes,
            )
            self.assertEqual(m_srv_tamper, m_cold)

            # 4. Negative control: symlinked part fails closed and rebuilds
            # without crashing or overwriting the symlink target.
            lean_calls.unlink()
            outside_part = Path(tmp) / "outside.olean"
            outside_part.write_bytes(b"outside-untouched-sentinel")
            tampered.unlink()
            tampered.symlink_to(outside_part)
            out_symlink = Path(tmp) / "out_symlink"
            prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_symlink,
                jobs=2,
                cache_dir=cache_dir,
            )
            self.assertTrue(lean_calls.exists(), "symlinked cached .olean must force rebuild")
            self.assertEqual(outside_part.read_bytes(), b"outside-untouched-sentinel")

            # 5. Negative controls (closed schema, canonical `OLEAN_PARTS`
            # order, `transitive_sha256`, and sysroot import-edge digests) all
            # force rebuild.
            clean_cache = Path(tmp) / "clean_cache"
            prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=Path(tmp) / "out_seed_clean",
                jobs=2,
                cache_dir=clean_cache,
            )
            base_manifest_text = (clean_cache / "manifest.json").read_text(encoding="utf-8")

            def assert_manifest_mutation_forces_rebuild(label: str, mutator) -> None:
                lean_calls.unlink(missing_ok=True)
                mut_manifest = json.loads(base_manifest_text)
                mutator(mut_manifest)
                (clean_cache / "manifest.json").write_text(
                    json.dumps(mut_manifest, indent=2) + "\n", encoding="utf-8"
                )
                out_mut = Path(tmp) / f"out_mut_{label}"
                m_mut = prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=out_mut,
                    jobs=2,
                    cache_dir=clean_cache,
                )
                self.assertTrue(lean_calls.exists(), f"{label} must force rebuild")
                self.assertEqual(m_mut, m_cold, f"{label} rebuild must restore clean manifest")

            # 5a. Unknown top-level / entry / part / import-edge keys.
            assert_manifest_mutation_forces_rebuild(
                "unknown_top_key", lambda m: m.__setitem__("extra", 1)
            )
            assert_manifest_mutation_forces_rebuild(
                "unknown_entry_key", lambda m: m["entries"][0].__setitem__("extra", 1)
            )
            assert_manifest_mutation_forces_rebuild(
                "unknown_part_key", lambda m: m["entries"][0]["parts"][0].__setitem__("extra", 1)
            )
            assert_manifest_mutation_forces_rebuild(
                "unknown_module_part_key",
                lambda m: next(e for e in m["entries"] if e["kind"] == "module")["parts"][0].__setitem__("extra", 1),
            )
            assert_manifest_mutation_forces_rebuild(
                "unknown_edge_key",
                lambda m: next(e for e in m["entries"] if e["kind"] == "module")["imports"][0].__setitem__("extra", 1),
            )
            # 5b. Swapped OLEAN_PARTS order (olean.private before olean.server).
            def swap_parts(m):
                mod_entry = next(e for e in m["entries"] if e["module"] == "Anneal.MirWp")
                mod_entry["parts"][1], mod_entry["parts"][2] = (
                    mod_entry["parts"][2],
                    mod_entry["parts"][1],
                )
            assert_manifest_mutation_forces_rebuild("swapped_parts_order", swap_parts)
            # 5c. Stale/tampered transitive_sha256 on bundled import edge.
            def tamper_bundled_transitive(m):
                mod_entry = next(e for e in m["entries"] if e["module"] == "Anneal.MirWp")
                mod_entry["imports"][0]["transitive_sha256"] = "0" * 64
            assert_manifest_mutation_forces_rebuild(
                "tampered_bundled_transitive", tamper_bundled_transitive
            )
            # 5d. Stale/tampered sysroot import edge `part_sha256s` and
            # `transitive_sha256`.
            def tamper_sysroot_part(m):
                mod_entry = next(e for e in m["entries"] if e["module"] == "Trusted.MirAst")
                mod_entry["imports"][0]["part_sha256s"] = ["f" * 64]
            assert_manifest_mutation_forces_rebuild("tampered_sysroot_part", tamper_sysroot_part)
            def tamper_sysroot_transitive(m):
                mod_entry = next(e for e in m["entries"] if e["module"] == "Trusted.MirAst")
                mod_entry["imports"][0]["transitive_sha256"] = "e" * 64
            assert_manifest_mutation_forces_rebuild(
                "tampered_sysroot_transitive", tamper_sysroot_transitive
            )

            # 6. Negative controls for _populate_cache_dir:
            # 6a. Symlinked intermediate directory (`cache/lib -> outside`) must
            # never receive writes and must not crash prebuild().
            lean_calls.unlink(missing_ok=True)
            sym_dir_cache = Path(tmp) / "sym_dir_cache"
            sym_dir_cache.mkdir()
            outside_dir = Path(tmp) / "outside_dir"
            outside_dir.mkdir()
            (sym_dir_cache / "lib").symlink_to(outside_dir, target_is_directory=True)
            out_sym_dir = Path(tmp) / "out_sym_dir"
            m_sym_dir = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_sym_dir,
                jobs=2,
                cache_dir=sym_dir_cache,
            )
            self.assertEqual(m_sym_dir, m_cold)
            self.assertEqual(list(outside_dir.iterdir()), [], "must not write through symlinked cache/lib")

            # 6b. Symlinked cache_dir/manifest.json must not raise ValueError or
            # overwrite the symlink target after fallback rebuild.
            lean_calls.unlink(missing_ok=True)
            sym_manifest_cache = Path(tmp) / "sym_manifest_cache"
            sym_manifest_cache.mkdir()
            outside_manifest = Path(tmp) / "outside_manifest.json"
            outside_manifest.write_text('{"sentinel": true}\n', encoding="utf-8")
            (sym_manifest_cache / "manifest.json").symlink_to(outside_manifest)
            out_sym_manifest = Path(tmp) / "out_sym_manifest"
            m_sym_manifest = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_sym_manifest,
                jobs=2,
                cache_dir=sym_manifest_cache,
            )
            self.assertEqual(m_sym_manifest, m_cold)
            self.assertEqual(
                outside_manifest.read_text(encoding="utf-8"),
                '{"sentinel": true}\n',
            )

            # 7. Negative control: FIFO in cache_dir must fail closed via
            # O_NONBLOCK without blocking and trigger a rebuild.
            if hasattr(os, "mkfifo"):
                lean_calls.unlink(missing_ok=True)
                fifo_cache = Path(tmp) / "fifo_cache"
                shutil.copytree(clean_cache, fifo_cache)
                tb_olean = fifo_cache / "TrustedBoundary.olean"
                tb_olean.unlink()
                os.mkfifo(tb_olean)
                out_fifo = Path(tmp) / "out_fifo"
                m_fifo = prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=out_fifo,
                    jobs=2,
                    cache_dir=fifo_cache,
                )
                self.assertTrue(lean_calls.exists(), "FIFO cache entry must force rebuild")
                self.assertEqual(m_fifo, m_cold)
                self.assertTrue(stat.S_ISFIFO(os.lstat(tb_olean).st_mode))

            # 8. Negative control: --cache-dir overlapping anneal_root is
            # rejected lexically and via symlinks.
            in_checkout_cache = root / ".olean-cache"
            in_checkout_cache.mkdir()
            with self.assertRaisesRegex(ValueError, "must not overlap anneal root"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=Path(tmp) / "out_overlap_direct",
                    jobs=2,
                    cache_dir=in_checkout_cache,
                )
            symlink_to_checkout = Path(tmp) / "link_into_checkout"
            symlink_to_checkout.symlink_to(in_checkout_cache, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "must not overlap anneal root"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=Path(tmp) / "out_overlap_symlink",
                    jobs=2,
                    cache_dir=symlink_to_checkout,
                )

            # 8b. Even when --anneal-root is a disjoint staged copy (as in
            # pack_omnibus_archive.sh), repeatable --checkout-root rejects
            # overlap with any listed checkout/source root and CLI rejects "".
            real_checkout = Path(tmp) / "real_checkout"
            real_checkout_cache = real_checkout / ".olean-cache"
            real_checkout_cache.mkdir(parents=True)
            with self.assertRaisesRegex(ValueError, "must not overlap anneal root"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    checkout_roots=(Path(tmp) / "other_src", real_checkout),
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=Path(tmp) / "out_overlap_checkout_root",
                    jobs=2,
                    cache_dir=real_checkout_cache,
                )
            symlink_to_real_checkout = Path(tmp) / "link_to_real_checkout"
            symlink_to_real_checkout.symlink_to(
                real_checkout_cache, target_is_directory=True
            )
            with self.assertRaisesRegex(ValueError, "must not overlap anneal root"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    checkout_roots=(real_checkout,),
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=Path(tmp) / "out_overlap_checkout_symlink",
                    jobs=2,
                    cache_dir=symlink_to_real_checkout,
                )
            empty_arg_proc = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(Path(prebuild_bundled_oleans.__file__)),
                    "--anneal-root",
                    str(root),
                    "--lean-bin",
                    str(fake_lean),
                    "--output-dir",
                    str(Path(tmp) / "out_empty_checkout"),
                    "--cache-dir",
                    str(clean_cache),
                    "--checkout-root",
                    "",
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(empty_arg_proc.returncode, 2)
            self.assertIn("--checkout-root must be non-empty", empty_arg_proc.stderr)
            empty_cache_proc = subprocess.run(
                [
                    sys.executable,
                    str(Path(prebuild_bundled_oleans.__file__)),
                    "--anneal-root",
                    str(root),
                    "--lean-bin",
                    str(fake_lean),
                    "--output-dir",
                    str(Path(tmp) / "out_empty_cache"),
                    "--cache-dir",
                    "",
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(empty_cache_proc.returncode, 2)
            self.assertIn("--cache-dir must be non-empty", empty_cache_proc.stderr)

            # 9. Negative control: changing a bundled module's .lean source
            # between cold and warm runs must invalidate cache restore via
            # source_sha256 and force a rebuild.
            lean_calls.unlink(missing_ok=True)
            src_drift_cache = Path(tmp) / "src_drift_cache"
            shutil.copytree(clean_cache, src_drift_cache)
            mir_ast = root / "trusted/lean/Trusted/MirAst.lean"
            mir_ast.write_text(
                mir_ast.read_text(encoding="utf-8") + "-- source-drift\n",
                encoding="utf-8",
            )
            out_src_drift = Path(tmp) / "out_src_drift"
            m_src_drift = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_src_drift,
                jobs=2,
                cache_dir=src_drift_cache,
            )
            self.assertTrue(
                lean_calls.exists(), "bundled module source edit must force rebuild"
            )
            self.assertNotEqual(m_src_drift, m_cold)

            # 10. Negative control: editing the --lean-exec wrapper script while
            # lean_bin and all sources stay identical must invalidate cache
            # restore via lean-exec.sha256 and force a rebuild, and a symlinked
            # lean-exec.sha256 must fail closed without overwriting its target.
            mir_ast.write_text(
                "module\nprelude\npublic import Init.Core\n", encoding="utf-8"
            )
            lean_calls.unlink(missing_ok=True)
            wrapper_v2 = Path(tmp) / "fake_lean_wrapper_v2"
            wrapper_v2.write_text(
                fake_lean.read_text(encoding="utf-8") + "# wrapper-edit\n",
                encoding="utf-8",
            )
            wrapper_v2.chmod(0o755)
            exec_drift_cache = Path(tmp) / "exec_drift_cache"
            shutil.copytree(clean_cache, exec_drift_cache)
            out_exec_drift = Path(tmp) / "out_exec_drift"
            m_exec_drift = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=wrapper_v2,
                lean_prefix=lean_prefix,
                output_dir=out_exec_drift,
                jobs=2,
                cache_dir=exec_drift_cache,
            )
            self.assertTrue(
                lean_calls.exists(), "--lean-exec wrapper edit must force rebuild"
            )
            self.assertEqual(m_exec_drift, m_cold)
            self.assertFalse((out_exec_drift / "lean-exec.sha256").exists())

            lean_calls.unlink(missing_ok=True)
            sym_exec_cache = Path(tmp) / "sym_exec_cache"
            shutil.copytree(clean_cache, sym_exec_cache)
            outside_exec_sha = Path(tmp) / "outside_exec.sha256"
            outside_exec_sha.write_text("sentinel\n", encoding="utf-8")
            (sym_exec_cache / "lean-exec.sha256").unlink()
            (sym_exec_cache / "lean-exec.sha256").symlink_to(outside_exec_sha)
            out_sym_exec = Path(tmp) / "out_sym_exec"
            m_sym_exec = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_sym_exec,
                jobs=2,
                cache_dir=sym_exec_cache,
            )
            self.assertTrue(
                lean_calls.exists(), "symlinked lean-exec.sha256 must force rebuild"
            )
            self.assertEqual(m_sym_exec, m_cold)
            self.assertEqual(
                outside_exec_sha.read_text(encoding="utf-8"), "sentinel\n"
            )

    def _build_synthetic_dag_fixture(
        self,
        tmp_path: Path,
        *,
        modules: list[tuple[str, str, list[str]]],
        lean_calls_log: Path,
        constant_olean_for: set[str] | None = None,
        inspector_submodules: list[tuple[str, str]] | None = None,
        inspector_root_content: str | None = None,
    ) -> dict:
        """Create an isolated synthetic Anneal + Lean fixture for DAG cache tests.

        `modules` is a list of `(mod_name, content, direct_imports)`.
        Modules under `Trusted.` are registered in `trusted_bundle.rs`; all
        others are placed under `theory/Anneal/` and `theory/bundle-manifest.json`.
        Optional `inspector_submodules` is a list of `(stem, content)` pairs
        staged under `trusted/audit/TrustedBoundary/<stem>.lean` and registered
        in `TRUSTED_BOUNDARY_SUBMODULES`.
        """
        root = tmp_path / "anneal"
        lean_prefix = tmp_path / "sysroot"
        (lean_prefix / "lib/lean/Init").mkdir(parents=True, exist_ok=True)
        (lean_prefix / "lib/lean/Std").mkdir(parents=True, exist_ok=True)
        (lean_prefix / "src/lean/Init").mkdir(parents=True, exist_ok=True)
        (lean_prefix / "src/lean/Std").mkdir(parents=True, exist_ok=True)
        (lean_prefix / "bin").mkdir(parents=True, exist_ok=True)
        (lean_prefix / "lib/lean/Init/Core.olean").write_bytes(b"olean\x02core")
        (lean_prefix / "src/lean/Init/Core.lean").write_text("-- core\n", encoding="utf-8")

        (root / "trusted/audit").mkdir(parents=True, exist_ok=True)
        (root / "trusted/lean").mkdir(parents=True, exist_ok=True)
        (root / "trusted/cargo-anneal/src").mkdir(parents=True, exist_ok=True)
        (root / "theory/Anneal").mkdir(parents=True, exist_ok=True)

        src_paths: dict[str, Path] = {}
        tb_sub_rels: list[str] = []
        if inspector_submodules:
            (root / "trusted/audit/TrustedBoundary").mkdir(parents=True, exist_ok=True)
            for stem, content in inspector_submodules:
                rel = f"trusted/audit/TrustedBoundary/{stem}.lean"
                tb_sub_rels.append(rel)
                sub_path = root / rel
                sub_path.write_text(content, encoding="utf-8")
                src_paths[f"TrustedBoundary.{stem}"] = sub_path

        if inspector_root_content is None:
            if inspector_submodules:
                inspector_root_content = (
                    "".join(f"import TrustedBoundary.{stem}\n" for stem, _ in inspector_submodules)
                    + "-- inspector\n"
                )
            else:
                inspector_root_content = "-- inspector\n"
        tb_root = root / "trusted/audit/TrustedBoundary.lean"
        tb_root.write_text(inspector_root_content, encoding="utf-8")
        src_paths["TrustedBoundary"] = tb_root
        sp_root = root / "trusted/audit/SpecPreflight.lean"
        sp_root.write_text("-- spec preflight\n", encoding="utf-8")
        src_paths["SpecPreflight"] = sp_root
        (root / "trusted/lean/foundation-lock.json").write_text(
            json.dumps({"modules": {"Init.Core": {}}, "graph": {"Init.Core": []}}),
            encoding="utf-8",
        )
        (root / "trusted/audit/library-lock.json").write_text(
            prebuild_bundled_oleans.render_library_lock_for_prefix(lean_prefix),
            encoding="utf-8",
        )

        edges_by_mod: dict[str, list[str]] = {}
        trusted_rel_paths: list[str] = []
        theory_entries: list[dict[str, str]] = []
        for mod_name, content, deps in modules:
            edges_by_mod[mod_name] = list(deps)
            if mod_name.startswith("Trusted."):
                rel = f"trusted/lean/{mod_name.replace('.', '/')}.lean"
                trusted_rel_paths.append(rel)
            elif mod_name.startswith("Anneal."):
                rel = f"theory/{mod_name.replace('.', '/')}.lean"
            else:
                raise ValueError(f"unsupported synthetic module prefix: {mod_name}")
            mod_path = root / rel
            mod_path.parent.mkdir(parents=True, exist_ok=True)
            mod_path.write_text(content, encoding="utf-8")
            src_paths[mod_name] = mod_path
            if rel.startswith("theory/"):
                theory_entries.append({"path": rel})

        bundle_lines = "".join(f'    "{rel}",\n' for rel in trusted_rel_paths)
        tb_sub_block = ""
        if tb_sub_rels:
            tb_sub_lines = "".join(f'    "{rel}",\n' for rel in tb_sub_rels)
            tb_sub_block = (
                f"pub const TRUSTED_BOUNDARY_SUBMODULES: &[&str] = &[\n{tb_sub_lines}];\n"
            )
        (root / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
            f"{tb_sub_block}pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[\n{bundle_lines}];\n",
            encoding="utf-8",
        )
        (root / "theory/bundle-manifest.json").write_text(
            json.dumps({"schema_version": 2, "modules": theory_entries}),
            encoding="utf-8",
        )

        edges_path = tmp_path / "dag_edges.json"
        edges_path.write_text(json.dumps(edges_by_mod), encoding="utf-8")
        const_mods_json = json.dumps(sorted(constant_olean_for or ()))
        fake_lean = lean_prefix / "bin/lean"
        fake_lean.write_text(
            f"""#!/usr/bin/env python3
import hashlib, json, pathlib, sys
args = sys.argv[1:]
with open({str(lean_calls_log)!r}, "a", encoding="utf-8") as fh:
    fh.write(json.dumps(args) + "\\n")
if "--run" in args:
    req = json.loads(pathlib.Path(args[-2]).read_text())
    if req.get("mode") == "resolve-imports":
        res = {{"ok": True, "result": {{"graph": {{"Init.Core": []}}}}}}
    else:
        edges_map = json.loads(pathlib.Path({str(edges_path)!r}).read_text())
        headers = []
        for mod_name, _ in req.get("sources", []):
            imps = [
                {{"module": d, "isExported": True, "importAll": False, "isMeta": False}}
                for d in edges_map.get(mod_name, [])
            ]
            headers.append({{"module": mod_name, "isModule": True, "imports": imps}})
        res = {{"ok": True, "result": {{"headers": headers}}}}
    pathlib.Path(args[-1]).write_text(json.dumps(res))
    sys.exit(0)
if "-o" in args:
    out = pathlib.Path(args[args.index("-o") + 1])
    out.parent.mkdir(parents=True, exist_ok=True)
    if "--setup" in args:
        setup = json.loads(pathlib.Path(args[args.index("--setup") + 1]).read_text())
        mod_name = setup["name"]
        src_digest = hashlib.sha256(pathlib.Path(args[-1]).read_bytes()).hexdigest()[:16]
        const_mods = set({const_mods_json})
        if mod_name in const_mods:
            payload = f"const-{{mod_name}}".encode()
        else:
            dep_tag = "|".join(sorted(setup.get("importArts", {{}}).keys()))
            payload = f"{{mod_name}}:{{src_digest}}:{{dep_tag}}".encode()
        out.write_bytes(b"olean\\x024.35.0\\x00" + payload)
        out.with_suffix(".olean.server").write_bytes(b"olean\\x024.35.0\\x00srv-" + payload)
        out.with_suffix(".olean.private").write_bytes(b"olean\\x024.35.0\\x00prv-" + payload)
    else:
        src_digest = hashlib.sha256(pathlib.Path(args[-1]).read_bytes()).hexdigest()[:16]
        out.write_bytes(b"olean\\x024.35.0\\x00ins-" + out.name.encode() + b":" + src_digest.encode())
    sys.exit(0)
sys.exit(1)
""",
            encoding="utf-8",
        )
        fake_lean.chmod(stat.S_IRWXU)
        return {
            "root": root,
            "lean_prefix": lean_prefix,
            "lean_bin": fake_lean,
            "src_paths": src_paths,
            "edges_path": edges_path,
        }

    @staticmethod
    def _parse_lean_invocations(log_path: Path) -> tuple[list[str], list[str], int]:
        """Return `(compiled_modules, compiled_inspectors, run_calls)`."""
        if not log_path.exists():
            return ([], [], 0)
        compiled_mods: list[str] = []
        compiled_ins: list[str] = []
        run_calls = 0
        for line in log_path.read_text(encoding="utf-8").splitlines():
            args = json.loads(line)
            if "--run" in args:
                run_calls += 1
            elif "--setup" in args:
                out_name = Path(args[args.index("-o") + 1]).name
                compiled_mods.append(out_name)
            elif "-o" in args:
                out_name = Path(args[args.index("-o") + 1]).name
                compiled_ins.append(out_name)
        return (compiled_mods, compiled_ins, run_calls)

    def test_incremental_merkle_dag_leaf_edit_restores_105_of_106(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            lean_calls = tmp_path / "lean_calls.log"
            # Build a 106-module DAG: `Trusted.Root` + 104 intermediate
            # modules + leaf `Anneal.Leaf` importing `Trusted.Root` and
            # `Trusted.M000`.
            modules: list[tuple[str, str, list[str]]] = [
                ("Trusted.Root", "module\nprelude\npublic import Init.Core\n", ["Init.Core"])
            ]
            for i in range(104):
                deps = ["Trusted.Root"] if i == 0 else [f"Trusted.M{i - 1:03d}"]
                modules.append(
                    (f"Trusted.M{i:03d}", f"module\nprelude\npublic import {deps[0]}\n", deps)
                )
            modules.append(
                (
                    "Anneal.Leaf",
                    "module\nprelude\npublic import Trusted.M103\n-- rev1\n",
                    ["Trusted.M103"],
                )
            )
            fix = self._build_synthetic_dag_fixture(
                tmp_path, modules=modules, lean_calls_log=lean_calls
            )
            base_cache = tmp_path / "base_cache"
            primary_cache = tmp_path / "primary_cache"

            # 1. Seed `base_cache` simulating `main`.
            m_main = prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_main",
                jobs=4,
                cache_dir=base_cache,
            )
            self.assertEqual(len(m_main["entries"]), 108)
            mods, ins, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(len(mods), 106)
            self.assertEqual(len(ins), 2)

            # 2. Edit the single leaf module (`Anneal.Leaf`) in a PR without
            # modifying `theory/bundle-manifest.json`, where `primary_cache`
            # starts empty (cold miss on PR commit) and `base_cache` holds
            # clean `main` `.olean`s.
            leaf_path = fix["src_paths"]["Anneal.Leaf"]
            leaf_path.write_text(
                "module\nprelude\npublic import Trusted.M103\n-- rev2-pr\n",
                encoding="utf-8",
            )
            lean_calls.unlink()
            out_pr = tmp_path / "out_pr"
            m_pr = prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=out_pr,
                jobs=4,
                cache_dir=primary_cache,
                base_cache_dir=base_cache,
            )
            mods, ins, run_calls = self._parse_lean_invocations(lean_calls)
            self.assertEqual(mods, ["Leaf.olean"], "105/106 modules must be restored")
            self.assertEqual(ins, [], "inspectors must be restored from cache")
            self.assertEqual(run_calls, 1)

            # Compare output manifest against a fresh cold build on edited PR.
            lean_calls.unlink()
            m_cold_pr = prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_cold_pr",
                jobs=4,
            )
            self.assertEqual(m_pr, m_cold_pr)

            # 3. Subsequent PR check hits `primary_cache` with 0 lean calls.
            lean_calls.unlink()
            m_warm = prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_warm_pr",
                jobs=4,
                cache_dir=primary_cache,
                base_cache_dir=base_cache,
            )
            self.assertFalse(lean_calls.exists(), "warm hit must not invoke lean")
            self.assertEqual(m_warm, m_cold_pr)

    def test_incremental_fallback_deleted_module_and_primary_corruption_recovery(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            lean_calls = tmp_path / "lean_calls.log"
            initial_mods = [
                ("Trusted.Base", "module\nprelude\npublic import Init.Core\n", ["Init.Core"]),
                ("Anneal.Keep", "module\nprelude\npublic import Trusted.Base\n", ["Trusted.Base"]),
                ("Anneal.Deleted", "module\nprelude\npublic import Anneal.Keep\n", ["Anneal.Keep"]),
            ]
            fix = self._build_synthetic_dag_fixture(
                tmp_path, modules=initial_mods, lean_calls_log=lean_calls
            )
            base_cache = tmp_path / "base_cache"
            primary_cache = tmp_path / "primary_cache"
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_seed",
                jobs=2,
                cache_dir=base_cache,
            )
            shutil.copytree(base_cache, primary_cache)

            # Corrupt `Trusted.Base.olean` in `primary_cache` while leaving
            # `base_cache` clean, delete `Anneal.Deleted`, and add `Added`.
            base_primary_part = primary_cache / "lib/Trusted/Base.olean"
            orig_part = base_primary_part.read_bytes()
            base_primary_part.write_bytes(orig_part[:-1] + bytes([orig_part[-1] ^ 0xFF]))

            deleted_path = fix["src_paths"]["Anneal.Deleted"]
            deleted_path.unlink()
            added_path = fix["root"] / "theory/Anneal/Added.lean"
            added_path.write_text(
                "module\nprelude\npublic import Anneal.Keep\n", encoding="utf-8"
            )
            edges_map = json.loads(fix["edges_path"].read_text(encoding="utf-8"))
            edges_map.pop("Anneal.Deleted")
            edges_map["Anneal.Added"] = ["Anneal.Keep"]
            fix["edges_path"].write_text(json.dumps(edges_map), encoding="utf-8")
            (fix["root"] / "theory/bundle-manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 2,
                        "modules": [
                            {"path": "theory/Anneal/Added.lean"},
                            {"path": "theory/Anneal/Keep.lean"},
                        ],
                    }
                ),
                encoding="utf-8",
            )

            lean_calls.unlink()
            out_pr = tmp_path / "out_pr"
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=out_pr,
                jobs=2,
                cache_dir=primary_cache,
                base_cache_dir=base_cache,
            )
            mods, ins, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(
                mods,
                ["Added.olean"],
                "primary corruption must recover from clean base_cache",
            )
            self.assertEqual(ins, [])
            # Obsolete `Deleted.olean*` parts must be pruned from both caches.
            for cache_root in (primary_cache, base_cache):
                self.assertFalse((cache_root / "lib/Anneal/Deleted.olean").exists())
                self.assertFalse(
                    (cache_root / "lib/Anneal/Deleted.olean.server").exists()
                )
            # Symlinked `--base-cache-dir` must never crash or write to target.
            outside_base = tmp_path / "outside_base"
            outside_base.mkdir()
            sentinel = outside_base / "sentinel.txt"
            sentinel.write_text("keep", encoding="utf-8")
            sym_base = tmp_path / "sym_base"
            sym_base.symlink_to(outside_base, target_is_directory=True)
            lean_calls.unlink()
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_sym_base",
                jobs=2,
                cache_dir=primary_cache,
                base_cache_dir=sym_base,
            )
            self.assertFalse(lean_calls.exists())
            self.assertEqual(sentinel.read_text(encoding="utf-8"), "keep")
            self.assertFalse((outside_base / "manifest.json").exists())

    def test_incremental_negative_controls_fail_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            lean_calls = tmp_path / "lean_calls.log"
            # DAG: Trusted.A -> Init.Core
            #      Trusted.B -> Trusted.A
            #      Anneal.C  -> Trusted.B
            #      Anneal.Sibling -> Init.Core
            dag_modules = [
                ("Trusted.A", "module\nprelude\npublic import Init.Core\n-- a1\n", ["Init.Core"]),
                ("Trusted.B", "module\nprelude\npublic import Trusted.A\n", ["Trusted.A"]),
                ("Anneal.C", "module\nprelude\npublic import Trusted.B\n", ["Trusted.B"]),
                ("Anneal.Sibling", "module\nprelude\npublic import Init.Core\n", ["Init.Core"]),
            ]
            # Deliberately return constant `.olean` bytes for `Trusted.B` and
            # `Anneal.C` to prove topological invalidation propagates down cones
            # even when downstream payloads match old digests.
            fix = self._build_synthetic_dag_fixture(
                tmp_path,
                modules=dag_modules,
                lean_calls_log=lean_calls,
                constant_olean_for={"Trusted.B", "Anneal.C"},
            )
            clean_cache = tmp_path / "clean_cache"
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_clean",
                jobs=2,
                cache_dir=clean_cache,
            )

            # 1. Modified upstream `Trusted.A.lean` invalidates cone {A, B, C}
            # while restoring `Anneal.Sibling`.
            case_cache = tmp_path / "case_upstream_src"
            shutil.copytree(clean_cache, case_cache)
            orig_a = fix["src_paths"]["Trusted.A"].read_text(encoding="utf-8")
            fix["src_paths"]["Trusted.A"].write_text(
                orig_a + "-- modified\n", encoding="utf-8"
            )
            lean_calls.unlink()
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_upstream_src",
                jobs=2,
                cache_dir=case_cache,
            )
            mods, ins, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(sorted(mods), ["A.olean", "B.olean", "C.olean"])
            self.assertEqual(ins, [])
            fix["src_paths"]["Trusted.A"].write_text(orig_a, encoding="utf-8")

            # 2. Tampered `.olean.server` on `Trusted.A` fails closed, forces
            # `A` to recompile clean bytes, and cleanly restores verified
            # downstream `{B, C}` via early cutoff once `A`'s compiled digests
            # match.
            srv_cache = tmp_path / "case_tamper_srv"
            shutil.copytree(clean_cache, srv_cache)
            srv_a = srv_cache / "lib/Trusted/A.olean.server"
            orig_srv = srv_a.read_bytes()
            srv_a.write_bytes(orig_srv[:-1] + bytes([orig_srv[-1] ^ 0x01]))
            lean_calls.unlink()
            out_tamper_srv = tmp_path / "out_tamper_srv"
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=out_tamper_srv,
                jobs=2,
                cache_dir=srv_cache,
            )
            mods, ins, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(mods, ["A.olean"])
            self.assertEqual(ins, [])
            self.assertEqual(
                (out_tamper_srv / "lib/Trusted/A.olean.server").read_bytes(),
                orig_srv,
            )

            # 3. Truncated `.olean` (< 6 bytes `olean\x02`) on `Trusted.B`
            # with a matching manifest SHA-256 isolates the `require_olean_v2`
            # header check from SHA-256 mismatch and rebuilds `B` cleanly.
            trunc_cache = tmp_path / "case_trunc_b"
            shutil.copytree(clean_cache, trunc_cache)
            orig_b = (trunc_cache / "lib/Trusted/B.olean").read_bytes()
            (trunc_cache / "lib/Trusted/B.olean").write_bytes(b"ole")
            trunc_manifest = json.loads(
                (trunc_cache / "manifest.json").read_text(encoding="utf-8")
            )
            trunc_b = next(
                e for e in trunc_manifest["entries"] if e["module"] == "Trusted.B"
            )
            trunc_b["parts"][0]["sha256"] = prebuild_bundled_oleans.sha256_bytes(b"ole")
            (trunc_cache / "manifest.json").write_text(
                json.dumps(trunc_manifest, indent=2) + "\n", encoding="utf-8"
            )
            lean_calls.unlink()
            out_trunc_b = tmp_path / "out_trunc_b"
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=out_trunc_b,
                jobs=2,
                cache_dir=trunc_cache,
            )
            mods, ins, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(mods, ["B.olean"])
            self.assertEqual(ins, [])
            self.assertEqual(
                (out_trunc_b / "lib/Trusted/B.olean").read_bytes(), orig_b
            )

            # 4. Modified import-edge flag metadata on `Trusted.B` in manifest
            # rejects `B`'s cached entry and rebuilds `B`.
            edge_cache = tmp_path / "case_edge_meta"
            shutil.copytree(clean_cache, edge_cache)
            edge_manifest = json.loads(
                (edge_cache / "manifest.json").read_text(encoding="utf-8")
            )
            b_entry = next(
                e for e in edge_manifest["entries"] if e["module"] == "Trusted.B"
            )
            b_entry["imports"][0]["is_exported"] = False
            (edge_cache / "manifest.json").write_text(
                json.dumps(edge_manifest, indent=2) + "\n", encoding="utf-8"
            )
            lean_calls.unlink()
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_edge_meta",
                jobs=2,
                cache_dir=edge_cache,
            )
            mods, ins, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(mods, ["B.olean"])
            self.assertEqual(ins, [])

            # 5. Symlinked cached `.olean` on `Trusted.B` fails closed, rebuilds
            # `B`, preserves Sibling & clean cache parts, and never writes to
            # the symlink target.
            sym_part_cache = tmp_path / "case_sym_part"
            shutil.copytree(clean_cache, sym_part_cache)
            outside_target = tmp_path / "outside_b.olean"
            outside_target.write_bytes(b"sentinel-untouched")
            sym_b = sym_part_cache / "lib/Trusted/B.olean"
            sym_b.unlink()
            sym_b.symlink_to(outside_target)
            lean_calls.unlink()
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_sym_b",
                jobs=2,
                cache_dir=sym_part_cache,
            )
            mods, ins, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(mods, ["B.olean"])
            self.assertEqual(ins, [])
            self.assertEqual(outside_target.read_bytes(), b"sentinel-untouched")

            # 6. Path-traversal `..` in cached `part["path"]` rejects cache
            # fail-closed and invalidates 100%.
            trav_cache = tmp_path / "case_traversal"
            shutil.copytree(clean_cache, trav_cache)
            trav_manifest = json.loads(
                (trav_cache / "manifest.json").read_text(encoding="utf-8")
            )
            trav_b = next(
                e for e in trav_manifest["entries"] if e["module"] == "Trusted.B"
            )
            trav_b["parts"][0]["path"] = "../../outside.olean"
            (trav_cache / "manifest.json").write_text(
                json.dumps(trav_manifest, indent=2) + "\n", encoding="utf-8"
            )
            lean_calls.unlink()
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_traversal",
                jobs=2,
                cache_dir=trav_cache,
            )
            mods, ins, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(len(mods), 4)
            self.assertEqual(len(ins), 2)

            # 7. Toolchain SHA mismatch (`lean_bin` changed) invalidates 100%.
            lean_bin_v2 = tmp_path / "lean_bin_v2"
            lean_bin_v2.write_text(
                fix["lean_bin"].read_text(encoding="utf-8") + "# bin-v2\n",
                encoding="utf-8",
            )
            lean_bin_v2.chmod(stat.S_IRWXU)
            tc_cache = tmp_path / "case_tc_mismatch"
            shutil.copytree(clean_cache, tc_cache)
            lean_calls.unlink()
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=lean_bin_v2,
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_tc_mismatch",
                jobs=2,
                cache_dir=tc_cache,
            )
            mods, ins, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(len(mods), 4)
            self.assertEqual(len(ins), 2)

            # 8. Sysroot manifest SHA mismatch invalidates 100%.
            (fix["lean_prefix"] / "lib/lean/Init/Core.ir").write_bytes(b"ir-drift")
            (fix["root"] / "trusted/audit/library-lock.json").write_text(
                prebuild_bundled_oleans.render_library_lock_for_prefix(
                    fix["lean_prefix"]
                ),
                encoding="utf-8",
            )
            sysroot_cache = tmp_path / "case_sysroot_mismatch"
            shutil.copytree(clean_cache, sysroot_cache)
            lean_calls.unlink()
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_sysroot_mismatch",
                jobs=2,
                cache_dir=sysroot_cache,
            )
            mods, ins, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(len(mods), 4)
            self.assertEqual(len(ins), 2)
            # Restore sysroot and library-lock so subsequent sub-tests match
            # `clean_cache`.
            (fix["lean_prefix"] / "lib/lean/Init/Core.ir").unlink()
            (fix["root"] / "trusted/audit/library-lock.json").write_text(
                prebuild_bundled_oleans.render_library_lock_for_prefix(
                    fix["lean_prefix"]
                ),
                encoding="utf-8",
            )

            # 9. `--base-cache-dir` overlap and empty-CLI-arg refusals.
            in_root_base = fix["root"] / ".base-cache"
            in_root_base.mkdir()
            with self.assertRaisesRegex(ValueError, "must not overlap anneal root"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=fix["root"],
                    lean_bin=fix["lean_bin"],
                    lean_exec=fix["lean_bin"],
                    lean_prefix=fix["lean_prefix"],
                    output_dir=tmp_path / "out_base_overlap",
                    jobs=2,
                    base_cache_dir=in_root_base,
                )
            with self.assertRaisesRegex(ValueError, "must not overlap"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=fix["root"],
                    lean_bin=fix["lean_bin"],
                    lean_exec=fix["lean_bin"],
                    lean_prefix=fix["lean_prefix"],
                    output_dir=tmp_path / "out_pair_overlap",
                    jobs=2,
                    cache_dir=clean_cache,
                    base_cache_dir=clean_cache / "sub",
                )
            empty_base_proc = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(Path(prebuild_bundled_oleans.__file__)),
                    "--anneal-root",
                    str(fix["root"]),
                    "--lean-bin",
                    str(fix["lean_bin"]),
                    "--output-dir",
                    str(tmp_path / "out_empty_base"),
                    "--base-cache-dir",
                    "",
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(empty_base_proc.returncode, 2)
            self.assertIn("--base-cache-dir must be non-empty", empty_base_proc.stderr)

            # 10. Uppercase SHA-256 hex (and trailing newlines) are rejected by
            # `SHA256_HEX_RE` and cached manifest validation (forces rebuild).
            self.assertIsNotNone(prebuild_bundled_oleans.SHA256_HEX_RE.match("a" * 64))
            self.assertIsNone(prebuild_bundled_oleans.SHA256_HEX_RE.match("A" * 64))
            self.assertIsNone(
                prebuild_bundled_oleans.SHA256_HEX_RE.match("a" * 63 + "F")
            )
            self.assertIsNone(
                prebuild_bundled_oleans.SHA256_HEX_RE.match("a" * 64 + "\n")
            )
            upper_cache = tmp_path / "case_upper_hex"
            shutil.copytree(clean_cache, upper_cache)
            # Prove unmutated `upper_cache` is a 0-Lean warm hit first so the
            # subsequent rejection isolates the uppercase hex mutation.
            lean_calls.unlink()
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_upper_hex_baseline",
                jobs=2,
                cache_dir=upper_cache,
            )
            self.assertFalse(lean_calls.exists(), "unmutated copy must warm-hit")
            upper_manifest = json.loads(
                (upper_cache / "manifest.json").read_text(encoding="utf-8")
            )
            upper_a = next(
                e for e in upper_manifest["entries"] if e["module"] == "Trusted.A"
            )
            orig_sha = upper_a["parts"][0]["sha256"]
            upper_sha = orig_sha.upper()
            self.assertNotEqual(upper_sha, orig_sha)
            upper_a["parts"][0]["sha256"] = upper_sha
            (upper_cache / "manifest.json").write_text(
                json.dumps(upper_manifest, indent=2) + "\n", encoding="utf-8"
            )
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_upper_hex",
                jobs=2,
                cache_dir=upper_cache,
            )
            mods, ins, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(len(mods), 4)
            self.assertEqual(len(ins), 2)

    def test_incremental_early_cutoff_reuses_downstream_when_dep_digest_unchanged(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            lean_calls = tmp_path / "lean_calls.log"
            modules = [
                ("Trusted.A", "module\nprelude\npublic import Init.Core\n-- a1\n", ["Init.Core"]),
                ("Trusted.B", "module\nprelude\npublic import Trusted.A\n", ["Trusted.A"]),
                ("Anneal.C", "module\nprelude\npublic import Trusted.B\n", ["Trusted.B"]),
            ]
            # Keep `Trusted.A`'s compiled `.olean*` digests constant across a
            # comment/proof-only source change so `Trusted.B` and `Anneal.C`
            # exercise Merkle early cutoff without compiling downstream.
            fix = self._build_synthetic_dag_fixture(
                tmp_path,
                modules=modules,
                lean_calls_log=lean_calls,
                constant_olean_for={"Trusted.A", "Trusted.B", "Anneal.C"},
            )
            base_cache = tmp_path / "base_cache"
            pr_cache = tmp_path / "pr_cache"
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_base",
                jobs=2,
                cache_dir=base_cache,
            )
            fix["src_paths"]["Trusted.A"].write_text(
                "module\nprelude\npublic import Init.Core\n-- comment edit\n",
                encoding="utf-8",
            )
            lean_calls.unlink()
            m_ec = prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_ec",
                jobs=2,
                cache_dir=pr_cache,
                base_cache_dir=base_cache,
            )
            mods, ins, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(mods, ["A.olean"])
            self.assertEqual(ins, [])
            m_cold = prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_cold",
                jobs=2,
            )
            self.assertEqual(m_ec, m_cold)

    def test_incremental_restore_succeeds_across_different_tmpdir_filesystem(self):
        import errno
        from unittest import mock

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            lean_calls = tmp_path / "lean_calls.log"
            modules = [
                ("Trusted.A", "module\nprelude\npublic import Init.Core\n", ["Init.Core"]),
                ("Anneal.B", "module\nprelude\npublic import Trusted.A\n", ["Trusted.A"]),
            ]
            fix = self._build_synthetic_dag_fixture(
                tmp_path, modules=modules, lean_calls_log=lean_calls
            )
            base_cache = tmp_path / "base_cache"
            pr_cache = tmp_path / "pr_cache"
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_seed",
                jobs=2,
                cache_dir=base_cache,
            )

            # Simulate `$TMPDIR` on a separate filesystem from `output_dir`
            # (as in `nested_bwrap` `/tmp` vs `/scratch`): any `os.replace`
            # whose source sits under `foreign_tmp` raises `EXDEV`.
            foreign_tmp = tmp_path / "foreign_tmp"
            foreign_tmp.mkdir()
            out_dir = tmp_path / "out_cross_fs"
            real_replace = os.replace

            def cross_fs_replace(src, dst, *args, **kwargs):
                src_p = Path(os.fspath(src))
                dst_p = Path(os.fspath(dst))
                if (dst_p == out_dir or out_dir in dst_p.parents) and (
                    foreign_tmp in src_p.parents
                    or src_p == foreign_tmp
                    or (out_dir not in src_p.parents and src_p != out_dir)
                ):
                    raise OSError(errno.EXDEV, "Invalid cross-device link")
                return real_replace(src, dst, *args, **kwargs)

            fix["src_paths"]["Anneal.B"].write_text(
                "module\nprelude\npublic import Trusted.A\n-- edited\n",
                encoding="utf-8",
            )
            lean_calls.unlink()
            with (
                mock.patch.dict(os.environ, {"TMPDIR": str(foreign_tmp)}),
                mock.patch.object(tempfile, "tempdir", None),
                mock.patch.object(os, "replace", side_effect=cross_fs_replace),
            ):
                self.assertEqual(tempfile.gettempdir(), str(foreign_tmp))
                m_cross = prebuild_bundled_oleans.prebuild(
                    anneal_root=fix["root"],
                    lean_bin=fix["lean_bin"],
                    lean_exec=fix["lean_bin"],
                    lean_prefix=fix["lean_prefix"],
                    output_dir=out_dir,
                    jobs=2,
                    cache_dir=pr_cache,
                    base_cache_dir=base_cache,
                )
            mods, ins, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(mods, ["B.olean"])
            self.assertEqual(ins, [])
            self.assertEqual(len(m_cross["entries"]), 4)

    def test_module_to_non_module_reused_output_dir_cleans_stale_parts(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            lean_calls = tmp_path / "lean_calls.log"
            modules = [
                ("Trusted.ModFlip", "module\nprelude\npublic import Init.Core\n", ["Init.Core"]),
                ("Anneal.ModLeaf", "module\nprelude\npublic import Trusted.ModFlip\n", ["Trusted.ModFlip"]),
            ]
            fix = self._build_synthetic_dag_fixture(
                tmp_path, modules=modules, lean_calls_log=lean_calls
            )
            reused_out = tmp_path / "reused_out"
            cache_dir = tmp_path / "cache"

            # Fake lean emits `.olean.server` & `.olean.private` iff `isModule`
            # is True, matching real Lean 4 behavior.
            fix["lean_bin"].write_text(
                f"""#!/usr/bin/env python3
import hashlib, json, pathlib, sys
args = sys.argv[1:]
if "--run" in args:
    req = json.loads(pathlib.Path(args[-2]).read_text())
    if req.get("mode") == "resolve-imports":
        res = {{"ok": True, "result": {{"graph": {{"Init.Core": []}}}}}}
    else:
        headers = []
        for mod_name, src in req.get("sources", []):
            is_mod = pathlib.Path(src).read_bytes().lstrip().startswith(b"module")
            headers.append({{
                "module": mod_name,
                "isModule": is_mod,
                "imports": [{{"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}}],
            }})
        res = {{"ok": True, "result": {{"headers": headers}}}}
    pathlib.Path(args[-1]).write_text(json.dumps(res))
    sys.exit(0)
if "-o" in args:
    out = pathlib.Path(args[args.index("-o") + 1])
    out.parent.mkdir(parents=True, exist_ok=True)
    if "--setup" in args:
        setup = json.loads(pathlib.Path(args[args.index("--setup") + 1]).read_text())
        out.write_bytes(b"olean\\x024.35.0\\x00" + setup["name"].encode())
        if setup.get("isModule"):
            out.with_suffix(".olean.server").write_bytes(b"olean\\x024.35.0\\x00srv")
            out.with_suffix(".olean.private").write_bytes(b"olean\\x024.35.0\\x00prv")
    else:
        out.write_bytes(b"olean\\x024.35.0\\x00ins-" + out.name.encode())
    sys.exit(0)
sys.exit(1)
""",
                encoding="utf-8",
            )
            fix["lean_bin"].chmod(stat.S_IRWXU)

            m_mod = prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=reused_out,
                jobs=1,
                cache_dir=cache_dir,
            )
            mod_parts_1 = [
                p["suffix"]
                for p in next(
                    e for e in m_mod["entries"] if e["module"] == "Trusted.ModFlip"
                )["parts"]
            ]
            self.assertEqual(mod_parts_1, ["olean", "olean.server", "olean.private"])
            self.assertTrue((reused_out / "lib/Trusted/ModFlip.olean.server").is_file())

            # Switch to non-`module` in the same `reused_out` & `cache_dir`.
            fix["src_paths"]["Trusted.ModFlip"].write_text(
                "prelude\nimport Init.Core\n", encoding="utf-8"
            )
            m_nonmod = prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=reused_out,
                jobs=1,
                cache_dir=cache_dir,
            )
            mod_parts_2 = [
                p["suffix"]
                for p in next(
                    e for e in m_nonmod["entries"] if e["module"] == "Trusted.ModFlip"
                )["parts"]
            ]
            self.assertEqual(mod_parts_2, ["olean"])
            self.assertFalse((reused_out / "lib/Trusted/ModFlip.olean.server").exists())
            self.assertFalse((reused_out / "lib/Trusted/ModFlip.olean.private").exists())
            self.assertFalse((cache_dir / "lib/Trusted/ModFlip.olean.server").exists())
            self.assertFalse((cache_dir / "lib/Trusted/ModFlip.olean.private").exists())

    def test_cache_pruning_requires_marker_and_preserves_unrelated_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            lean_calls = tmp_path / "lean_calls.log"
            modules = [
                ("Trusted.A", "module\nprelude\npublic import Init.Core\n-- v1\n", ["Init.Core"]),
                ("Anneal.B", "module\nprelude\npublic import Trusted.A\n", ["Trusted.A"]),
            ]
            fix = self._build_synthetic_dag_fixture(
                tmp_path, modules=modules, lean_calls_log=lean_calls
            )
            marker_name = prebuild_bundled_oleans.CACHE_MARKER_FILENAME

            # 1. Pre-existing unmarked directory (simulating a shared dir like
            # `~/.cache` or `/tmp`): neither unrelated files nor stale `.olean*`
            # files are deleted, and the script does NOT adopt/mark the dir
            # even across repeated runs.
            unmarked_cache = tmp_path / "unmarked_shared"
            (unmarked_cache / "nested").mkdir(parents=True)
            (unmarked_cache / "lib/Stale").mkdir(parents=True)
            unmarked_keep = {
                unmarked_cache / "unrelated.txt": b"keep-root",
                unmarked_cache / "nested/keep.dat": b"keep-nested",
                unmarked_cache / "lib/keep.txt": b"keep-lib",
                unmarked_cache / "lib/Stale/Old.olean": b"old-olean",
                unmarked_cache / "lib/Stale/Old.olean.server": b"old-srv",
                unmarked_cache / "lib/Stale/Old.olean.private": b"old-prv",
                unmarked_cache / "TrustedBoundary.olean.server": b"old-ins-srv",
            }
            for p, data in unmarked_keep.items():
                p.write_bytes(data)

            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_unmarked_1",
                jobs=2,
                cache_dir=unmarked_cache,
            )
            self.assertFalse((unmarked_cache / marker_name).exists())
            for p, data in unmarked_keep.items():
                self.assertEqual(p.read_bytes(), data, f"unmarked dir must preserve {p}")

            # Second run after a source edit still must not mark or prune.
            fix["src_paths"]["Trusted.A"].write_text(
                "module\nprelude\npublic import Init.Core\n-- v2\n", encoding="utf-8"
            )
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_unmarked_2",
                jobs=2,
                cache_dir=unmarked_cache,
            )
            self.assertFalse((unmarked_cache / marker_name).exists())
            for p, data in unmarked_keep.items():
                self.assertEqual(p.read_bytes(), data, f"unmarked dir run 2 must preserve {p}")

            # 2. Dedicated cache directory created/populated by the script gets
            # the marker, prunes stale `lib/**/*.olean*` and known inspector
            # `.olean*` artifacts (plus emptied `lib/` subdirs), and NEVER
            # deletes unrelated files or directories outside `lib/`.
            marked_cache = tmp_path / "marked_cache"
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_marked_1",
                jobs=2,
                cache_dir=marked_cache,
            )
            self.assertTrue((marked_cache / marker_name).is_file())

            (marked_cache / "nested").mkdir(parents=True)
            (marked_cache / "nested_empty").mkdir(parents=True)
            (marked_cache / "lib/KeepDir").mkdir(parents=True)
            (marked_cache / "lib/Stale/Deep").mkdir(parents=True)
            marked_keep = {
                marked_cache / "unrelated.txt": b"keep-root",
                marked_cache / "nested/keep.dat": b"keep-nested",
                marked_cache / "nested/Outside.olean": b"outside-lib",
                marked_cache / "Other.olean": b"unknown-root-olean",
                marked_cache / "lib/keep.txt": b"keep-lib",
                marked_cache / "lib/KeepDir/notes.md": b"keep-notes",
                marked_cache / "lib/.olean": b"empty-stem",
            }
            for p, data in marked_keep.items():
                p.write_bytes(data)
            marked_stale = [
                marked_cache / "lib/Stale/Deep/Old.olean",
                marked_cache / "lib/Stale/Deep/Old.olean.server",
                marked_cache / "lib/Stale/Deep/Old.olean.private",
                marked_cache / "lib/KeepDir/Gone.olean",
                marked_cache / "TrustedBoundary.olean.server",
                marked_cache / "SpecPreflight.olean.private",
            ]
            for p in marked_stale:
                p.write_bytes(b"stale")

            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_marked_2",
                jobs=2,
                cache_dir=marked_cache,
            )
            self.assertTrue((marked_cache / marker_name).is_file())
            for p in marked_stale:
                self.assertFalse(p.exists(), f"marked cache must prune stale {p}")
            self.assertFalse((marked_cache / "lib/Stale").exists())
            self.assertTrue((marked_cache / "nested_empty").is_dir())
            self.assertTrue((marked_cache / "lib/KeepDir").is_dir())
            for p, data in marked_keep.items():
                self.assertEqual(p.read_bytes(), data, f"marked cache must preserve {p}")

            # 3. Symlinked marker file is rejected via `O_NOFOLLOW` and must
            # not enable pruning.
            sym_marker_cache = tmp_path / "sym_marker_cache"
            (sym_marker_cache / "lib/Stale").mkdir(parents=True)
            outside_marker = tmp_path / "outside_marker"
            outside_marker.write_bytes(prebuild_bundled_oleans.CACHE_MARKER_CONTENT)
            (sym_marker_cache / marker_name).symlink_to(outside_marker)
            sym_stale = sym_marker_cache / "lib/Stale/Old.olean"
            sym_stale.write_bytes(b"keep-when-symlink-marker")
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_sym_marker",
                jobs=2,
                cache_dir=sym_marker_cache,
            )
            self.assertEqual(sym_stale.read_bytes(), b"keep-when-symlink-marker")

            # 4. CLI `--help` documents the cache marker and bounded pruning.
            help_proc = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(Path(prebuild_bundled_oleans.__file__)),
                    "--help",
                ],
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertIn(marker_name, help_proc.stdout)
            self.assertIn("lib/**/*.olean*", help_proc.stdout)

    def test_load_trusted_boundary_submodules_and_parse_imports_parity(self):
        # 1. `parse_trusted_boundary_imports` parity with Rust `stage.rs`:
        # comments, nested block comments, `module`/`prelude`, `public`/`meta`/
        # `import all`, non-`TrustedBoundary.` filtering, and header cutoff.
        raw = (
            b"-- import TrustedBoundary.CommentedOut\n"
            b"/- outer /- import TrustedBoundary.NestedComment -/ still -/\n"
            b"module\n"
            b"prelude\n"
            b"import Lean\n"
            b"import Anneal.Audit.TrustedBoundary.Ignored\n"
            b"public import TrustedBoundary.Types--eol\n"
            b"meta import all TrustedBoundary.KernelAudit\n"
            b"public meta import/-inline-/all TrustedBoundary.Preflight\n"
            b"import all TrustedBoundary.Types\n"
            b"open Lean\n"
            b"import TrustedBoundary.AfterHeaderIgnored\n"
        )
        self.assertEqual(
            prebuild_bundled_oleans.parse_trusted_boundary_imports(raw),
            [
                "TrustedBoundary.KernelAudit",
                "TrustedBoundary.Preflight",
                "TrustedBoundary.Types",
            ],
        )

        # 2. Live repo parity: every canonical submodule only imports earlier
        # submodules, and root `TrustedBoundary.lean` imports all of them.
        live_root = Path(prebuild_bundled_oleans.__file__).resolve().parent.parent
        live_subs = prebuild_bundled_oleans.load_trusted_boundary_submodule_sources(live_root)
        self.assertGreaterEqual(len(live_subs), 6)
        seen_mods: set[str] = set()
        for mod_name, path in live_subs:
            deps = prebuild_bundled_oleans.parse_trusted_boundary_imports(path.read_bytes())
            for dep in deps:
                self.assertIn(
                    dep,
                    seen_mods,
                    f"{mod_name} imports {dep} before its topological position",
                )
            seen_mods.add(mod_name)
        root_deps = set(
            prebuild_bundled_oleans.parse_trusted_boundary_imports(
                (live_root / "trusted/audit/TrustedBoundary.lean").read_bytes()
            )
        )
        self.assertEqual(root_deps, seen_mods)

        # 3. `load_trusted_boundary_submodule_sources` positive + fail-closed.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            (root / "trusted/cargo-anneal/src").mkdir(parents=True)
            (root / "trusted/audit/TrustedBoundary").mkdir(parents=True)
            # Absent `trusted_bundle.rs` -> empty list.
            self.assertEqual(
                prebuild_bundled_oleans.load_trusted_boundary_submodule_sources(root), []
            )
            tb_rs = root / "trusted/cargo-anneal/src/trusted_bundle.rs"
            # Missing const -> empty list.
            tb_rs.write_text("pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[];\n", encoding="utf-8")
            self.assertEqual(
                prebuild_bundled_oleans.load_trusted_boundary_submodule_sources(root), []
            )
            # Unterminated const -> RuntimeError.
            tb_rs.write_text(
                'pub const TRUSTED_BOUNDARY_SUBMODULES: &[&str] = &[\n'
                '    "trusted/audit/TrustedBoundary/Types.lean",\n',
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, "unterminated TRUSTED_BOUNDARY_SUBMODULES"):
                prebuild_bundled_oleans.load_trusted_boundary_submodule_sources(root)
            # Missing submodule file -> RuntimeError.
            tb_rs.write_text(
                'pub const TRUSTED_BOUNDARY_SUBMODULES: &[&str] = &[\n'
                '    "trusted/audit/TrustedBoundary/Types.lean",\n'
                "];\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, "missing or symlinked inspector submodule"):
                prebuild_bundled_oleans.load_trusted_boundary_submodule_sources(root)
            # Symlinked submodule file -> RuntimeError.
            outside = Path(tmp) / "outside.lean"
            outside.write_text("-- outside\n", encoding="utf-8")
            types_path = root / "trusted/audit/TrustedBoundary/Types.lean"
            types_path.symlink_to(outside)
            with self.assertRaisesRegex(RuntimeError, "missing or symlinked inspector submodule"):
                prebuild_bundled_oleans.load_trusted_boundary_submodule_sources(root)
            # Regular submodule file -> succeeds.
            types_path.unlink()
            types_path.write_text("-- types\n", encoding="utf-8")
            self.assertEqual(
                prebuild_bundled_oleans.load_trusted_boundary_submodule_sources(root),
                [("TrustedBoundary.Types", types_path)],
            )

    def test_load_trusted_module_sources_reads_and_validates_candidate_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            (root / "trusted/cargo-anneal/src").mkdir(parents=True)
            (root / "trusted/lean/Trusted").mkdir(parents=True)
            (root / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
                'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[\n'
                '    "trusted/lean/Trusted.lean",\n'
                "];\n",
                encoding="utf-8",
            )
            (root / "trusted/lean/Trusted.lean").write_text("-- vetted\n", encoding="utf-8")
            mir_ast = root / "trusted/lean/Trusted/MirAst.lean"
            mir_ast.write_text("-- anneal-trust-tier: candidate:mir_ast\n", encoding="utf-8")
            cm = root / "trusted/lean/candidate-manifest.json"
            cm.write_text(
                json.dumps({"schema_version": 1, "modules": ["trusted/lean/Trusted/MirAst.lean"]}),
                encoding="utf-8",
            )
            mods = prebuild_bundled_oleans.load_trusted_module_sources(root)
            self.assertEqual(sorted(mods.keys()), ["Trusted", "Trusted.MirAst"])

            # Invalid Vetted path fails closed.
            cm.write_text(
                json.dumps({"schema_version": 1, "modules": ["trusted/lean/Trusted/Vetted/X.lean"]}),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, "invalid candidate Lean path"):
                prebuild_bundled_oleans.load_trusted_module_sources(root)

            # Symlinked candidate manifest fails closed.
            outside = Path(tmp) / "outside.json"
            outside.write_text(
                json.dumps({"schema_version": 1, "modules": ["trusted/lean/Trusted/MirAst.lean"]}),
                encoding="utf-8",
            )
            cm.unlink()
            cm.symlink_to(outside)
            with self.assertRaisesRegex(RuntimeError, "symlinked candidate manifest"):
                prebuild_bundled_oleans.load_trusted_module_sources(root)

    def test_inspector_import_edge_schema_and_unlisted_or_cyclic_edges_rejected(self):
        sha = "a" * 64
        base_entry = {
            "kind": "inspector",
            "module": "TrustedBoundary.Preflight",
            "lean_sha256": sha,
            "sysroot_manifest_sha256": sha,
            "source_sha256": sha,
            "is_module": False,
            "flags": list(prebuild_bundled_oleans.CANONICAL_COMPILE_FLAGS),
            "imports": [
                {
                    "module": "TrustedBoundary.Types",
                    "is_exported": True,
                    "import_all": False,
                    "is_meta": False,
                    "part_sha256s": [sha],
                    "transitive_sha256": sha,
                }
            ],
            "parts": [
                {
                    "suffix": "olean",
                    "path": "TrustedBoundary/Preflight.olean",
                    "sha256": sha,
                }
            ],
        }
        self.assertIsNotNone(
            prebuild_bundled_oleans._validate_manifest_entry_schema(
                base_entry, lean_sha256=sha, sysroot_manifest_sha256=sha
            )
        )

        # Negative schema cases on inspector import edges.
        bad_edges = [
            # Missing key
            {k: v for k, v in base_entry["imports"][0].items() if k != "transitive_sha256"},
            # Extra key
            {**base_entry["imports"][0], "extra": True},
            # Empty module name
            {**base_entry["imports"][0], "module": ""},
            # Non-bool flags
            {**base_entry["imports"][0], "is_exported": 1},
            {**base_entry["imports"][0], "import_all": "no"},
            {**base_entry["imports"][0], "is_meta": None},
            # Empty or malformed `part_sha256s`
            {**base_entry["imports"][0], "part_sha256s": []},
            {**base_entry["imports"][0], "part_sha256s": ["not-a-sha"]},
            # Malformed `transitive_sha256`
            {**base_entry["imports"][0], "transitive_sha256": "zz" * 32},
        ]
        for bad_edge in bad_edges:
            mutated = dict(base_entry, imports=[bad_edge])
            self.assertIsNone(
                prebuild_bundled_oleans._validate_manifest_entry_schema(
                    mutated, lean_sha256=sha, sysroot_manifest_sha256=sha
                ),
                f"expected malformed inspector edge to be rejected: {bad_edge}",
            )

        # Unknown and cyclic submodule edges fail closed during `prebuild`.
        for label, subs in (
            (
                "unknown",
                [("Types", "import TrustedBoundary.Unknown\n")],
            ),
            (
                "cyclic",
                [
                    ("Types", "import TrustedBoundary.Preflight\n"),
                    ("Preflight", "import TrustedBoundary.Types\n"),
                ],
            ),
        ):
            with tempfile.TemporaryDirectory() as tmp:
                tmp_path = Path(tmp)
                fix = self._build_synthetic_dag_fixture(
                    tmp_path,
                    modules=[
                        ("Trusted.A", "module\nprelude\npublic import Init.Core\n", ["Init.Core"]),
                        ("Anneal.B", "module\nprelude\npublic import Trusted.A\n", ["Trusted.A"]),
                    ],
                    lean_calls_log=tmp_path / "calls.log",
                    inspector_submodules=subs,
                )
                with self.assertRaisesRegex(
                    RuntimeError, "imports uncompiled or unlisted submodule"
                ):
                    prebuild_bundled_oleans.prebuild(
                        anneal_root=fix["root"],
                        lean_bin=fix["lean_bin"],
                        lean_exec=fix["lean_bin"],
                        lean_prefix=fix["lean_prefix"],
                        output_dir=tmp_path / f"out_{label}",
                        jobs=1,
                    )

    def test_verify_and_promote_full_cache_inspector_merkle_dag(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            lean_calls = tmp_path / "lean_calls.log"
            fix = self._build_synthetic_dag_fixture(
                tmp_path,
                modules=[
                    ("Trusted.A", "module\nprelude\npublic import Init.Core\n", ["Init.Core"]),
                    ("Anneal.B", "module\nprelude\npublic import Trusted.A\n", ["Trusted.A"]),
                ],
                lean_calls_log=lean_calls,
                inspector_submodules=[
                    ("Types", "-- types v1\n"),
                    ("Preflight", "import TrustedBoundary.Types\n-- preflight v1\n"),
                    ("Sibling", "-- sibling v1\n"),
                ],
            )
            cache_dir = tmp_path / "cache"
            manifest = prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_cold",
                jobs=2,
                cache_dir=cache_dir,
            )
            ins_by_mod = {
                e["module"]: e for e in manifest["entries"] if e["kind"] == "inspector"
            }
            self.assertEqual(
                set(ins_by_mod.keys()),
                {
                    "TrustedBoundary.Types",
                    "TrustedBoundary.Preflight",
                    "TrustedBoundary.Sibling",
                    "TrustedBoundary",
                    "SpecPreflight",
                },
            )
            self.assertEqual(
                [imp["module"] for imp in ins_by_mod["TrustedBoundary.Preflight"]["imports"]],
                ["TrustedBoundary.Types"],
            )

            # 1. Valid whole-bundle restore succeeds with zero Lean invocations.
            lean_calls.unlink()
            out_warm = tmp_path / "out_warm"
            restored = prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=out_warm,
                jobs=2,
                cache_dir=cache_dir,
            )
            self.assertEqual(restored, manifest)
            self.assertEqual(self._parse_lean_invocations(lean_calls), ([], [], 0))
            self.assertTrue((out_warm / "TrustedBoundary/Types.olean").is_file())
            self.assertTrue((out_warm / "TrustedBoundary/Preflight.olean").is_file())
            self.assertTrue((out_warm / "TrustedBoundary/Sibling.olean").is_file())
            self.assertTrue((out_warm / "TrustedBoundary.olean").is_file())

            # Call `_try_restore_from_cache` directly on mutated cache copies.
            lean_sha = prebuild_bundled_oleans.sha256_file(fix["lean_bin"])
            sysroot_sha, path_shas = prebuild_bundled_oleans.compute_sysroot_manifest(
                fix["lean_prefix"] / "lib/lean", jobs=1
            )
            found_lock = json.loads(
                (fix["root"] / "trusted/lean/foundation-lock.json").read_text(encoding="utf-8")
            )
            inspector_sources = prebuild_bundled_oleans.load_inspector_sources(fix["root"])
            bundled_sources = {
                **prebuild_bundled_oleans.load_trusted_module_sources(fix["root"]),
                **prebuild_bundled_oleans.load_theory_module_sources(fix["root"]),
            }

            def try_restore(cand_dir: Path, name: str):
                return prebuild_bundled_oleans._try_restore_from_cache(
                    cand_dir,
                    tmp_path / f"restore_{name}",
                    lean_sha256=lean_sha,
                    lean_exec_sha256=lean_sha,
                    sysroot_manifest_sha256=sysroot_sha,
                    lean_lib_dir=fix["lean_prefix"] / "lib/lean",
                    foundation_graph=found_lock["graph"],
                    foundation_mods=set(found_lock["modules"].keys()),
                    path_shas=path_shas,
                    inspector_sources=inspector_sources,
                    bundled_sources=bundled_sources,
                )

            # Positive direct restore check.
            self.assertIsNotNone(try_restore(cache_dir, "ok"))

            # 2. Tampered submodule `.olean` bytes rejected.
            c_tampered = tmp_path / "c_tampered"
            shutil.copytree(cache_dir, c_tampered)
            (c_tampered / "TrustedBoundary/Types.olean").write_bytes(b"olean\x02tampered")
            self.assertIsNone(try_restore(c_tampered, "tampered"))

            # 3. Missing submodule `.olean` file rejected.
            c_missing_file = tmp_path / "c_missing_file"
            shutil.copytree(cache_dir, c_missing_file)
            (c_missing_file / "TrustedBoundary/Preflight.olean").unlink()
            self.assertIsNone(try_restore(c_missing_file, "missing_file"))

            # 4. Missing submodule entry in manifest rejected.
            c_missing_entry = tmp_path / "c_missing_entry"
            shutil.copytree(cache_dir, c_missing_entry)
            m_drop = json.loads((c_missing_entry / "manifest.json").read_text(encoding="utf-8"))
            m_drop["entries"] = [
                e for e in m_drop["entries"] if e["module"] != "TrustedBoundary.Sibling"
            ]
            (c_missing_entry / "manifest.json").write_text(json.dumps(m_drop), encoding="utf-8")
            self.assertIsNone(try_restore(c_missing_entry, "missing_entry"))

            # 5. Mismatched transitive hash on inspector import edge rejected.
            c_bad_trans = tmp_path / "c_bad_trans"
            shutil.copytree(cache_dir, c_bad_trans)
            m_trans = json.loads((c_bad_trans / "manifest.json").read_text(encoding="utf-8"))
            for e in m_trans["entries"]:
                if e["module"] == "TrustedBoundary.Preflight":
                    e["imports"][0]["transitive_sha256"] = "0" * 64
            (c_bad_trans / "manifest.json").write_text(json.dumps(m_trans), encoding="utf-8")
            self.assertIsNone(try_restore(c_bad_trans, "bad_trans"))

            # 6. Unlisted extra inspector entry in manifest rejected.
            c_extra_entry = tmp_path / "c_extra_entry"
            shutil.copytree(cache_dir, c_extra_entry)
            m_extra = json.loads((c_extra_entry / "manifest.json").read_text(encoding="utf-8"))
            extra_e = json.loads(json.dumps(ins_by_mod["TrustedBoundary.Sibling"]))
            extra_e["module"] = "TrustedBoundary.Shadow"
            extra_e["parts"][0]["path"] = "TrustedBoundary/Shadow.olean"
            (c_extra_entry / "TrustedBoundary/Shadow.olean").write_bytes(
                (c_extra_entry / "TrustedBoundary/Sibling.olean").read_bytes()
            )
            m_extra["entries"].append(extra_e)
            (c_extra_entry / "manifest.json").write_text(json.dumps(m_extra), encoding="utf-8")
            self.assertIsNone(try_restore(c_extra_entry, "extra_entry"))

            # 7. Unlisted extra `.olean` in marked cache's `TrustedBoundary/`
            # forces `_cache_is_exact_match` to fail closed (return False).
            c_extra_file = tmp_path / "c_extra_file"
            shutil.copytree(cache_dir, c_extra_file)
            self.assertTrue(
                prebuild_bundled_oleans._cache_is_exact_match(
                    c_extra_file, manifest, lean_exec_sha256=lean_sha
                )
            )
            (c_extra_file / "TrustedBoundary/Shadow.olean").write_bytes(b"olean\x02shadow")
            self.assertFalse(
                prebuild_bundled_oleans._cache_is_exact_match(
                    c_extra_file, manifest, lean_exec_sha256=lean_sha
                )
            )

    def test_incremental_inspector_submodule_restore_and_merkle_invalidation(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            lean_calls = tmp_path / "lean_calls.log"
            fix = self._build_synthetic_dag_fixture(
                tmp_path,
                modules=[
                    ("Trusted.A", "module\nprelude\npublic import Init.Core\n", ["Init.Core"]),
                    ("Anneal.B", "module\nprelude\npublic import Trusted.A\n", ["Trusted.A"]),
                ],
                lean_calls_log=lean_calls,
                inspector_submodules=[
                    ("Types", "-- types v1\n"),
                    ("Preflight", "import TrustedBoundary.Types\n-- preflight v1\n"),
                    ("Sibling", "-- sibling v1\n"),
                ],
            )
            cache_dir = tmp_path / "cache"
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_1",
                jobs=2,
                cache_dir=cache_dir,
            )

            # 1. Edit `Preflight`: `Types`, `Sibling`, and `SpecPreflight`
            # restore from cache; only `Preflight` and root rebuild.
            lean_calls.unlink()
            fix["src_paths"]["TrustedBoundary.Preflight"].write_text(
                "import TrustedBoundary.Types\n-- preflight v2\n", encoding="utf-8"
            )
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_2",
                jobs=2,
                cache_dir=cache_dir,
            )
            compiled_mods_2, compiled_ins_2, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(compiled_mods_2, [])
            self.assertEqual(compiled_ins_2, ["Preflight.olean", "TrustedBoundary.olean"])

            # 2. Edit upstream `Types`: `Types`, `Preflight`, and root
            # rebuild; unrelated `Sibling` and `SpecPreflight` restore.
            lean_calls.unlink()
            fix["src_paths"]["TrustedBoundary.Types"].write_text(
                "-- types v2\n", encoding="utf-8"
            )
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_3",
                jobs=2,
                cache_dir=cache_dir,
            )
            compiled_mods_3, compiled_ins_3, _ = self._parse_lean_invocations(lean_calls)
            self.assertEqual(compiled_mods_3, [])
            self.assertEqual(
                compiled_ins_3,
                ["Types.olean", "Preflight.olean", "TrustedBoundary.olean"],
            )

            # 3. Direct unit check of `_try_restore_inspector_from_caches`:
            # mismatched `expected_imports` misses; exact match restores.
            lean_sha = prebuild_bundled_oleans.sha256_file(fix["lean_bin"])
            sysroot_sha, _ = prebuild_bundled_oleans.compute_sysroot_manifest(
                fix["lean_prefix"] / "lib/lean", jobs=1
            )
            cand = prebuild_bundled_oleans._load_validated_cache(
                cache_dir,
                lean_sha256=lean_sha,
                lean_exec_sha256=lean_sha,
                sysroot_manifest_sha256=sysroot_sha,
            )
            self.assertIsNotNone(cand)
            preflight_bytes = fix["src_paths"]["TrustedBoundary.Preflight"].read_bytes()
            good_imports = cand.inspectors["TrustedBoundary.Preflight"]["imports"]
            bad_imports = [dict(good_imports[0], transitive_sha256="f" * 64)]
            self.assertIsNone(
                prebuild_bundled_oleans._try_restore_inspector_from_caches(
                    "TrustedBoundary.Preflight",
                    preflight_bytes,
                    bad_imports,
                    [cand],
                    tmp_path / "direct_miss",
                    tmp_path / "stage_miss",
                )
            )
            hit = prebuild_bundled_oleans._try_restore_inspector_from_caches(
                "TrustedBoundary.Preflight",
                preflight_bytes,
                good_imports,
                [cand],
                tmp_path / "direct_hit",
                tmp_path / "stage_hit",
            )
            self.assertIsNotNone(hit)
            self.assertTrue((tmp_path / "direct_hit/TrustedBoundary/Preflight.olean").is_file())

    def test_trusted_boundary_cache_pruning_removes_stale_and_preserves_canonical(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            lean_calls = tmp_path / "lean_calls.log"
            fix = self._build_synthetic_dag_fixture(
                tmp_path,
                modules=[
                    ("Trusted.A", "module\nprelude\npublic import Init.Core\n", ["Init.Core"]),
                    ("Anneal.B", "module\nprelude\npublic import Trusted.A\n", ["Trusted.A"]),
                ],
                lean_calls_log=lean_calls,
                inspector_submodules=[
                    ("Types", "-- types v1\n"),
                    ("Preflight", "import TrustedBoundary.Types\n-- preflight v1\n"),
                ],
            )
            cache_dir = tmp_path / "marked_tb_cache"
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_1",
                jobs=2,
                cache_dir=cache_dir,
            )

            # Seed stale `.olean*` files, subdir, and unrelated non-`.olean`.
            (cache_dir / "TrustedBoundary/OldSub").mkdir(parents=True)
            stale_files = [
                cache_dir / "TrustedBoundary/Stale.olean",
                cache_dir / "TrustedBoundary/Types.olean.server",
                cache_dir / "TrustedBoundary/OldSub/Dead.olean.private",
            ]
            for p in stale_files:
                p.write_bytes(b"stale")
            keep_file = cache_dir / "TrustedBoundary/keep.txt"
            keep_file.write_bytes(b"unrelated-keep")

            # Re-run `prebuild`: stale `TrustedBoundary/` entries are pruned,
            # while canonical submodule `.olean`s and unrelated files stay.
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out_2",
                jobs=2,
                cache_dir=cache_dir,
            )
            for p in stale_files:
                self.assertFalse(p.exists(), f"stale TrustedBoundary file was not pruned: {p}")
            self.assertFalse((cache_dir / "TrustedBoundary/OldSub").exists())
            self.assertTrue((cache_dir / "TrustedBoundary/Types.olean").is_file())
            self.assertTrue((cache_dir / "TrustedBoundary/Preflight.olean").is_file())
            self.assertEqual(keep_file.read_bytes(), b"unrelated-keep")

            # Remove `keep.txt` and rebuild against a repo with zero
            # submodules: stale `.olean`s and empty `TrustedBoundary/` prune.
            keep_file.unlink()
            fix_no_sub = self._build_synthetic_dag_fixture(
                tmp_path / "no_sub_repo",
                modules=[
                    ("Trusted.A", "module\nprelude\npublic import Init.Core\n", ["Init.Core"]),
                    ("Anneal.B", "module\nprelude\npublic import Trusted.A\n", ["Trusted.A"]),
                ],
                lean_calls_log=tmp_path / "calls_no_sub.log",
            )
            prebuild_bundled_oleans.prebuild(
                anneal_root=fix_no_sub["root"],
                lean_bin=fix_no_sub["lean_bin"],
                lean_exec=fix_no_sub["lean_bin"],
                lean_prefix=fix_no_sub["lean_prefix"],
                output_dir=tmp_path / "out_3",
                jobs=2,
                cache_dir=cache_dir,
            )
            self.assertFalse((cache_dir / "TrustedBoundary").exists())

    def test_theory_modules_use_warning_as_error_while_trusted_and_inspectors_omit_it(
        self,
    ):
        self.assertEqual(
            prebuild_bundled_oleans.canonical_compile_flags_for(
                "inspector", "TrustedBoundary"
            ),
            list(prebuild_bundled_oleans.CANONICAL_COMPILE_FLAGS),
        )
        self.assertEqual(
            prebuild_bundled_oleans.canonical_compile_flags_for(
                "module", "Trusted.MirSemantics"
            ),
            list(prebuild_bundled_oleans.CANONICAL_COMPILE_FLAGS),
        )
        self.assertEqual(
            prebuild_bundled_oleans.canonical_compile_flags_for(
                "module", "Anneal.MirWp"
            ),
            [*prebuild_bundled_oleans.CANONICAL_COMPILE_FLAGS, "-DwarningAsError=true"],
        )

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            calls_log = tmp_path / "lean_calls.log"
            fix = self._build_synthetic_dag_fixture(
                tmp_path / "repo",
                modules=[
                    ("Trusted.A", "module\nprelude\npublic import Init.Core\n", ["Init.Core"]),
                    ("Anneal.B", "module\nprelude\npublic import Trusted.A\n", ["Trusted.A"]),
                ],
                lean_calls_log=calls_log,
            )
            manifest = prebuild_bundled_oleans.prebuild(
                anneal_root=fix["root"],
                lean_bin=fix["lean_bin"],
                lean_exec=fix["lean_bin"],
                lean_prefix=fix["lean_prefix"],
                output_dir=tmp_path / "out",
                jobs=2,
            )
            by_key = {(e["kind"], e["module"]): e for e in manifest["entries"]}
            self.assertNotIn(
                "-DwarningAsError=true",
                by_key[("inspector", "TrustedBoundary")]["flags"],
            )
            self.assertNotIn(
                "-DwarningAsError=true",
                by_key[("module", "Trusted.A")]["flags"],
            )
            self.assertIn(
                "-DwarningAsError=true",
                by_key[("module", "Anneal.B")]["flags"],
            )

            # Schema validation rejects an Anneal.* entry missing
            # `-DwarningAsError=true` and rejects a Trusted.* entry carrying
            # `-DwarningAsError=true`.
            lean_sha = by_key[("module", "Anneal.B")]["lean_sha256"]
            sys_sha = by_key[("module", "Anneal.B")]["sysroot_manifest_sha256"]
            stale_theory = dict(
                by_key[("module", "Anneal.B")],
                flags=list(prebuild_bundled_oleans.CANONICAL_COMPILE_FLAGS),
            )
            self.assertIsNone(
                prebuild_bundled_oleans._validate_manifest_entry_schema(
                    stale_theory,
                    lean_sha256=lean_sha,
                    sysroot_manifest_sha256=sys_sha,
                )
            )
            bad_trusted = dict(
                by_key[("module", "Trusted.A")],
                flags=list(prebuild_bundled_oleans.CANONICAL_THEORY_COMPILE_FLAGS),
            )
            self.assertIsNone(
                prebuild_bundled_oleans._validate_manifest_entry_schema(
                    bad_trusted,
                    lean_sha256=lean_sha,
                    sysroot_manifest_sha256=sys_sha,
                )
            )


if __name__ == "__main__":
    unittest.main()
