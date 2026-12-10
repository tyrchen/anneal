#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Hermetic unit tests and live drift checks for the Semantics Profile Card."""

from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

CI_DIR = Path(__file__).resolve().parent
REPO_ROOT = CI_DIR.parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import generate_semantics_profile_card as gspc  # noqa: E402


def _write_synthetic_repo(root: Path) -> None:
    """Create a minimal valid Anneal tree exercising every card input."""
    (root / "trusted/audit").mkdir(parents=True)
    (root / "trusted/cargo-anneal/src").mkdir(parents=True)
    (root / "trusted/lean/Trusted/MirAst").mkdir(parents=True)
    (root / "trusted/correspondence/Trusted/Correspondence").mkdir(parents=True)
    (root / "correspondence/Anneal/MirCorrespondence").mkdir(parents=True)
    (root / "vendor/lean-miri").mkdir(parents=True)
    (root / "vendor/minirust").mkdir(parents=True)
    (root / "ci").mkdir(parents=True)

    sysroot_sha = "a" * 64
    (root / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
        f'pub const LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256: &str = "{sysroot_sha}";\n'
        'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[\n'
        '    "trusted/lean/lean-toolchain",\n'
        "];\n"
        'pub const CORRESPONDENCE_ADAPTER_PATHS: &[&str] = &[\n'
        '    "trusted/correspondence/Trusted/Correspondence.lean",\n'
        '    "trusted/correspondence/Trusted/Correspondence/State.lean",\n'
        "];\n"
        'pub const CORRESPONDENCE_PROOF_PATHS: &[&str] = &[\n'
        '    "correspondence/Anneal/MiniRustProof.lean",\n'
        '    "correspondence/Anneal/MirCorrespondence/ProfileV2C3AndBundles.lean",\n'
        '    "correspondence/Anneal/MirCorrespondence/ProfileV2EdgeWitnesses.lean",\n'
        '    "correspondence/Anneal/MirCorrespondence/ProfileV2RefMachine.lean",\n'
        "];\n",
        encoding="utf-8",
    )
    (root / "trusted/lean/candidate-manifest.json").write_text(
        json.dumps(
            {
                "schema_version": 1,
                "modules": [
                    "trusted/lean/Trusted/MirAst/Rvalues.lean",
                    "trusted/lean/Trusted/MirAst/Statements.lean",
                    "trusted/lean/Trusted/MirAst/Terminators.lean",
                    "trusted/lean/Trusted/MirAst/Types.lean",
                    "trusted/lean/Trusted/MirModel.lean",
                ],
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    (root / "trusted/lean/lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
    (root / "trusted/lean/Trusted/MirModel.lean").write_text(
        "inductive FaultKind where\n  | undefined\n  | unsupported\n\n"
        "inductive AllocByte where\n  | uninit\n  | init\n",
        encoding="utf-8",
    )
    (root / "trusted/lean/Trusted/MirAst/Types.lean").write_text(
        "inductive IntWidth where\n  | i8 | i16 | i32 | i64 | i128 | isize\n\n"
        "inductive MirTy where\n  | bool\n  | int\n  | unit\n",
        encoding="utf-8",
    )
    (root / "trusted/lean/Trusted/MirAst/Rvalues.lean").write_text(
        "inductive BinOp where\n  | add\n\n"
        "inductive CastKind where\n  | intToInt\n\n"
        "inductive UnOp where\n  | not\n\n"
        "inductive Rvalue where\n  | use\n",
        encoding="utf-8",
    )
    (root / "trusted/lean/Trusted/MirAst/Statements.lean").write_text(
        "inductive StatementKind where\n  | assign\n  | nop\n",
        encoding="utf-8",
    )
    (root / "trusted/lean/Trusted/MirAst/Terminators.lean").write_text(
        "inductive AssertKind where\n  | divByZero\n\n"
        "inductive CoreCallOp where\n  | sliceLen\n\n"
        "inductive TerminatorKind where\n  | return_\n",
        encoding="utf-8",
    )
    (root / "trusted/correspondence/Trusted/Correspondence.lean").write_text(
        "def CorrespondenceClaim : Prop := True\n"
        "def FaultEquivalenceClaim : Prop := True\n",
        encoding="utf-8",
    )
    (root / "trusted/audit/TrustedBoundary.lean").write_text(
        "def verifyCorrespondenceClaims (env : Environment)\n"
        "    (corrLocals : Std.HashMap Name ConstantInfo) : IO Unit := do\n"
        "  requireCorrClaimProof env corrLocals\n"
        "    `Trusted.Correspondence.CorrespondenceClaim\n"
        "    `Anneal.MirCorrespondenceProof.correspondence_claim_holds\n"
        "    [`Trusted.Correspondence.encodeProg]\n"
        "  for (claimName, proofName, reqConsts) in [\n"
        "      (`Trusted.Correspondence.FaultEquivalenceClaim,\n"
        "        `Anneal.MirCorrespondenceProof.fault_equivalence_claim_holds,\n"
        "        [`Trusted.Correspondence.encodeProg])] do\n"
        "    requireCorrClaimProof env corrLocals claimName proofName reqConsts\n",
        encoding="utf-8",
    )
    (root / "trusted/correspondence/Trusted/Correspondence/State.lean").write_text(
        "noncomputable def mkRefMiriFrame : Unit := { extra := { borrowTracker := none } }\n"
        "noncomputable def mkRefMiriCallFrame : Unit := { extra := { borrowTracker := none } }\n"
        "noncomputable def mkRefMiriStackState : Unit := { machine := { borrowTracker := none } }\n"
        "noncomputable def mkRefMiriState : Unit := mkRefMiriStackState\n",
        encoding="utf-8",
    )
    (root / "correspondence/Anneal/MiniRustProof.lean").write_text(
        "theorem minirust_forward_sim_holds : True := trivial\n"
        "theorem minirust_bi_fault_equiv_holds : True := trivial\n"
        "theorem minirust_spec_anchors_count : specAnchors.length = 58 := rfl\n"
        "theorem witness_arith_holds : True := trivial\n",
        encoding="utf-8",
    )
    (root / "correspondence/Anneal/MirCorrespondence/ProfileV2EdgeWitnesses.lean").write_text(
        "\n".join(
            f"theorem {t} : True := trivial"
            for t in (gspc.REQUIRED_EDGE_SEPARATIONS + gspc.REQUIRED_NON_EQUIV_THEOREMS)
        )
        + "\n",
        encoding="utf-8",
    )
    (root / "correspondence/Anneal/MirCorrespondence/ProfileV2C3AndBundles.lean").write_text(
        "\n".join(f"theorem {t} : True := trivial" for t in gspc.REQUIRED_V2_BUNDLE_THEOREMS) + "\n",
        encoding="utf-8",
    )
    (root / "correspondence/Anneal/MirCorrespondence/ProfileV2RefMachine.lean").write_text(
        "noncomputable def mkRefMiriFrameV2 : Unit := { mkRefMiriFrame with returnContinuation := .stop true }\n"
        "noncomputable def initRefStateV2 : Unit := let frame := mkRefMiriFrameV2; mkRefMiriState frame\n",
        encoding="utf-8",
    )
    (root / "vendor/lean-miri/UPSTREAM_PIN.json").write_text(
        json.dumps(
            {
                "repository": "https://github.com/proofs-rs/lean-miri.git",
                "commit": "c" * 40,
                "upstream_lean_toolchain": "leanprover/lean4:v4.35.0",
                "build_lean_toolchain": "leanprover/lean4:v4.35.0",
                "execution_machine_closure": [{"module": "Miri.ABI.Size", "path": "Miri/ABI/Size.lean"}],
                "patched_files": [
                    {"path": "Miri/Test.lean", "upstream_sha256": "1" * 64, "patched_sha256": "2" * 64}
                ],
            }
        ),
        encoding="utf-8",
    )
    (root / "vendor/minirust/UPSTREAM_PIN.json").write_text(
        json.dumps(
            {
                "upstream_repo": "https://github.com/minirust/minirust",
                "commit": "d" * 40,
                "commit_date": "2026-07-27T07:10:24Z",
                "tarball_sha256": "3" * 64,
                "manifest_sha256": "4" * 64,
                "file_count": 30,
            }
        ),
        encoding="utf-8",
    )
    (root / "ci/miri_oracle_pin.json").write_text(
        json.dumps(
            {
                "upstream_repo": "rust-lang/miri",
                "miri_commit": "e" * 40,
                "rustc_toolchain_channel": "nightly-2026-05-31",
                "rustc_commit": "f" * 40,
                "target": "x86_64-unknown-linux-gnu",
                "expected_file_count": 512,
                "expected_unit_count": 571,
                "max_unsound_accepts": 0,
                "min_caught_ub": 6,
                "tier_b_min_counts": {
                    "mir_ub_caught": 13,
                    "rust_ub_caught": 17,
                    "rust_ub_fail_closed": 13,
                },
            }
        ),
        encoding="utf-8",
    )


class TestGenerateSemanticsProfileCard(unittest.TestCase):
    def test_live_repo_collection_and_rendering_deterministic(self) -> None:
        # Exercise extraction, canonical hashing, and rendering on the live
        # repository without coupling `ci-core`'s repo-wide `ci-tests` discovery
        # to `PROFILE_CARD.md`; drift enforcement runs in the required,
        # path-filtered `semantics-profile-card-sync` check (`ci/checks.toml`).
        hash_out1 = io.StringIO()
        with contextlib.redirect_stdout(hash_out1):
            self.assertEqual(gspc.main(["--repo-root", str(REPO_ROOT), "--print-hash"]), 0)
        digest1 = hash_out1.getvalue().strip()
        self.assertRegex(digest1, r"^[0-9a-f]{64}$")

        json_out = io.StringIO()
        with contextlib.redirect_stdout(json_out):
            self.assertEqual(gspc.main(["--repo-root", str(REPO_ROOT), "--json"]), 0)
        parsed = json.loads(json_out.getvalue())
        self.assertEqual(parsed["schema"], gspc.SCHEMA_ID)
        self.assertEqual(parsed["content_sha256"], digest1)
        self.assertRegex(parsed["source_closure_sha256"], r"^[0-9a-f]{64}$")
        self.assertRegex(
            parsed["payload"]["rendered_card_template_sha256"], r"^[0-9a-f]{64}$"
        )
        self.assertEqual(
            parsed["payload"]["profiles"]["mir-profile-v2"]["conservative_edge_witness_count"],
            3,
        )

        rendered = gspc.render_profile_card_markdown(parsed)
        self.assertIn(f"| Canonical Content Hash (`SHA-256`) | `{digest1}` |", rendered)
        self.assertIn(f"Canonical-Content-SHA256:\n       {digest1}", rendered)
        self.assertIn("no Tree Borrows", rendered)
        self.assertIn("conservative_edge1_zero_offset_oob_separation", rendered)
        self.assertIn("**kernel-replayed (unlocked statements):**", rendered)
        self.assertNotIn("=None", rendered)
        for k, v in parsed["payload"]["pins"]["miri_ub_oracle"]["tier_b_min_counts"].items():
            self.assertIn(f"`{k}={v}`", rendered)

        card_text = (REPO_ROOT / gspc.DEFAULT_OUTPUT_REL).read_text(encoding="utf-8")
        self.assertRegex(
            card_text,
            r"\| Canonical Content Hash \(`SHA-256`\) \| `[0-9a-f]{64}` \|",
        )

    def test_narrative_prose_change_alters_canonical_hash(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_synthetic_repo(root)
            d1 = gspc.collect_profile_card_data(root)["content_sha256"]
            orig_render = gspc._render_profile_card_markdown_with_hash
            try:
                gspc._render_profile_card_markdown_with_hash = (
                    lambda payload, sha: orig_render(payload, sha).replace(
                        "no Tree Borrows", "no-Tree-Borrows", 1
                    )
                )
                d2 = gspc.collect_profile_card_data(root)["content_sha256"]
            finally:
                gspc._render_profile_card_markdown_with_hash = orig_render
            self.assertNotEqual(d1, d2)

    def test_write_check_and_drift_detection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_synthetic_repo(root)

            # Missing card fails --check with rc 1.
            err_missing = io.StringIO()
            with contextlib.redirect_stderr(err_missing):
                self.assertEqual(gspc.main(["--repo-root", str(root), "--check"]), 1)

            # --write generates the card and --check passes.
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(gspc.main(["--repo-root", str(root), "--write"]), 0)
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(gspc.main(["--repo-root", str(root), "--check"]), 0)

            d1 = gspc.collect_profile_card_data(root)

            # Editing a comment inside a correspondence proof module changes
            # `source_closure_sha256` without churning the committed card hash
            # (`content_sha256`), avoiding spurious merge conflicts on proof
            # edits.
            mr_proof = root / "correspondence/Anneal/MiniRustProof.lean"
            mr_proof.write_text(
                mr_proof.read_text(encoding="utf-8") + "-- proof comment\n",
                encoding="utf-8",
            )
            d_comment = gspc.collect_profile_card_data(root)
            self.assertEqual(d1["content_sha256"], d_comment["content_sha256"])
            self.assertNotEqual(
                d1["source_closure_sha256"], d_comment["source_closure_sha256"]
            )

            # Adding a new locked `*Claim` definition changes `content_sha256`
            # and fails `--check`.
            corr_file = root / "trusted/correspondence/Trusted/Correspondence.lean"
            corr_file.write_text(
                corr_file.read_text(encoding="utf-8") + "def ExtraClaim : Prop := True\n",
                encoding="utf-8",
            )
            boundary_file = root / "trusted/audit/TrustedBoundary.lean"
            boundary_file.write_text(
                boundary_file.read_text(encoding="utf-8")
                + "  requireCorrClaimProof env corrLocals\n"
                + "    `Trusted.Correspondence.ExtraClaim\n"
                + "    `Anneal.MirCorrespondenceProof.extra_claim_holds []\n",
                encoding="utf-8",
            )
            d2 = gspc.collect_profile_card_data(root)
            self.assertNotEqual(d1["content_sha256"], d2["content_sha256"])

            err_drift = io.StringIO()
            with contextlib.redirect_stderr(err_drift):
                rc = gspc.main(["--repo-root", str(root), "--check"])
            self.assertEqual(rc, 1)
            self.assertIn("out of date", err_drift.getvalue())

            # Mutating a pin manifest also changes `content_sha256`.
            pin_file = root / "vendor/minirust/UPSTREAM_PIN.json"
            pin = json.loads(pin_file.read_text(encoding="utf-8"))
            pin["commit"] = "9" * 40
            pin_file.write_text(json.dumps(pin), encoding="utf-8")
            d3 = gspc.collect_profile_card_data(root)
            self.assertNotEqual(d2["content_sha256"], d3["content_sha256"])

    def test_fail_closed_on_symlinks_duplicate_json_and_inventory_mismatch(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_synthetic_repo(root)

            # Unregistered correspondence file fails closed.
            extra = root / "trusted/correspondence/Trusted/Rogue.lean"
            extra.write_text("-- rogue\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                gspc.collect_profile_card_data(root)
            extra.unlink()

            # Symlinked input file fails closed.
            real_tc = root / "real-toolchain"
            real_tc.write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
            tc_path = root / "trusted/lean/lean-toolchain"
            tc_path.unlink()
            os.symlink(real_tc, tc_path)
            with self.assertRaisesRegex(ValueError, "regular file"):
                gspc.collect_profile_card_data(root)
            tc_path.unlink()
            shutil.copyfile(real_tc, tc_path)

            # Duplicate JSON key in pin manifest fails closed.
            mr_path = root / "vendor/minirust/UPSTREAM_PIN.json"
            orig_mr = mr_path.read_text(encoding="utf-8")
            mr_path.write_text('{"upstream_repo":"a","upstream_repo":"b"}', encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
                gspc.collect_profile_card_data(root)
            mr_path.write_text(orig_mr, encoding="utf-8")

            # Enabling borrowTracker in State.lean fails closed even if comments
            # say none.
            state_path = root / "trusted/correspondence/Trusted/Correspondence/State.lean"
            orig_state = state_path.read_text(encoding="utf-8")
            state_path.write_text(
                orig_state.replace("borrowTracker := none", "borrowTracker := some tb", 1)
                + "-- borrowTracker := none\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "expected borrowTracker := none"):
                gspc.collect_profile_card_data(root)
            state_path.write_text(orig_state, encoding="utf-8")

            # Comment-only borrowTracker := none in State.lean fails closed.
            state_path.write_text(
                "noncomputable def mkRefMiriFrame : Unit := () -- borrowTracker := none\n"
                "noncomputable def mkRefMiriCallFrame : Unit := { extra := { borrowTracker := none } }\n"
                "noncomputable def mkRefMiriStackState : Unit := { machine := { borrowTracker := none } }\n"
                "noncomputable def mkRefMiriState : Unit := mkRefMiriStackState\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "expected `borrowTracker := none` in mkRefMiriFrame"):
                gspc.collect_profile_card_data(root)
            state_path.write_text(orig_state, encoding="utf-8")

            # Non-delegating `mkRefMiriState` followed by an attributed
            # declaration mentioning `mkRefMiriStackState` must fail closed.
            state_path.write_text(
                "noncomputable def mkRefMiriFrame : Unit := { extra := { borrowTracker := none } }\n"
                "noncomputable def mkRefMiriCallFrame : Unit := { extra := { borrowTracker := none } }\n"
                "noncomputable def mkRefMiriStackState : Unit := { machine := { borrowTracker := none } }\n"
                "noncomputable def mkRefMiriState : Unit := ()\n"
                "@[simp] theorem unrelated : True := by exact mkRefMiriStackState\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "mkRefMiriState"):
                gspc.collect_profile_card_data(root)
            state_path.write_text(orig_state, encoding="utf-8")

            # Overriding extra in mkRefMiriFrameV2 fails closed.
            ref_path = root / "correspondence/Anneal/MirCorrespondence/ProfileV2RefMachine.lean"
            orig_ref = ref_path.read_text(encoding="utf-8")
            ref_path.write_text(
                "noncomputable def mkRefMiriFrameV2 : Unit := { mkRefMiriFrame with extra := custom }\n"
                "noncomputable def initRefStateV2 : Unit := let frame := mkRefMiriFrameV2; mkRefMiriState frame\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "overrides `extra :=`"):
                gspc.collect_profile_card_data(root)

            # Commenting out a required witness inside `/- ... -/` fails closed.
            ref_path.write_text(orig_ref, encoding="utf-8")
            edge_path = root / "correspondence/Anneal/MirCorrespondence/ProfileV2EdgeWitnesses.lean"
            orig_edges = edge_path.read_text(encoding="utf-8")
            edge_path.write_text(f"/-\n{orig_edges}-/\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "missing expected Profile v2 edge witness"):
                gspc.collect_profile_card_data(root)
            edge_path.write_text(orig_edges, encoding="utf-8")

            # Commenting out all locked claims in Correspondence.lean fails
            # closed.
            corr_path = root / "trusted/correspondence/Trusted/Correspondence.lean"
            orig_corr = corr_path.read_text(encoding="utf-8")
            corr_path.write_text(f"/-\n{orig_corr}-/\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, r"no \*Claim definitions"):
                gspc.collect_profile_card_data(root)
            corr_path.write_text(orig_corr, encoding="utf-8")

            # Stale commented-out `minirust_spec_anchors_count` before the real
            # theorem must be ignored (comment-stripped extraction).
            mr_proof = root / "correspondence/Anneal/MiniRustProof.lean"
            orig_mr_proof = mr_proof.read_text(encoding="utf-8")
            mr_proof.write_text(
                "/- theorem minirust_spec_anchors_count : specAnchors.length = 999 := rfl -/\n"
                + orig_mr_proof,
                encoding="utf-8",
            )
            data_with_comment = gspc.collect_profile_card_data(root)
            self.assertEqual(
                data_with_comment["payload"]["pins"]["minirust"]["spec_anchor_count"], 58
            )
            mr_proof.write_text(orig_mr_proof, encoding="utf-8")

            # An unlocked `*Claim` def in `Trusted/Correspondence.lean` that is
            # not enforced by `TrustedBoundary.lean` must fail closed, as must
            # an enforced claim missing from `Trusted/Correspondence.lean`.
            base_data = gspc.collect_profile_card_data(root)
            orig_corr2 = corr_path.read_text(encoding="utf-8")
            boundary_path = root / "trusted/audit/TrustedBoundary.lean"
            orig_boundary = boundary_path.read_text(encoding="utf-8")

            corr_path.write_text(
                orig_corr2 + "def DraftClaim : Prop := True\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, r"unlocked \*Claim defs=\['DraftClaim'\]"):
                gspc.collect_profile_card_data(root)
            corr_path.write_text(orig_corr2, encoding="utf-8")

            boundary_path.write_text(
                orig_boundary
                + "  requireCorrClaimProof env corrLocals\n"
                + "    `Trusted.Correspondence.GhostClaim\n"
                + "    `Anneal.MirCorrespondenceProof.ghost_holds []\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(
                ValueError,
                r"enforced claims missing from Trusted/Correspondence\.lean=\['GhostClaim'\]",
            ):
                gspc.collect_profile_card_data(root)
            boundary_path.write_text(orig_boundary, encoding="utf-8")

            # Attributed, modified, `abbrev`, dotted, and indented claims
            # enforced in `TrustedBoundary.lean` must be captured and alter
            # `content_sha256`.
            extra_claims = ("NcClaim", "AbClaim", "AttrClaim", "Foo.BarClaim", "IndentedClaim")
            corr_path.write_text(
                orig_corr2
                + "noncomputable def NcClaim : Prop := True\n"
                + "abbrev AbClaim : Prop := True\n"
                + "@[reducible] protected def AttrClaim : Prop := True\n"
                + "def Foo.BarClaim : Prop := True\n"
                + "  def IndentedClaim : Prop := True\n",
                encoding="utf-8",
            )
            boundary_extra = "".join(
                f"  requireCorrClaimProof env corrLocals\n"
                f"    `Trusted.Correspondence.{name}\n"
                f"    `Anneal.MirCorrespondenceProof.p_{idx} []\n"
                for idx, name in enumerate(extra_claims)
            )
            boundary_path.write_text(orig_boundary + boundary_extra, encoding="utf-8")
            mod_corr_data = gspc.collect_profile_card_data(root)
            for name in extra_claims:
                self.assertIn(name, mod_corr_data["payload"]["locked_claims"])
            self.assertNotEqual(base_data["content_sha256"], mod_corr_data["content_sha256"])
            corr_path.write_text(orig_corr2, encoding="utf-8")
            boundary_path.write_text(orig_boundary, encoding="utf-8")

            orig_mr2 = mr_proof.read_text(encoding="utf-8")
            mr_proof.write_text(
                orig_mr2
                + "@[simp] theorem attr_thm : True := trivial\n"
                + "protected lemma aux_lemma : True := trivial\n"
                + "theorem Foo.dotted_thm : True := trivial\n"
                + "  theorem indented_thm : True := trivial\n",
                encoding="utf-8",
            )
            mod_mr_data = gspc.collect_profile_card_data(root)
            for name in ("attr_thm", "aux_lemma", "Foo.dotted_thm", "indented_thm"):
                self.assertIn(name, mod_mr_data["payload"]["minirust_theorems"])
            self.assertNotEqual(base_data["content_sha256"], mod_mr_data["content_sha256"])
            mr_proof.write_text(orig_mr2, encoding="utf-8")

            # Tab-indented constructor lines and unparseable declaration names
            # fail closed.
            model_path = root / "trusted/lean/Trusted/MirModel.lean"
            orig_model = model_path.read_text(encoding="utf-8")
            model_path.write_text(
                "inductive FaultKind where\n  | undefined\n\t| unsupported\n\n"
                "inductive AllocByte where\n  | uninit\n  | init\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "non-space indentation"):
                gspc.collect_profile_card_data(root)
            model_path.write_text(orig_model, encoding="utf-8")

            corr_path.write_text(orig_corr2 + "def 123BadClaim : Prop := True\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "could not parse Lean declaration name"):
                gspc.collect_profile_card_data(root)
            corr_path.write_text(orig_corr2, encoding="utf-8")

            # Relaxing `max_unsound_accepts` above 0 in `miri_oracle_pin.json`
            # fails closed so Section 5 cannot silently contradict the pin.
            oracle_path = root / "ci/miri_oracle_pin.json"
            orig_oracle = oracle_path.read_text(encoding="utf-8")
            bad_oracle = json.loads(orig_oracle)
            bad_oracle["max_unsound_accepts"] = 1
            oracle_path.write_text(json.dumps(bad_oracle), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "max_unsound_accepts == 0"):
                gspc.collect_profile_card_data(root)
            oracle_path.write_text(orig_oracle, encoding="utf-8")

            # Empty or non-integer `tier_b_min_counts` entries fail closed.
            bad_tier_b = json.loads(orig_oracle)
            bad_tier_b["tier_b_min_counts"] = {}
            oracle_path.write_text(json.dumps(bad_tier_b), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "missing tier_b_min_counts"):
                gspc.collect_profile_card_data(root)
            bad_tier_b["tier_b_min_counts"] = {"mir_ub_caught": "bad"}
            oracle_path.write_text(json.dumps(bad_tier_b), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "invalid tier_b_min_counts"):
                gspc.collect_profile_card_data(root)
            oracle_path.write_text(orig_oracle, encoding="utf-8")

            # Removing a required conservative-edge witness fails closed.
            edge_path.write_text("theorem unrelated : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "missing expected Profile v2 edge witness"):
                gspc.collect_profile_card_data(root)

    def test_trusted_boundary_submodules_inventory_enforced_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_synthetic_repo(root)
            tb_rs = root / "trusted/cargo-anneal/src/trusted_bundle.rs"
            orig_tb_rs = tb_rs.read_text(encoding="utf-8")
            tb_sub_dir = root / "trusted/audit/TrustedBoundary"
            tb_sub_dir.mkdir(parents=True)
            (tb_sub_dir / "Types.lean").write_text("-- types\n", encoding="utf-8")

            # 1. Directory without `TRUSTED_BOUNDARY_SUBMODULES` -> rejected.
            with self.assertRaisesRegex(
                ValueError, "without TRUSTED_BOUNDARY_SUBMODULES"
            ):
                gspc.collect_profile_card_data(root)

            # 2. Exact canonical membership -> passes.
            tb_rs.write_text(
                orig_tb_rs
                + 'pub const TRUSTED_BOUNDARY_SUBMODULES: &[&str] = &[\n'
                + '    "trusted/audit/TrustedBoundary/Types.lean",\n'
                + "];\n",
                encoding="utf-8",
            )
            data = gspc.collect_profile_card_data(root)
            self.assertIn("content_sha256", data)

            # 3. Extra unlisted file under `TrustedBoundary/` -> rejected.
            extra = tb_sub_dir / "Shadow.lean"
            extra.write_text("-- shadow\n", encoding="utf-8")
            with self.assertRaisesRegex(
                ValueError, "TrustedBoundary submodule inventory mismatch"
            ):
                gspc.collect_profile_card_data(root)
            extra.unlink()

            # 4. Missing canonical submodule file -> rejected.
            (tb_sub_dir / "Types.lean").unlink()
            with self.assertRaisesRegex(
                ValueError, "TrustedBoundary submodule inventory mismatch"
            ):
                gspc.collect_profile_card_data(root)


if __name__ == "__main__":
    unittest.main()
