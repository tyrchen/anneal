# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""`ci-core` workflow, TCB dominance, sandbox, cache, and runner invariants."""

from .support import (
    os,
    Path,
    re,
    REPO_ROOT,
    subprocess,
    tempfile,
    tomllib,
)


class CiCoreWorkflowCases:
    """`ci-core` workflow tests of `CiWorkflowManifestGuardTests`."""

    def test_active_ci_core_workflows_and_tcb_dominance(self):
        for retired in ("anneal.yml", "anneal-current.yml", "ci.yml"):
            self.assertFalse(
                (REPO_ROOT / ".github/workflows" / retired).exists(),
                f"legacy workflow {retired} must be retired after cutover",
            )

        repo_cfg = self.checks_cfg["repo"]
        trusted_shas = set(repo_cfg["trusted_engine_shas"])
        self.assertTrue(trusted_shas)
        for sha in trusted_shas:
            self.assertRegex(sha, r"^[0-9a-f]{40}$")

        trusted_engine_wf = repo_cfg["trusted_engine_workflow"]
        self.assertTrue(trusted_engine_wf.endswith("/.github/workflows/ci.yml"))
        pr_engine_wf = trusted_engine_wf[: -len("ci.yml")] + "ci-pr.yml"

        for wf, expected_workflow in (
            (self.pr_wf, pr_engine_wf),
            (self.trusted_wf, trusted_engine_wf),
        ):
            self.assertEqual(wf.get("permissions"), {})
            job = wf["jobs"]["ci-core"]
            self.assertEqual(job["with"]["config_path"], "ci/checks.toml")
            uses_wf, sep, uses_sha = job["uses"].partition("@")
            self.assertEqual(sep, "@")
            self.assertEqual(uses_wf, expected_workflow)
            self.assertIn(uses_sha, trusted_shas)

        self.assertEqual(
            self.pr_wf["jobs"]["ci-core"]["with"].get("shadow_mode", "false"),
            "false",
        )
        self.assertNotIn("shadow_mode", self.trusted_wf["jobs"]["ci-core"]["with"])

        self.assertEqual(
            self.pr_wf["jobs"]["ci-core"]["permissions"],
            {
                "actions": "read",
                "contents": "read",
                "packages": "read",
                "pull-requests": "read",
            },
        )
        self.assertEqual(
            self.trusted_wf["jobs"]["ci-core"]["permissions"],
            {
                "actions": "read",
                "contents": "read",
                "id-token": "write",
                "packages": "write",
                "pull-requests": "read",
            },
        )

        tcb_cfg = self.checks_cfg["tcb"]
        self.assertIs(tcb_cfg["allow_owner_self_approval"], True)
        # Every root workflow stays in the TCB: the engine's non-TCB
        # permission scan cannot see `secrets.*` use or job names that spoof
        # required checks.
        self.assertEqual(tcb_cfg.get("non_tcb_workflows", []), [])
        for exec_glob in (
            "ci/*.py",
            "ci/*.sh",
            "ci/scripts/**",
        ):
            self.assertIn(exec_glob, tcb_cfg["extra_executable_paths"])
        self.assertEqual(
            tcb_cfg["caller"]["caller_workflows"],
            [
                ".github/workflows/ci-core-pr.yml",
                ".github/workflows/ci-core-trusted.yml",
            ],
        )
        self.assertEqual(tcb_cfg["caller"]["gate_check_name"], "ci-core / gate")

        # Candidate surfaces are deliberately unowned; see
        # `ci/check_codeowners_boundary.py`, which fails closed on any other
        # unowned file under `trusted/` or `ci/`.
        for owner_rule in (
            "/.github/**",
            "/ci/*.py",
            "/ci/*.sh",
            "/ci/scripts/**",
            "/ci/docker/**",
            "/ci/pins/**",
            "/tools/**/Cargo.toml",
            "/crates/**/Cargo.toml",
            "/flake.nix",
            "/flake.lock",
            "/Cargo.toml",
            "/Cargo.lock",
            "/trusted/locks/**",
            "/trusted/audit/**",
            "/trusted/anneal-tcb-verify/**",
            "/trusted/cargo-anneal/**",
            "/trusted/*/Cargo.toml",
            "/vendor/lean-miri/UPSTREAM_PIN.json",
        ):
            self.assertIn(f"\n{owner_rule} ", self.codeowners)
        # Every rule names exactly the `ci-core` caller's owners.
        owners = tcb_cfg["caller"]["codeowners"]
        self.assertEqual(len(owners), len(tcb_cfg["owner_user_ids"]))
        for line in self.codeowners.splitlines():
            if line.strip() and not line.startswith("#"):
                self.assertEqual(line.split()[1:], owners, line)

    def test_anneal_checks_nested_bwrap_and_miri_cache_isolation(self):
        checks_by_id = {c["id"]: c for c in self.checks_cfg["checks"]}
        self.assertEqual(
            checks_by_id["meta-githooks"]["command"],
            ["./ci/scripts/check_shell_and_hooks.sh", "--require-shellcheck"],
        )

        expected_pr_and_trusted_anneal = (
            "anneal-structure-lint",
            "anneal-ci-tests",
            "anneal-clippy",
            "anneal-cargo-boundary",
            "anneal-ws-meta",
            "anneal-rustc-capture-ops",
            "anneal-pass1-theory",
            "anneal-zerocopy-smoke",
        )
        expected_trusted_only_anneal = (
            "anneal-flake-eval",
            "anneal-sandbox-aarch64",
            "anneal-audit",
            "anneal-guard-mutation",
            "anneal-ws-test",
            "anneal-installed-smoke",
            "anneal-dogfood-full",
        )
        expected_fast_pr_checks = (
            "fmt-tools",
            "fmt-exocrate",
            "exocrate-test",
            "tools-anneal-corpus-scan",
            "tools-anneal-mir-eval",
            "tools-anneal-statement",
            "tools-anneal-ndjson-merge",
            "tools-anneal-spec",
            "tools-anneal-scaffold",
            "meta-actions",
            "meta-githooks",
            *expected_pr_and_trusted_anneal,
        )
        trusted_only_set = set(expected_trusted_only_anneal)
        for cid in (*expected_fast_pr_checks, *expected_trusted_only_anneal):
            self.assertIn(cid, checks_by_id)
        for cid, chk in checks_by_id.items():
            if cid in trusted_only_set:
                self.assertEqual(
                    chk.get("events"),
                    ["merge_group", "push"],
                    f"{cid} must be restricted to merge_group and push",
                )
            else:
                self.assertNotIn(
                    "events",
                    chk,
                    f"{cid} must run across pull_request, merge_group, and push",
                )
            effective_events = chk.get(
                "events", ["pull_request", "merge_group", "push"]
            )
            self.assertIn(
                "merge_group",
                effective_events,
                f"{cid} must remain enforced on merge_group",
            )
            self.assertIn(
                "push",
                effective_events,
                f"{cid} must remain enforced on push",
            )

        expected_bwrap_images = {
            "anneal-structure-lint": "anneal-lean-lite",
            "anneal-flake-eval": "anneal-flake-eval",
            "anneal-ci-tests": "anneal-lean-lite",
            "anneal-audit": "anneal-audit-lite",
            "anneal-guard-mutation": "anneal-lean-lite",
            "anneal-ws-meta": "anneal-tc",
            "anneal-rustc-capture-ops": "anneal-tc",
            "anneal-pass1-theory": "anneal-tc",
            "anneal-zerocopy-smoke": "anneal-tc",
            "anneal-ws-test": "anneal-tc",
            "anneal-installed-smoke": "anneal-tc",
            "anneal-dogfood-full": "anneal-tc",
        }
        for bwrap_cid, expected_image in expected_bwrap_images.items():
            chk = checks_by_id[bwrap_cid]
            self.assertEqual(chk.get("sandbox"), "nested_bwrap", bwrap_cid)
            self.assertEqual(chk.get("image"), expected_image, bwrap_cid)

        # `ci-core` requires every check in a `shard_group` to share the same
        # execution environment (`image`, `runner`, and `sandbox`).
        shard_group_envs: dict[str, tuple[str | None, str | None, str | None]] = {}
        for chk in self.checks_cfg["checks"]:
            sg = chk.get("shard_group")
            if sg is None:
                continue
            env_key = (chk.get("image"), chk.get("runner"), chk.get("sandbox"))
            prev = shard_group_envs.setdefault(sg, env_key)
            self.assertEqual(
                env_key,
                prev,
                f"check {chk['id']} in shard_group {sg!r} has mismatched "
                f"(image, runner, sandbox): {env_key} != {prev}",
            )

        lite_img = self.checks_cfg["images"]["anneal-lean-lite"]
        self.assertEqual(
            lite_img["dockerfile"], "ci/docker/anneal-lean-lite.Dockerfile"
        )
        self.assertEqual(lite_img["runner"], "ubuntu-24.04")
        lite_ctx = [
            pat
            for entry in lite_img.get("context", [])
            for pat in entry.get("include", [])
        ]
        self.assertEqual(
            lite_ctx,
            [
                "flake.nix",
                "flake.lock",
                "trusted/lean/lean-toolchain",
                "trusted/lean/foundation-lock.json",
            ],
        )
        tc_df = (REPO_ROOT / "ci/docker/anneal-tc.Dockerfile").read_text(
            encoding="utf-8"
        )
        lite_df = (
            REPO_ROOT / "ci/docker/anneal-lean-lite.Dockerfile"
        ).read_text(encoding="utf-8")
        rust_df = (
            REPO_ROOT / "ci/docker/anneal-rust.Dockerfile"
        ).read_text(encoding="utf-8")
        flake_eval_img = self.checks_cfg["images"]["anneal-flake-eval"]
        self.assertEqual(
            flake_eval_img["dockerfile"],
            "ci/docker/anneal-flake-eval.Dockerfile",
        )
        self.assertEqual(flake_eval_img["runner"], "ubuntu-24.04")
        flake_eval_ctx = [
            pat
            for entry in flake_eval_img.get("context", [])
            for pat in entry.get("include", [])
        ]
        self.assertEqual(
            flake_eval_ctx,
            [
                "flake.nix",
                "flake.lock",
                "Cargo.lock",
                "trusted/rustc-capture/Cargo.toml",
                "trusted/lean/lean-toolchain",
                "trusted/lean/foundation-lock.json",
            ],
        )
        flake_eval_df = (
            REPO_ROOT / "ci/docker/anneal-flake-eval.Dockerfile"
        ).read_text(encoding="utf-8")
        tc_froms = re.findall(r"(?m)^FROM\s+(\S+)(?:\s+AS\s+\S+)?$", tc_df)
        self.assertEqual(len(tc_froms), 2, "anneal-tc must use a 2-stage build")
        self.assertEqual(tc_froms[0], tc_froms[1])
        lite_froms = re.findall(r"(?m)^FROM\s+(\S+)(?:\s+AS\s+\S+)?$", lite_df)
        self.assertEqual(
            len(lite_froms), 2, "anneal-lean-lite must use a 2-stage build"
        )
        self.assertEqual(lite_froms[0], lite_froms[1])
        tc_from = re.search(r"(?m)^FROM\s+(\S+)$", tc_df)
        lite_from = re.search(r"(?m)^FROM\s+(\S+)$", lite_df)
        flake_eval_from = re.search(r"(?m)^FROM\s+(\S+)$", flake_eval_df)
        self.assertIsNotNone(tc_from)
        self.assertIsNotNone(lite_from)
        self.assertIsNotNone(flake_eval_from)
        self.assertEqual(lite_from.group(1), tc_from.group(1))
        self.assertEqual(flake_eval_from.group(1), tc_from.group(1))
        self.assertNotIn("sha256sum -c -", lite_df)
        self.assertNotIn("sha256sum -c -", tc_df)
        self.assertNotIn("sha256sum -c -", flake_eval_df)
        nix_pins = {}
        for label, df_text in (
            ("anneal-tc", tc_df),
            ("anneal-lean-lite", lite_df),
            ("anneal-flake-eval", flake_eval_df),
        ):
            m = re.search(r"([0-9a-f]{64})\s+/tmp/dl/nix\.tar\.xz", df_text)
            self.assertIsNotNone(m, label)
            nix_pins[label] = m.group(1)
        self.assertEqual(nix_pins["anneal-lean-lite"], nix_pins["anneal-tc"])
        self.assertEqual(nix_pins["anneal-flake-eval"], nix_pins["anneal-tc"])
        tc_code = "\n".join(
            line for line in tc_df.splitlines() if not line.lstrip().startswith("#")
        )
        lite_code = "\n".join(
            line for line in lite_df.splitlines() if not line.lstrip().startswith("#")
        )
        flake_eval_code = "\n".join(
            line
            for line in flake_eval_df.splitlines()
            if not line.lstrip().startswith("#")
        )
        for tool_target in (
            "/usr/local/bin/action-validator",
            "/usr/local/bin/yq",
        ):
            rust_pin = re.search(
                rf'([0-9a-f]{{64}})\s+{re.escape(tool_target)}', rust_df
            )
            lite_pin = re.search(
                rf'([0-9a-f]{{64}})\s+{re.escape(tool_target)}', lite_df
            )
            self.assertIsNotNone(rust_pin, tool_target)
            self.assertIsNotNone(lite_pin, tool_target)
            self.assertEqual(lite_pin.group(1), rust_pin.group(1), tool_target)
            self.assertNotIn(tool_target, tc_code)
        self.assertNotIn("/tmp/dl/zola.tar.gz", tc_code)
        self.assertNotIn("release-check-python", tc_code)
        self.assertIn("test ! -e /nix", tc_code)
        self.assertIn("test ! -e /opt/zerocopy-dogfood/zerocopy/vendor", tc_code)
        self.assertNotIn("release-check-python", lite_code)
        self.assertIn("python3-yaml", lite_code)
        self.assertIn("bubblewrap", lite_code)
        self.assertIn("test ! -e /nix", lite_code)
        self.assertNotIn("#lean-toolchain", flake_eval_code)
        self.assertNotIn("#rust-toolchain", flake_eval_code)
        self.assertNotIn("cargo vendor", flake_eval_code)
        self.assertNotIn("zerocopy-dogfood", flake_eval_code)

        audit_lite_img = self.checks_cfg["images"]["anneal-audit-lite"]
        self.assertEqual(
            audit_lite_img["dockerfile"],
            "ci/docker/anneal-audit-lite.Dockerfile",
        )
        self.assertEqual(audit_lite_img.get("pins"), ["rust-toolchains"])
        self.assertEqual(audit_lite_img.get("runner"), "ubuntu-24.04")
        root_cargo = tomllib.loads(
            (REPO_ROOT / "Cargo.toml").read_text(encoding="utf-8")
        )
        workspace_member_manifests = {
            f"{member}/Cargo.toml" for member in root_cargo["workspace"]["members"]
        }
        audit_lite_ctx = {
            pat
            for entry in audit_lite_img.get("context", [])
            if entry.get("kind") == "glob"
            for pat in entry.get("include", [])
        }
        self.assertEqual(
            audit_lite_ctx,
            {
                "flake.nix",
                "flake.lock",
                "Cargo.toml",
                "Cargo.lock",
                *workspace_member_manifests,
                "trusted/lean/lean-toolchain",
                "trusted/lean/foundation-lock.json",
            },
        )
        audit_lite_dockerfile = REPO_ROOT / audit_lite_img["dockerfile"]
        self.assertTrue(
            audit_lite_dockerfile.is_file(),
            "anneal-audit-lite Dockerfile must exist",
        )
        audit_lite_text = audit_lite_dockerfile.read_text(encoding="utf-8")
        audit_lite_froms = re.findall(
            r"(?m)^FROM\s+(\S+)(?:\s+AS\s+\S+)?$", audit_lite_text
        )
        self.assertEqual(
            len(audit_lite_froms), 2, "anneal-audit-lite must use a 2-stage build"
        )
        self.assertEqual(audit_lite_froms[0], audit_lite_froms[1])
        self.assertEqual(audit_lite_froms[1], tc_from.group(1))
        self.assertNotIn("sha256sum -c -", audit_lite_text)
        audit_lite_code = "\n".join(
            line
            for line in audit_lite_text.splitlines()
            if not line.lstrip().startswith("#")
        )
        self.assertIn("bubblewrap", audit_lite_code)
        self.assertIn("test ! -e /nix", audit_lite_code)
        for manifest in sorted({"Cargo.toml", "Cargo.lock", *workspace_member_manifests}):
            self.assertIn(
                f"COPY {manifest} /tmp/anneal-cargo-seed/{manifest}",
                audit_lite_text,
            )
        self.assertIn(
            "cargo vendor --locked --versioned-dirs",
            audit_lite_text,
        )
        self.assertIn("/opt/anneal-cargo-vendor", audit_lite_text)
        self.assertIn(
            "rm -rf /tmp/anneal-cargo-seed /tmp/vendor-cargo-home /root/.cargo",
            audit_lite_text,
        )
        audit_chk = checks_by_id["anneal-audit"]
        self.assertEqual(
            audit_chk.get("caches"),
            ["miri-v1"],
            "anneal-audit must not mount a writable Cargo cache alongside "
            "unsandboxed Pass 1 elaboration",
        )
        self.assertNotIn("CARGO_HOME", audit_chk.get("env", {}))
        self.assertEqual(
            audit_chk.get("env", {}).get("ANNEAL_CI_MIRI_CACHE_DIR"),
            "/ci-cache/miri",
        )
        self.assertEqual(
            audit_chk.get("env", {}).get("AUDIT_SHARD"),
            "${matrix.shard}",
        )
        audit_shards = audit_chk.get("matrix", {}).get("shard", [])
        self.assertEqual(
            audit_shards,
            [
                "correspondence",
                "pass1-1/4",
                "pass1-2/4",
                "pass1-3/4",
                "pass1-4/4",
                "pass2-canaries",
            ],
        )
        # `correspondence` must sort lexicographically first so `ci-core`'s
        # `winning_cache_updaters` selects the Pass 2 shard for `miri-v1`.
        self.assertEqual(min(audit_shards), "correspondence")
        audit_lite_consumers = [
            c["id"]
            for c in self.checks_cfg["checks"]
            if c.get("image") == "anneal-audit-lite"
        ]
        self.assertEqual(
            audit_lite_consumers,
            ["anneal-audit"],
            "anneal-audit must remain the sole check on anneal-audit-lite so "
            "PerImage cache miri-v1 stays isolated",
        )
        cargo_cache = self.checks_cfg["caches"]["anneal-cargo-v1"]
        self.assertEqual(cargo_cache.get("mount"), "/cargo-home")
        self.assertEqual(
            cargo_cache.get("cargo_locked"),
            {"workspace": "Cargo.toml"},
        )
        self.assertNotIn("scope", cargo_cache)

        cb_chk = checks_by_id["anneal-cargo-boundary"]
        self.assertEqual(cb_chk.get("image"), "anneal-rust")
        self.assertEqual(cb_chk.get("runner"), "ubuntu-24.04")
        self.assertEqual(cb_chk.get("caches"), ["anneal-cargo-v1"])
        self.assertEqual(
            cb_chk.get("command"),
            ["./ci/run_anneal_check.sh", "cargo-boundary"],
        )
        self.assertEqual(cb_chk.get("env"), {"CARGO_HOME": "/cargo-home"})

        cb_match = re.search(
            r"(?ms)^\s*cargo-boundary\)\n(.*?)\n\s*;;$", self.runner_script
        )
        self.assertIsNotNone(cb_match)
        cb_body = cb_match.group(1)
        self.assertIn(
            'cargo "${HASH_OPT_ARGS[@]}" run --locked --offline -p anneal-audit --',
            cb_body,
        )
        self.assertIn("--cargo-boundary-only", cb_body)

        self.assertEqual(
            checks_by_id["anneal-guard-mutation"]["matrix"]["shard"],
            ["1/6", "2/6", "3/6", "4/6", "5/6", "6/6"],
        )
        self.assertEqual(
            checks_by_id["anneal-ws-meta"]["matrix"]["shard"],
            ["1/2", "2/2"],
        )
        self.assertEqual(
            checks_by_id["anneal-ws-meta"]["env"],
            {"WS_META_SHARD_SPEC": "${matrix.shard}"},
        )
        self.assertEqual(
            checks_by_id["anneal-pass1-theory"]["matrix"]["shard"],
            ["1/4", "2/4", "3/4", "4/4"],
        )
        self.assertEqual(
            checks_by_id["anneal-pass1-theory"]["env"].get("PASS1_THEORY_SHARD"),
            "${matrix.shard}",
        )
        self.assertEqual(
            checks_by_id["anneal-zerocopy-smoke"]["env"].get("ANNEAL_ZEROCOPY_ROOT"),
            "/opt/zerocopy-dogfood/zerocopy",
        )
        self.assertEqual(
            checks_by_id["anneal-ws-test"]["matrix"]["shard"],
            [
                *(f"{i}/20" for i in range(1, 21)),
                "heavy-diff",
                "heavy-corresp",
                "heavy-cyclic",
                "heavy-batch",
                "heavy-kernel-physics",
            ],
        )
        self.assertEqual(
            checks_by_id["anneal-ws-test"]["env"].get("ANNEAL_ZEROCOPY_ROOT"),
            "/opt/zerocopy-dogfood/zerocopy",
        )
        self.assertEqual(
            checks_by_id["anneal-dogfood-full"]["matrix"]["shard"],
            ["starnix-and-spec", "zerocopy-1/2", "zerocopy-2/2"],
        )
        self.assertEqual(
            checks_by_id["anneal-dogfood-full"]["env"].get("DOGFOOD_SHARD"),
            "${matrix.shard}",
        )
        for cid, chk in checks_by_id.items():
            for inp in chk.get("inputs", []):
                self.assertNotIn(
                    "**",
                    inp.get("include", []),
                    f"{cid} must use explicit scoped inputs instead of wildcard **",
                )

        arm_chk = checks_by_id["anneal-sandbox-aarch64"]
        self.assertEqual(arm_chk.get("sandbox"), "nested_bwrap")
        self.assertEqual(arm_chk.get("runner"), "ubuntu-24.04-arm")
        self.assertEqual(arm_chk.get("image"), "anneal-arm64")
        self.assertEqual(arm_chk.get("command"), ["./ci/run_anneal_check.sh", "sandbox"])
        self.assertEqual(
            self.checks_cfg["images"]["anneal-arm64"].get("platform"),
            "linux/arm64",
        )

        miri_cache = self.checks_cfg["caches"]["miri-v1"]
        self.assertEqual(miri_cache["tier"], "public_cas")
        self.assertEqual(miri_cache["mount"], "/ci-cache/miri")
        self.assertFalse(miri_cache["mount"].startswith("/work"))
        miri_inputs = set()
        for entry in miri_cache["inputs"]:
            miri_inputs.update(entry.get("include", ()))
        for key_file in (
            "flake.nix",
            "flake.lock",
            "trusted/lean/lean-toolchain",
            "trusted/lean/foundation-lock.json",
            "vendor/lean-miri/UPSTREAM_PIN.json",
        ):
            self.assertIn(key_file, miri_inputs)

        olean_cache = self.checks_cfg["caches"]["anneal-bundled-oleans-v1"]
        self.assertEqual(olean_cache["tier"], "public_cas")
        self.assertEqual(olean_cache["mount"], "/ci-cache/bundled-oleans")
        self.assertFalse(olean_cache["mount"].startswith("/work"))
        olean_inputs = set()
        for entry in olean_cache["inputs"]:
            olean_inputs.update(entry.get("include", ()))
        for key_file in (
            "flake.nix",
            "flake.lock",
            "trusted/lean/**",
            "theory/bundle-manifest.json",
            "trusted/audit/SpecPreflight.lean",
            "trusted/audit/TrustedBoundary.lean",
            "trusted/audit/TrustedBoundary/**",
            "trusted/audit/library-lock.json",
            "trusted/cargo-anneal/src/trusted_bundle.rs",
            "ci/anneal_ci_lib.py",
            "ci/pack_omnibus_archive.sh",
            "ci/prebuild_bundled_oleans.py",
            "ci/run_anneal_check.sh",
            "ci/workflow_yaml.py",
        ):
            self.assertIn(key_file, olean_inputs)
        self.assertNotIn("theory/**/*.lean", olean_inputs)
        self.assertNotIn("theory/**", olean_inputs)
        mounting_olean_cache = {
            c["id"]
            for c in self.checks_cfg["checks"]
            if "anneal-bundled-oleans-v1" in c.get("caches", ())
        }
        self.assertEqual(
            mounting_olean_cache,
            {
                "anneal-pass1-theory",
                "anneal-zerocopy-smoke",
                "anneal-ws-test",
                "anneal-installed-smoke",
                "anneal-dogfood-full",
            },
        )

        olean_base_cache = self.checks_cfg["caches"]["anneal-bundled-oleans-base-v1"]
        self.assertEqual(olean_base_cache["tier"], "public_cas")
        self.assertEqual(olean_base_cache["mount"], "/ci-cache/bundled-oleans-base")
        self.assertFalse(olean_base_cache["mount"].startswith("/work"))
        base_inputs = set()
        for entry in olean_base_cache["inputs"]:
            base_inputs.update(entry.get("include", ()))
        self.assertEqual(
            base_inputs,
            {
                "flake.nix",
                "flake.lock",
                "trusted/lean/lean-toolchain",
                "trusted/lean/foundation-lock.json",
                "trusted/audit/library-lock.json",
                "ci/anneal_ci_lib.py",
                "ci/pack_omnibus_archive.sh",
                "ci/prebuild_bundled_oleans.py",
                "ci/run_anneal_check.sh",
                "ci/workflow_yaml.py",
            },
        )
        for excluded_path in (
            "trusted/lean/**",
            "theory/**",
            "theory/**/*.lean",
            "theory/bundle-manifest.json",
            "trusted/audit/TrustedBoundary.lean",
            "trusted/audit/TrustedBoundary/**",
            "trusted/audit/SpecPreflight.lean",
            "trusted/cargo-anneal/src/trusted_bundle.rs",
        ):
            self.assertNotIn(excluded_path, base_inputs)
        mounting_base_cache = {
            c["id"]
            for c in self.checks_cfg["checks"]
            if "anneal-bundled-oleans-base-v1" in c.get("caches", ())
        }
        self.assertEqual(
            mounting_base_cache,
            {
                "anneal-pass1-theory",
                "anneal-zerocopy-smoke",
                "anneal-ws-test",
                "anneal-installed-smoke",
                "anneal-dogfood-full",
            },
        )
        self.assertNotIn(
            "anneal-bundled-oleans-base-v1",
            checks_by_id["anneal-audit"].get("caches", ()),
        )
        for cid in (
            "anneal-pass1-theory",
            "anneal-zerocopy-smoke",
            "anneal-ws-test",
            "anneal-installed-smoke",
            "anneal-dogfood-full",
        ):
            chk_env = checks_by_id[cid].get("env", {})
            self.assertEqual(
                chk_env.get("ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR"),
                "/ci-cache/bundled-oleans",
            )
            self.assertEqual(
                chk_env.get("ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR"),
                "/ci-cache/bundled-oleans-base",
            )
            if cid != "anneal-pass1-theory":
                self.assertEqual(
                    chk_env.get("ANNEAL_CI_RUSTC_CAPTURE_CACHE_DIR"),
                    "/ci-cache/rustc-capture",
                )
        self.assertEqual(
            checks_by_id["anneal-ws-test"].get("env", {}).get(
                "ANNEAL_CI_WS_ARCHIVE_CACHE_DIR"
            ),
            "/ci-cache/ws-nextest-archive",
        )
        for mode_header in (
            "zerocopy-smoke)",
            "ws-test)",
            "installed-smoke)",
            "dogfood-full)",
        ):
            idx = self.runner_script.index(f"  {mode_header}\n")
            end = self.runner_script.index("\n    ;;", idx)
            window = self.runner_script[idx:end]
            self.assertIn(
                "unset ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR "
                "ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR "
                "ANNEAL_CI_RUSTC_CAPTURE_CACHE_DIR",
                window,
            )
            if mode_header == "ws-test)":
                self.assertIn("unset ANNEAL_CI_WS_ARCHIVE_CACHE_DIR", window)
        p1_idx = self.runner_script.index("  pass1-theory)\n")
        p1_end = self.runner_script.index("\n    ;;", p1_idx)
        p1_window = self.runner_script[p1_idx:p1_end]
        self.assertIn(
            "unset ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR "
            "ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR "
            "ANNEAL_AUDIT_PREBUILT_DIR",
            p1_window,
        )

        capture_cache = self.checks_cfg["caches"]["anneal-rustc-capture-v1"]
        self.assertEqual(capture_cache["tier"], "public_cas")
        self.assertEqual(capture_cache["mount"], "/ci-cache/rustc-capture")
        self.assertFalse(capture_cache["mount"].startswith("/work"))
        self.assertNotIn("scope", capture_cache)
        capture_inputs = {
            pat
            for entry in capture_cache["inputs"]
            for pat in entry.get("include", ())
        }
        for key_file in (
            "flake.nix",
            "flake.lock",
            "Cargo.toml",
            "Cargo.lock",
            "trusted/rustc-capture/**",
            "ci/anneal_ci_lib.py",
            "ci/run_anneal_check.sh",
            "ci/workflow_yaml.py",
            "ci/ws_build_cache.py",
        ):
            self.assertIn(key_file, capture_inputs)
        mounting_capture_cache = {
            c["id"]
            for c in self.checks_cfg["checks"]
            if "anneal-rustc-capture-v1" in c.get("caches", ())
        }
        self.assertEqual(
            mounting_capture_cache,
            {
                "anneal-zerocopy-smoke",
                "anneal-ws-test",
                "anneal-installed-smoke",
                "anneal-dogfood-full",
            },
        )

        ws_archive_cache = self.checks_cfg["caches"]["anneal-ws-nextest-archive-v1"]
        self.assertEqual(ws_archive_cache["tier"], "public_cas")
        self.assertEqual(ws_archive_cache["mount"], "/ci-cache/ws-nextest-archive")
        self.assertFalse(ws_archive_cache["mount"].startswith("/work"))
        self.assertNotIn("scope", ws_archive_cache)
        ws_archive_inputs = {
            pat
            for entry in ws_archive_cache["inputs"]
            for pat in entry.get("include", ())
        }
        for key_file in (
            "flake.nix",
            "flake.lock",
            "Cargo.toml",
            "Cargo.lock",
            "trusted/**",
            "theory/bundle-manifest.json",
            "ci/anneal_ci_lib.py",
            "ci/run_anneal_check.sh",
            "ci/workflow_yaml.py",
            "ci/ws_build_cache.py",
        ):
            self.assertIn(key_file, ws_archive_inputs)
        self.assertNotIn(".config/nextest.toml", ws_archive_inputs)
        self.assertNotIn("tests/**", ws_archive_inputs)
        self.assertNotIn("theory/**", ws_archive_inputs)
        mounting_ws_archive_cache = {
            c["id"]
            for c in self.checks_cfg["checks"]
            if "anneal-ws-nextest-archive-v1" in c.get("caches", ())
        }
        self.assertEqual(mounting_ws_archive_cache, {"anneal-ws-test"})
        # `anneal-ws-test` shard `1/20` is the designated cold-miss producer;
        # lock it as lexicographically first after `ci-core`'s `-` fragment
        # sanitization (`publish` picks the lexicographically first CheckId).
        ws_shards = checks_by_id["anneal-ws-test"]["matrix"]["shard"]
        self.assertEqual(min(ws_shards), "1/20")
        self.assertEqual(
            min(ws_shards, key=lambda s: re.sub(r"[^A-Za-z0-9._-]", "-", s)),
            "1/20",
        )
        # Strict `anneal-audit` isolation: audit mounts ONLY `miri-v1`.
        self.assertNotIn(
            "anneal-rustc-capture-v1",
            checks_by_id["anneal-audit"].get("caches", ()),
        )
        self.assertNotIn(
            "anneal-ws-nextest-archive-v1",
            checks_by_id["anneal-audit"].get("caches", ()),
        )
        self.assertNotIn(
            "ANNEAL_CI_RUSTC_CAPTURE_CACHE_DIR",
            checks_by_id["anneal-audit"].get("env", {}),
        )
        self.assertNotIn(
            "ANNEAL_CI_WS_ARCHIVE_CACHE_DIR",
            checks_by_id["anneal-audit"].get("env", {}),
        )

        # Verify `codex_review.py` keeps regular `theory/**/*.lean` and
        # `tests/**/*.rs` files in `tier1_code` (not escalated to `tier2`).
        import codex_review

        codex_review._load_ci_policy_rules_cached.cache_clear()
        self.assertEqual(
            codex_review._min_path_risk_tier("theory/Anneal/MirWp.lean"),
            "tier1_code",
        )
        self.assertEqual(
            codex_review._min_path_risk_tier("theory/Anneal/MirWp/Canaries.lean"),
            "tier1_code",
        )
        self.assertEqual(
            codex_review._min_path_risk_tier("tests/audit/tests/target_audit.rs"),
            "tier1_code",
        )

        audit_match = re.search(
            r"(?ms)^\s*audit\)\n(.*?)\n\s*;;$", self.runner_script
        )
        self.assertIsNotNone(audit_match)
        audit_body = audit_match.group(1)
        parse_audit_match = re.search(
            r"(?ms)^parse_audit_shard_spec\(\) \{\n.*?\n\}$", self.runner_script
        )
        self.assertIsNotNone(parse_audit_match)
        parse_audit_fn = parse_audit_match.group(0)

        with tempfile.TemporaryDirectory(prefix="anneal-miri-cache-") as tmp:
            tmp_path = Path(tmp)
            bin_dir = tmp_path / "bin"
            bin_dir.mkdir()
            recorded = tmp_path / "cargo_args.txt"
            recorded_canaries = tmp_path / "canary_args.txt"
            seen_env = tmp_path / "ambient_env.txt"
            stub_cargo = bin_dir / "cargo"
            stub_cargo.write_text(
                "#!/usr/bin/env bash\n"
                f"printf '%s\\n' \"$@\" > '{recorded}'\n"
                f"printf '%s' \"${{ANNEAL_MIRI_CACHE_DIR-UNSET}}\" > '{seen_env}'\n"
            )
            stub_cargo.chmod(0o755)
            scratch_root = tmp_path / "scratch"
            scratch_miri = scratch_root / "miri-cache"

            # Execute the real `audit)` cache-selection logic with
            # `SCRATCH_ROOT` bound directly and stubbed
            # `verify_bwrap_sandbox`/`apply_bundle_env`/`run_pass2_canaries_check`.
            adapted_body = audit_body.replace(
                "cp -rL /opt/anneal-nix/lean-toolchain",
                "mkdir -p",
            )
            harness = (
                "set -euo pipefail\n"
                "unset ANNEAL_MIRI_CACHE_DIR ANNEAL_TEST_ARCHIVE ANNEAL_TEST_CASE AUDIT_SHARD\n"
                f"{parse_audit_fn}\n"
                "HOST_CPUS=4\n"
                "detect_eff_mem_mib() { echo 15984; }\n"
                "resolve_audit_compile_workers() { :; }\n"
                f"export SCRATCH_ROOT='{scratch_root}'\n"
                "HASH_OPT_ARGS=(--config 'profile.dev.package.sha2.opt-level=3')\n"
                "verify_bwrap_sandbox() { :; }\n"
                "apply_bundle_env() { export ANNEAL_TEST_INSTALL_ROOT=/fake/install; }\n"
                f"run_pass2_canaries_check() {{ printf '%s\\n' \"$@\" > '{recorded_canaries}'; }}\n"
                f"{adapted_body}\n"
            )

            def run_audit_probe(cache_path: Path):
                recorded.unlink(missing_ok=True)
                recorded_canaries.unlink(missing_ok=True)
                seen_env.unlink(missing_ok=True)
                env = os.environ.copy()
                env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
                env["ANNEAL_MIRI_CACHE_DIR"] = "/ambient/poison"
                env["ANNEAL_CI_MIRI_CACHE_DIR"] = str(cache_path)
                res = subprocess.run(
                    ["bash", "--noprofile", "--norc", "-c", harness],
                    cwd=tmp_path,
                    env=env,
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertEqual(seen_env.read_text(), "UNSET")
                return (
                    recorded.read_text().splitlines(),
                    recorded_canaries.read_text().splitlines(),
                )

            # 1. Absent cache -> cold build without --miri-cache-dir, while
            # passing the locked offline auditor flags and correspondence gate.
            cold_args, cold_canary_args = run_audit_probe(tmp_path / "missing-cache")
            self.assertIn("--locked", cold_args)
            self.assertIn("--offline", cold_args)
            self.assertIn("anneal-audit", cold_args)
            self.assertIn("--lean", cold_args)
            self.assertIn("/fake/install/lean/bin/lean", cold_args)
            self.assertIn("--require-correspondence", cold_args)
            self.assertNotIn("--miri-cache-dir", cold_args)
            self.assertEqual(
                cold_canary_args,
                ["--lean", "/fake/install/lean/bin/lean"],
            )

            # 2. Writable cache -> passes --miri-cache-dir directly.
            rw_cache = tmp_path / "rw-cache"
            rw_cache.mkdir()
            rw_args, rw_canary_args = run_audit_probe(rw_cache)
            self.assertIn("--miri-cache-dir", rw_args)
            self.assertIn(str(rw_cache), rw_args)
            self.assertEqual(
                rw_canary_args,
                [
                    "--lean",
                    "/fake/install/lean/bin/lean",
                    "--miri-cache-dir",
                    str(rw_cache),
                ],
            )

            # 3. Read-only cache -> copies to scratch and passes scratch dir.
            ro_cache = tmp_path / "ro-cache"
            ro_cache.mkdir()
            (ro_cache / "marker.olean").write_text("olean")
            ro_cache.chmod(0o555)
            try:
                ro_args, ro_canary_args = run_audit_probe(ro_cache)
            finally:
                ro_cache.chmod(0o755)
            if os.geteuid() != 0:
                self.assertIn("--miri-cache-dir", ro_args)
                self.assertIn(str(scratch_miri), ro_args)
                self.assertEqual(
                    ro_canary_args,
                    [
                        "--lean",
                        "/fake/install/lean/bin/lean",
                        "--miri-cache-dir",
                        str(scratch_miri),
                    ],
                )
                self.assertTrue((scratch_miri / "marker.olean").is_file())

        # Exercise `prepare_omnibus_payload`'s cache-directory handling
        # (missing, regular dir, symlink) against stubbed `cargo` and
        # `pack_omnibus_archive.sh`.
        prep_match = re.search(
            r"(?ms)^prepare_omnibus_payload\(\) \{\n.*?\n\}$", self.runner_script
        )
        self.assertIsNotNone(prep_match)
        prep_fn = prep_match.group(0)
        with tempfile.TemporaryDirectory(prefix="anneal-olean-cache-shell-") as tmp:
            tmp_path = Path(tmp)
            checkout_dir = tmp_path / "checkout"
            checkout_dir.mkdir()
            bin_dir = tmp_path / "bin"
            bin_dir.mkdir()
            (checkout_dir / "ci").mkdir()
            pack_args_file = tmp_path / "pack_args.txt"
            for tool_name in ("cargo", "readlink"):
                stub = bin_dir / tool_name
                if tool_name == "readlink":
                    stub.write_text(
                        "#!/usr/bin/env bash\n"
                        'if [[ "${2:-}" == /opt/anneal-nix/* ]]; then\n'
                        "  echo /fake/tc\n"
                        "else\n"
                        '  exec /usr/bin/readlink "$@"\n'
                        "fi\n"
                    )
                else:
                    stub.write_text("#!/usr/bin/env bash\nexit 0\n")
                stub.chmod(0o755)
            stub_pack = checkout_dir / "ci/pack_omnibus_archive.sh"
            stub_pack.write_text(
                "#!/usr/bin/env bash\n"
                f"printf '%s\\n' \"$@\" > '{pack_args_file}'\n"
            )
            stub_pack.chmod(0o755)

            def run_prep_probe(
                cache_path: Path | str,
                base_cache_path: Path | str | None = None,
            ) -> list[str]:
                pack_args_file.unlink(missing_ok=True)
                env = os.environ.copy()
                env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
                env["SCRATCH_ROOT"] = str(tmp_path / "scratch")
                env["ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR"] = str(cache_path)
                if base_cache_path is None:
                    env["ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR"] = str(
                        tmp_path / "missing-base-cache"
                    )
                else:
                    env["ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR"] = str(
                        base_cache_path
                    )
                res = subprocess.run(
                    [
                        "bash",
                        "--noprofile",
                        "--norc",
                        "-c",
                        f"set -euo pipefail\n{prep_fn}\nprepare_omnibus_payload --stage-dir /fake/out\n",
                    ],
                    cwd=checkout_dir,
                    env=env,
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                return pack_args_file.read_text().splitlines()

            missing_args = run_prep_probe(tmp_path / "missing-olean-cache")
            self.assertNotIn("--prebuilt-oleans-cache", missing_args)
            self.assertNotIn("--prebuilt-oleans-base-cache", missing_args)

            real_dir = tmp_path / "real-olean-cache"
            real_dir.mkdir()
            present_args = run_prep_probe(real_dir)
            self.assertIn("--prebuilt-oleans-cache", present_args)
            self.assertIn(str(real_dir), present_args)
            self.assertNotIn("--prebuilt-oleans-base-cache", present_args)

            base_dir = tmp_path / "real-base-cache"
            base_dir.mkdir()
            both_args = run_prep_probe(real_dir, base_dir)
            self.assertIn("--prebuilt-oleans-cache", both_args)
            self.assertIn("--prebuilt-oleans-base-cache", both_args)
            self.assertIn(str(base_dir), both_args)

            in_checkout_dir = checkout_dir / "in-checkout-cache"
            in_checkout_dir.mkdir()
            in_checkout_args = run_prep_probe(in_checkout_dir, in_checkout_dir)
            self.assertNotIn("--prebuilt-oleans-cache", in_checkout_args)
            self.assertNotIn("--prebuilt-oleans-base-cache", in_checkout_args)

            root_args = run_prep_probe("/", "/")
            self.assertNotIn("--prebuilt-oleans-cache", root_args)
            self.assertNotIn("--prebuilt-oleans-base-cache", root_args)

            link_dir = tmp_path / "link-olean-cache"
            link_dir.symlink_to(real_dir, target_is_directory=True)
            link_args = run_prep_probe(link_dir, link_dir)
            self.assertNotIn("--prebuilt-oleans-cache", link_args)
            self.assertNotIn("--prebuilt-oleans-base-cache", link_args)
            link_slash_args = run_prep_probe(f"{link_dir}/", f"{link_dir}/")
            self.assertNotIn("--prebuilt-oleans-cache", link_slash_args)
            self.assertNotIn("--prebuilt-oleans-base-cache", link_slash_args)

        pack_script = (REPO_ROOT / "ci/pack_omnibus_archive.sh").read_text(encoding="utf-8")
        self.assertIn('--checkout-root "$anneal_root"', pack_script)
        self.assertIn('--checkout-root "$lean_foundation"', pack_script)
        self.assertIn('--prebuilt-oleans-base-cache)', pack_script)
        self.assertIn('--base-cache-dir "$prebuilt_oleans_base_cache"', pack_script)

    def test_runner_optimization_sandbox_and_python_isolation_invariants(self):
        self.assertIn('HOST_CPUS="$(detect_host_cpus)"', self.runner_script)
        self.assertIn(
            'CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-$DEFAULT_JOBS}"',
            self.runner_script,
        )
        self.assertIn(
            'RUST_TEST_THREADS="${RUST_TEST_THREADS:-$DEFAULT_JOBS}"',
            self.runner_script,
        )
        self.assertIn("CARGO_NET_OFFLINE=true", self.runner_script)
        self.assertIn('ANNEAL_TEST_JOBS="4"', self.runner_script)

        for pkg in ("cpufeatures", "digest", "sha2", "zstd-sys"):
            self.assertIn(
                f"--config 'profile.dev.package.{pkg}.opt-level=3'",
                self.runner_script,
            )

        for mode_header in (
            "sandbox)",
            "audit)",
            "ws-meta)",
            "rustc-capture-ops)",
            "pass1-theory)",
            "zerocopy-smoke)",
            "ws-test)",
            "installed-smoke)",
            "dogfood-full)",
        ):
            idx = self.runner_script.index(f"  {mode_header}\n")
            end = self.runner_script.index("\n    ;;", idx)
            window = self.runner_script[idx:end]
            self.assertIn("verify_bwrap_sandbox", window, mode_header)

        for sandbox_test in (
            "sandbox_escape_vectors_blocked_in_tier1_and_tier2",
            "wall_clock_timeout_kills_process_group_in_tier1_and_tier2",
            "tier1_as_pid1_prevents_post_exit_out_writes",
        ):
            self.assertIn(sandbox_test, self.runner_script)

        self.assertIn(
            "cargo package --allow-dirty --no-verify --offline --registry crates-io",
            self.runner_script,
        )
        self.assertIn(
            'cargo build --locked --offline --manifest-path "$PREPARED_MANIFEST"',
            self.runner_script,
        )
        self.assertIn(
            'cargo test --locked --offline --manifest-path "$PREPARED_MANIFEST" --no-run',
            self.runner_script,
        )
        self.assertIn("ci/probe_alpha.py --cli /cargo-anneal", self.runner_script)
        self.assertIn("ci/verify_starnix_e2e.py", self.runner_script)
        self.assertIn("ci/verify_zerocopy.py", self.runner_script)

        # Every inline python3 heredoc in run_anneal_check.sh must run with
        # `-I -B` so repository files cannot shadow stdlib modules.
        heredocs = list(re.finditer(r"python3\b[^;\n]*<<", self.runner_script))
        self.assertGreaterEqual(len(heredocs), 1)
        for match in heredocs:
            self.assertIn("python3 -I -B -", match.group(0))

    def test_scoped_check_ci_python_import_closure(self):
        """Every explicitly-listed ci/*.py input in checks/caches must include its transitive ci/*.py imports."""
        import ast

        ci_dir = REPO_ROOT / "ci"
        ci_mods = {p.stem: f"ci/{p.name}" for p in ci_dir.glob("*.py")}

        def direct_ci_imports(rel_path: str) -> set[str]:
            tree = ast.parse((REPO_ROOT / rel_path).read_text(encoding="utf-8"))
            found: set[str] = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        mod = alias.name.split(".")[0]
                        if mod in ci_mods:
                            found.add(ci_mods[mod])
                elif isinstance(node, ast.ImportFrom) and node.module:
                    mod = node.module.split(".")[0]
                    if mod in ci_mods:
                        found.add(ci_mods[mod])
            return found

        scoped_targets = [
            (f"check:{check['id']}", check)
            for check in self.checks_cfg["checks"]
        ] + [
            (f"cache:{cache_id}", cache_cfg)
            for cache_id, cache_cfg in self.checks_cfg.get("caches", {}).items()
        ]
        for target_label, target_cfg in scoped_targets:
            includes = [
                pat
                for entry in target_cfg.get("inputs", [])
                if entry.get("kind") == "glob"
                for pat in entry.get("include", [])
            ]
            if any(pat in ("**", "ci/**", "ci/*.py") for pat in includes):
                continue
            explicit_py = {
                pat for pat in includes if pat.startswith("ci/") and pat.endswith(".py")
            }
            if not explicit_py:
                continue
            missing: set[str] = set()
            seen: set[str] = set()
            stack = list(explicit_py)
            while stack:
                cur = stack.pop()
                if cur in seen:
                    continue
                seen.add(cur)
                if cur not in explicit_py:
                    missing.add(cur)
                for dep in direct_ci_imports(cur):
                    if dep not in seen:
                        stack.append(dep)
            self.assertEqual(
                missing,
                set(),
                f"{target_label} is missing transitive ci/*.py imports: {sorted(missing)}",
            )

    def test_anneal_audit_inputs_cover_cargo_boundary_scan_trees(self):
        """`anneal-cargo-boundary` covers full `trusted/**`, `tests/**`,
        `crates/**`, and `tools/**`, while `anneal-audit` retains workspace
        manifests, test sources, and root overrides."""
        checks_by_id = {c["id"]: c for c in self.checks_cfg["checks"]}
        cargo_boundary = checks_by_id["anneal-cargo-boundary"]
        cb_includes = {
            pat
            for entry in cargo_boundary.get("inputs", [])
            if entry.get("kind") == "glob"
            for pat in entry.get("include", [])
        }
        self.assertTrue(
            any(
                entry.get("kind") == "cargo_workspace"
                and entry.get("manifest_path") == "Cargo.toml"
                for entry in cargo_boundary.get("inputs", [])
            ),
            "anneal-cargo-boundary must include root cargo_workspace inputs",
        )
        root_override_globs = (
            "experimental",
            "experimental/**",
            "[eE][xX][pP][eE][rR][iI][mM][eE][nN][tT][aA][lL]",
            "[eE][xX][pP][eE][rR][iI][mM][eE][nN][tT][aA][lL]/**",
            ".cargo",
            ".cargo/**",
            ".gitmodules",
            "rust-toolchain",
            "rust-toolchain.toml",
            "rust-toolchain.*",
            ".[cC][aA][rR][gG][oO]",
            ".[cC][aA][rR][gG][oO]/**",
            ".[gG][iI][tT][mM][oO][dD][uU][lL][eE][sS]",
            "[rR][uU][sS][tT]-[tT][oO][oO][lL][cC][hH][aA][iI][nN]",
            "[rR][uU][sS][tT]-[tT][oO][oO][lL][cC][hH][aA][iI][nN].*",
        )
        for required in (
            "flake.nix",
            "flake.lock",
            "trusted/root-manifest.sha256",
            "trusted/**",
            "theory/bundle-manifest.json",
            "theory/Anneal/**",
            "tests/**",
            "crates/**",
            "tools/**",
            *root_override_globs,
        ):
            self.assertIn(
                required,
                cb_includes,
                f"anneal-cargo-boundary must include {required!r} so cargo_boundary scans cannot miss overrides or symlinks",
            )

        audit = checks_by_id["anneal-audit"]
        includes = {
            pat
            for entry in audit.get("inputs", [])
            if entry.get("kind") == "glob"
            for pat in entry.get("include", [])
        }
        for required in (
            "Cargo.toml",
            "Cargo.lock",
            "flake.nix",
            "flake.lock",
            "trusted/**",
            "theory/**",
            "correspondence/**",
            "vendor/lean-miri/**",
            "vendor/minirust/**",
            "tests/**/Cargo.toml",
            "tests/**/build.rs",
            "tests/**/src/**",
            "crates/**/Cargo.toml",
            "crates/**/Cargo.lock",
            "crates/**/build.rs",
            "tools/**/Cargo.toml",
            "tools/**/Cargo.lock",
            "tools/**/build.rs",
            *root_override_globs,
        ):
            self.assertIn(
                required,
                includes,
                f"anneal-audit must include {required!r}",
            )

        pass1_theory = checks_by_id["anneal-pass1-theory"]
        pass1_includes = {
            pat
            for entry in pass1_theory.get("inputs", [])
            if entry.get("kind") == "glob"
            for pat in entry.get("include", [])
        }
        for required in (
            "Cargo.toml",
            "Cargo.lock",
            "flake.nix",
            "flake.lock",
            "trusted/**",
            "theory/**",
            "correspondence/**",
            "vendor/lean-miri/**",
            "vendor/minirust/UPSTREAM_PIN.json",
            "tests/**/Cargo.toml",
            "tests/**/build.rs",
            "tests/**/src/**",
            "crates/**/Cargo.toml",
            "crates/**/Cargo.lock",
            "crates/**/build.rs",
            "tools/**/Cargo.toml",
            "tools/**/Cargo.lock",
            "tools/**/build.rs",
            *root_override_globs,
        ):
            self.assertIn(
                required,
                pass1_includes,
                f"anneal-pass1-theory must include {required!r} so anneal-audit "
                "hygiene, vendor pin, and correspondence provenance checks pass",
            )
        for required in (
            "ci/check_pass2_canaries.py",
            "ci/fixtures/canaries/**",
        ):
            self.assertIn(
                required,
                includes,
                f"anneal-audit must include {required!r}",
            )
        for non_canary_cid in ("anneal-ws-meta", "anneal-ws-test"):
            non_canary_includes = {
                pat
                for entry in checks_by_id[non_canary_cid].get("inputs", [])
                if entry.get("kind") == "glob"
                for pat in entry.get("include", [])
            }
            self.assertNotIn("ci/check_pass2_canaries.py", non_canary_includes)
            self.assertNotIn("ci/fixtures/canaries/**", non_canary_includes)
        self.assertNotIn("crates/**", includes)
        self.assertNotIn("tools/**", includes)
        expected_excludes = {
            "target/**",
            "tools/*/target/**",
            "crates/*/target/**",
        }
        for check_name, chk in (
            ("anneal-cargo-boundary", cargo_boundary),
            ("anneal-audit", audit),
        ):
            excludes = {
                pat
                for entry in chk.get("inputs", [])
                if entry.get("kind") == "glob"
                for pat in entry.get("exclude", [])
            }
            self.assertEqual(
                excludes,
                expected_excludes,
                f"{check_name} must not broaden target excludes past base depth",
            )
        # Verify case-variant root overrides and multi-segment experimental
        # paths match via segment-aware POSIX globbing (Python 3.11+).
        import fnmatch

        def _posix_glob_match(path_str: str, pat_str: str) -> bool:
            p_parts = [s for s in path_str.split("/") if s]
            g_parts = [s for s in pat_str.split("/") if s]

            def _rec(pi: int, gi: int) -> bool:
                if gi == len(g_parts):
                    return pi == len(p_parts)
                if g_parts[gi] == "**":
                    return _rec(pi, gi + 1) or (
                        pi < len(p_parts) and _rec(pi + 1, gi)
                    )
                if pi == len(p_parts):
                    return False
                return fnmatch.fnmatchcase(p_parts[pi], g_parts[gi]) and _rec(
                    pi + 1, gi + 1
                )

            return _rec(0, 0)

        for check_name, pats in (
            ("anneal-cargo-boundary", cb_includes),
            ("anneal-audit", includes),
        ):
            for variant in (
                ".CARGO/config.toml",
                ".Cargo/config",
                "Rust-Toolchain.toml",
                "RUST-TOOLCHAIN",
                ".GITMODULES",
                "Experimental/Cargo.toml",
                "Experimental/demo/Cargo.toml",
                "experimental/.cargo/config.toml",
            ):
                matched = any(_posix_glob_match(variant, pat) for pat in pats)
                self.assertTrue(
                    matched,
                    f"{check_name} inputs must match override/case-variant {variant!r}",
                )
        for tests_path in (
            "tests/.cargo/config.toml",
            "tests/rust-toolchain.toml",
            "tests/.gitmodules",
            "tests/audit/Cargo.lock",
            "tests/rogue/cargo.toml",
            "tests/evil_link",
            "tests/corpora/evil_link",
        ):
            self.assertTrue(
                any(_posix_glob_match(tests_path, pat) for pat in cb_includes),
                f"anneal-cargo-boundary inputs must match tests/ path {tests_path!r}",
            )

    def test_pr_workflow_cancels_superseded_runs_while_trusted_does_not(self):
        self.assertEqual(
            self.pr_wf.get("concurrency"),
            {
                "group": (
                    "${{ github.run_attempt == '1' && "
                    "format('ci-core-pr-{0}', github.event.pull_request.number) || "
                    "format('ci-core-pr-{0}-rerun-{1}-{2}', "
                    "github.event.pull_request.number, github.run_id, github.run_attempt) }}"
                ),
                "cancel-in-progress": "${{ github.run_attempt == '1' }}",
            },
        )
        self.assertNotIn("concurrency", self.trusted_wf)
