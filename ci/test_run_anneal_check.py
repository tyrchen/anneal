# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit and behavioral tests for `run_anneal_check.sh` and `pack_omnibus_archive.sh`.

Both `anneal/flake.nix` and `anneal/ci/run_anneal_check.sh` delegate omnibus
staging, exclusion filtering, `libLLVM`/`librustc_driver` symlink deduplication,
and single-pass archive verification to `anneal/ci/pack_omnibus_archive.sh`.
These tests verify that wiring and exercise `pack_omnibus_archive.sh` directly.
"""

import ctypes
import functools
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import tomllib
import unittest


ANNEAL_ROOT = Path(__file__).resolve().parent.parent
REPO_ROOT = ANNEAL_ROOT
SCRIPT = ANNEAL_ROOT / "ci" / "run_anneal_check.sh"
PACK_SCRIPT = ANNEAL_ROOT / "ci" / "pack_omnibus_archive.sh"
CHECK_BUNDLE_TREE = ANNEAL_ROOT / "ci" / "check_bundle_tree.py"
FLAKE = ANNEAL_ROOT / "flake.nix"
CHECKS_TOML = REPO_ROOT / "ci" / "checks.toml"
ANNEAL_TC_DOCKERFILE = REPO_ROOT / "ci" / "docker" / "anneal-tc.Dockerfile"
ANNEAL_FLAKE_EVAL_DOCKERFILE = (
    REPO_ROOT / "ci" / "docker" / "anneal-flake-eval.Dockerfile"
)


def shell_function(text: str, name: str) -> str:
    match = re.search(rf"^{name}\(\) \{{\n.*?^\}}\n", text, re.M | re.S)
    if match is None:
        raise AssertionError(f"function {name} not found")
    return match.group(0)


def case_branch(text: str, label: str) -> str:
    match = re.search(rf"^  {re.escape(label)}\)\n(.*?)^    ;;$", text, re.M | re.S)
    if match is None:
        raise AssertionError(f"case branch {label!r} not found")
    return match.group(1)


@functools.lru_cache(maxsize=None)
def _linux_shared_lib_bytes(soname: str) -> bytes:
    """Return valid host ELF shared-library bytes for `soname` on Linux."""
    if not sys.platform.startswith("linux"):
        return b""
    try:
        ctypes.CDLL(soname)
    except OSError:
        pass
    stem = soname.split(".so", 1)[0] + ".so"
    maps_path = Path("/proc/self/maps")
    if maps_path.is_file():
        for line in maps_path.read_text(encoding="utf-8", errors="replace").splitlines():
            parts = line.strip().split(None, 5)
            if len(parts) < 6 or not parts[5].startswith("/"):
                continue
            cand = Path(parts[5])
            if (cand.name == soname or cand.name.startswith(stem)) and cand.is_file():
                data = cand.read_bytes()
                if data.startswith(b"\x7fELF"):
                    return data
    for lib_dir in (
        "/lib/x86_64-linux-gnu",
        "/usr/lib/x86_64-linux-gnu",
        "/lib/aarch64-linux-gnu",
        "/usr/lib/aarch64-linux-gnu",
        "/lib64",
        "/usr/lib64",
        "/lib",
        "/usr/lib",
    ):
        cand = Path(lib_dir) / soname
        if cand.is_file():
            data = cand.read_bytes()
            if data.startswith(b"\x7fELF"):
                return data
    return b""


def _tagged_shared_lib_bytes(soname: str, tag: bytes, *, platform: str) -> bytes:
    prefix = _linux_shared_lib_bytes(soname) if platform == "linux" else b""
    return (prefix + b"\n" + tag) if prefix else tag


def tree_digest(tree_dir: Path) -> str:
    files = []
    for cur, _dirs, names in os.walk(tree_dir, followlinks=False):
        cur_p = Path(cur)
        for name in names:
            fp = cur_p / name
            files.append((fp.relative_to(tree_dir).as_posix(), fp))
    files.sort(key=lambda item: item[0].encode("utf-8"))
    h = hashlib.sha256()
    for rel, fp in files:
        fh = hashlib.sha256(fp.read_bytes())
        h.update(rel.encode("utf-8"))
        h.update(b"\0")
        h.update(fh.digest())
    return h.hexdigest()


class OmnibusPackWiringTests(unittest.TestCase):
    def setUp(self) -> None:
        self.flake_text = FLAKE.read_text(encoding="utf-8")
        self.script_text = SCRIPT.read_text(encoding="utf-8")
        self.pack_text = PACK_SCRIPT.read_text(encoding="utf-8")

    def test_pack_script_is_executable_and_single_pass_verified(self) -> None:
        mode = PACK_SCRIPT.stat().st_mode
        self.assertTrue(mode & stat.S_IXUSR, "pack_omnibus_archive.sh must be executable")
        self.assertEqual(
            self.pack_text.count("zstd -dc "),
            1,
            "archive verification must decompress the .tar.zst in a single pass",
        )
        self.assertIn("-12 --long=27", self.pack_text)

    def test_flake_and_run_script_both_invoke_canonical_pack_script(self) -> None:
        start = self.flake_text.index("omnibus-archive = pkgs.stdenv.mkDerivation {")
        end = self.flake_text.index("release-check-python =", start)
        omnibus_section = self.flake_text[start:end]

        self.assertIn("packOmnibusScript = ./ci/pack_omnibus_archive.sh;", omnibus_section)
        self.assertIn("minirustUpstreamPin = ./vendor/minirust/UPSTREAM_PIN.json;", omnibus_section)
        self.assertIn('--minirust-upstream-pin "$minirustUpstreamPin"', omnibus_section)
        self.assertIn("targetSpecPreflight = ./trusted/audit/SpecPreflight.lean;", omnibus_section)
        self.assertIn('--target-spec-preflight "$targetSpecPreflight"', omnibus_section)
        self.assertIn('bash "$packOmnibusScript"', omnibus_section)
        self.assertIn("darwin.cctools", omnibus_section)
        self.assertIn("darwin.sigtool", omnibus_section)
        self.assertNotIn("--exclude=", omnibus_section)
        self.assertNotIn("excluded_patterns", omnibus_section)
        self.assertNotIn("zstd -dc", omnibus_section)

        self.assertIn("./ci/pack_omnibus_archive.sh", self.script_text)
        self.assertIn('--minirust-upstream-pin "$minirust_upstream_pin"', self.pack_text)
        self.assertNotIn("--exclude=", self.script_text)
        self.assertNotIn("excluded_patterns", self.script_text)
        self.assertNotIn("zstd -dc", self.script_text)

    def test_ws_test_stages_directly_while_installed_smoke_packs_archive(self) -> None:
        ci_tests_mode = case_branch(self.script_text, "ci-tests")
        clippy_mode = case_branch(self.script_text, "clippy")
        ws_test = case_branch(self.script_text, "ws-test")
        ws_meta = case_branch(self.script_text, "ws-meta")
        installed_smoke = case_branch(self.script_text, "installed-smoke")

        self.assertIn("export ANNEAL_CI_STRICT=1", ci_tests_mode)
        self.assertTrue(
            any(
                line.strip()
                == '"$PY_BIN" -I -B ./ci/check_phase0_tripwires.py --mode tree'
                for line in ci_tests_mode.splitlines()
            ),
            "ci-tests must invoke check_phase0_tripwires.py --mode tree",
        )
        self.assertNotIn(
            "check_taxonomy_lockstep.py",
            ci_tests_mode,
            "ci-tests must not enforce retired taxonomy lockstep",
        )
        self.assertTrue(
            any(
                line.strip() == '"$PY_BIN" -I -B ./ci/check_unstable_registry.py'
                for line in ci_tests_mode.splitlines()
            ),
            "ci-tests must invoke check_unstable_registry.py",
        )
        self.assertTrue(
            any(
                line.strip() == '"$PY_BIN" -I -B ./ci/check_cartridges_lock.py'
                for line in ci_tests_mode.splitlines()
            ),
            "ci-tests must invoke check_cartridges_lock.py",
        )
        self.assertTrue(
            any(
                line.strip() == '"$PY_BIN" -I -B ./ci/check_codeowners_boundary.py'
                for line in ci_tests_mode.splitlines()
            ),
            "ci-tests must invoke check_codeowners_boundary.py",
        )
        self.assertIn(
            "/usr/bin/python3 -I -B ci/check_codeowners_boundary.py",
            [line.strip() for line in
             case_branch(self.script_text, "structure-lint").splitlines()],
            "structure-lint must invoke check_codeowners_boundary.py",
        )
        self.assertTrue(
            any(
                line.strip() == '"$PY_BIN" -I -B ./ci/check_experimental_isolation.py'
                for line in ci_tests_mode.splitlines()
            ),
            "ci-tests must invoke check_experimental_isolation.py",
        )
        self.assertIn("./ci/check_pass2_canaries.py", ci_tests_mode)
        self.assertIn("--test cli --test inspect", clippy_mode)
        self.assertIn("--lib --target wasm32-unknown-unknown", clippy_mode)

        self.assertIn('stage_ws_toolchain_root "$INSTALL_ROOT"', ws_test)
        self.assertNotIn("build_omnibus_archive", ws_test)
        self.assertNotIn("--zstd", ws_test)
        # `ws-test` routes `check_mir_differential.py` and the four 4-thread
        # heavy test groups onto dedicated `heavy-*` shards while metadata/doc
        # checks live exclusively in `ws-meta`.
        self.assertIn('parse_ws_test_shard_spec "$SHARD_SPEC"', ws_test)
        self.assertIn('WS_SHARD_KIND" == "heavy-diff"', ws_test)
        self.assertIn("ci/check_mir_differential.py", ws_test)
        self.assertIn('-E "not (${WS_HEAVY_ALL})"', ws_test)

        for cmd_fragment in (
            "--example regenerate_bundle",
            "-p cargo-anneal --no-default-features",
            "-p cargo-anneal-tests --no-default-features",
            "--test cli --test inspect",
            "cargo test --workspace --locked --offline",
            "--doc",
            "--crate-name anneal_core_verified",
            "anneal-tcb-verify\" check-unstable-channel",
        ):
            self.assertIn(cmd_fragment, ws_meta)
            self.assertNotIn(cmd_fragment, ws_test)

        self.assertIn('build_omnibus_archive "$ARCHIVE_PATH"', installed_smoke)
        self.assertIn('setup --local-archive "$ARCHIVE_PATH"', installed_smoke)
        self.assertIn("./bundled_resources.rs", installed_smoke)
        self.assertIn("./bundled_theory.json", installed_smoke)

    def test_ws_meta_preserves_internal_lean_symlinks(self) -> None:
        ws_meta = case_branch(self.script_text, "ws-meta")
        self.assertNotIn("cp -rL", ws_meta)
        self.assertIn('LEAN_TC="$(readlink -f /opt/anneal-nix/lean-toolchain)"', ws_meta)
        self.assertIn('cp -r "$LEAN_TC" "$INSTALL_ROOT/lean"', ws_meta)
        self.assertIn('chmod -R u+w "$INSTALL_ROOT/lean"', ws_meta)

        start = ws_meta.index('    INSTALL_CACHE="')
        end = ws_meta.index('    apply_bundle_env ')
        stage_snippet = ws_meta[start:end]

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            lean_store = tmp_path / "nix-store-lean"
            (lean_store / "bin").mkdir(parents=True)
            (lean_store / "lib").mkdir(parents=True)
            (lean_store / "bin" / "lean").write_text("#!/bin/sh\n")
            (lean_store / "lib" / "libLLVM.so.22.1").write_bytes(b"elf")
            (lean_store / "lib" / "libLLVM.so").symlink_to("libLLVM.so.22.1")
            top_link = tmp_path / "lean-toolchain-link"
            top_link.symlink_to(lean_store)
            scratch_root = tmp_path / "scratch"
            scratch_root.mkdir()

            for root_dir, _, files in os.walk(lean_store):
                for name in files:
                    p = Path(root_dir) / name
                    if not p.is_symlink():
                        p.chmod(0o444)
                Path(root_dir).chmod(0o555)
            try:
                adapted = stage_snippet.replace(
                    "/opt/anneal-nix/lean-toolchain", str(top_link)
                )
                subprocess.run(
                    [
                        "bash",
                        "-euo",
                        "pipefail",
                        "-c",
                        f'export SCRATCH_ROOT="{scratch_root}"\n{adapted}',
                    ],
                    check=True,
                    capture_output=True,
                    text=True,
                )
            finally:
                for root_dir, _, files in os.walk(lean_store, topdown=False):
                    Path(root_dir).chmod(0o755)
                    for name in files:
                        p = Path(root_dir) / name
                        if not p.is_symlink():
                            p.chmod(0o644)

            staged = scratch_root / "anneal-ws-meta-toolchain/anneal/toolchain/extracted/lean"
            self.assertFalse(staged.is_symlink())
            self.assertTrue(staged.is_dir())
            llvm_real = staged / "lib" / "libLLVM.so.22.1"
            llvm_link = staged / "lib" / "libLLVM.so"
            self.assertFalse(llvm_real.is_symlink())
            self.assertTrue(llvm_real.is_file())
            self.assertTrue(stat.S_IMODE(llvm_real.stat().st_mode) & stat.S_IWUSR)
            self.assertTrue(llvm_link.is_symlink())
            self.assertEqual(os.readlink(llvm_link), "libLLVM.so.22.1")

    def test_checks_toml_and_dockerfile_wire_pack_script_and_ws_meta(self) -> None:
        data = tomllib.loads(CHECKS_TOML.read_text(encoding="utf-8"))
        checks = {c["id"]: c for c in data["checks"]}

        flake_eval = checks["anneal-flake-eval"]
        flake_globs = [
            pat
            for inp in flake_eval["inputs"]
            if inp.get("kind") == "glob"
            for pat in inp.get("include", [])
        ]
        self.assertIn("ci/pack_omnibus_archive.sh", flake_globs)

        ci_tests = checks["anneal-ci-tests"]
        ci_tests_globs = [
            pat
            for inp in ci_tests["inputs"]
            if inp.get("kind") == "glob"
            for pat in inp.get("include", [])
        ]
        self.assertIn("ci/**", ci_tests_globs)
        self.assertEqual(
            ci_tests["command"], ["./ci/run_anneal_check.sh", "ci-tests"]
        )
        self.assertIn("trusted/**", ci_tests_globs)
        self.assertIn("tests/**", ci_tests_globs)

        self.assertIn("anneal-ws-meta", checks)
        ws_meta = checks["anneal-ws-meta"]
        ws_test = checks["anneal-ws-test"]
        self.assertEqual(ws_meta["image"], ws_test["image"])
        self.assertEqual(ws_meta["sandbox"], ws_test["sandbox"])
        self.assertEqual(ws_meta["runner"], ws_test["runner"])
        self.assertEqual(ws_meta.get("workdir"), ws_test.get("workdir"))
        self.assertEqual(ws_test["inputs"], ws_meta["inputs"])
        self.assertEqual(ws_meta["command"], ["./ci/run_anneal_check.sh", "ws-meta"])

        dockerfile_text = ANNEAL_TC_DOCKERFILE.read_text(encoding="utf-8")
        self.assertIn("/tmp/anneal-seed/anneal/ci/pack_omnibus_archive.sh", dockerfile_text)
        flake_eval_df_text = ANNEAL_FLAKE_EVAL_DOCKERFILE.read_text(encoding="utf-8")
        self.assertIn(
            "/tmp/anneal-seed/anneal/ci/pack_omnibus_archive.sh",
            flake_eval_df_text,
        )


class PackOmnibusArchiveBehaviorTests(unittest.TestCase):
    RUST_TARGET = "x86_64-unknown-linux-gnu"

    def _require_tools(self, *tools: str) -> None:
        missing = [tool for tool in tools if shutil.which(tool) is None]
        if missing:
            msg = f"required tools missing from PATH: {', '.join(missing)}"
            if os.environ.get("ANNEAL_CI_STRICT") == "1":
                self.fail(msg)
            self.skipTest(msg)

    def build_fixture(
        self,
        root: Path,
        *,
        platform: str = "linux",
        rust_target: str | None = None,
        duplicate_llvm_identical: bool = True,
        leak_prebuilt_canary: bool = False,
        leak_prebuilt_umbrella: bool = False,
        leak_prebuilt_experimental: bool = False,
        manifest_extra_paths: list[str] | None = None,
        tamper_lock: bool = False,
        plant_sysroot_symlink: bool = False,
        capture_already_needs_libz: bool = False,
        leak_elf_rpath_nix_store: bool = False,
        extra_elf_needed: str | None = None,
        leak_darwin_nix_dylib: bool = False,
        rustdoc_as_dir: bool = False,
    ) -> dict[str, Path]:
        target = rust_target or (
            self.RUST_TARGET if platform == "linux" else "aarch64-apple-darwin"
        )
        rust_tc = root / "nix-rust-toolchain"
        lean_tc = root / "nix-lean-toolchain"
        anneal = root / "anneal"
        fake_bin = root / "fake-bin"
        runtime_libs = root / "runtime-libs"
        work_dir = root / "work"

        for d in (rust_tc, lean_tc, anneal, fake_bin, runtime_libs, work_dir):
            d.mkdir(parents=True, exist_ok=True)

        # Stateful fake `patchelf` so Linux ELF rewriting and post-rewrite
        # closure checks run cleanly without host `patchelf` installed.
        patchelf_log = root / "patchelf.log"
        patchelf_state = root / "patchelf_state.json"
        initial_needed = (
            ["libz.so.1", "libc.so.6"]
            if capture_already_needs_libz
            else ["libc.so.6"]
        )
        if extra_elf_needed is not None:
            initial_needed.append(extra_elf_needed)
        patchelf_state.write_text(
            json.dumps(
                {
                    "interp": "/nix/store/fake-glibc/lib/ld-linux-x86-64.so.2",
                    "rpath": "/nix/store/fake-rustc/lib",
                    "needed": initial_needed,
                    "leak_rpath": leak_elf_rpath_nix_store,
                }
            ),
            encoding="utf-8",
        )
        patchelf = fake_bin / "patchelf"
        patchelf.write_text(
            f"#!{sys.executable}\n"
            "import json, sys\n"
            "from pathlib import Path\n"
            f"log = Path({str(patchelf_log)!r})\n"
            f"state_p = Path({str(patchelf_state)!r})\n"
            "args = sys.argv[1:]\n"
            "with log.open('a', encoding='utf-8') as f:\n"
            "    f.write(' '.join(args) + '\\n')\n"
            "st = json.loads(state_p.read_text(encoding='utf-8'))\n"
            "if args[:1] == ['--print-interpreter']:\n"
            "    if args[1].endswith('/rustc'):\n"
            "        print('/lib64/ld-linux-x86-64.so.2')\n"
            "    else:\n"
            "        print(st['interp'])\n"
            "elif args[:1] == ['--print-rpath']:\n"
            "    print('/nix/store/leaked/lib' if st['leak_rpath'] else st['rpath'])\n"
            "elif args[:1] == ['--print-needed']:\n"
            "    for lib in st['needed']:\n"
            "        print(lib)\n"
            "else:\n"
            "    i = 0\n"
            "    while i < len(args):\n"
            "        if args[i] == '--set-interpreter':\n"
            "            st['interp'] = args[i + 1]\n"
            "            i += 2\n"
            "        elif args[i] == '--set-rpath':\n"
            "            st['rpath'] = args[i + 1]\n"
            "            i += 2\n"
            "        elif args[i] == '--add-needed':\n"
            "            st['needed'].append(args[i + 1])\n"
            "            i += 2\n"
            "        else:\n"
            "            i += 1\n"
            "    state_p.write_text(json.dumps(st), encoding='utf-8')\n",
            encoding="utf-8",
        )
        patchelf.chmod(0o755)

        # Stateful fake Darwin Mach-O tools (`otool`, `install_name_tool`,
        # `codesign`) so Darwin Nix-store stripping and closure checks run on
        # Linux CI runners too.
        darwin_log = root / "darwin_tools.log"
        macho_state = root / "macho_state.json"
        initial_dylibs = [
            "/nix/store/abc-libiconv/lib/libiconv.2.dylib",
            "/nix/store/def-zlib/lib/libz.dylib",
            "/usr/lib/libSystem.B.dylib",
        ]
        if leak_darwin_nix_dylib:
            initial_dylibs.append("/nix/store/xyz-extra/lib/libextra.dylib")
        macho_state.write_text(
            json.dumps(
                {
                    "dylibs": initial_dylibs,
                    "rpaths": ["/nix/store/abc-rustc/lib"],
                }
            ),
            encoding="utf-8",
        )
        otool = fake_bin / "otool"
        otool.write_text(
            f"#!{sys.executable}\n"
            "import json, sys\n"
            "from pathlib import Path\n"
            f"log = Path({str(darwin_log)!r})\n"
            f"state_p = Path({str(macho_state)!r})\n"
            "args = sys.argv[1:]\n"
            "with log.open('a', encoding='utf-8') as f:\n"
            "    f.write('otool ' + ' '.join(args) + '\\n')\n"
            "st = json.loads(state_p.read_text(encoding='utf-8'))\n"
            "if args[:1] == ['-L']:\n"
            "    print(f'{args[1]}:')\n"
            "    for d in st['dylibs']:\n"
            "        print(f'\\t{d} (compatibility version 1.0.0, current version 1.0.0)')\n"
            "elif args[:1] == ['-l']:\n"
            "    for idx, rp in enumerate(st['rpaths']):\n"
            "        print(f'Load command {idx}')\n"
            "        print('          cmd LC_RPATH')\n"
            "        print('      cmdsize 48')\n"
            "        print(f'         path {rp} (offset 12)')\n",
            encoding="utf-8",
        )
        otool.chmod(0o755)

        install_name_tool = fake_bin / "install_name_tool"
        install_name_tool.write_text(
            f"#!{sys.executable}\n"
            "import json, sys\n"
            "from pathlib import Path\n"
            f"log = Path({str(darwin_log)!r})\n"
            f"state_p = Path({str(macho_state)!r})\n"
            "args = sys.argv[1:]\n"
            "with log.open('a', encoding='utf-8') as f:\n"
            "    f.write('install_name_tool ' + ' '.join(args) + '\\n')\n"
            "st = json.loads(state_p.read_text(encoding='utf-8'))\n"
            "if args[:1] == ['-change']:\n"
            "    old, new = args[1], args[2]\n"
            "    st['dylibs'] = [new if d == old else d for d in st['dylibs']]\n"
            "elif args[:1] == ['-delete_rpath']:\n"
            "    st['rpaths'] = [rp for rp in st['rpaths'] if rp != args[1]]\n"
            "elif args[:1] == ['-add_rpath']:\n"
            "    st['rpaths'].append(args[1])\n"
            "state_p.write_text(json.dumps(st), encoding='utf-8')\n",
            encoding="utf-8",
        )
        install_name_tool.chmod(0o755)

        codesign = fake_bin / "codesign"
        codesign.write_text(
            f"#!{sys.executable}\n"
            "import sys\n"
            "from pathlib import Path\n"
            f"log = Path({str(darwin_log)!r})\n"
            "with log.open('a', encoding='utf-8') as f:\n"
            "    f.write('codesign ' + ' '.join(sys.argv[1:]) + '\\n')\n",
            encoding="utf-8",
        )
        codesign.chmod(0o755)

        # Synthetic Rust toolchain with both required and excluded payloads.
        # Use `#!/bin/sh` (never `#!/usr/bin/env bash`) and loadable ELF bytes
        # for `libgcc_s.so.1` / `libz.so.1` so `LD_LIBRARY_PATH="$rust_tc/lib"`
        # cannot break `uutils` `/usr/bin/env` or Nix `bash` on Linux runners.
        rustc_bin = rust_tc / "bin" / "rustc"
        rustc_bin.parent.mkdir(parents=True, exist_ok=True)
        rustc_bin.write_text(
            f"#!/bin/sh\necho 'rustc 1.99.0-nightly'\necho 'host: {target}'\n",
            encoding="utf-8",
        )
        rustc_bin.chmod(0o755)
        stale_libz = _tagged_shared_lib_bytes(
            "libz.so.1", b"stale-rust-libz", platform=platform
        )
        stale_libgcc = _tagged_shared_lib_bytes(
            "libgcc_s.so.1", b"stale-rust-libgcc", platform=platform
        )
        rust_files = {
            "bin/cargo": b"cargo-bin",
            "bin/rustdoc": b"rustdoc-bin",
            "bin/miri": b"excluded-miri",
            "bin/cargo-miri": b"excluded-cargo-miri",
            "bin/rust-gdb": b"excluded-gdb",
            "bin/rust-lldb": b"excluded-lldb",
            "share/doc/readme.txt": b"excluded-share",
            "etc/bash_completion.d/cargo": b"excluded-etc",
            "manifest.in": b"excluded-manifest",
            "libexec/rust-analyzer-proc-macro-srv": b"excluded-libexec",
            "lib/libLLVM-21.so": b"llvm-shared-bytes-v1",
            "lib/librustc_driver-deadbeef.so": b"driver-shared-bytes-v1",
            "lib/libz.so.1": stale_libz,
            "lib/libgcc_s.so.1": stale_libgcc,
            "lib/rustlib/src/rust/library/core/src/lib.rs": b"excluded-rust-src",
            "lib/rustlib/rustc-src/rust/compiler/lib.rs": b"excluded-rustc-src",
            "lib/rustlib/etc/gdb_lookup.py": b"excluded-rustlib-etc",
            f"lib/rustlib/{target}/bin/rust-lld": b"lld-bin",
            f"lib/rustlib/{target}/bin/gcc-ld/ld.lld": b"gcc-lld-bin",
            f"lib/rustlib/{target}/bin/llc": b"excluded-llc",
            f"lib/rustlib/{target}/bin/llvm-strip": b"excluded-llvm-strip",
            f"lib/rustlib/{target}/bin/opt": b"excluded-opt",
            f"lib/rustlib/{target}/bin/wasm-component-ld": b"excluded-wasm-ld",
            f"lib/rustlib/{target}/bin/rust-objcopy": b"excluded-rust-objcopy",
            f"lib/rustlib/{target}/lib/librustc-nightly_rt.asan.a": b"excluded-rt-a",
            f"lib/rustlib/{target}/lib/libLLVM-21.so": (
                b"llvm-shared-bytes-v1"
                if duplicate_llvm_identical
                else b"llvm-divergent-bytes-v2"
            ),
            f"lib/rustlib/{target}/lib/librustc_driver-deadbeef.so": b"driver-shared-bytes-v1",
        }
        if rustdoc_as_dir:
            rust_files.pop("bin/rustdoc")
            (rust_tc / "bin" / "rustdoc").mkdir(parents=True, exist_ok=True)
        for rel, content in rust_files.items():
            p = rust_tc / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(content)

        # Synthetic Lean toolchain with 4 pinned sysroot trees + excluded
        # payloads.
        for rel, content in {
            "bin/lean": b"lean-bin",
            "bin/lake": b"excluded-lake",
            "bin/leanchecker": b"excluded-leanchecker",
            "bin/leanchecker-paranoid": b"excluded-leanchecker-paranoid",
            "bin/clang": b"excluded-clang",
            "bin/ld.lld": b"excluded-ld-lld",
            "bin/llvm-ar": b"excluded-llvm-ar",
            "bin/leanc": b"excluded-leanc",
            "bin/leanir": b"excluded-leanir",
            "bin/leantar": b"excluded-leantar",
            "bin/cadical": b"excluded-cadical",
            "bin/leanmake": b"excluded-leanmake",
            "include/lean/lean.h": b"excluded-header",
            "lib/clang/19/include/stddef.h": b"excluded-clang-lib",
            "lib/libLLVM.so": b"excluded-lean-llvm",
            "lib/libclang.so": b"excluded-lean-clang",
            "lib/libfoo.a": b"excluded-static-lib",
            "lib/lean/libbar.a": b"excluded-lean-static-lib",
            "lib/lean/Init.olean": b"init-olean",
            "lib/lean/Init.ir": b"init-ir",
            "lib/lean/Init.ilean": b"excluded-init-ilean",
            "lib/lean/Std.ilean": b"excluded-std-ilean",
            "lib/lean/Lean.ilean": b"excluded-lean-ilean",
            "lib/lean/Lean/Core.ilean": b"excluded-lean-core-ilean",
            "lib/lean/Lake.olean": b"excluded-lake-olean",
            "lib/lean/Lake/Build.olean": b"excluded-lake-dir",
            "lib/lean/LakeMain.olean": b"excluded-lakemain",
            "lib/lean/LeanIR.olean": b"excluded-leanir-olean",
            "lib/lean/LeanChecker.olean": b"excluded-leanchecker-olean",
            "lib/lean/Leanc.olean": b"excluded-leanc-olean",
            "lib/lean/libInit_shared.so": b"init-so",
            "lib/lean/libLake_shared.so": b"lake-so",
            "lib/lean/libleanshared.so": b"lean-so",
            "lib/lean/libleanshared_1.so": b"lean-so-1",
            "lib/lean/libleanshared_2.so": b"lean-so-2",
            "lib/lean/Init/Prelude.olean": b"init-prelude-olean",
            "lib/lean/Std/Basic.olean": b"std-basic-olean",
            "src/lean/Init/Prelude.lean": b"-- init prelude\n",
            "src/lean/Std/Basic.lean": b"-- std basic\n",
            "src/lean/lake/Lake.lean": b"excluded-src-lake",
            "src/lean/Lean/Meta.lean": b"excluded-src-lean-dir",
            "src/lean/Lean.lean": b"excluded-src-lean",
            "src/lean/Std.lean": b"excluded-src-std",
            "src/lean/LeanChecker.lean": b"excluded-src-lc",
            "src/lean/LeanExport.lean": b"excluded-src-leanexport",
            "src/lean/LeanExport/Basic.lean": b"excluded-src-leanexport-dir",
            "src/lean/LeanIR.lean": b"excluded-src-ir",
            "src/lean/Leanc.lean": b"excluded-src-leanc",
        }.items():
            p = lean_tc / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(content)

        lock_lines = []
        for label in (
            "lean/lib/lean/Init/**",
            "lean/lib/lean/Std/**",
            "lean/src/lean/Init/**",
            "lean/src/lean/Std/**",
        ):
            sub = label[len("lean/") : -3]
            digest = tree_digest(lean_tc / sub)
            if tamper_lock and label == "lean/lib/lean/Init/**":
                digest = "0" * 64
            lock_lines.append(f"{digest}  {label}")

        if plant_sysroot_symlink:
            (lean_tc / "lib/lean/Init/Link.olean").symlink_to("Prelude.olean")

        # Synthetic Anneal source tree.
        modules = [
            {"path": "theory/Anneal/MirWp.lean"},
            {"path": "theory/Anneal/Scalar.lean"},
            {"path": "theory/Anneal/Wp.lean"},
        ]
        if manifest_extra_paths:
            for extra in manifest_extra_paths:
                modules.append({"path": extra})
        for rel, content in {
            "trusted/lean/foundation-lock.json": b"{}\n",
            "trusted/lean/lean-toolchain": b"leanprover/lean4:v4.34.1\n",
            "trusted/lean/Trusted/MirAst.lean": b"-- MirAst\n",
            "trusted/lean/Trusted/MirSemantics.lean": b"-- MirSemantics\n",
            "trusted/audit/SpecPreflight.lean": b"-- SpecPreflight\n",
            "trusted/audit/TrustedBoundary.lean": b"-- TrustedBoundary\n",
            "trusted/audit/TrustedBoundary/Types.lean": b"-- Types\n",
            "trusted/audit/TrustedBoundary/Preflight.lean": b"-- Preflight\n",
            "trusted/audit/TrustedBoundary/KernelAudit.lean": b"-- KernelAudit\n",
            "trusted/audit/TrustedBoundary/RepoAudit.lean": b"-- RepoAudit\n",
            "trusted/audit/TrustedBoundary/SpecLint.lean": b"-- SpecLint\n",
            "trusted/audit/TrustedBoundary/TargetAudit.lean": b"-- TargetAudit\n",
            "trusted/audit/library-lock.json": ("\n".join(lock_lines) + "\n").encode("utf-8"),
            "trusted/cargo-anneal/src/trusted_bundle.rs": b"// bundle\n",
            "vendor/lean-miri/UPSTREAM_PIN.json": b"{}\n",
            "vendor/minirust/UPSTREAM_PIN.json": b"{}\n",
            "trusted/correspondence/adapter.lean": b"-- adapter\n",
            "correspondence/proof.lean": b"-- proof\n",
            "theory/Anneal/MirWp.lean": b"-- MirWp\n",
            "theory/Anneal/Scalar.lean": b"-- Scalar\n",
            "theory/Anneal/Wp.lean": b"-- Wp\n",
            "theory/Anneal/Canaries.lean": b"-- must never enter archive\n",
            "theory/bundle-manifest.json": (
                json.dumps({"schema_version": 2, "modules": modules}) + "\n"
            ).encode("utf-8"),
        }.items():
            p = anneal / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(content)

        # Stub provenance and prebuild scripts.
        render_script = anneal / "ci" / "render_correspondence_provenance.py"
        render_script.parent.mkdir(parents=True, exist_ok=True)
        render_script.write_text(
            "import argparse, json\n"
            "from pathlib import Path\n"
            "p = argparse.ArgumentParser()\n"
            "p.add_argument('--output', required=True)\n"
            "args, _ = p.parse_known_args()\n"
            "Path(args.output).write_text(json.dumps({'schema_version': 1}) + '\\n')\n",
            encoding="utf-8",
        )
        canary_stmt = (
            "(out / 'lib/Anneal/Canaries.olean').write_bytes(b'canary')\n"
            if leak_prebuilt_canary
            else ""
        )
        umbrella_stmt = (
            "(out / 'lib/Anneal.olean').write_bytes(b'umbrella')\n"
            if leak_prebuilt_umbrella
            else ""
        )
        experimental_stmt = (
            "exp_dir = out / 'lib' / 'Experimental'\n"
            "exp_dir.mkdir(parents=True, exist_ok=True)\n"
            "(exp_dir / 'Leak.olean').write_bytes(b'exp')\n"
            if leak_prebuilt_experimental
            else ""
        )
        prebuild_script = anneal / "ci" / "prebuild_bundled_oleans.py"
        prebuild_script.write_text(
            "import argparse, json, os, sys\n"
            "from pathlib import Path\n"
            "args_out = os.environ.get('PREBUILD_ARGS_OUT')\n"
            "if args_out:\n"
            "    Path(args_out).write_text('\\n'.join(sys.argv[1:]) + '\\n')\n"
            "p = argparse.ArgumentParser()\n"
            "p.add_argument('--output-dir', required=True)\n"
            "args, _ = p.parse_known_args()\n"
            "out = Path(args.output_dir)\n"
            "(out / 'lib/Trusted').mkdir(parents=True, exist_ok=True)\n"
            "(out / 'lib/Anneal').mkdir(parents=True, exist_ok=True)\n"
            "(out / 'manifest.json').write_text(json.dumps({'schema_version': 1}) + '\\n')\n"
            "(out / 'TrustedBoundary').mkdir(parents=True, exist_ok=True)\n"
            "(out / 'SpecPreflight.olean').write_bytes(b'sp-olean')\n"
            "(out / 'TrustedBoundary.olean').write_bytes(b'tb-olean')\n"
            "for _sub in ('Types', 'Preflight', 'KernelAudit', 'RepoAudit', 'SpecLint', 'TargetAudit'):\n"
            "    (out / 'TrustedBoundary' / f'{_sub}.olean').write_bytes(b'tb-sub-olean')\n"
            "(out / 'lib/Trusted/MirAst.olean').write_bytes(b'ast-olean')\n"
            "(out / 'lib/Anneal/MirWp.olean').write_bytes(b'wp-olean')\n"
            "(out / 'lib/Anneal/Scalar.olean').write_bytes(b'scalar-olean')\n"
            "(out / 'lib/Anneal/Wp.olean').write_bytes(b'wp-umbrella-olean')\n"
            + canary_stmt
            + umbrella_stmt
            + experimental_stmt,
            encoding="utf-8",
        )

        capture_bin = root / "anneal-rustc-capture"
        capture_bin.write_bytes(b"capture-bin")
        capture_bin.chmod(0o755)
        lean_exec = root / "build-lean"
        lean_exec.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        lean_exec.chmod(0o755)

        libz = runtime_libs / "libz.so.1"
        libz.write_bytes(
            _tagged_shared_lib_bytes(
                "libz.so.1", b"canonical-runtime-libz", platform=platform
            )
        )
        libgcc = runtime_libs / "libgcc_s.so.1"
        libgcc.write_bytes(
            _tagged_shared_lib_bytes(
                "libgcc_s.so.1", b"canonical-runtime-libgcc", platform=platform
            )
        )

        return {
            "rust_tc": rust_tc,
            "lean_tc": lean_tc,
            "anneal": anneal,
            "fake_bin": fake_bin,
            "capture_bin": capture_bin,
            "lean_exec": lean_exec,
            "libz": libz,
            "libgcc": libgcc,
            "work_dir": work_dir,
            "patchelf_log": patchelf_log,
            "darwin_log": darwin_log,
        }

    def run_pack(
        self,
        fix: dict[str, Path],
        *,
        platform: str = "linux",
        rust_target: str | None = None,
        output_archive: Path | None = None,
        stage_dir: Path | None = None,
    ) -> subprocess.CompletedProcess[str]:
        cmd = [
            "bash",
            str(PACK_SCRIPT),
            "--platform",
            platform,
            "--anneal-root",
            str(fix["anneal"]),
            "--rust-toolchain",
            str(fix["rust_tc"]),
            "--lean-toolchain",
            str(fix["lean_tc"]),
            "--lean-exec",
            str(fix["lean_exec"]),
            "--rustc-capture-bin",
            str(fix["capture_bin"]),
            "--python",
            sys.executable,
            "--work-dir",
            str(fix["work_dir"]),
            "--prebuild-jobs",
            "2",
            "--zstd-jobs",
            "1",
        ]
        if rust_target is not None:
            cmd.extend(["--rust-target", rust_target])
        if platform == "linux":
            cmd.extend(["--libz", str(fix["libz"]), "--libgcc-s", str(fix["libgcc"])])
        if output_archive is not None:
            cmd.extend(["--output-archive", str(output_archive)])
        if stage_dir is not None:
            cmd.extend(["--stage-dir", str(stage_dir)])
        env = dict(os.environ)
        env["PATH"] = f"{fix['fake_bin']}:{env.get('PATH', '')}"
        return subprocess.run(cmd, env=env, capture_output=True, text=True, check=False)

    def test_linux_archive_pack_exclusions_dedup_and_single_pass_verification(self) -> None:
        self._require_tools("zstd", "jq")
        with tempfile.TemporaryDirectory(prefix="anneal-pack-linux-") as tmp:
            root = Path(tmp)
            fix = self.build_fixture(root, platform="linux")
            out_archive = root / "omnibus.tar.zst"
            res = self.run_pack(fix, platform="linux", output_archive=out_archive)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertIn(
                "Verified all 4 library-lock.json sysroot tree digests in archive.",
                res.stdout,
            )
            self.assertTrue(out_archive.is_file())

            decompressed = subprocess.run(
                ["zstd", "-dc", str(out_archive)],
                capture_output=True,
                check=True,
            ).stdout
            import io

            members: dict[str, tarfile.TarInfo] = {}
            contents: dict[str, bytes] = {}
            with tarfile.open(fileobj=io.BytesIO(decompressed), mode="r:") as tf:
                for m in tf.getmembers():
                    name = m.name.rstrip("/")
                    members[name] = m
                    self.assertEqual(m.mtime, 0, name)
                    self.assertEqual(m.uid, 0, name)
                    self.assertEqual(m.gid, 0, name)
                    if m.isreg():
                        fobj = tf.extractfile(m)
                        assert fobj is not None
                        contents[name] = fobj.read()

            # Excluded payloads must be absent.
            for forbidden in (
                "lean/bin/lake",
                "lean/lib/libfoo.a",
                "lean/lib/lean/Init.ilean",
                "lean/src/lean/Lean.lean",
                "rust/bin/miri",
                "rust/share/doc/readme.txt",
                "rust/lib/rustlib/src/rust/library/core/src/lib.rs",
                f"rust/lib/rustlib/{self.RUST_TARGET}/bin/llc",
                f"rust/lib/rustlib/{self.RUST_TARGET}/bin/rust-objcopy",
                "share/anneal/theory/Anneal/Canaries.lean",
                "share/anneal/theory/Anneal.lean",
                "share/anneal/prebuilt/lib/Anneal.olean",
            ):
                self.assertNotIn(forbidden, members)

            for required in (
                "share/anneal/trusted/audit/SpecPreflight.lean",
                "share/anneal/prebuilt/SpecPreflight.olean",
                "share/anneal/theory/Anneal/MirWp.lean",
                "share/anneal/theory/Anneal/Scalar.lean",
                "share/anneal/theory/Anneal/Wp.lean",
                "share/anneal/prebuilt/lib/Anneal/MirWp.olean",
                "share/anneal/prebuilt/lib/Anneal/Scalar.olean",
                "share/anneal/prebuilt/lib/Anneal/Wp.olean",
            ):
                self.assertIn(required, members)

            # Duplicate byte-identical `libLLVM` and `librustc_driver-` are
            # symlinked.
            for lib_name in ("libLLVM-21.so", "librustc_driver-deadbeef.so"):
                rel = f"rust/lib/rustlib/{self.RUST_TARGET}/lib/{lib_name}"
                self.assertIn(rel, members)
                self.assertTrue(members[rel].issym(), rel)
                self.assertEqual(members[rel].linkname, f"../../../{lib_name}")

            # Runtime libs come from `--libz` / `--libgcc-s`, not stale rust
            # copies.
            expected_libz = fix["libz"].read_bytes()
            expected_libgcc = fix["libgcc"].read_bytes()
            self.assertTrue(expected_libz.endswith(b"canonical-runtime-libz"))
            self.assertTrue(expected_libgcc.endswith(b"canonical-runtime-libgcc"))
            self.assertNotEqual(
                expected_libz, (fix["rust_tc"] / "lib/libz.so.1").read_bytes()
            )
            self.assertNotEqual(
                expected_libgcc, (fix["rust_tc"] / "lib/libgcc_s.so.1").read_bytes()
            )
            self.assertEqual(contents["rust/lib/libz.so.1"], expected_libz)
            self.assertEqual(contents["rust/lib/libgcc_s.so.1"], expected_libgcc)

            # `patchelf` added `libz.so.1` when absent from `--print-needed`.
            patchelf_calls = fix["patchelf_log"].read_text(encoding="utf-8")
            self.assertIn("--print-needed", patchelf_calls)
            self.assertIn("--add-needed libz.so.1", patchelf_calls)
            self.assertIn("--set-rpath $ORIGIN/../rust/lib", patchelf_calls)

    def test_linux_fixture_rust_lib_is_ld_so_loadable_under_ld_library_path(self) -> None:
        with tempfile.TemporaryDirectory(prefix="anneal-pack-ldso-") as tmp:
            root = Path(tmp)
            fix = self.build_fixture(root, platform="linux")
            rust_lib = fix["rust_tc"] / "lib"
            env = dict(os.environ, LD_LIBRARY_PATH=str(rust_lib))
            env_res = subprocess.run(
                ["/usr/bin/env", "true"],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(env_res.returncode, 0, env_res.stderr)
            rustc_res = subprocess.run(
                [str(fix["rust_tc"] / "bin/rustc"), "-vV"],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(rustc_res.returncode, 0, rustc_res.stderr)
            self.assertIn(f"host: {self.RUST_TARGET}", rustc_res.stdout)
            if sys.platform.startswith("linux"):
                dlopen_res = subprocess.run(
                    [
                        sys.executable,
                        "-I",
                        "-B",
                        "-c",
                        "import ctypes, sys\n"
                        "for p in sys.argv[1:]:\n"
                        "    ctypes.CDLL(p)\n",
                        str(rust_lib / "libgcc_s.so.1"),
                        str(rust_lib / "libz.so.1"),
                        str(fix["libgcc"]),
                        str(fix["libz"]),
                    ],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(dlopen_res.returncode, 0, dlopen_res.stderr)

    def test_patchelf_skips_add_needed_when_libz_already_present(self) -> None:
        self._require_tools("jq")
        with tempfile.TemporaryDirectory(prefix="anneal-pack-patchelf-") as tmp:
            root = Path(tmp)
            fix = self.build_fixture(
                root, platform="linux", capture_already_needs_libz=True
            )
            stage_dir = root / "staged"
            res = self.run_pack(fix, platform="linux", stage_dir=stage_dir)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            patchelf_calls = fix["patchelf_log"].read_text(encoding="utf-8")
            self.assertIn("--print-needed", patchelf_calls)
            self.assertNotIn("--add-needed libz.so.1", patchelf_calls)
            self.assertIn("--set-rpath $ORIGIN/../rust/lib", patchelf_calls)

    def test_relative_work_and_toolchain_dirs_succeed_with_dedup_symlinks(self) -> None:
        self._require_tools("zstd", "jq")
        with tempfile.TemporaryDirectory(prefix="anneal-pack-relwork-") as tmp:
            root = Path(tmp)
            fix = self.build_fixture(root, platform="linux")
            cmd = [
                "bash",
                str(PACK_SCRIPT),
                "--platform",
                "linux",
                "--anneal-root",
                "anneal",
                "--rust-toolchain",
                "nix-rust-toolchain",
                "--lean-toolchain",
                "nix-lean-toolchain",
                "--lean-exec",
                "./build-lean",
                "--rustc-capture-bin",
                "./anneal-rustc-capture",
                "--libz",
                "runtime-libs/libz.so.1",
                "--libgcc-s",
                "runtime-libs/libgcc_s.so.1",
                "--python",
                sys.executable,
                "--work-dir",
                "work/rel-stage",
                "--prebuild-jobs",
                "2",
                "--zstd-jobs",
                "1",
                "--output-archive",
                "omnibus-rel.tar.zst",
            ]
            env = dict(os.environ)
            env["PATH"] = f"{fix['fake_bin']}:{env.get('PATH', '')}"
            res = subprocess.run(
                cmd, cwd=root, env=env, capture_output=True, text=True, check=False
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertTrue((root / "omnibus-rel.tar.zst").is_file())

    def test_darwin_archive_pack_succeeds_without_patchelf_or_linux_libs(self) -> None:
        self._require_tools("zstd", "jq")
        with tempfile.TemporaryDirectory(prefix="anneal-pack-darwin-") as tmp:
            root = Path(tmp)
            fix = self.build_fixture(
                root, platform="darwin", rust_target="aarch64-apple-darwin"
            )
            out_archive = root / "omnibus-darwin.tar.zst"
            res = self.run_pack(
                fix,
                platform="darwin",
                rust_target="aarch64-apple-darwin",
                output_archive=out_archive,
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertFalse(fix["patchelf_log"].exists())
            darwin_calls = fix["darwin_log"].read_text(encoding="utf-8")
            self.assertIn(
                "install_name_tool -change /nix/store/abc-libiconv/lib/libiconv.2.dylib "
                "/usr/lib/libiconv.2.dylib",
                darwin_calls,
            )
            self.assertIn(
                "install_name_tool -change /nix/store/def-zlib/lib/libz.dylib "
                "/usr/lib/libz.1.dylib",
                darwin_calls,
            )
            self.assertIn(
                "install_name_tool -delete_rpath /nix/store/abc-rustc/lib",
                darwin_calls,
            )
            self.assertIn(
                "install_name_tool -add_rpath @executable_path/../rust/lib",
                darwin_calls,
            )
            self.assertIn("codesign -s - --force", darwin_calls)

    def test_stage_dir_mode_skips_archive_and_passes_check_bundle_tree(self) -> None:
        self._require_tools("jq")
        with tempfile.TemporaryDirectory(prefix="anneal-stage-dir-") as tmp:
            root = Path(tmp)
            fix = self.build_fixture(root, platform="linux")
            cache_root = root / "cache"
            stage_dir = cache_root / "anneal" / "toolchain" / "extracted"
            res = self.run_pack(fix, platform="linux", stage_dir=stage_dir)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

            self.assertTrue((stage_dir / "bin/anneal-rustc-capture").is_file())
            self.assertTrue(
                (stage_dir / "share/anneal/trusted/audit/SpecPreflight.lean").is_file()
            )
            self.assertTrue(
                (stage_dir / "share/anneal/prebuilt/SpecPreflight.olean").is_file()
            )
            self.assertFalse((stage_dir / "lean/bin/lake").exists())
            self.assertFalse((stage_dir / "rust/bin/miri").exists())
            self.assertFalse((stage_dir / "share/anneal/theory/Anneal/Canaries.lean").exists())
            llvm_link = stage_dir / f"rust/lib/rustlib/{self.RUST_TARGET}/lib/libLLVM-21.so"
            self.assertTrue(llvm_link.is_symlink())
            self.assertEqual(os.readlink(llvm_link), "../../../libLLVM-21.so")
            self.assertEqual(
                (stage_dir / "rust/lib/libz.so.1").read_bytes(),
                fix["libz"].read_bytes(),
            )
            self.assertTrue(
                (stage_dir / "rust/lib/libz.so.1")
                .read_bytes()
                .endswith(b"canonical-runtime-libz")
            )

            # Verify the staged directory satisfies `check_bundle_tree.py`
            # end-to-end.
            chk = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(CHECK_BUNDLE_TREE),
                    "--cache-root",
                    str(cache_root),
                    "--root",
                    str(stage_dir),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(chk.returncode, 0, chk.stdout + chk.stderr)
            self.assertIn(f"ANNEAL_TEST_INSTALL_ROOT={stage_dir.resolve()}", chk.stdout)

    def test_stage_dir_forwards_base_cache_and_checkout_root(self) -> None:
        self._require_tools("jq")
        with tempfile.TemporaryDirectory(prefix="anneal-pack-base-cache-") as tmp:
            root = Path(tmp)
            fix = self.build_fixture(root, platform="linux")
            stage_dir = root / "stage"
            base_cache = root / "base_cache"
            base_cache.mkdir()
            args_out = root / "prebuild_args.txt"
            env = dict(os.environ)
            env["PATH"] = f"{fix['fake_bin']}:{env.get('PATH', '')}"
            env["PREBUILD_ARGS_OUT"] = str(args_out)
            res = subprocess.run(
                [
                    "bash",
                    str(PACK_SCRIPT),
                    "--platform",
                    "linux",
                    "--anneal-root",
                    str(fix["anneal"]),
                    "--rust-toolchain",
                    str(fix["rust_tc"]),
                    "--lean-toolchain",
                    str(fix["lean_tc"]),
                    "--lean-exec",
                    str(fix["lean_exec"]),
                    "--rustc-capture-bin",
                    str(fix["capture_bin"]),
                    "--python",
                    sys.executable,
                    "--work-dir",
                    str(fix["work_dir"]),
                    "--prebuild-jobs",
                    "2",
                    "--zstd-jobs",
                    "1",
                    "--libz",
                    str(fix["libz"]),
                    "--libgcc-s",
                    str(fix["libgcc"]),
                    "--prebuilt-oleans-base-cache",
                    str(base_cache),
                    "--stage-dir",
                    str(stage_dir),
                ],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            recorded = args_out.read_text(encoding="utf-8").splitlines()
            self.assertIn("--base-cache-dir", recorded)
            self.assertIn(str(base_cache), recorded)
            self.assertIn("--checkout-root", recorded)
            self.assertIn(str(fix["anneal"]), recorded)
            self.assertNotIn("--cache-dir", recorded)

    def test_negative_invariants_fail_closed(self) -> None:
        self._require_tools("zstd", "jq")
        cases = [
            (
                "forbidden_manifest_canary",
                "linux",
                {"manifest_extra_paths": ["theory/Anneal/Canaries.lean"]},
                "forbidden bundle-manifest path",
            ),
            (
                "forbidden_manifest_traversal",
                "linux",
                {"manifest_extra_paths": ["theory/Anneal/../Secret.lean"]},
                "forbidden bundle-manifest path",
            ),
            (
                "tampered_library_lock",
                "linux",
                {"tamper_lock": True},
                "library-lock mismatch",
            ),
            (
                "sysroot_symlink",
                "linux",
                {"plant_sysroot_symlink": True},
                "symlink forbidden in sysroot",
            ),
            (
                "prebuilt_canary_leak",
                "linux",
                {"leak_prebuilt_canary": True},
                "canary module leaked",
            ),
            (
                "prebuilt_umbrella_leak",
                "linux",
                {"leak_prebuilt_umbrella": True},
                "retired monolithic Anneal umbrella leaked",
            ),
            (
                "prebuilt_experimental_leak",
                "linux",
                {"leak_prebuilt_experimental": True},
                "experimental/ incubator files leaked into",
            ),
            (
                "elf_rpath_nix_store_leak",
                "linux",
                {"leak_elf_rpath_nix_store": True},
                "Nix store reference leaked into ELF header",
            ),
            (
                "elf_unexpected_dt_needed",
                "linux",
                {"extra_elf_needed": "libunexpected.so.1"},
                "unexpected DT_NEEDED dependency libunexpected.so.1",
            ),
            (
                "darwin_unexpected_nix_dylib",
                "darwin",
                {"leak_darwin_nix_dylib": True},
                "unexpected Nix store dylib",
            ),
            (
                "divergent_duplicate_libllvm",
                "linux",
                {"duplicate_llvm_identical": False},
                "duplicate regular-file libLLVM/librustc_driver in archive",
            ),
            (
                "expected_entry_is_directory",
                "linux",
                {"rustdoc_as_dir": True},
                "expected archive entry missing or not a file/symlink",
            ),
        ]
        for label, plat, kwargs, expected_error in cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory(prefix=f"anneal-pack-neg-{label}-") as tmp:
                    root = Path(tmp)
                    fix = self.build_fixture(root, platform=plat, **kwargs)
                    out_archive = root / "omnibus.tar.zst"
                    res = self.run_pack(fix, platform=plat, output_archive=out_archive)
                    self.assertNotEqual(res.returncode, 0, f"{label} unexpectedly passed")
                    self.assertIn(expected_error, res.stderr)

    def test_archive_verifier_rejects_retired_monolithic_umbrella(self) -> None:
        pack_text = PACK_SCRIPT.read_text(encoding="utf-8")
        match = re.search(
            r'cat > "\$work_dir/verify_archive\.py" <<\'PYEOF\'\n(.*?)^PYEOF$',
            pack_text,
            re.M | re.S,
        )
        self.assertIsNotNone(match, "verify_archive.py heredoc not found")
        verifier_code = match.group(1)

        import io

        cases = [
            ("theory_umbrella_file", "share/anneal/theory/Anneal.lean", False),
            ("theory_umbrella_symlink", "share/anneal/theory/Anneal.lean", True),
            ("prebuilt_umbrella_file", "share/anneal/prebuilt/lib/Anneal.olean", False),
            ("prebuilt_umbrella_symlink", "share/anneal/prebuilt/lib/Anneal.olean", True),
        ]
        for label, member_name, as_symlink in cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory(prefix=f"anneal-pack-{label}-") as tmp:
                    root = Path(tmp)
                    fix = self.build_fixture(root, platform="linux")
                    buf = io.BytesIO()
                    with tarfile.open(fileobj=buf, mode="w") as tf:
                        info = tarfile.TarInfo(member_name)
                        if as_symlink:
                            info.type = tarfile.SYMTYPE
                            info.linkname = "Anneal/Wp.lean"
                            tf.addfile(info)
                        else:
                            data = b"-- retired umbrella\n"
                            info.size = len(data)
                            tf.addfile(info, io.BytesIO(data))
                    env = dict(
                        os.environ,
                        OUT_ARCHIVE=str(root / f"{label}.tar.zst"),
                        PLATFORM="linux",
                        RUST_TARGET=self.RUST_TARGET,
                        BUNDLE_MANIFEST=str(fix["anneal"] / "theory/bundle-manifest.json"),
                        STAGED_LIBRARY_LOCK=str(
                            fix["anneal"] / "trusted/audit/library-lock.json"
                        ),
                    )
                    verifier_path = root / "verify_archive.py"
                    verifier_path.write_text(verifier_code, encoding="utf-8")
                    res = subprocess.run(
                        [sys.executable, "-I", "-B", str(verifier_path)],
                        input=buf.getvalue(),
                        env=env,
                        capture_output=True,
                        check=False,
                    )
                    self.assertNotEqual(res.returncode, 0, f"{label} unexpectedly passed")
                    self.assertIn(
                        b"retired monolithic Anneal umbrella leaked",
                        res.stderr,
                    )

    def test_archive_verifier_rejects_duplicate_archive_member(self) -> None:
        pack_text = PACK_SCRIPT.read_text(encoding="utf-8")
        match = re.search(
            r'cat > "\$work_dir/verify_archive\.py" <<\'PYEOF\'\n(.*?)^PYEOF$',
            pack_text,
            re.M | re.S,
        )
        self.assertIsNotNone(match, "verify_archive.py heredoc not found")
        verifier_code = match.group(1)

        import io

        with tempfile.TemporaryDirectory(prefix="anneal-pack-dup-member-") as tmp:
            root = Path(tmp)
            fix = self.build_fixture(root, platform="linux")
            buf = io.BytesIO()
            with tarfile.open(fileobj=buf, mode="w") as tf:
                for _ in range(2):
                    data = b"-- dup\n"
                    info = tarfile.TarInfo("share/anneal/theory/Anneal/MirWp.lean")
                    info.size = len(data)
                    tf.addfile(info, io.BytesIO(data))
            env = dict(
                os.environ,
                OUT_ARCHIVE=str(root / "dup.tar.zst"),
                PLATFORM="linux",
                RUST_TARGET=self.RUST_TARGET,
                BUNDLE_MANIFEST=str(fix["anneal"] / "theory/bundle-manifest.json"),
                STAGED_LIBRARY_LOCK=str(
                    fix["anneal"] / "trusted/audit/library-lock.json"
                ),
            )
            verifier_path = root / "verify_archive.py"
            verifier_path.write_text(verifier_code, encoding="utf-8")
            res = subprocess.run(
                [sys.executable, "-I", "-B", str(verifier_path)],
                input=buf.getvalue(),
                env=env,
                capture_output=True,
                check=False,
            )
            self.assertNotEqual(res.returncode, 0)
            self.assertIn(
                b"duplicate archive entry",
                res.stderr,
            )

    def test_pack_archive_accepts_pre_deduplicated_rustlib_symlinks(self) -> None:
        self._require_tools("zstd", "jq", "tar")
        with tempfile.TemporaryDirectory() as tmpd:
            root = Path(tmpd)
            fix = self.build_fixture(root, platform="linux")
            target_lib = (
                fix["rust_tc"] / "lib" / "rustlib" / self.RUST_TARGET / "lib"
            )
            deduped = []
            for prefix in ("libLLVM", "librustc_driver-"):
                for lib_path in sorted((fix["rust_tc"] / "lib").glob(f"{prefix}*")):
                    if not lib_path.is_file() or lib_path.is_symlink():
                        continue
                    dup = target_lib / lib_path.name
                    if dup.is_file() and not dup.is_symlink():
                        dup.unlink()
                        dup.symlink_to(f"../../../{lib_path.name}")
                        deduped.append(lib_path.name)
            self.assertGreaterEqual(len(deduped), 2)

            out_archive = root / "out.tar.zst"
            res = self.run_pack(fix, platform="linux", output_archive=out_archive)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertIn(
                "Verified all 4 library-lock.json sysroot tree digests in archive.",
                res.stdout,
            )
            raw = subprocess.run(
                ["zstd", "-dc", str(out_archive)],
                capture_output=True,
                check=True,
            ).stdout
            with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as tf:
                by_name = {m.name: m for m in tf.getmembers()}
            for name in deduped:
                key = f"rust/lib/rustlib/{self.RUST_TARGET}/lib/{name}"
                self.assertIn(key, by_name)
                self.assertTrue(by_name[key].issym(), key)
                self.assertEqual(by_name[key].linkname, f"../../../{name}")

    def test_require_tools_fails_under_ci_strict_when_tool_missing(self) -> None:
        from unittest.mock import patch

        with patch.dict(os.environ, {"ANNEAL_CI_STRICT": "1"}):
            with patch.object(shutil, "which", return_value=None):
                with self.assertRaises(AssertionError) as ctx:
                    self._require_tools("zstd", "jq")
        self.assertIn("required tools missing from PATH: zstd, jq", str(ctx.exception))


class CargoHomeGuardTests(unittest.TestCase):
    NAMES = ("config", "config.toml", "credentials", "credentials.toml", "bin")
    GUARD_CALL = 'guard_mounted_cargo_home "${CARGO_HOME:-}" /cargo-home'

    def run_guard(self, cargo_home: str, mount: Path) -> subprocess.CompletedProcess[str]:
        text = SCRIPT.read_text(encoding="utf-8")
        functions = shell_function(text, "require_inert_cargo_home") + shell_function(
            text, "guard_mounted_cargo_home"
        )
        return subprocess.run(
            ["bash", "-euo", "pipefail", "-c",
             functions + 'guard_mounted_cargo_home "$1" "$2"',
             "guard", cargo_home, str(mount)],
            capture_output=True,
            text=True,
            check=False,
        )

    @staticmethod
    def seed(path: Path, kind: str) -> None:
        if kind == "file":
            path.write_text("")
        elif kind == "dir":
            path.mkdir()
        else:
            path.symlink_to(path.parent / "missing")

    @staticmethod
    def spellings(root: Path, mount: Path) -> list[str]:
        link = root / "link"
        if not link.exists():
            link.symlink_to(mount, target_is_directory=True)
        return [str(mount), f"{mount}/", f"{mount}//", f"{mount}/.",
                f"{mount}/../{mount.name}", str(link)]

    def test_clean_mount_is_accepted(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            mount = Path(tmp) / "cargo-home"
            (mount / "registry").mkdir(parents=True)
            (mount / ".package-cache").write_text("")
            for cargo_home in self.spellings(Path(tmp), mount):
                with self.subTest(cargo_home=cargo_home):
                    self.assertEqual(self.run_guard(cargo_home, mount).returncode, 0)

    def test_preset_or_adopted_mount_with_steering_entry_is_rejected(self) -> None:
        for name in self.NAMES:
            for kind in ("file", "dir", "dangling-symlink"):
                with tempfile.TemporaryDirectory() as tmp:
                    mount = Path(tmp) / "cargo-home"
                    mount.mkdir()
                    self.seed(mount / name, kind)
                    for cargo_home in self.spellings(Path(tmp), mount):
                        with self.subTest(name=name, kind=kind, cargo_home=cargo_home):
                            result = self.run_guard(cargo_home, mount)
                            self.assertEqual(result.returncode, 1)
                            self.assertIn(f"it contains {name}", result.stderr)

    def test_other_cargo_home_does_not_inspect_mount(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            mount = Path(tmp) / "cargo-home"
            mount.mkdir()
            (mount / "config.toml").write_text("")
            other = Path(tmp) / "other"
            other.mkdir()
            for cargo_home in ("", str(other), f"{mount}-2"):
                with self.subTest(cargo_home=cargo_home):
                    self.assertEqual(self.run_guard(cargo_home, mount).returncode, 0)

    def test_guard_runs_once_cargo_home_is_final(self) -> None:
        lines = SCRIPT.read_text(encoding="utf-8").splitlines()
        calls = [i for i, line in enumerate(lines) if line == self.GUARD_CALL]
        self.assertEqual(len(calls), 1)
        exports = [i for i, line in enumerate(lines)
                   if re.match(r"\s*export CARGO_HOME=", line)]
        first_use = lines.index('case "$MODE" in')
        self.assertTrue(exports)
        self.assertLess(max(exports), calls[0])
        self.assertLess(calls[0], first_use)


class PreparedCrateExtractionTests(unittest.TestCase):
    def program(self) -> str:
        text = SCRIPT.read_text(encoding="utf-8")
        match = re.search(
            r"PREPARED_MANIFEST=\"\$\(/usr/bin/python3 -I -B - <<'PY'\n"
            r"(.*?)^PY$",
            text,
            re.M | re.S,
        )
        if match is None:
            raise AssertionError("prepared-crate extraction program not found")
        return match.group(1)

    def run_extract(self, root: Path, seed) -> tuple[subprocess.CompletedProcess[str], Path]:
        diag = root / "diag"
        target = root / "target"
        prepared = target / "package"
        diag.mkdir()
        prepared.mkdir(parents=True)
        (diag / "package-metadata.json").write_text(json.dumps(
            {"packages": [{"name": "cargo-anneal", "version": "9.9.9"}]}
        ))
        src = root / "src" / "cargo-anneal-9.9.9"
        src.mkdir(parents=True)
        (src / "Cargo.toml").write_text("[package]\n")
        with tarfile.open(prepared / "cargo-anneal-9.9.9.crate", "w:gz") as tf:
            tf.add(src, arcname="cargo-anneal-9.9.9")
        seed(prepared / "cargo-anneal-9.9.9")
        env = dict(os.environ, ANNEAL_TEST_DIAGNOSTICS=str(diag),
                   CARGO_TARGET_DIR=str(target))
        result = subprocess.run(
            [sys.executable, "-I", "-B", "-"],
            input=self.program(),
            capture_output=True,
            text=True,
            env=env,
            check=False,
        )
        return result, prepared / "cargo-anneal-9.9.9"

    def test_stale_extraction_is_removed(self) -> None:
        def seed(extracted: Path) -> None:
            extracted.mkdir()
            (extracted / "stale.rs").write_text("")

        with tempfile.TemporaryDirectory() as tmp:
            result, extracted = self.run_extract(Path(tmp), seed)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip(), str(extracted / "Cargo.toml"))
            self.assertFalse((extracted / "stale.rs").exists())
            self.assertTrue((extracted / "Cargo.toml").is_file())

    def test_symlinked_extraction_is_replaced(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            outside = Path(tmp) / "outside"
            outside.mkdir()
            (outside / "stale.rs").write_text("")

            def seed(extracted: Path) -> None:
                extracted.symlink_to(outside, target_is_directory=True)

            result, extracted = self.run_extract(Path(tmp), seed)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertFalse(extracted.is_symlink())
            self.assertTrue((extracted / "Cargo.toml").is_file())
            self.assertTrue((outside / "stale.rs").is_file())


class ModeTimeoutTests(unittest.TestCase):
    """Pin the per-mode limit table and the `timeout` re-exec guard."""

    LIMITS = {
        "ws-test": 2700,
        "audit": 2700,
        "installed-smoke": 2700,
        "dogfood-full": 2700,
        "guard-mutation": 2700,
        "pass1-theory": 2700,
        "zerocopy-smoke": 2700,
        "clippy": 1800,
        "flake-eval": 1800,
        "ci-tests": 1800,
        "sandbox": 1800,
        "cargo-boundary": 1800,
        "ws-meta": 1800,
        "rustc-capture-ops": 1800,
        "structure-lint": 1800,
    }
    FUNCTIONS = ("check_timeout_secs", "report_sigterm", "reexec_under_timeout")
    # Each driver mode runs after the guard, standing in for a real mode.
    DRIVER_BODY = """
case "$1" in
  hang) sleep 60 ;;
  ignore-term) trap '' TERM; sleep 60 ;;
  exit7) exit 7 ;;
  self-kill) kill -USR1 "$$" ;;
  env)
    echo "active=${ANNEAL_CHECK_TIMEOUT_ACTIVE-unset}"
    echo "args=$*"
    ;;
esac
"""

    def limit(self, mode: str) -> int:
        text = SCRIPT.read_text(encoding="utf-8")
        result = subprocess.run(
            ["bash", "-euo", "pipefail", "-c",
             shell_function(text, "check_timeout_secs") + 'check_timeout_secs "$1"',
             "limit", mode],
            capture_output=True, text=True, check=True,
        )
        return int(result.stdout)

    def run_driver(self, args: list[str], *, kill_after: str = "120s",
                   env_extra: dict[str, str] | None = None,
                   ) -> subprocess.CompletedProcess[str]:
        text = SCRIPT.read_text(encoding="utf-8")
        functions = "".join(shell_function(text, name) for name in self.FUNCTIONS)
        self.assertIn("--kill-after=120s", functions)
        functions = functions.replace("--kill-after=120s", f"--kill-after={kill_after}")
        env = {k: v for k, v in os.environ.items()
               if not k.startswith("ANNEAL_CHECK_TIMEOUT")}
        env.update(env_extra or {})
        with tempfile.TemporaryDirectory() as tmp:
            driver = Path(tmp) / "driver.sh"
            driver.write_text(
                "#!/usr/bin/env bash\nset -euo pipefail\n" + functions
                + 'reexec_under_timeout "$@"\n' + self.DRIVER_BODY,
                encoding="utf-8",
            )
            return subprocess.run(
                ["bash", str(driver), *args], capture_output=True, text=True,
                env=env, timeout=50, check=False,
            )

    def test_limit_table(self) -> None:
        for mode, secs in self.LIMITS.items():
            with self.subTest(mode=mode):
                self.assertEqual(self.limit(mode), secs)
        self.assertEqual(self.limit("some-future-mode"), 1800)

    def test_every_dispatched_mode_has_explicit_limit(self) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        dispatch = text[text.index('\ncase "$MODE" in\n'):]
        modes = set(re.findall(r"^  ([a-z][a-z0-9-]*)\)$", dispatch, re.M))
        self.assertEqual(modes, set(self.LIMITS))
        table = shell_function(text, "check_timeout_secs")
        for mode in modes:
            with self.subTest(mode=mode):
                self.assertRegex(table, rf"[ |]{re.escape(mode)}[|)]")

    def test_guard_runs_before_any_work(self) -> None:
        lines = SCRIPT.read_text(encoding="utf-8").splitlines()
        call = lines.index('reexec_under_timeout "$@"')
        self.assertEqual(lines.count('reexec_under_timeout "$@"'), 1)
        self.assertLess(call, lines.index('MODE="$1"'))
        self.assertLess(call, next(i for i, line in enumerate(lines)
                                   if line.startswith("cd ")))

    def test_guard_execs_timeout_with_kill_after(self) -> None:
        guard = shell_function(SCRIPT.read_text(encoding="utf-8"),
                               "reexec_under_timeout")
        self.assertIn(
            'exec /usr/bin/timeout --verbose --kill-after=120s "${limit}s" \\\n'
            '    "$BASH" "$0" "$@"',
            guard,
        )

    def test_timeout_exits_124_with_clear_message(self) -> None:
        result = self.run_driver(["hang"], env_extra={"ANNEAL_CHECK_TIMEOUT_SECS": "1"})
        self.assertEqual(result.returncode, 124, result.stderr)
        self.assertIn("hang: limit 1s", result.stderr)
        self.assertIn("timeout: sending signal TERM", result.stderr)
        self.assertIn("error: run_anneal_check.sh hang got SIGTERM: its 1s limit",
                      result.stderr)

    def test_term_ignoring_mode_is_killed(self) -> None:
        result = self.run_driver(["ignore-term"], kill_after="1s",
                                 env_extra={"ANNEAL_CHECK_TIMEOUT_SECS": "1"})
        # `timeout` kills its own process group, itself included, so a shell
        # parent sees status 137 and Python sees death by SIGKILL.
        self.assertIn(result.returncode, (137, -9), result.stderr)
        self.assertIn("timeout: sending signal KILL", result.stderr)

    def test_exit_status_and_signal_pass_through(self) -> None:
        result = self.run_driver(["exit7"])
        self.assertEqual(result.returncode, 7, result.stderr)
        result = self.run_driver(["self-kill"])
        self.assertIn(result.returncode, (128 + 10, -10), result.stderr)

    def test_sentinel_is_cleared_and_args_preserved(self) -> None:
        result = self.run_driver(["env", "a b", "c"])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "active=unset\nargs=env a b c\n")

    def test_override_may_only_tighten(self) -> None:
        for value in ("1801", "0", "-1", "1e3", "abc", "9999999"):
            with self.subTest(value=value):
                result = self.run_driver(
                    ["exit7"], env_extra={"ANNEAL_CHECK_TIMEOUT_SECS": value})
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("ANNEAL_CHECK_TIMEOUT_SECS must be in 1..1800",
                              result.stderr)


class DifferentialAdapterParityTests(unittest.TestCase):
    def test_ws_test_overlays_miri_and_runs_check_mir_differential(
        self,
    ) -> None:
        script_text = SCRIPT.read_text(encoding="utf-8")
        ws_match = re.search(r"^\s*ws-test\)\n(.*?)^\s*;;", script_text, re.M | re.S)
        self.assertIsNotNone(ws_match)
        assert ws_match is not None
        ws_body = ws_match.group(1)
        self.assertIn("bin/miri bin/cargo-miri lib/rustlib/src", ws_body)
        self.assertIn("tar --no-same-owner -xf /miri-overlay.tar -C /out", ws_body)
        self.assertIn("--require-miri", ws_body)
        self.assertIn(
            "cargo build --locked --offline -p anneal-differential-tests",
            ws_body,
        )
        self.assertIn("ci/check_mir_differential.py", ws_body)
        self.assertIn("--expect-capture-source env_anneal_capture", ws_body)

        dockerfile = (
            REPO_ROOT / "ci" / "docker" / "anneal-tc.Dockerfile"
        ).read_text(encoding="utf-8")
        self.assertIn("tests/differential/Cargo.toml", dockerfile)
        self.assertIn("tests/differential/src/lib.rs", dockerfile)
        self.assertIn(
            "tests/differential/src/bin/anneal-diff.rs", dockerfile
        )

        checks = tomllib.loads(
            (REPO_ROOT / "ci" / "checks.toml").read_text(
                encoding="utf-8"
            )
        )
        tc_ctx = checks["images"]["anneal-tc"]["context"][0]["include"]
        self.assertIn("tests/differential/Cargo.toml", tc_ctx)
        ci_tests_check = next(
            c for c in checks["checks"] if c["id"] == "anneal-ci-tests"
        )
        ci_tests_globs = [
            pat
            for inp in ci_tests_check["inputs"]
            for pat in inp.get("include", [])
        ]
        self.assertIn("ci/**", ci_tests_globs)

        codeowners = (REPO_ROOT / ".github" / "CODEOWNERS").read_text(
            encoding="utf-8"
        )
        self.assertIn(
            "\n/tests/**/Cargo.toml @joshlf @jswrenn @mdittmer\n",
            codeowners,
        )

    def test_build_differential_check_args_prefers_ci_revision_or_git(self) -> None:
        fn_src = shell_function(
            SCRIPT.read_text(encoding="utf-8"), "build_differential_check_args"
        )

        def eval_args(cwd: Path, env_extra: dict[str, str]) -> list[str]:
            env = {k: v for k, v in os.environ.items() if not k.startswith("ANNEAL_DIFF_")}
            env.update(env_extra)
            proc = subprocess.run(
                [
                    "bash",
                    "-euo",
                    "pipefail",
                    "-c",
                    f"{fn_src}\nbuild_differential_check_args /bin/diff /tmp/diag\n"
                    'printf \'%s\\0\' "${DIFF_CHECK_ARGS[@]}"',
                ],
                cwd=cwd,
                env=env,
                capture_output=True,
                check=True,
            )
            return [s for s in proc.stdout.decode("utf-8").split("\0") if s]

        with tempfile.TemporaryDirectory() as tmpd:
            root = Path(tmpd)
            # 1. Explicit CI revision vars emit `--commit-sha` /
            # `--commit-unix-ts` and `--perf-record-out` without
            # `--allow-unknown-git`.
            explicit = eval_args(
                root,
                {
                    "ANNEAL_DIFF_COMMIT_SHA": "ab" * 20,
                    "ANNEAL_DIFF_COMMIT_UNIX_TS": "1785000123",
                    "ANNEAL_DIFF_BRANCH": "pr-head",
                },
            )
            self.assertIn("--commit-sha", explicit)
            self.assertIn("ab" * 20, explicit)
            self.assertIn("--commit-unix-ts", explicit)
            self.assertIn("--branch=pr-head", explicit)
            self.assertIn("--perf-record-out", explicit)
            self.assertNotIn("--allow-unknown-git", explicit)

            # 2. `.git`-less sandbox without CI revision env falls back to
            # `--allow-unknown-git` cleanly and skips 1970 perf records.
            gitless = eval_args(root, {"PATH": "/usr/bin:/bin"})
            self.assertIn("--allow-unknown-git", gitless)
            self.assertIn("--branch=offline-ws-test", gitless)
            self.assertNotIn("--perf-record-out", gitless)

            # 3. Live git checkout uses git metadata without unknown-git.
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(
                ["git", "config", "user.name", "Test"], cwd=root, check=True
            )
            subprocess.run(
                ["git", "config", "user.email", "test@example.com"],
                cwd=root,
                check=True,
            )
            (root / "f.txt").write_text("x\n", encoding="utf-8")
            subprocess.run(["git", "add", "f.txt"], cwd=root, check=True)
            subprocess.run(
                ["git", "commit", "-q", "-m", "init"], cwd=root, check=True
            )
            with_git = eval_args(root, {})
            self.assertNotIn("--allow-unknown-git", with_git)
            self.assertIn("--perf-record-out", with_git)
            self.assertFalse(any("offline-ws-test" in a for a in with_git))

            # 4. Partial revision overrides fail closed in both `.git`-less
            # sandboxes and live Git checkouts instead of silently falling back.
            with tempfile.TemporaryDirectory() as gitless_tmp:
                for cwd in (Path(gitless_tmp), root):
                    for bad_env in (
                        {"ANNEAL_DIFF_COMMIT_SHA": "ab" * 20},
                        {"ANNEAL_DIFF_COMMIT_UNIX_TS": "1785000123"},
                        {
                            "ANNEAL_DIFF_COMMIT_SHA": "ab" * 20,
                            "ANNEAL_DIFF_COMMIT_UNIX_TS": "",
                        },
                        {
                            "ANNEAL_DIFF_COMMIT_SHA": "",
                            "ANNEAL_DIFF_COMMIT_UNIX_TS": "1785000123",
                        },
                        {
                            "ANNEAL_DIFF_COMMIT_SHA": "",
                            "ANNEAL_DIFF_COMMIT_UNIX_TS": "",
                        },
                    ):
                        with self.subTest(cwd=cwd.name, bad_env=bad_env):
                            env = {
                                k: v
                                for k, v in os.environ.items()
                                if not k.startswith("ANNEAL_DIFF_")
                            }
                            env.update(bad_env)
                            proc = subprocess.run(
                                [
                                    "bash",
                                    "-euo",
                                    "pipefail",
                                    "-c",
                                    f"{fn_src}\n"
                                    "build_differential_check_args /bin/diff /tmp/diag\n",
                                ],
                                cwd=cwd,
                                env=env,
                                capture_output=True,
                                text=True,
                                check=False,
                            )
                            self.assertNotEqual(proc.returncode, 0)
                            self.assertIn("must both be non-empty", proc.stderr)


class HostAwareWorkerScalingTests(unittest.TestCase):
    """Pin host CPU/memory detection and formula-bounded Pass-2 scaling."""

    def setUp(self) -> None:
        self.script_text = SCRIPT.read_text(encoding="utf-8")

    def _run_fn(self, fn_names: tuple[str, ...], body: str) -> str:
        fns = "".join(shell_function(self.script_text, name) for name in fn_names)
        proc = subprocess.run(
            ["bash", "-euo", "pipefail", "-c", f"{fns}\n{body}"],
            capture_output=True,
            text=True,
            check=True,
        )
        return proc.stdout.strip()

    def test_resolve_audit_compile_workers_respects_75pct_ram_ceiling(self) -> None:
        cases = [
            # 4-core runners leave ANNEAL_COMPILE_WORKERS unset -> default 3.
            ("4", "15984", ""),
            ("4", "65536", ""),
            # 8-core runners compute min(6, floor(0.75 * EFF_MEM_MIB / 4096)).
            ("8", "32090", "5"),
            ("8", "32768", "6"),
            ("8", "28672", "5"),
            ("8", "21846", "4"),
            ("8", "21845", ""),
            ("8", "16384", ""),
            # Higher core counts remain capped at 6 workers.
            ("16", "64000", "6"),
            # Missing or malformed inputs fail safe (unset).
            ("8", "", ""),
            ("", "32768", ""),
            ("0", "32768", ""),
            ("8", "abc", ""),
        ]
        for cpus, mem_mib, expected in cases:
            with self.subTest(cpus=cpus, mem_mib=mem_mib):
                actual = self._run_fn(
                    ("resolve_audit_compile_workers",),
                    f'resolve_audit_compile_workers "{cpus}" "{mem_mib}"',
                )
                self.assertEqual(actual, expected)

    def test_detect_eff_mem_mib_takes_min_of_meminfo_and_cgroup_ancestors(self) -> None:
        with tempfile.TemporaryDirectory() as tmpd:
            root = Path(tmpd)
            meminfo = root / "meminfo"
            meminfo.write_text("MemTotal:       32860160 kB\nMemFree: 1000 kB\n")
            cg_root = root / "cgroup"
            nested = cg_root / "slice.slice" / "job.scope"
            nested.mkdir(parents=True)
            proc_cg = root / "proc_cgroup"
            proc_cg.write_text("0::/slice.slice/job.scope\n")

            # Unbounded cgroup (`max`) -> falls back to MemTotal (32090 MiB).
            (cg_root / "memory.max").write_text("max\n")
            (cg_root / "slice.slice" / "memory.max").write_text("max\n")
            (nested / "memory.max").write_text("max\n")
            self.assertEqual(
                self._run_fn(
                    ("detect_eff_mem_mib",),
                    f'detect_eff_mem_mib "{meminfo}" "{cg_root}" "{proc_cg}"',
                ),
                "32090",
            )

            # Ancestor cgroup tighter than MemTotal -> clamps to 16384 MiB.
            (cg_root / "slice.slice" / "memory.max").write_text(
                f"{16384 * 1048576}\n"
            )
            self.assertEqual(
                self._run_fn(
                    ("detect_eff_mem_mib",),
                    f'detect_eff_mem_mib "{meminfo}" "{cg_root}" "{proc_cg}"',
                ),
                "16384",
            )

            # Leaf cgroup tighter still -> clamps to leaf (12288 MiB).
            (nested / "memory.max").write_text(f"{12288 * 1048576}\n")
            self.assertEqual(
                self._run_fn(
                    ("detect_eff_mem_mib",),
                    f'detect_eff_mem_mib "{meminfo}" "{cg_root}" "{proc_cg}"',
                ),
                "12288",
            )

            # Path traversal in `/proc/self/cgroup` is ignored safely.
            proc_cg.write_text("0::/../../etc\n")
            self.assertEqual(
                self._run_fn(
                    ("detect_eff_mem_mib",),
                    f'detect_eff_mem_mib "{meminfo}" "{cg_root}" "{proc_cg}"',
                ),
                "32090",
            )

    def test_audit_mode_exports_formula_workers_and_preserves_caller_override(
        self,
    ) -> None:
        audit_body = case_branch(self.script_text, "audit")
        adapted = audit_body.replace(
            "cp -rL /opt/anneal-nix/lean-toolchain", "mkdir -p"
        )
        resolve_fn = shell_function(
            self.script_text, "resolve_audit_compile_workers"
        )
        parse_audit_fn = shell_function(
            self.script_text, "parse_audit_shard_spec"
        )
        with tempfile.TemporaryDirectory() as tmpd:
            tmp_path = Path(tmpd)
            bin_dir = tmp_path / "bin"
            bin_dir.mkdir()
            seen = tmp_path / "seen_workers.txt"
            stub_cargo = bin_dir / "cargo"
            stub_cargo.write_text(
                "#!/usr/bin/env bash\n"
                f'printf "%s" "${{ANNEAL_COMPILE_WORKERS-UNSET}}" > "{seen}"\n',
                encoding="utf-8",
            )
            stub_cargo.chmod(0o755)
            scratch = tmp_path / "scratch"

            def probe(
                cpus: int, mem_mib: int, preset: str | None = None
            ) -> str:
                seen.unlink(missing_ok=True)
                env = {
                    k: v
                    for k, v in os.environ.items()
                    if k not in ("ANNEAL_COMPILE_WORKERS", "AUDIT_SHARD")
                }
                env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
                if preset is not None:
                    env["ANNEAL_COMPILE_WORKERS"] = preset
                harness = (
                    "set -euo pipefail\n"
                    f"HOST_CPUS={cpus}\n"
                    f"detect_eff_mem_mib() {{ echo {mem_mib}; }}\n"
                    f"{resolve_fn}\n"
                    f"{parse_audit_fn}\n"
                    f'export SCRATCH_ROOT="{scratch}"\n'
                    "HASH_OPT_ARGS=()\n"
                    "verify_bwrap_sandbox() { :; }\n"
                    "apply_bundle_env() { export ANNEAL_TEST_INSTALL_ROOT=/fake; }\n"
                    "run_pass2_canaries_check() { :; }\n"
                    f"{adapted}\n"
                )
                subprocess.run(
                    ["bash", "--noprofile", "--norc", "-c", harness],
                    cwd=tmp_path,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=True,
                )
                return seen.read_text(encoding="utf-8")

            self.assertEqual(probe(4, 15984), "UNSET")
            self.assertEqual(probe(8, 32090), "5")
            self.assertEqual(probe(8, 32768), "6")
            self.assertEqual(probe(8, 16384), "UNSET")
            self.assertEqual(probe(8, 32768, preset="2"), "2")

    def test_dogfood_bwrap_invocations_pass_prebuilt_dir(self) -> None:
        script_text = SCRIPT.read_text(encoding="utf-8")
        prebuilt_arg = '--prebuilt-dir "$ANNEAL_TEST_INSTALL_ROOT/share/anneal/prebuilt"'
        installed_smoke = case_branch(script_text, "installed-smoke")
        dogfood_full = case_branch(script_text, "dogfood-full")
        self.assertEqual(
            installed_smoke.count(prebuilt_arg),
            1,
            "installed-smoke canary verify_zerocopy.py must pass --prebuilt-dir",
        )
        self.assertEqual(
            dogfood_full.count(prebuilt_arg),
            3,
            "dogfood-full starnix, zerocopy, and anneal-spec invocations must pass --prebuilt-dir",
        )

        # Also verify verify_starnix_e2e forwards --prebuilt-dir when set.
        if str(ANNEAL_ROOT / "ci") not in sys.path:
            sys.path.insert(0, str(ANNEAL_ROOT / "ci"))
        import verify_starnix_e2e
        from types import SimpleNamespace
        from unittest import mock

        captured: list[tuple[str, ...]] = []

        def fake_verify(**kwargs):
            captured.append(tuple(kwargs["extra_flags"]))
            return (
                subprocess.CompletedProcess(["cargo-anneal"], 0, stdout="", stderr=""),
                {"status": "selected_unit_verified"},
            )

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            req = root / "request.json"
            req.write_text("{}\n", encoding="utf-8")
            pb = root / "prebuilt"
            args = SimpleNamespace(
                cli=root / "cargo-anneal",
                capture=root / "capture",
                sysroot=root / "sysroot",
                lean=root / "lean",
                prebuilt_dir=pb,
            )
            with (
                mock.patch.object(
                    verify_starnix_e2e.anneal_ci_lib,
                    "run_cargo_anneal_verify",
                    side_effect=fake_verify,
                ),
                mock.patch.object(
                    verify_starnix_e2e.anneal_ci_lib,
                    "validate_receipt_v3_envelope",
                    return_value=[],
                ),
            ):
                verify_starnix_e2e.verification(
                    args, req, root / "art", root / "log", "selected_unit_verified"
                )
        self.assertEqual(captured, [("--prebuilt-dir", str(pb))])


class WsTestShardRebalanceTests(unittest.TestCase):
    """Pin `ws-test`, `ws-meta`, and `dogfood-full` sharding and union lockstep."""

    @staticmethod
    def _extract_heavy_blocks(ws_body: str) -> list[tuple[str, str]]:
        return [
            (m.group(1), m.group(2))
            for m in re.finditer(
                r'if \[\[ "\$WS_SHARD_KIND" == "(heavy-[a-z-]+)" \|\| "\$WS_SHARD_KIND" == "all" \]\]; then\n'
                r"(.*?)\n    fi",
                ws_body,
                re.S,
            )
        ]

    def test_parse_ws_test_shard_spec_accepts_valid_and_rejects_malformed(self) -> None:
        fn_src = shell_function(
            SCRIPT.read_text(encoding="utf-8"), "parse_ws_test_shard_spec"
        )
        valid_cases = (
            ("1/1", "all 1 1"),
            ("1/20", "partition 1 20"),
            ("20/20", "partition 20 20"),
            ("heavy-diff", "heavy-diff  "),
            ("heavy-corresp", "heavy-corresp  "),
            ("heavy-cyclic", "heavy-cyclic  "),
            ("heavy-batch", "heavy-batch  "),
            ("heavy-kernel-physics", "heavy-kernel-physics  "),
        )
        for spec, expected in valid_cases:
            with self.subTest(valid=spec):
                proc = subprocess.run(
                    [
                        "bash",
                        "-euo",
                        "pipefail",
                        "-c",
                        f'{fn_src}\nparse_ws_test_shard_spec "$1"\nprintf "%s %s %s" "$WS_SHARD_KIND" "$WS_SHARD_INDEX" "$WS_SHARD_TOTAL"',
                        "parse",
                        spec,
                    ],
                    capture_output=True,
                    text=True,
                    check=True,
                )
                self.assertEqual(proc.stdout, expected)

        for bad in (
            "",
            "0/20",
            "21/20",
            "1/0",
            "01/20",
            "heavy-unknown",
            "all",
            "partition",
            "1/2/3",
            "-1/20",
        ):
            with self.subTest(invalid=bad):
                proc = subprocess.run(
                    [
                        "bash",
                        "-euo",
                        "pipefail",
                        "-c",
                        f'{fn_src}\nparse_ws_test_shard_spec "$1"',
                        "parse",
                        bad,
                    ],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertNotEqual(proc.returncode, 0, bad)

    def test_heavy_filter_union_checks_toml_and_nextest_toml_lockstep(self) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        ws_body = case_branch(text, "ws-test")
        # Extract every WS_HEAVY_* definition and verify union + execution.
        heavy_defs = dict(
            re.findall(r"^\s*(WS_HEAVY_[A-Z_]+)='([^']+)'$", ws_body, re.M)
        )
        self.assertTrue(heavy_defs, "expected WS_HEAVY_* filter definitions")
        all_match = re.search(r'^\s*WS_HEAVY_ALL="([^"]+)"$', ws_body, re.M)
        self.assertIsNotNone(all_match, "missing WS_HEAVY_ALL definition")
        assert all_match is not None
        union_parts = [p.strip() for p in all_match.group(1).split(" | ")]
        union_vars: list[str] = []
        for part in union_parts:
            m = re.fullmatch(r"\(\$\{(WS_HEAVY_[A-Z_]+)\}\)", part)
            self.assertIsNotNone(m, f"unexpected WS_HEAVY_ALL union term: {part!r}")
            assert m is not None
            union_vars.append(m.group(1))
        self.assertEqual(set(union_vars), set(heavy_defs))
        self.assertEqual(len(union_vars), len(heavy_defs))
        self.assertIn('-E "not (${WS_HEAVY_ALL})"', ws_body)

        heavy_blocks = self._extract_heavy_blocks(ws_body)
        heavy_names = [name for name, _ in heavy_blocks]
        self.assertEqual(len(heavy_names), 5, f"expected 5 heavy blocks, got {heavy_names}")
        self.assertEqual(len(set(heavy_names)), len(heavy_names))

        executed_vars: list[str] = []
        diff_blocks = 0
        for _name, body in heavy_blocks:
            if "ci/check_mir_differential.py" in body:
                diff_blocks += 1
            block_vars = re.findall(r'-E "\$\{(WS_HEAVY_[A-Z_]+)\}"', body)
            if block_vars:
                self.assertIn("cargo nextest run", body)
                # Both archive-hit and cold-miss fallback branches must use
                # the same heavy filter variable.
                self.assertEqual(len(set(block_vars)), 1, f"mismatched filters in {_name}: {block_vars}")
                executed_vars.append(block_vars[0])
        self.assertEqual(diff_blocks, 1)
        self.assertEqual(sorted(executed_vars), sorted(heavy_defs))

        # Matrix in `ci/checks.toml` must cover every dedicated heavy shard and
        # the full `1/N..N/N` partition range without gaps or duplicates.
        checks_cfg = tomllib.loads(CHECKS_TOML.read_text(encoding="utf-8"))
        checks_by_id = {c["id"]: c for c in checks_cfg["checks"]}
        ws_matrix = checks_by_id["anneal-ws-test"]["matrix"]["shard"]
        self.assertEqual(len(ws_matrix), len(set(ws_matrix)))
        matrix_heavy = [s for s in ws_matrix if s.startswith("heavy-")]
        matrix_parts = [s for s in ws_matrix if not s.startswith("heavy-")]
        self.assertEqual(sorted(matrix_heavy), sorted(heavy_names))
        self.assertEqual(matrix_parts, [f"{i}/20" for i in range(1, 21)])

        # Bidirectional lockstep with all threads-required = 4 overrides in
        # `.config/nextest.toml`.
        nextest_cfg = tomllib.loads(
            (REPO_ROOT / ".config" / "nextest.toml").read_text(encoding="utf-8")
        )
        nextest_clauses: set[str] = set()
        for ov in nextest_cfg["profile"]["default"]["overrides"]:
            if ov.get("threads-required") != 4:
                continue
            for part in ov["filter"].split(" | "):
                clause = part.strip()
                if clause.startswith("(") and clause.endswith(")"):
                    clause = clause[1:-1].strip()
                nextest_clauses.add(clause)
        self.assertEqual(set(heavy_defs.values()), nextest_clauses)

    def test_ws_meta_shard_spec_and_matrix_coverage(self) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        fn_src = shell_function(text, "parse_ws_meta_shard_spec")
        for spec, expected in (("1/1", "1 1"), ("1/2", "1 2"), ("2/2", "2 2")):
            with self.subTest(valid=spec):
                proc = subprocess.run(
                    [
                        "bash",
                        "-euo",
                        "pipefail",
                        "-c",
                        f'{fn_src}\nparse_ws_meta_shard_spec "$1"\necho "$WS_META_SHARD_INDEX $WS_META_SHARD_TOTAL"',
                        "parse",
                        spec,
                    ],
                    capture_output=True,
                    text=True,
                    check=True,
                )
                self.assertEqual(proc.stdout.strip(), expected)

        for bad in ("", "0/2", "3/2", "1/0", "01/2", "foo", "1/2/3"):
            with self.subTest(invalid=bad):
                proc = subprocess.run(
                    [
                        "bash",
                        "-euo",
                        "pipefail",
                        "-c",
                        f'{fn_src}\nparse_ws_meta_shard_spec "$1"',
                        "parse",
                        bad,
                    ],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertNotEqual(proc.returncode, 0, bad)

        ws_meta = case_branch(text, "ws-meta")
        self.assertIn('WS_META_SHARD_SPEC="${WS_META_SHARD_SPEC:-1/1}"', ws_meta)
        self.assertIn('parse_ws_meta_shard_spec "$WS_META_SHARD_SPEC"', ws_meta)
        self.assertIn('--partition "count:${WS_META_SHARD_SPEC}"', ws_meta)
        self.assertIn("if (( WS_META_SHARD_INDEX == 1 )); then", ws_meta)
        self.assertIn(
            "if (( WS_META_SHARD_INDEX == WS_META_SHARD_TOTAL )); then", ws_meta
        )

        checks_cfg = tomllib.loads(CHECKS_TOML.read_text(encoding="utf-8"))
        checks_by_id = {c["id"]: c for c in checks_cfg["checks"]}
        meta_matrix = checks_by_id["anneal-ws-meta"]["matrix"]["shard"]
        self.assertEqual(meta_matrix, ["1/2", "2/2"])

        # Lock `ws-meta` cold-compiling live Lean unit tests to the 240s /
        # `threads-required = 2` override in `.config/nextest.toml`.
        nextest_cfg = tomllib.loads(
            (REPO_ROOT / ".config" / "nextest.toml").read_text(encoding="utf-8")
        )
        slow_2t_filters = [
            ov["filter"]
            for ov in nextest_cfg["profile"]["default"]["overrides"]
            if ov.get("threads-required") == 2
            and ov.get("slow-timeout") == {"period": "60s", "terminate-after": 4}
        ]
        self.assertTrue(slow_2t_filters, "missing 240s threads-required=2 override")
        combined_2t = " | ".join(slow_2t_filters)
        self.assertNotIn("pinned_dual_engine_", combined_2t)
        for token in (
            "target::tests::live_",
            "target::tests::pinned_",
            "colon_in_stage_dir_succeeds_across_tier2",
            "unpinned_admission_tests",
            "verify::tests::proof_failed_export_lean_lib_fails_closed_on_ledger_or_fs_error",
            "stage::process_tests::unpinned_bazel_runfiles_admission_and_fail_closed_symlink_guards_end_to_end",
        ):
            self.assertIn(token, combined_2t)

        # Verify the `test(/.../)` regexes cover every `target::tests::pinned_*`
        # cold-Lean test (including standalone and forged-olean siblings), the
        # live-Lean ledger-export test in `verify.rs`, and the full-sysroot
        # Bazel-runfiles test in `stage.rs`, without matching unrelated fast
        # `pinned_*` tests.
        regexes = [
            re.compile(m)
            for flt in slow_2t_filters
            for m in re.findall(r"test\(/([^/]+)/\)", flt)
        ]
        self.assertTrue(regexes, "expected test(/.../) regex in 240s override")
        target_rs = (
            REPO_ROOT / "trusted" / "cargo-anneal" / "src" / "target.rs"
        ).read_text(encoding="utf-8")
        pinned_target_tests = re.findall(
            r"#\[test\]\s+fn\s+(pinned_[a-zA-Z0-9_]+)\s*\(", target_rs
        )
        self.assertGreaterEqual(
            len(pinned_target_tests),
            13,
            f"expected >=13 #[test] fn pinned_* in target.rs, got {pinned_target_tests}",
        )
        for name in pinned_target_tests:
            fqn = f"target::tests::{name}"
            self.assertTrue(
                any(rx.search(fqn) for rx in regexes),
                f"240s override does not match {fqn}",
            )
        for required_fqn in (
            "verify::tests::proof_failed_export_lean_lib_fails_closed_on_ledger_or_fs_error",
            "stage::process_tests::unpinned_bazel_runfiles_admission_and_fail_closed_symlink_guards_end_to_end",
        ):
            self.assertTrue(
                any(rx.search(required_fqn) for rx in regexes),
                f"240s override does not match {required_fqn}",
            )
        for unrelated in (
            "toolchain::unpinned_sysroot_tests::pinned_comparator_tools_reject_symlinks",
            "stage::process_tests::pinned_admission_runs_version_and_prefix_inside_exec_seal",
            "target::tests::merge_pinned_replay_enforces_parity_and_preserves_sorry_alternates",
            "verify::tests::pinned_envelope_comparator_failures_classify_as_proof_or_tool_failed",
        ):
            self.assertFalse(
                any(rx.search(unrelated) for rx in regexes),
                f"240s override unexpectedly matched unrelated fast test {unrelated}",
            )

        # Serialize the ~2.85 GiB `/tmp` real-sysroot copy tests across nextest
        # worker processes via a `max-threads = 1` test-group (preserving
        # in-process `lock_sysroot_copy()` tmpfs headroom without setting
        # `threads-required = 4`).
        test_groups = nextest_cfg.get("test-groups", {})
        self.assertIn("sysroot-copy", test_groups)
        self.assertEqual(test_groups["sysroot-copy"].get("max-threads"), 1)
        sysroot_copy_overrides = [
            ov
            for ov in nextest_cfg["profile"]["default"]["overrides"]
            if ov.get("test-group") == "sysroot-copy"
        ]
        self.assertTrue(
            sysroot_copy_overrides,
            "missing [[profile.default.overrides]] assigning test-group = 'sysroot-copy'",
        )
        for ov in sysroot_copy_overrides:
            self.assertNotEqual(ov.get("threads-required"), 4)
        sysroot_copy_regexes = [
            re.compile(m)
            for ov in sysroot_copy_overrides
            for m in re.findall(r"test\(/([^/]+)/\)", ov["filter"])
        ]
        self.assertTrue(sysroot_copy_regexes)
        for sysroot_test in (
            "target::unpinned_admission_tests::tool_admission_rejects_missing_tampered_or_symlinked_comparator_binary",
            "target::unpinned_admission_tests::tool_admission_rejects_tampered_or_injected_lean_runtime_shared_lib",
            "target::unpinned_admission_tests::tool_admission_rejects_tampered_real_lean_sysroot_before_inspector_runs",
            "stage::process_tests::unpinned_bazel_runfiles_admission_and_fail_closed_symlink_guards_end_to_end",
        ):
            self.assertTrue(
                any(rx.search(sysroot_test) for rx in sysroot_copy_regexes),
                f"sysroot-copy test-group does not match {sysroot_test}",
            )

    def test_dogfood_shard_spec_and_matrix_coverage(self) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        fn_src = shell_function(text, "parse_dogfood_shard_spec")
        valid_cases = (
            ("all", "1 1 1 "),
            ("starnix-and-spec", "1 0 1 "),
            ("zerocopy-1/2", "0 1 0 1/2"),
            ("zerocopy-2/2", "0 1 0 2/2"),
        )
        for spec, expected in valid_cases:
            with self.subTest(valid=spec):
                proc = subprocess.run(
                    [
                        "bash",
                        "-euo",
                        "pipefail",
                        "-c",
                        (
                            f'{fn_src}\nparse_dogfood_shard_spec "$1"\n'
                            'printf "%s %s %s %s" "$DOGFOOD_RUN_STARNIX" '
                            '"$DOGFOOD_RUN_ZEROCOPY" "$DOGFOOD_RUN_SPEC" '
                            '"$DOGFOOD_ZEROCOPY_SHARD"'
                        ),
                        "parse",
                        spec,
                    ],
                    capture_output=True,
                    text=True,
                    check=True,
                )
                self.assertEqual(proc.stdout, expected)

        for bad in (
            "",
            "zerocopy",
            "zerocopy-0/2",
            "zerocopy-3/2",
            "zerocopy-01/2",
            "starnix",
            "unknown",
        ):
            with self.subTest(invalid=bad):
                proc = subprocess.run(
                    [
                        "bash",
                        "-euo",
                        "pipefail",
                        "-c",
                        f'{fn_src}\nparse_dogfood_shard_spec "$1"',
                        "parse",
                        bad,
                    ],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertNotEqual(proc.returncode, 0, bad)

        # Verify `ci/checks.toml`'s `anneal-dogfood-full` matrix covers Starnix
        # once, `anneal-spec` once, and the complete `1/N..N/N` zerocopy range.
        checks_cfg = tomllib.loads(CHECKS_TOML.read_text(encoding="utf-8"))
        checks_by_id = {c["id"]: c for c in checks_cfg["checks"]}
        df_matrix = checks_by_id["anneal-dogfood-full"]["matrix"]["shard"]
        starnix_runs = 0
        spec_runs = 0
        zc_slices: list[str] = []
        for entry in df_matrix:
            proc = subprocess.run(
                [
                    "bash",
                    "-euo",
                    "pipefail",
                    "-c",
                    (
                        f'{fn_src}\nparse_dogfood_shard_spec "$1"\n'
                        'printf "%s %s %s %s" "$DOGFOOD_RUN_STARNIX" '
                        '"$DOGFOOD_RUN_ZEROCOPY" "$DOGFOOD_RUN_SPEC" '
                        '"$DOGFOOD_ZEROCOPY_SHARD"'
                    ),
                    "parse",
                    entry,
                ],
                capture_output=True,
                text=True,
                check=True,
            )
            parts = proc.stdout.split(" ")
            starnix_runs += int(parts[0])
            if int(parts[1]):
                zc_slices.append(parts[3])
            spec_runs += int(parts[2])
        self.assertEqual(starnix_runs, 1)
        self.assertEqual(spec_runs, 1)
        self.assertEqual(zc_slices, ["1/2", "2/2"])

    def test_ws_test_behavioral_dispatch_isolates_heavy_and_partition_shards(self) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        parse_fn = shell_function(text, "parse_ws_test_shard_spec")
        ws_body = case_branch(text, "ws-test")
        dispatch_start = ws_body.index("    WS_HEAVY_CORRESP=")
        dispatch_body = ws_body[dispatch_start:]

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            log_file = tmp_path / "cmds.log"
            bin_dir = tmp_path / "bin"
            bin_dir.mkdir()
            for tool in ("cargo",):
                stub = bin_dir / tool
                stub.write_text(
                    "#!/usr/bin/env bash\n"
                    f"printf '{tool} %s\\n' \"$*\" >> '{log_file}'\n",
                    encoding="utf-8",
                )
                stub.chmod(0o755)
            # Replace `/usr/bin/python3` with a shell stub logging its args.
            adapted = dispatch_body.replace(
                "/usr/bin/python3", f"'{bin_dir}/py3'"
            )
            py_stub = bin_dir / "py3"
            py_stub.write_text(
                "#!/usr/bin/env bash\n"
                f"printf 'python3 %s\\n' \"$*\" >> '{log_file}'\n"
                'if [[ "$*" == *" ws-partition "* ]]; then\n'
                '  if [[ -n "${STUB_EMPTY_FILTER:-}" ]]; then\n'
                "    exit 0\n"
                "  fi\n"
                "  printf 'binary_id(=stub) & (test(=t1) | test(=t2))\\n'\n"
                "fi\n",
                encoding="utf-8",
            )
            py_stub.chmod(0o755)

            def run_dispatch(spec: str) -> list[str]:
                log_file.unlink(missing_ok=True)
                harness = (
                    "set -euo pipefail\n"
                    f"{parse_fn}\n"
                    f'SHARD_SPEC="{spec}"\n'
                    'parse_ws_test_shard_spec "$SHARD_SPEC"\n'
                    f'SCRATCH_ROOT="{tmp_path}/scratch"\n'
                    'mkdir -p "$SCRATCH_ROOT"\n'
                    f'CARGO_TARGET_DIR="{tmp_path}/target"\n'
                    "FULL_OPT_ARGS=()\n"
                    "build_differential_check_args() { DIFF_CHECK_ARGS=(--stub); }\n"
                    f"{adapted}\n"
                )
                env = os.environ.copy()
                env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
                res = subprocess.run(
                    ["bash", "--noprofile", "--norc", "-c", harness],
                    env=env,
                    capture_output=True,
                    text=True,
                    check=True,
                )
                self.assertEqual(res.returncode, 0, res.stderr)
                return log_file.read_text(encoding="utf-8").splitlines()

            part_cmds = run_dispatch("12/20")
            self.assertEqual(len(part_cmds), 3)
            self.assertIn("cargo nextest list --workspace", part_cmds[0])
            self.assertIn("--message-format json", part_cmds[0])
            self.assertIn("ws-partition", part_cmds[1])
            self.assertIn("--shard 12/20", part_cmds[1])
            self.assertIn("cargo nextest run --workspace", part_cmds[2])
            self.assertIn("-E binary_id(=stub) & (test(=t1) | test(=t2))", part_cmds[2])
            self.assertNotIn("--partition", part_cmds[2])

            # Fail closed when ws-partition produces an empty filter.
            empty_harness = (
                "set -euo pipefail\n"
                f"{parse_fn}\n"
                'SHARD_SPEC="12/20"\n'
                'parse_ws_test_shard_spec "$SHARD_SPEC"\n'
                f'SCRATCH_ROOT="{tmp_path}/scratch"\n'
                'mkdir -p "$SCRATCH_ROOT"\n'
                f'CARGO_TARGET_DIR="{tmp_path}/target"\n'
                "FULL_OPT_ARGS=()\n"
                f"{adapted}\n"
            )
            empty_env = os.environ.copy()
            empty_env["PATH"] = f"{bin_dir}:{empty_env.get('PATH', '')}"
            empty_env["STUB_EMPTY_FILTER"] = "1"
            empty_res = subprocess.run(
                ["bash", "--noprofile", "--norc", "-c", empty_harness],
                env=empty_env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(empty_res.returncode, 0)
            self.assertIn("produced no filter", empty_res.stderr)

            batch_cmds = run_dispatch("heavy-batch")
            self.assertEqual(len(batch_cmds), 1)
            self.assertIn("-p cargo-anneal-tests --test batch_verify", batch_cmds[0])
            self.assertNotIn("--workspace", batch_cmds[0])
            self.assertIn("-E binary(batch_verify)", batch_cmds[0])
            self.assertNotIn("--partition", batch_cmds[0])

            corresp_cmds = run_dispatch("heavy-corresp")
            self.assertEqual(len(corresp_cmds), 1)
            self.assertIn("-p anneal-audit-tests --test boundary_audit", corresp_cmds[0])
            self.assertNotIn("--workspace", corresp_cmds[0])
            self.assertIn("pass2_module_isolation::correspondence", corresp_cmds[0])
            self.assertNotIn("--partition", corresp_cmds[0])

            cyclic_cmds = run_dispatch("heavy-cyclic")
            self.assertEqual(len(cyclic_cmds), 1)
            self.assertIn("-p cargo-anneal-tests --test suite", cyclic_cmds[0])
            self.assertNotIn("--workspace", cyclic_cmds[0])
            self.assertIn("sharded_cyclic_crate", cyclic_cmds[0])
            self.assertNotIn("--partition", cyclic_cmds[0])

            kp_cmds = run_dispatch("heavy-kernel-physics")
            self.assertEqual(len(kp_cmds), 1)
            self.assertIn("-p anneal-audit-tests --test kernel_physics", kp_cmds[0])
            self.assertNotIn("--workspace", kp_cmds[0])
            self.assertIn("-E binary(kernel_physics)", kp_cmds[0])
            self.assertNotIn("--partition", kp_cmds[0])

            diff_cmds = run_dispatch("heavy-diff")
            self.assertEqual(len(diff_cmds), 2)
            self.assertIn("anneal-diff", diff_cmds[0])
            self.assertIn("ci/check_mir_differential.py", diff_cmds[1])

            all_cmds = run_dispatch("1/1")
            # 1 diff build + 1 diff python + 4 heavy + 1 non-heavy partition.
            self.assertEqual(len(all_cmds), 7)
            self.assertIn("--partition count:1/1", all_cmds[-1])

    def test_ws_test_skips_miri_overlay_on_non_miri_heavy_shards(self) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        parse_fn = shell_function(text, "parse_ws_test_shard_spec")
        ws_body = case_branch(text, "ws-test")
        setup_end = ws_body.index("    WS_HEAVY_CORRESP=")
        setup_body = ws_body[:setup_end].replace('    : "${SHARD_SPEC:?}"\n', "")

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            fake_rust = tmp_path / "rust-tc"
            (fake_rust / "bin").mkdir(parents=True)
            (fake_rust / "lib" / "rustlib" / "src").mkdir(parents=True)
            (fake_rust / "bin" / "miri").write_text("m", encoding="utf-8")
            (fake_rust / "bin" / "cargo-miri").write_text("cm", encoding="utf-8")
            (fake_rust / "lib" / "rustlib" / "src" / "x.rs").write_text("", encoding="utf-8")
            log_file = tmp_path / "setup.log"
            bin_dir = tmp_path / "bin"
            bin_dir.mkdir()
            for tool in ("tar", "bwrap"):
                stub = bin_dir / tool
                stub.write_text(
                    "#!/usr/bin/env bash\n"
                    f"printf '{tool} %s\\n' \"$*\" >> '{log_file}'\n",
                    encoding="utf-8",
                )
                stub.chmod(0o755)
            adapted = (
                setup_body.replace("$(readlink -f /opt/anneal-nix/rust-toolchain)", str(fake_rust))
                .replace("    tar ", f"    '{bin_dir}/tar' ")
                .replace("    bwrap ", f"    '{bin_dir}/bwrap' ")
            )

            def run_setup(spec: str) -> list[str]:
                log_file.unlink(missing_ok=True)
                harness = (
                    "set -euo pipefail\n"
                    f"{parse_fn}\n"
                    f'SHARD_SPEC="{spec}"\n'
                    f'SCRATCH_ROOT="{tmp_path}/scratch"\n'
                    'mkdir -p "$SCRATCH_ROOT"\n'
                    "verify_bwrap_sandbox() { :; }\n"
                    "stage_ws_toolchain_root() { mkdir -p \"$1\"; }\n"
                    f"apply_bundle_env() {{ printf 'apply_bundle_env %s\\n' \"$*\" >> '{log_file}'; }}\n"
                    f"{adapted}\n"
                )
                res = subprocess.run(
                    ["bash", "--noprofile", "--norc", "-c", harness],
                    capture_output=True,
                    text=True,
                    check=True,
                )
                self.assertEqual(res.returncode, 0, res.stderr)
                return log_file.read_text(encoding="utf-8").splitlines()

            for need_miri in ("heavy-diff", "1/20", "1/1"):
                lines = run_setup(need_miri)
                self.assertTrue(any("miri-overlay.tar" in l for l in lines), need_miri)
                self.assertTrue(any("--require-miri" in l for l in lines), need_miri)

            for no_miri in (
                "heavy-corresp",
                "heavy-cyclic",
                "heavy-batch",
                "heavy-kernel-physics",
            ):
                lines = run_setup(no_miri)
                self.assertFalse(any("miri-overlay.tar" in l for l in lines), no_miri)
                self.assertFalse(any("--require-miri" in l for l in lines), no_miri)
                self.assertTrue(
                    any("apply_bundle_env" in l for l in lines),
                    no_miri,
                )

    def test_ci_tests_runs_parallel_runner_matching_unittest_discover_parity(
        self,
    ) -> None:
        ci_dir = REPO_ROOT / "ci"
        ci_tests_mode = case_branch(SCRIPT.read_text(encoding="utf-8"), "ci-tests")
        self.assertNotIn("unittest discover", ci_tests_mode)
        self.assertIn("./ci/run_py_tests.py -s ci -p 'test_*.py' --jobs 4", ci_tests_mode)

        if str(ci_dir) not in sys.path:
            sys.path.insert(0, str(ci_dir))
        import run_py_tests

        discovered = run_py_tests.discover_test_modules(ci_dir, "test_*.py")
        self.assertGreater(len(discovered), 0)

        def collect_ids(suite: unittest.TestSuite) -> list[str]:
            ids: list[str] = []
            for item in suite:
                if isinstance(item, unittest.TestSuite):
                    ids.extend(collect_ids(item))
                else:
                    ids.append(item.id())
            return ids

        loader = unittest.TestLoader()
        parallel_ids: list[str] = []
        for mod_name, _ in discovered:
            mod_ids = collect_ids(loader.loadTestsFromName(mod_name))
            self.assertGreater(
                len(mod_ids), 0, f"discovered module {mod_name} loaded 0 tests"
            )
            parallel_ids.extend(mod_ids)

        discover_ids = collect_ids(loader.discover(str(ci_dir), pattern="test_*.py"))
        self.assertEqual(len(parallel_ids), len(set(parallel_ids)))
        self.assertEqual(len(discover_ids), len(set(discover_ids)))
        self.assertEqual(set(parallel_ids), set(discover_ids))

    def test_ws_test_partition_union_disjoint_and_heavy_scoping_parity(
        self,
    ) -> None:
        ci_dir = REPO_ROOT / "ci"
        if str(ci_dir) not in sys.path:
            sys.path.insert(0, str(ci_dir))
        import anneal_ci_lib

        ws_body = case_branch(SCRIPT.read_text(encoding="utf-8"), "ws-test")
        heavy_defs = dict(
            re.findall(r"^\s*(WS_HEAVY_[A-Z_]+)='([^']+)'$", ws_body, re.M)
        )
        all_expr = f"({' ) | ( '.join(heavy_defs.values())})"

        # 1. Verify each scoped heavy -p <pkg> --test <bin> exists uniquely
        #    in Cargo.toml and its test sources avoid host Miri sysroot usage.
        ws_cfg = tomllib.loads((REPO_ROOT / "Cargo.toml").read_text(encoding="utf-8"))
        members = ws_cfg["workspace"]["members"]
        pkg_dirs: dict[str, Path] = {}
        bin_owners: dict[str, list[str]] = {}
        for rel in members:
            mdir = REPO_ROOT / rel
            mcfg = tomllib.loads((mdir / "Cargo.toml").read_text(encoding="utf-8"))
            pname = mcfg["package"]["name"]
            pkg_dirs[pname] = mdir
            tests_dir = mdir / "tests"
            if tests_dir.is_dir():
                for entry in tests_dir.iterdir():
                    if entry.is_file() and entry.suffix == ".rs":
                        bin_owners.setdefault(entry.stem, []).append(pname)
                    elif entry.is_dir() and (entry / "main.rs").is_file():
                        bin_owners.setdefault(entry.name, []).append(pname)
            for tcfg in mcfg.get("test", []):
                if isinstance(tcfg.get("name"), str):
                    bin_owners.setdefault(tcfg["name"], []).append(pname)

        expected_heavy_targets = {
            "heavy-corresp": ("anneal-audit-tests", "boundary_audit"),
            "heavy-cyclic": ("cargo-anneal-tests", "suite"),
            "heavy-batch": ("cargo-anneal-tests", "batch_verify"),
            "heavy-kernel-physics": ("anneal-audit-tests", "kernel_physics"),
        }
        heavy_blocks = dict(self._extract_heavy_blocks(ws_body))
        for shard_name, (exp_pkg, exp_test) in expected_heavy_targets.items():
            body = heavy_blocks[shard_name]
            self.assertIn(f"-p {exp_pkg}", body)
            self.assertIn(f"--test {exp_test}", body)
            self.assertEqual(
                set(bin_owners.get(exp_test, [])),
                {exp_pkg},
                f"test target {exp_test!r} must belong uniquely to {exp_pkg}",
            )

        # Ensure non-Miri heavy test modules (including submodule files where
        # correspondence and cyclic DAG steps actually live) do not invoke host
        # Miri tools, and cyclic heavy test appears only in cargo-anneal-tests.
        cross_dag_dir = (
            REPO_ROOT
            / "tests/cargo-anneal/tests/suite/sharded_capture_and_cache/cross_shard_dag"
        )
        heavy_non_miri_sources = [
            REPO_ROOT / "tests/audit/tests/boundary_audit/pass2_module_isolation.rs",
            REPO_ROOT
            / "tests/audit/tests/boundary_audit/pass2_module_isolation/correspondence.rs",
            REPO_ROOT
            / "tests/cargo-anneal/tests/suite/sharded_capture_and_cache/cross_shard_dag.rs",
            *sorted(cross_dag_dir.rglob("*.rs")),
            REPO_ROOT / "tests/cargo-anneal/tests/batch_verify.rs",
            REPO_ROOT / "tests/audit/tests/kernel_physics.rs",
        ]
        self.assertGreaterEqual(len(heavy_non_miri_sources), 9)
        for src_path in heavy_non_miri_sources:
            src_txt = src_path.read_text(encoding="utf-8")
            for miri_tok in ("bin/miri", "cargo-miri", "lib/rustlib/src", "ANNEAL_MIRI"):
                self.assertNotIn(miri_tok, src_txt, str(src_path))

        cyclic_hits = [
            str(p.relative_to(REPO_ROOT))
            for root_sub in ("tests", "trusted", "crates")
            if (REPO_ROOT / root_sub).is_dir()
            for p in (REPO_ROOT / root_sub).rglob("*.rs")
            if "sharded_cyclic_crate_verifies_cross_shard_dag_id_tree_and_incremental_cache"
            in p.read_text(encoding="utf-8")
        ]
        self.assertEqual(
            cyclic_hits,
            ["tests/cargo-anneal/tests/suite/sharded_capture_and_cache/cross_shard_dag.rs"],
        )

        # 2. Verify full union == 100% and pairwise disjointness across all
        #    4 nextest heavy shards + 20 balanced partition shards, plus
        #    ignored tests excluded and round-trip filterset parity.
        synthetic_tests: list[tuple[str, str]] = [
            (
                "anneal-audit-tests::boundary_audit",
                "pass2_module_isolation::correspondence::case_1",
            ),
            (
                "anneal-audit-tests::boundary_audit",
                "pass2_module_isolation::correspondence::case_2",
            ),
            (
                "cargo-anneal-tests::suite",
                "sharded_capture_and_cache::cross_shard_dag::"
                "sharded_cyclic_crate_verifies_cross_shard_dag_id_tree_and_incremental_cache",
            ),
            ("cargo-anneal-tests::batch_verify", "batch_case_1"),
            ("cargo-anneal-tests::batch_verify", "batch_case_2"),
            ("anneal-audit-tests::kernel_physics", "bundled_theory_kernel_physics"),
            ("anneal-differential-tests", "r#gen::tests::raw_ident_case"),
            ("anneal-itree-diff::bin/itree-diff", "cli_slash_binary_case"),
            ("anneal-itree-diff::bin/itree-diff", "edge\\/with(parens),and spaces"),
            ("anneal-audit-tests::new_binary", "brand_new_unweighted_test"),
        ]
        # Realistic test distribution spanning all heavy & slow CI binaries.
        bin_counts = [
            ("anneal-audit-tests::target_audit", 100),
            ("anneal-audit-tests::boundary_audit", 110),
            ("cargo-anneal-tests::profile_v2_e2e", 54),
            ("cargo-anneal-tests::suite", 84),
            ("cargo-anneal", 150),
            ("cargo-anneal-tests::mir_wp_stability_api", 6),
            ("anneal-itree-diff::itree_differential", 50),
            ("cargo-anneal-tests::aipcc_e2e", 6),
            ("anneal-audit-tests::target_session", 16),
            ("cargo-anneal-tests::ndjson_comparator_e2e", 18),
        ]
        for bin_id, count in bin_counts:
            for i in range(count):
                synthetic_tests.append((bin_id, f"mod_{i // 10}::case_{i:03d}"))

        self.assertGreater(len(anneal_ci_lib._WS_TEST_WEIGHTS_SEC), 400)

        heavy_matchers = {
            "heavy-corresp": anneal_ci_lib._compile_nextest_filter(
                heavy_defs["WS_HEAVY_CORRESP"]
            ),
            "heavy-cyclic": anneal_ci_lib._compile_nextest_filter(
                heavy_defs["WS_HEAVY_CYCLIC"]
            ),
            "heavy-batch": anneal_ci_lib._compile_nextest_filter(
                heavy_defs["WS_HEAVY_BATCH"]
            ),
            "heavy-kernel-physics": anneal_ci_lib._compile_nextest_filter(
                heavy_defs["WS_HEAVY_KERNEL_PHYSICS"]
            ),
        }
        non_heavy_matcher = anneal_ci_lib._compile_nextest_filter(f"not ({all_expr})")

        list_json = {"rust-suites": {}}
        for bin_id, tname in synthetic_tests:
            suite = list_json["rust-suites"].setdefault(
                bin_id, {"binary-id": bin_id, "testcases": {}}
            )
            status = "matches" if non_heavy_matcher(bin_id, tname) else "mismatch"
            suite["testcases"][tname] = {
                "ignored": False,
                "filter-match": {"status": status},
            }
        # Plant an ignored testcase matching nextest JSON schema.
        list_json["rust-suites"]["cargo-anneal"]["testcases"]["ignored_case"] = {
            "ignored": True,
            "filter-match": {"status": "mismatch", "reason": "ignored"},
        }

        matched = anneal_ci_lib.extract_matched_nextest_tests(list_json)
        self.assertNotIn(("cargo-anneal", "ignored_case"), matched)

        threads_fn = anneal_ci_lib.load_nextest_threads_policy(
            REPO_ROOT / ".config" / "nextest.toml", num_slots=4
        )
        def synth_weight(bin_id: str, tname: str) -> float:
            if bin_id in (
                "anneal-audit-tests::boundary_audit",
                "anneal-audit-tests::target_audit",
                "cargo-anneal-tests::profile_v2_e2e",
                "cargo-anneal-tests::mir_wp_stability_api",
                "cargo-anneal-tests::aipcc_e2e",
            ):
                return 80.0 if tname.endswith(("000", "001", "002")) else 18.0
            return anneal_ci_lib.ws_test_weight(bin_id, tname)

        shards = anneal_ci_lib.partition_ws_tests(
            matched,
            num_shards=20,
            threads_fn=threads_fn,
            weight_fn=synth_weight,
            num_slots=4,
        )

        # Re-evaluate every formatted filter chunk against ALL synthetic tests
        # (including heavy & ignored!) to verify zero leaks or drops.
        all_reconstructed: list[set[tuple[str, str]]] = []
        for idx, shard_pairs in enumerate(shards):
            chunks = anneal_ci_lib.format_nextest_filter_chunks(shard_pairs)
            for ch in chunks:
                self.assertLessEqual(len(ch.encode("utf-8")), 32768)
            chunk_matchers = [anneal_ci_lib._compile_nextest_filter(c) for c in chunks]
            hit_set = {
                (b, t)
                for b, t in synthetic_tests
                if any(cm(b, t) for cm in chunk_matchers)
            }
            self.assertEqual(
                hit_set,
                set(shard_pairs),
                f"shard {idx + 1}/20 filter expression drifted",
            )
            all_reconstructed.append(hit_set)

        for name, matcher in heavy_matchers.items():
            pkg, tbin = expected_heavy_targets[name]
            scoped_matches = {
                (b, t)
                for b, t in synthetic_tests
                if (b == pkg or b == f"{pkg}::{tbin}") and matcher(b, t)
            }
            unscoped_matches = {
                (b, t) for b, t in synthetic_tests if matcher(b, t)
            }
            self.assertEqual(scoped_matches, unscoped_matches, name)
            self.assertGreater(len(scoped_matches), 0, name)
            all_reconstructed.append(scoped_matches)

        expected_full = set(synthetic_tests)
        union_all = set().union(*all_reconstructed)
        self.assertEqual(union_all, expected_full)
        self.assertEqual(sum(len(s) for s in all_reconstructed), len(expected_full))

        # Check 4-vCPU slot balance across the 20 partition shards.
        walls = [
            anneal_ci_lib._simulate_shard_wall_sec(
                [
                    (
                        synth_weight(b, t),
                        threads_fn(b, t),
                        (b, t),
                    )
                    for b, t in s
                ],
                num_slots=4,
            )
            for s in shards
        ]
        mean_wall = sum(walls) / len(walls)
        self.assertLess(
            max(walls),
            mean_wall * 1.25,
            f"partition wall imbalance too high: min={min(walls):.1f}s max={max(walls):.1f}s",
        )

        # Negative controls: 0-matched nextest list & dup test fail closed.
        with self.assertRaises(ValueError):
            anneal_ci_lib.extract_matched_nextest_tests(
                {
                    "rust-suites": {
                        "x": {
                            "binary-id": "x",
                            "testcases": {
                                "t": {"ignored": False, "filter-match": {"status": "mismatch"}}
                            },
                        }
                    }
                }
            )
        with self.assertRaises(ValueError):
            anneal_ci_lib.partition_ws_tests(
                [("x", "a"), ("x", "a")], num_shards=2, threads_fn=threads_fn
            )
        with self.assertRaises(ValueError):
            anneal_ci_lib.parse_shard_spec("21/20")

        # Verify empirical `target_audit` and `boundary_audit` duration weights
        # cover heavy audit tests and give newly added audit tests realistic
        # empirical defaults (>= 20s) so they spread across all 20 shards.
        self.assertGreaterEqual(
            anneal_ci_lib._WS_BIN_DEFAULT_WEIGHT_SEC[
                "anneal-audit-tests::target_audit"
            ],
            20.0,
        )
        self.assertGreaterEqual(
            anneal_ci_lib._WS_BIN_DEFAULT_WEIGHT_SEC[
                "anneal-audit-tests::boundary_audit"
            ],
            20.0,
        )
        unseen_audit_tests = [
            ("anneal-audit-tests::target_audit", f"unseen_target_case_{i:02d}")
            for i in range(10)
        ] + [
            ("anneal-audit-tests::boundary_audit", f"unseen_boundary_case_{i:02d}")
            for i in range(10)
        ]
        audit_shards = anneal_ci_lib.partition_ws_tests(
            unseen_audit_tests,
            num_shards=20,
            threads_fn=threads_fn,
            num_slots=4,
        )
        self.assertEqual(
            sorted(p for s in audit_shards for p in s),
            sorted(unseen_audit_tests),
        )
        self.assertEqual(
            max(len(s) for s in audit_shards),
            1,
            "20 unseen heavy audit tests must spread 1-per-shard across 20 shards",
        )

    def test_ws_test_archive_cache_hit_miss_and_cold_producer_dispatch(self) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        parse_fn = shell_function(text, "parse_ws_test_shard_spec")
        ws_body = case_branch(text, "ws-test")
        dispatch_start = ws_body.index("    WS_HEAVY_CORRESP=")
        dispatch_body = ws_body[dispatch_start:]

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            checkout = tmp_path / "checkout"
            checkout.mkdir()
            log_file = tmp_path / "cmds.log"
            env_leak_file = tmp_path / "env_leak.txt"
            bin_dir = tmp_path / "bin"
            bin_dir.mkdir()
            cache_dir = tmp_path / "ws-archive-cache"
            cache_dir.mkdir()

            cargo_stub = bin_dir / "cargo"
            cargo_stub.write_text(
                "#!/usr/bin/env bash\n"
                f"printf 'cargo[TD=%s] %s\\n' \"${{CARGO_TARGET_DIR-UNSET}}\" \"$*\" >> '{log_file}'\n"
                f"printf '%s\\n' \"${{ANNEAL_CI_WS_ARCHIVE_CACHE_DIR-UNSET}}\" >> '{env_leak_file}'\n"
                'if [[ "$1" == "nextest" && "${2:-}" == "archive" ]]; then\n'
                '  mkdir -p "$CARGO_TARGET_DIR"\n'
                '  printf "built\\n" > "$CARGO_TARGET_DIR/.producer-sentinel"\n'
                'elif [[ "$1" == "nextest" && "${2:-}" == "list" && "$*" == *"--archive-file"* ]]; then\n'
                f'  if [[ -e "{tmp_path}/scratch/ws-nextest-extracted/target/.producer-sentinel" ]]; then\n'
                '    echo "producer build dir was not cleared before archive extract" >&2\n'
                '    exit 99\n'
                '  fi\n'
                'fi\n',
                encoding="utf-8",
            )
            cargo_stub.chmod(0o755)
            nx_stub = bin_dir / "cargo-nextest"
            nx_stub.write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
            nx_stub.chmod(0o755)

            py_stub = bin_dir / "py3"
            py_stub.write_text(
                "#!/usr/bin/env bash\n"
                f"printf 'python3 %s\\n' \"$*\" >> '{log_file}'\n"
                'if [[ "$*" == *" restore-ws-archive "* ]]; then\n'
                '  printf "%s\\n" "${STUB_ARCHIVE_STATUS:-miss}"\n'
                'elif [[ "$*" == *" ws-partition "* ]]; then\n'
                "  printf 'binary_id(=stub) & test(=t1)\\n'\n"
                "fi\n",
                encoding="utf-8",
            )
            py_stub.chmod(0o755)

            adapted = dispatch_body.replace("/usr/bin/python3", f"'{bin_dir}/py3'")

            def run_case(spec: str, status: str) -> list[str]:
                log_file.unlink(missing_ok=True)
                env_leak_file.unlink(missing_ok=True)
                harness = (
                    "set -euo pipefail\n"
                    f"{parse_fn}\n"
                    f'SHARD_SPEC="{spec}"\n'
                    'parse_ws_test_shard_spec "$SHARD_SPEC"\n'
                    f'SCRATCH_ROOT="{tmp_path}/scratch"\n'
                    'mkdir -p "$SCRATCH_ROOT"\n'
                    f'CARGO_TARGET_DIR="{tmp_path}/target"\n'
                    f'ANNEAL_SYSROOT="{tmp_path}/sysroot"\n'
                    f'RUSTC="{bin_dir}/cargo"\n'
                    'RUSTFLAGS="-Lnative=/fake/rust/lib"\n'
                    f'export ANNEAL_CI_WS_ARCHIVE_CACHE_DIR="{cache_dir}"\n'
                    "FULL_OPT_ARGS=(--config 'profile.dev.package.sha2.opt-level=3')\n"
                    "build_differential_check_args() { DIFF_CHECK_ARGS=(--stub); }\n"
                    f"{adapted}\n"
                )
                env = os.environ.copy()
                env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
                env["STUB_ARCHIVE_STATUS"] = status
                subprocess.run(
                    ["bash", "--noprofile", "--norc", "-c", harness],
                    cwd=checkout,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=True,
                )
                for line in env_leak_file.read_text(encoding="utf-8").splitlines():
                    self.assertEqual(line, "UNSET")
                return log_file.read_text(encoding="utf-8").splitlines()

            # 1. Warm HIT on partition shard 12/20 -> zero --workspace build,
            #    single extract in `list`, reused via `--binaries-metadata`.
            hit_cmds = run_case("12/20", "hit")
            self.assertTrue(any(" restore-ws-archive " in c for c in hit_cmds))
            self.assertTrue(
                any(f"--target-dir {tmp_path}/scratch/ws-nextest-extracted/target" in c for c in hit_cmds)
            )
            self.assertTrue(any(f"--cargo-bin {bin_dir}/cargo" in c for c in hit_cmds))
            self.assertTrue(any("nextest list --archive-file" in c for c in hit_cmds))
            self.assertTrue(any("nextest run --binaries-metadata" in c for c in hit_cmds))
            self.assertFalse(any("nextest list --workspace" in c for c in hit_cmds))
            self.assertFalse(any("nextest run --workspace" in c for c in hit_cmds))
            self.assertFalse(any("nextest archive" in c for c in hit_cmds))

            # 2. Cold MISS on producer shard 1/20 -> builds archive with
            #    CARGO_TARGET_DIR matching extract layout, stores best-effort,
            #    clears extract dir, and runs from the archive.
            cold_prod_cmds = run_case("1/20", "miss")
            self.assertTrue(any(" restore-ws-archive " in c for c in cold_prod_cmds))
            self.assertTrue(
                any(
                    f"cargo[TD={tmp_path}/scratch/ws-nextest-extracted/target] "
                    "nextest archive --workspace --locked --offline" in c
                    for c in cold_prod_cmds
                )
            )
            self.assertTrue(
                any(" store-ws-archive " in c and "--best-effort-store" in c for c in cold_prod_cmds)
            )
            self.assertTrue(any("nextest list --archive-file" in c for c in cold_prod_cmds))
            self.assertTrue(any("nextest run --binaries-metadata" in c for c in cold_prod_cmds))

            # 3. Cold MISS on non-producer shard 12/20 -> clean direct fallback
            #    without redundant archive packing.
            cold_other_cmds = run_case("12/20", "miss")
            self.assertTrue(any(" restore-ws-archive " in c for c in cold_other_cmds))
            self.assertFalse(any("nextest archive" in c for c in cold_other_cmds))
            self.assertFalse(any(" store-ws-archive " in c for c in cold_other_cmds))
            self.assertTrue(any("nextest list --workspace --locked --offline" in c for c in cold_other_cmds))
            self.assertTrue(any("nextest run --workspace --locked --offline" in c for c in cold_other_cmds))

            # 4. Warm HIT on heavy-batch -> runs directly from `--archive-file`.
            heavy_hit_cmds = run_case("heavy-batch", "hit")
            self.assertTrue(any("nextest run --archive-file" in c for c in heavy_hit_cmds))
            self.assertFalse(any("-p cargo-anneal-tests" in c for c in heavy_hit_cmds))

    def test_prepare_omnibus_payload_rustc_capture_cache_hit_miss_and_guards(self) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        prep_fn = shell_function(text, "prepare_omnibus_payload")

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            checkout = tmp_path / "checkout"
            (checkout / "ci").mkdir(parents=True)
            (checkout / "ci" / "ws_build_cache.py").write_text("# stub\n", encoding="utf-8")
            pack_stub = checkout / "ci" / "pack_omnibus_archive.sh"
            pack_stub.write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
            pack_stub.chmod(0o755)

            bin_dir = tmp_path / "bin"
            bin_dir.mkdir()
            log_file = tmp_path / "prep.log"

            cargo_stub = bin_dir / "cargo"
            cargo_stub.write_text(
                "#!/usr/bin/env bash\n"
                f"printf 'cargo %s\\n' \"$*\" >> '{log_file}'\n",
                encoding="utf-8",
            )
            cargo_stub.chmod(0o755)

            rl_stub = bin_dir / "readlink"
            rl_stub.write_text(
                "#!/usr/bin/env bash\n"
                'if [[ "${2:-}" == /opt/anneal-nix/* ]]; then\n'
                "  echo /fake/tc\n"
                "else\n"
                '  exec /usr/bin/readlink "$@"\n'
                "fi\n",
                encoding="utf-8",
            )
            rl_stub.chmod(0o755)

            py_stub = bin_dir / "py3"
            py_stub.write_text(
                "#!/usr/bin/env bash\n"
                f"printf 'python3 %s\\n' \"$*\" >> '{log_file}'\n"
                'if [[ "$*" == *" restore-rustc-capture "* ]]; then\n'
                '  printf "%s\\n" "${STUB_CAPTURE_STATUS:-miss}"\n'
                "fi\n",
                encoding="utf-8",
            )
            py_stub.chmod(0o755)

            adapted_fn = prep_fn.replace("/usr/bin/python3", f"'{bin_dir}/py3'")

            def run_prep(cache_path: Path, status: str) -> list[str]:
                log_file.unlink(missing_ok=True)
                env = os.environ.copy()
                env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
                env["SCRATCH_ROOT"] = str(tmp_path / "scratch")
                env["ANNEAL_CI_RUSTC_CAPTURE_CACHE_DIR"] = str(cache_path)
                env["ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR"] = str(tmp_path / "absent-1")
                env["ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR"] = str(tmp_path / "absent-2")
                env["STUB_CAPTURE_STATUS"] = status
                subprocess.run(
                    [
                        "bash",
                        "--noprofile",
                        "--norc",
                        "-c",
                        f"set -euo pipefail\n{adapted_fn}\nprepare_omnibus_payload --stage-dir '{tmp_path}/stage'\n",
                    ],
                    cwd=checkout,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=True,
                )
                return log_file.read_text(encoding="utf-8").splitlines()

            valid_cache = tmp_path / "cap-cache"
            valid_cache.mkdir()

            # Warm HIT skips cargo build entirely.
            hit_cmds = run_prep(valid_cache, "hit")
            self.assertTrue(any(" restore-rustc-capture " in c for c in hit_cmds))
            self.assertFalse(any(c.startswith("cargo build") for c in hit_cmds))
            self.assertFalse(any(" store-rustc-capture " in c for c in hit_cmds))

            # Cold MISS builds and stores into writable cache (best-effort).
            miss_cmds = run_prep(valid_cache, "miss")
            self.assertTrue(any(" restore-rustc-capture " in c for c in miss_cmds))
            self.assertTrue(any(c.startswith("cargo build") for c in miss_cmds))
            self.assertTrue(
                any(" store-rustc-capture " in c and "--best-effort-store" in c for c in miss_cmds)
            )

            # Symlinked or in-checkout cache dir is ignored fail-closed.
            sym_cache = tmp_path / "sym-cap-cache"
            sym_cache.symlink_to(valid_cache)
            sym_cmds = run_prep(sym_cache, "hit")
            self.assertFalse(any("restore-rustc-capture" in c for c in sym_cmds))
            self.assertTrue(any(c.startswith("cargo build") for c in sym_cmds))

            in_checkout = checkout / "nested-cache"
            in_checkout.mkdir()
            in_cmds = run_prep(in_checkout, "hit")
            self.assertFalse(any("restore-rustc-capture" in c for c in in_cmds))
            self.assertTrue(any(c.startswith("cargo build") for c in in_cmds))

    def test_dogfood_behavioral_dispatch_isolates_starnix_zerocopy_and_spec(self) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        parse_fn = shell_function(text, "parse_dogfood_shard_spec")
        df_body = case_branch(text, "dogfood-full")
        dispatch_start = df_body.index("    if (( DOGFOOD_RUN_STARNIX )); then")
        dispatch_body = df_body[dispatch_start:]

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            log_file = tmp_path / "df.log"
            bin_dir = tmp_path / "bin"
            bin_dir.mkdir()
            bwrap_stub = bin_dir / "bwrap"
            bwrap_stub.write_text(
                "#!/usr/bin/env bash\n"
                f"printf 'bwrap %s\\n' \"$*\" >> '{log_file}'\n",
                encoding="utf-8",
            )
            bwrap_stub.chmod(0o755)
            starnix_dir = tmp_path / "starnix"
            starnix_dir.mkdir()
            cargo_home = tmp_path / "cargo-home"
            cargo_home.mkdir()
            (cargo_home / "config.toml").write_text("", encoding="utf-8")
            vendor_dir = tmp_path / "vendor"
            vendor_dir.mkdir()
            fake_tool = bin_dir / "fake-tool"
            fake_tool.write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
            fake_tool.chmod(0o755)

            adapted = (
                dispatch_body.replace("/opt/anneal-cargo-vendor", str(vendor_dir))
                .replace("/opt/anneal-nix/build-rustc", str(fake_tool))
                .replace("/opt/anneal-nix/rust-toolchain/bin/cargo", str(fake_tool))
            )

            def run_df(spec: str) -> list[str]:
                log_file.unlink(missing_ok=True)
                harness = (
                    "set -euo pipefail\n"
                    f"{parse_fn}\n"
                    f'DOGFOOD_SHARD="{spec}"\n'
                    'parse_dogfood_shard_spec "$DOGFOOD_SHARD"\n'
                    f'SCRATCH_ROOT="{tmp_path}/scratch"\n'
                    f'REPO_ROOT="{tmp_path}"\n'
                    f'ZEROCOPY_ROOT="{tmp_path}/zc"\n'
                    f'ANNEAL_STARNIX_SOURCE_DIR="{starnix_dir}"\n'
                    f'ANNEAL_CARGO_HOME="{cargo_home}"\n'
                    'ANNEAL_SYSROOT="/fake/sysroot"\n'
                    'ANNEAL_TEST_INSTALL_ROOT="/fake/install"\n'
                    'ANNEAL_TEST_TOOLS_ROOT="/fake/tools"\n'
                    'ANNEAL_TEST_CARGO_ANNEAL="/fake/cargo-anneal"\n'
                    'ANNEAL_CAPTURE="/fake/capture"\n'
                    'ANNEAL_LEAN="/fake/lean"\n'
                    'ANNEAL_TEST_JOBS="4"\n'
                    f"{adapted}\n"
                )
                env = os.environ.copy()
                env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
                subprocess.run(
                    ["bash", "--noprofile", "--norc", "-c", harness],
                    env=env,
                    capture_output=True,
                    text=True,
                    check=True,
                )
                return log_file.read_text(encoding="utf-8").splitlines()

            ss_cmds = run_df("starnix-and-spec")
            self.assertEqual(len(ss_cmds), 3)
            self.assertIn("ci/verify_starnix_e2e.py", ss_cmds[0])
            self.assertIn("anneal-spec-lower", ss_cmds[1])
            self.assertIn("ci/verify_anneal_spec_zerocopy.py", ss_cmds[2])

            zc1_cmds = run_df("zerocopy-1/2")
            self.assertEqual(len(zc1_cmds), 1)
            self.assertIn("ci/verify_zerocopy.py", zc1_cmds[0])
            self.assertIn("--shard 1/2", zc1_cmds[0])

            zc2_cmds = run_df("zerocopy-2/2")
            self.assertEqual(len(zc2_cmds), 1)
            self.assertIn("ci/verify_zerocopy.py", zc2_cmds[0])
            self.assertIn("--shard 2/2", zc2_cmds[0])

            all_cmds = run_df("all")
            self.assertEqual(len(all_cmds), 4)
            self.assertIn("ci/verify_starnix_e2e.py", all_cmds[0])
            self.assertIn("ci/verify_zerocopy.py", all_cmds[1])
            self.assertNotIn("--shard", all_cmds[1])
            self.assertIn("anneal-spec-lower", all_cmds[2])
            self.assertIn("ci/verify_anneal_spec_zerocopy.py", all_cmds[3])

    def test_ws_meta_behavioral_dispatch_splits_unit_tests_and_covers_all_steps(self) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        parse_fn = shell_function(text, "parse_ws_meta_shard_spec")
        wm_body = case_branch(text, "ws-meta")
        dispatch_start = wm_body.index("    if (( WS_META_SHARD_INDEX == 1 )); then")
        dispatch_body = wm_body[dispatch_start:]

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            log_file = tmp_path / "wm.log"
            bin_dir = tmp_path / "bin"
            bin_dir.mkdir()
            cargo_stub = bin_dir / "cargo"
            cargo_stub.write_text(
                "#!/usr/bin/env bash\n"
                f"printf 'cargo %s\\n' \"$*\" >> '{log_file}'\n",
                encoding="utf-8",
            )
            cargo_stub.chmod(0o755)
            rustc_stub = bin_dir / "rustc"
            rustc_stub.write_text(
                "#!/usr/bin/env bash\n"
                f"printf 'rustc %s\\n' \"$*\" >> '{log_file}'\n"
                'out=""\n'
                'while [[ $# -gt 0 ]]; do\n'
                '  if [[ "$1" == "-o" ]]; then out="$2"; shift 2; else shift; fi\n'
                'done\n'
                'if [[ -n "$out" && "$out" != *.rlib ]]; then\n'
                '  cat > "$out" <<\'BIN\'\n'
                '#!/usr/bin/env bash\n'
                'for arg in "$@"; do\n'
                '  if [[ "$arg" == --allow-anneal-unstable=* || "$arg" == "--help" ]]; then exit 0; fi\n'
                'done\n'
                'exit 1\n'
                'BIN\n'
                '  chmod +x "$out"\n'
                'fi\n',
                encoding="utf-8",
            )
            rustc_stub.chmod(0o755)

            def run_wm(spec: str) -> list[str]:
                log_file.unlink(missing_ok=True)
                harness = (
                    "set -euo pipefail\n"
                    f"{parse_fn}\n"
                    f'WS_META_SHARD_SPEC="{spec}"\n'
                    'parse_ws_meta_shard_spec "$WS_META_SHARD_SPEC"\n'
                    f'SCRATCH_ROOT="{tmp_path}/scratch"\n'
                    f'RUSTC="{rustc_stub}"\n'
                    "FULL_OPT_ARGS=()\n"
                    f"{dispatch_body}\n"
                )
                env = os.environ.copy()
                env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
                subprocess.run(
                    ["bash", "--noprofile", "--norc", "-c", harness],
                    cwd=tmp_path,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=True,
                )
                return log_file.read_text(encoding="utf-8").splitlines()

            s1 = run_wm("1/2")
            self.assertTrue(any("--example regenerate_bundle" in c for c in s1))
            self.assertTrue(any("--test cli --test inspect" in c for c in s1))
            self.assertTrue(any("--partition count:1/2" in c for c in s1))
            self.assertFalse(any("--doc" in c for c in s1))
            self.assertFalse(any(c.startswith("rustc ") for c in s1))

            s2 = run_wm("2/2")
            self.assertFalse(any("--example regenerate_bundle" in c for c in s2))
            self.assertFalse(any("--test cli --test inspect" in c for c in s2))
            self.assertTrue(any("--partition count:2/2" in c for c in s2))
            self.assertTrue(any("--doc" in c for c in s2))
            self.assertTrue(any("-p anneal-core-verified" in c for c in s2))
            self.assertTrue(any("tools/anneal-stage-elab/Cargo.toml" in c for c in s2))
            self.assertTrue(any(c.startswith("rustc ") for c in s2))

            s_all = run_wm("1/1")
            self.assertTrue(any("--example regenerate_bundle" in c for c in s_all))
            self.assertTrue(any("--partition count:1/1" in c for c in s_all))
            self.assertTrue(any("--doc" in c for c in s_all))
            self.assertTrue(any(c.startswith("rustc ") for c in s_all))


class AuditShardTests(unittest.TestCase):
    """Pin `audit` shard parsing, matrix coverage, and behavioral dispatch."""

    def test_parse_audit_shard_spec_accepts_valid_and_rejects_malformed(self) -> None:
        fn_src = shell_function(
            SCRIPT.read_text(encoding="utf-8"), "parse_audit_shard_spec"
        )
        valid_cases = (
            ("all", "all "),
            ("correspondence", "correspondence "),
            ("pass2-canaries", "pass2-canaries "),
            ("pass1-1/4", "pass1 1/4"),
            ("pass1-4/4", "pass1 4/4"),
        )
        for spec, expected in valid_cases:
            with self.subTest(valid=spec):
                proc = subprocess.run(
                    [
                        "bash",
                        "-euo",
                        "pipefail",
                        "-c",
                        (
                            f'{fn_src}\nparse_audit_shard_spec "$1"\n'
                            'printf "%s %s" "$AUDIT_RUN_KIND" "$AUDIT_PASS1_SHARD"'
                        ),
                        "parse",
                        spec,
                    ],
                    capture_output=True,
                    text=True,
                    check=True,
                )
                self.assertEqual(proc.stdout, expected)

        for bad in (
            "",
            "pass1",
            "pass1-0/4",
            "pass1-5/4",
            "pass1-01/4",
            "pass1-1/0",
            "pass1-18446744073709551617/2",
            "pass1-9999999999999999999/9999999999999999999",
            "pass2",
            "unknown",
        ):
            with self.subTest(invalid=bad):
                proc = subprocess.run(
                    [
                        "bash",
                        "-euo",
                        "pipefail",
                        "-c",
                        f'{fn_src}\nparse_audit_shard_spec "$1"',
                        "parse",
                        bad,
                    ],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertNotEqual(proc.returncode, 0, bad)

    def test_audit_behavioral_dispatch_isolates_pass1_correspondence_and_canaries(
        self,
    ) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        parse_fn = shell_function(text, "parse_audit_shard_spec")
        audit_body = case_branch(text, "audit").replace(
            "cp -rL /opt/anneal-nix/lean-toolchain", "mkdir -p"
        )
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            bin_dir = tmp_path / "bin"
            bin_dir.mkdir()
            cargo_log = tmp_path / "cargo.log"
            canary_log = tmp_path / "canary.log"
            stub_cargo = bin_dir / "cargo"
            stub_cargo.write_text(
                "#!/usr/bin/env bash\n"
                f"printf '%s\\n' \"$*\" >> '{cargo_log}'\n",
                encoding="utf-8",
            )
            stub_cargo.chmod(0o755)
            miri_cache = tmp_path / "miri-cache"
            miri_cache.mkdir()

            def run_audit(shard: str) -> tuple[list[str], list[str]]:
                cargo_log.unlink(missing_ok=True)
                canary_log.unlink(missing_ok=True)
                harness = (
                    "set -euo pipefail\n"
                    f"{parse_fn}\n"
                    f'AUDIT_SHARD="{shard}"\n'
                    f'ANNEAL_CI_MIRI_CACHE_DIR="{miri_cache}"\n'
                    "HOST_CPUS=4\n"
                    "detect_eff_mem_mib() { echo 15984; }\n"
                    "resolve_audit_compile_workers() { :; }\n"
                    f'SCRATCH_ROOT="{tmp_path}/scratch"\n'
                    "HASH_OPT_ARGS=()\n"
                    "verify_bwrap_sandbox() { :; }\n"
                    "apply_bundle_env() { export ANNEAL_TEST_INSTALL_ROOT=/fake; }\n"
                    f"run_pass2_canaries_check() {{ printf '%s\\n' \"$*\" >> '{canary_log}'; }}\n"
                    f"{audit_body}\n"
                )
                env = os.environ.copy()
                env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
                subprocess.run(
                    ["bash", "--noprofile", "--norc", "-c", harness],
                    env=env,
                    capture_output=True,
                    text=True,
                    check=True,
                )
                c_lines = (
                    cargo_log.read_text(encoding="utf-8").splitlines()
                    if cargo_log.exists()
                    else []
                )
                k_lines = (
                    canary_log.read_text(encoding="utf-8").splitlines()
                    if canary_log.exists()
                    else []
                )
                return c_lines, k_lines

            c_p1, k_p1 = run_audit("pass1-2/4")
            self.assertEqual(len(c_p1), 1)
            self.assertIn("--pass1-theory-shard 2/4", c_p1[0])
            self.assertNotIn("--miri-cache-dir", c_p1[0])
            self.assertNotIn("--require-correspondence", c_p1[0])
            self.assertEqual(k_p1, [])

            c_corr, k_corr = run_audit("correspondence")
            self.assertEqual(len(c_corr), 1)
            self.assertIn("--correspondence-only", c_corr[0])
            self.assertIn("--require-correspondence", c_corr[0])
            self.assertIn(f"--miri-cache-dir {miri_cache}", c_corr[0])
            self.assertEqual(k_corr, [])

            c_can, k_can = run_audit("pass2-canaries")
            self.assertEqual(c_can, [])
            self.assertEqual(len(k_can), 1)
            self.assertIn(f"--miri-cache-dir {miri_cache}", k_can[0])

            c_all, k_all = run_audit("all")
            self.assertEqual(len(c_all), 1)
            self.assertIn("--require-correspondence", c_all[0])
            self.assertNotIn("--correspondence-only", c_all[0])
            self.assertNotIn("--pass1-theory-shard", c_all[0])
            self.assertEqual(len(k_all), 1)

            # An explicit empty AUDIT_SHARD="" must fail closed instead of
            # silently defaulting to "all".
            empty_harness = (
                "set -euo pipefail\n"
                f"{parse_fn}\n"
                'AUDIT_SHARD=""\n'
                f'ANNEAL_CI_MIRI_CACHE_DIR="{miri_cache}"\n'
                "HOST_CPUS=4\n"
                "detect_eff_mem_mib() { echo 15984; }\n"
                "resolve_audit_compile_workers() { :; }\n"
                f'SCRATCH_ROOT="{tmp_path}/scratch"\n'
                "HASH_OPT_ARGS=()\n"
                "verify_bwrap_sandbox() { :; }\n"
                "apply_bundle_env() { export ANNEAL_TEST_INSTALL_ROOT=/fake; }\n"
                "run_pass2_canaries_check() { :; }\n"
                f"{audit_body}\n"
            )
            empty_res = subprocess.run(
                ["bash", "--noprofile", "--norc", "-c", empty_harness],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(empty_res.returncode, 0)
            self.assertIn("invalid AUDIT_SHARD", empty_res.stderr)

    def test_pass1_theory_shard_spec_and_prebuilt_cache_selection(self) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        parse_fn = shell_function(text, "parse_pass1_theory_shard_spec")
        resolve_fn = shell_function(text, "resolve_pass1_prebuilt_cache")
        pass1_body = case_branch(text, "pass1-theory").replace(
            "cp -rL /opt/anneal-nix/lean-toolchain",
            "mkdir -p",
        )

        for valid in ("1/1", "1/4", "4/4"):
            with self.subTest(valid=valid):
                res = subprocess.run(
                    [
                        "bash",
                        "--noprofile",
                        "--norc",
                        "-euo",
                        "pipefail",
                        "-c",
                        f'{parse_fn}\nparse_pass1_theory_shard_spec "$1"',
                        "parse",
                        valid,
                    ],
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(res.returncode, 0, res.stderr)

        for invalid in ("", "0/4", "5/4", "1/0", "01/4", "pass1-1/4", "1/2/3"):
            with self.subTest(invalid=invalid):
                res = subprocess.run(
                    [
                        "bash",
                        "--noprofile",
                        "--norc",
                        "-euo",
                        "pipefail",
                        "-c",
                        f'{parse_fn}\nparse_pass1_theory_shard_spec "$1"',
                        "parse",
                        invalid,
                    ],
                    capture_output=True,
                    text=True,
                )
                self.assertNotEqual(res.returncode, 0, invalid)
                self.assertIn("PASS1_THEORY_SHARD", res.stderr)

        with tempfile.TemporaryDirectory(prefix="anneal-pass1-theory-test-") as tmp:
            tmp_path = Path(tmp)
            checkout_dir = tmp_path / "checkout"
            checkout_dir.mkdir()
            bin_dir = tmp_path / "bin"
            bin_dir.mkdir()
            cargo_log = tmp_path / "cargo.log"
            env_log = tmp_path / "env.log"
            stub_cargo = bin_dir / "cargo"
            stub_cargo.write_text(
                "#!/usr/bin/env bash\n"
                f"printf '%s\\n' \"$*\" >> '{cargo_log}'\n"
                f"printf '%s|%s|%s' "
                '"${ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR-UNSET}" '
                '"${ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR-UNSET}" '
                f'"${{ANNEAL_AUDIT_PREBUILT_DIR-UNSET}}" > \'{env_log}\'\n',
                encoding="utf-8",
            )
            stub_cargo.chmod(0o755)

            primary = tmp_path / "primary"
            primary.mkdir()
            (primary / "manifest.json").write_text('{"schema_version":2,"entries":[]}', encoding="utf-8")
            (primary / "marker").write_text("primary", encoding="utf-8")

            base = tmp_path / "base"
            base.mkdir()
            (base / "manifest.json").write_text('{"schema_version":2,"entries":[]}', encoding="utf-8")
            (base / "marker").write_text("base", encoding="utf-8")

            empty_dir = tmp_path / "empty"
            empty_dir.mkdir()

            in_checkout = checkout_dir / "in-checkout-cache"
            in_checkout.mkdir()
            (in_checkout / "manifest.json").write_text('{"schema_version":2,"entries":[]}', encoding="utf-8")

            link_cache = tmp_path / "link-cache"
            link_cache.symlink_to(primary, target_is_directory=True)

            def run_pass1(shard: str, prim: Path, bas: Path) -> tuple[str, str]:
                cargo_log.unlink(missing_ok=True)
                env_log.unlink(missing_ok=True)
                harness = (
                    "set -euo pipefail\n"
                    f"{parse_fn}\n"
                    f"{resolve_fn}\n"
                    f'PASS1_THEORY_SHARD="{shard}"\n'
                    f'export ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR="{prim}"\n'
                    f'export ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR="{bas}"\n'
                    'export ANNEAL_AUDIT_PREBUILT_DIR="/ambient/poison"\n'
                    "HOST_CPUS=4\n"
                    "detect_eff_mem_mib() { echo 15984; }\n"
                    "resolve_audit_compile_workers() { :; }\n"
                    f'SCRATCH_ROOT="{tmp_path}/scratch"\n'
                    "HASH_OPT_ARGS=()\n"
                    "verify_bwrap_sandbox() { :; }\n"
                    "apply_bundle_env() { export ANNEAL_TEST_INSTALL_ROOT=/fake; }\n"
                    f"{pass1_body}\n"
                )
                env = os.environ.copy()
                env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
                subprocess.run(
                    ["bash", "--noprofile", "--norc", "-c", harness],
                    cwd=checkout_dir,
                    env=env,
                    capture_output=True,
                    text=True,
                    check=True,
                )
                return (
                    cargo_log.read_text(encoding="utf-8").strip(),
                    env_log.read_text(encoding="utf-8"),
                )

            # 1. Primary cache hit passes --prebuilt-dir and unsets cache env
            # vars.
            cmd_prim, env_prim = run_pass1("2/4", primary, base)
            self.assertIn("--pass1-theory-shard 2/4", cmd_prim)
            self.assertIn(f"--prebuilt-dir {tmp_path}/scratch/anneal-pass1-prebuilt", cmd_prim)
            self.assertEqual(env_prim, "UNSET|UNSET|UNSET")

            # 2. Empty primary falls back to base cache.
            cmd_base, env_base = run_pass1("3/4", empty_dir, base)
            self.assertIn("--pass1-theory-shard 3/4", cmd_base)
            self.assertIn(f"--prebuilt-dir {tmp_path}/scratch/anneal-pass1-prebuilt", cmd_base)
            self.assertEqual(env_base, "UNSET|UNSET|UNSET")

            # 3. Symlinked / in-checkout / empty caches degrade cleanly to a
            # cold compile.
            for bad_prim, bad_base in (
                (empty_dir, empty_dir),
                (link_cache, in_checkout),
            ):
                cmd_cold, env_cold = run_pass1("1/4", bad_prim, bad_base)
                self.assertIn("--pass1-theory-shard 1/4", cmd_cold)
                self.assertNotIn("--prebuilt-dir", cmd_cold)
                self.assertEqual(env_cold, "UNSET|UNSET|UNSET")

            # 4. Explicit empty PASS1_THEORY_SHARD="" fails closed.
            empty_harness = (
                "set -euo pipefail\n"
                f"{parse_fn}\n"
                f"{resolve_fn}\n"
                'PASS1_THEORY_SHARD=""\n'
                "HOST_CPUS=4\n"
                "detect_eff_mem_mib() { echo 15984; }\n"
                "resolve_audit_compile_workers() { :; }\n"
                f'SCRATCH_ROOT="{tmp_path}/scratch"\n'
                "HASH_OPT_ARGS=()\n"
                "verify_bwrap_sandbox() { :; }\n"
                "apply_bundle_env() { export ANNEAL_TEST_INSTALL_ROOT=/fake; }\n"
                f"{pass1_body}\n"
            )
            empty_res = subprocess.run(
                ["bash", "--noprofile", "--norc", "-c", empty_harness],
                cwd=checkout_dir,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(empty_res.returncode, 0)
            self.assertIn("invalid PASS1_THEORY_SHARD", empty_res.stderr)

    def test_zerocopy_smoke_mode_and_populated_prebuilt_nextest_override(self) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        smoke_body = case_branch(text, "zerocopy-smoke")
        self.assertIn('stage_ws_toolchain_root "$INSTALL_ROOT"', smoke_body)
        self.assertIn("--clearenv --cap-drop ALL", smoke_body)
        self.assertIn("ci/verify_zerocopy.py", smoke_body)
        self.assertIn('--prebuilt-dir "$ANNEAL_TEST_INSTALL_ROOT/share/anneal/prebuilt"', smoke_body)
        for unit in (
            "01_usize_pointer_metadata",
            "08_byte_slice_split_at_unchecked",
            "16_enum_impls_and_pointer_to_metadata",
        ):
            self.assertIn(f"--unit {unit}", smoke_body)

        nextest_cfg = tomllib.loads(
            (REPO_ROOT / ".config" / "nextest.toml").read_text(encoding="utf-8")
        )
        overrides = nextest_cfg["profile"]["default"]["overrides"]
        for binary_name, test_name in (
            ("suite", "populated_prebuilt_supports_readonly_no_cache_and_precedes_disk"),
            ("suite", "real_profile_v2_zerocopy_receipt_and_artifacts_pass_strict_inspect_e2e"),
            ("suite", "rustc_mode_symlinks_replay_export_lean_lib_and_unpinned_taint"),
            ("suite", "verifies_under_hostile_environment_and_cargo_configs"),
            ("boundary_audit", "enforces_mir_wp_canary_claim_proof_rules"),
            ("boundary_audit", "anneal_auto_lincert_pass1_replay_and_propext_only"),
        ):
            with self.subTest(binary=binary_name, test_name=test_name):
                matching = [
                    ov
                    for ov in overrides
                    if test_name in ov.get("filter", "")
                ]
                self.assertEqual(len(matching), 1)
                first_match = None
                for ov in overrides:
                    flt = ov.get("filter", "")
                    if (
                        (f"binary({binary_name})" in flt and " & " not in flt)
                        or any(
                            re.search(m.group(1), test_name)
                            for m in re.finditer(r"test\(/([^/]+)/\)", flt)
                        )
                    ):
                        first_match = ov
                        break
                self.assertIsNotNone(first_match)
                assert first_match is not None
                self.assertEqual(first_match.get("threads-required"), 2)
                self.assertEqual(
                    first_match.get("slow-timeout"),
                    {"period": "90s", "terminate-after": 4},
                )


if __name__ == "__main__":
    unittest.main()
