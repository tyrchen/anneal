#!/usr/bin/env bash
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

set -euo pipefail

if [[ $# -lt 1 ]]; then
  echo "usage: $0 <flake-eval|ci-tests|structure-lint|clippy|sandbox|cargo-boundary|audit|guard-mutation|ws-meta|rustc-capture-ops|pass1-theory|zerocopy-smoke|ws-test|installed-smoke|dogfood-full>" >&2
  exit 2
fi

# Wall-clock limit in seconds for each mode. Heavy verification modes get 45
# minutes (2700s, enough headroom over observed ~10-30m script runtimes while
# preventing 72m+ zombie runner hangs on merge-queue shards), and lightweight
# modes get 30 minutes (1800s). An unlisted mode gets the shorter tier so that
# a new mode added without an entry here fails fast and visibly, prompting an
# explicit entry, rather than running unbounded.
check_timeout_secs() {
  case "$1" in
    ws-test|audit|installed-smoke|dogfood-full|guard-mutation|pass1-theory|zerocopy-smoke) echo 2700 ;;
    clippy|flake-eval|ci-tests|structure-lint|sandbox|cargo-boundary|ws-meta|rustc-capture-ops) echo 1800 ;;
    *) echo 1800 ;;
  esac
}

# Name the likely cause when the re-executed script receives SIGTERM, then
# re-raise it with the default action so `timeout` sees the termination.
report_sigterm() {
  echo "error: run_anneal_check.sh $TIMEOUT_MODE got SIGTERM: its" \
    "${TIMEOUT_LIMIT}s limit expired or the run was cancelled" >&2
  trap - TERM
  kill -TERM "$$"
}

# Re-execute this script once under coreutils `timeout`, so every mode is
# bounded without wrapping individual commands. At the limit, `timeout` sends
# SIGTERM to the script's whole process group and exits 124; if anything
# survives another 120 seconds, it sends SIGKILL and exits 137. Any other exit
# status or terminating signal of the script passes through unchanged. The
# re-executed copy sees `ANNEAL_CHECK_TIMEOUT_ACTIVE` and clears it, so the
# sentinel never leaks into the commands the mode runs.
# `ANNEAL_CHECK_TIMEOUT_SECS` can only tighten the limit; tests use it.
reexec_under_timeout() {
  local mode="$1" limit override
  if [[ -n "${ANNEAL_CHECK_TIMEOUT_ACTIVE:-}" ]]; then
    TIMEOUT_MODE="$mode"
    TIMEOUT_LIMIT="$ANNEAL_CHECK_TIMEOUT_ACTIVE"
    unset ANNEAL_CHECK_TIMEOUT_ACTIVE
    trap report_sigterm TERM
    return 0
  fi
  limit="$(check_timeout_secs "$mode")"
  override="${ANNEAL_CHECK_TIMEOUT_SECS:-}"
  if [[ -n "$override" ]]; then
    if [[ ! "$override" =~ ^[1-9][0-9]{0,5}$ ]] || ((override > limit)); then
      echo "error: ANNEAL_CHECK_TIMEOUT_SECS must be in 1..$limit: $override" >&2
      exit 2
    fi
    limit="$override"
  fi
  echo "run_anneal_check.sh $mode: limit ${limit}s; exit 124 or 137 means it" \
    "timed out" >&2
  export ANNEAL_CHECK_TIMEOUT_ACTIVE="$limit"
  exec /usr/bin/timeout --verbose --kill-after=120s "${limit}s" \
    "$BASH" "$0" "$@"
}

reexec_under_timeout "$@"

MODE="$1"
shift

cd "$(cd "$(dirname "$0")/.." && pwd)"

verify_root_tcb_manifest() {
  local linked_path
  linked_path="$(find trusted -type l -print -quit)"
  if [[ -n "$linked_path" ]]; then
    echo "symlink in Anneal trusted tree: $linked_path" >&2
    exit 1
  fi
  sha256sum --check --strict trusted/root-manifest.sha256
  local name path
  for name in .cargo rust-toolchain rust-toolchain.toml .gitmodules; do
    path="./$name"
    if [[ -e "$path" || -L "$path" ]]; then
      echo "forbidden root config override: $path" >&2
      exit 1
    fi
  done
}

# Parse `KEY=VALUE` lines from `ci/check_bundle_tree.py` fail-closed without
# `eval` or pipeline `errexit` suppression, preserving spaces in values such as
# `RUSTFLAGS`.
apply_bundle_env() {
  local output line key val
  output="$(/usr/bin/python3 -I -B ci/check_bundle_tree.py "$@")"
  while IFS= read -r line; do
    [[ -n "$line" ]] || continue
    if [[ "$line" != *=* ]]; then
      echo "error: malformed check_bundle_tree.py line: $line" >&2
      exit 1
    fi
    key="${line%%=*}"
    val="${line#*=}"
    if [[ ! "$key" =~ ^[A-Z0-9_]+$ ]]; then
      echo "error: invalid check_bundle_tree.py env key: $key" >&2
      exit 1
    fi
    export "$key=$val"
  done <<< "$output"
}

run_pass2_canaries_check() {
  /usr/bin/python3 -I -B ./ci/check_pass2_canaries.py --repo-root . "$@"
}

# Build CLI arguments for `ci/check_mir_differential.py`. Inside `ci-core`
# `anneal-ws-test` (which strips `GITHUB_*`, omits `.git`, and uploads no
# workflow artifacts), this enforces the Stage-1 differential oracle gate using
# `--allow-unknown-git` without emitting synthetic 1970 perf records.
# In a local Git checkout or with explicit `ANNEAL_DIFF_COMMIT_*` overrides,
# it also writes `mir-differential-perf-record.json` under `$diff_diag`. When
# either `ANNEAL_DIFF_COMMIT_SHA` or `ANNEAL_DIFF_COMMIT_UNIX_TS` is set, both
# must be non-empty so partial overrides fail closed.
build_differential_check_args() {
  local diff_bin="$1" diff_diag="$2"
  local sha_set=0 ts_set=0
  if [[ -n "${ANNEAL_DIFF_COMMIT_SHA+x}" ]]; then
    sha_set=1
  fi
  if [[ -n "${ANNEAL_DIFF_COMMIT_UNIX_TS+x}" ]]; then
    ts_set=1
  fi
  if (( sha_set != ts_set )) || (
    (( sha_set == 1 )) \
      && [[ -z "${ANNEAL_DIFF_COMMIT_SHA:-}" || -z "${ANNEAL_DIFF_COMMIT_UNIX_TS:-}" ]]
  ); then
    echo "error: ANNEAL_DIFF_COMMIT_SHA and ANNEAL_DIFF_COMMIT_UNIX_TS must both be non-empty when either is set" >&2
    return 1
  fi
  DIFF_CHECK_ARGS=(
    --anneal-diff-bin "$diff_bin"
    --output "$diff_diag/mir-differential.json"
    --perf-metrics-out "$diff_diag/mir-differential-perf.json"
  )
  if (( sha_set == 1 )); then
    DIFF_CHECK_ARGS+=(
      --commit-sha "$ANNEAL_DIFF_COMMIT_SHA"
      --commit-unix-ts "$ANNEAL_DIFF_COMMIT_UNIX_TS"
      --branch="${ANNEAL_DIFF_BRANCH:-ci-ws-test}"
      --perf-record-out "$diff_diag/mir-differential-perf-record.json"
    )
  elif git rev-parse --verify HEAD >/dev/null 2>&1; then
    if [[ -n "${ANNEAL_DIFF_BRANCH:-}" ]]; then
      DIFF_CHECK_ARGS+=(--branch="$ANNEAL_DIFF_BRANCH")
    fi
    DIFF_CHECK_ARGS+=(
      --perf-record-out "$diff_diag/mir-differential-perf-record.json"
    )
  else
    DIFF_CHECK_ARGS+=(
      --allow-unknown-git
      --branch="${ANNEAL_DIFF_BRANCH:-offline-ws-test}"
    )
  fi
}

# Refuse to use a mounted Cargo cache that could steer later cargo runs:
# `config`/`config.toml` can set `build.rustc-wrapper`, target runners, or
# source replacement, `credentials`/`credentials.toml` must never reach a
# shared cache, and `bin/` can shadow cargo subcommands. Any entry with one of
# these names, including a symlink, fails closed.
require_inert_cargo_home() {
  local cargo_home="$1" name
  for name in config config.toml credentials credentials.toml bin; do
    if [[ -e "$cargo_home/$name" || -L "$cargo_home/$name" ]]; then
      echo "error: refusing CARGO_HOME $cargo_home: it contains $name" >&2
      exit 1
    fi
  done
}

# Apply `require_inert_cargo_home` to `<mount>` whenever the effective
# `CARGO_HOME` (`<cargo_home>`) names it, whether the caller preset it or this
# script adopted it. Trailing slashes and, via `realpath -m`, `.`/`..`
# components and symlinks are normalized before comparing.
guard_mounted_cargo_home() {
  local cargo_home="$1" mount="$2"
  [[ -n "$cargo_home" ]] || return 0
  while [[ "$cargo_home" == */ && "$cargo_home" != / ]]; do
    cargo_home="${cargo_home%/}"
  done
  while [[ "$mount" == */ && "$mount" != / ]]; do
    mount="${mount%/}"
  done
  if [[ "$cargo_home" == "$mount" ]] || {
    command -v realpath >/dev/null 2>&1 \
      && [[ "$(realpath -m -- "$cargo_home")" == "$(realpath -m -- "$mount")" ]]
  }; then
    require_inert_cargo_home "$mount"
  fi
}

verify_bwrap_sandbox() {
  bwrap --unshare-all --die-with-parent --new-session --clearenv \
    --tmpfs / --dev /dev --proc /proc \
    --ro-bind /usr/lib /usr/lib \
    --ro-bind-try /usr/lib64 /usr/lib64 \
    --ro-bind-try /lib /lib \
    --ro-bind-try /lib64 /lib64 \
    --ro-bind-try /etc/ld.so.cache /etc/ld.so.cache \
    --ro-bind /usr/bin/true /true \
    -- /true
}

# Build `anneal-rustc-capture` and delegate staging/packing to the canonical
# `ci/pack_omnibus_archive.sh` shared with `flake.nix`.
prepare_omnibus_payload() {
  local mode_flag="$1"
  local target_path="$2"
  local stage_root="${SCRATCH_ROOT}/omnibus-stage"
  local capture_target="${SCRATCH_ROOT}/rustc-capture-target"
  rm -rf "$stage_root" "$capture_target"
  mkdir -p "$stage_root"

  local rust_tc lean_tc
  rust_tc="$(readlink -f /opt/anneal-nix/rust-toolchain)"
  lean_tc="$(readlink -f /opt/anneal-nix/lean-toolchain)"

  local resolved_pwd
  resolved_pwd="$(readlink -f "$PWD")"

  local capture_cache_dir="" raw_capture_cache resolved_capture_cache
  raw_capture_cache="${ANNEAL_CI_RUSTC_CAPTURE_CACHE_DIR:-/ci-cache/rustc-capture}"
  while [[ "$raw_capture_cache" == */ && "$raw_capture_cache" != "/" ]]; do
    raw_capture_cache="${raw_capture_cache%/}"
  done
  if [[ -d "$raw_capture_cache" && ! -L "$raw_capture_cache" ]]; then
    resolved_capture_cache="$(readlink -f "$raw_capture_cache")"
    if [[ "$resolved_capture_cache" != "/" \
      && "$resolved_capture_cache" != "$resolved_pwd" \
      && "$resolved_capture_cache" != "$resolved_pwd/"* \
      && "$resolved_pwd" != "$resolved_capture_cache/"* ]]; then
      capture_cache_dir="$raw_capture_cache"
    fi
  fi

  local capture_bin="${capture_target}/release/anneal-rustc-capture"
  local capture_rustflags="-Lnative=${rust_tc}/lib"
  local capture_cache_status="miss"
  if [[ -n "$capture_cache_dir" && -f ci/ws_build_cache.py ]]; then
    capture_cache_status="$(/usr/bin/python3 -I -B ci/ws_build_cache.py \
      restore-rustc-capture \
      --anneal-root "$PWD" \
      --rust-toolchain "$rust_tc" \
      --rustc-exec /opt/anneal-nix/build-rustc \
      --profile release \
      --rustflags="$capture_rustflags" \
      --cargo-arg=--locked \
      --cargo-arg=--offline \
      --cargo-arg=--release \
      --cargo-arg=--manifest-path \
      --cargo-arg=trusted/rustc-capture/Cargo.toml \
      --cache-dir "$capture_cache_dir" \
      --output "$capture_bin" \
      --purge-corrupt)"
  fi

  if [[ "$capture_cache_status" != "hit" ]]; then
    CARGO_TARGET_DIR="$capture_target" \
    RUSTC=/opt/anneal-nix/build-rustc \
    RUSTFLAGS="$capture_rustflags" \
    cargo build --locked --offline --release \
      --manifest-path trusted/rustc-capture/Cargo.toml
    if [[ -n "$capture_cache_dir" && -w "$capture_cache_dir" && -f ci/ws_build_cache.py ]]; then
      /usr/bin/python3 -I -B ci/ws_build_cache.py \
        store-rustc-capture \
        --anneal-root "$PWD" \
        --rust-toolchain "$rust_tc" \
        --rustc-exec /opt/anneal-nix/build-rustc \
        --profile release \
        --rustflags="$capture_rustflags" \
        --cargo-arg=--locked \
        --cargo-arg=--offline \
        --cargo-arg=--release \
        --cargo-arg=--manifest-path \
        --cargo-arg=trusted/rustc-capture/Cargo.toml \
        --cache-dir "$capture_cache_dir" \
        --source "$capture_bin" \
        --best-effort-store
    fi
  fi

  printf '%s\n' \
    '#!/usr/bin/env bash' \
    "export LEAN_SYSROOT=\"$lean_tc\"" \
    "export LD_LIBRARY_PATH=\"$lean_tc/lib:$lean_tc/lib/lean:/opt/anneal-nix/runtime-libs\${LD_LIBRARY_PATH:+:\$LD_LIBRARY_PATH}\"" \
    "exec \"$lean_tc/bin/lean\" \"\$@\"" \
    > "$stage_root/build-lean"
  chmod 0755 "$stage_root/build-lean"

  local prebuilt_cache_args=()
  local cache_flag cache_dir resolved_cache
  for cache_flag in --prebuilt-oleans-cache --prebuilt-oleans-base-cache; do
    if [[ "$cache_flag" == "--prebuilt-oleans-cache" ]]; then
      cache_dir="${ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR:-/ci-cache/bundled-oleans}"
    else
      cache_dir="${ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR:-/ci-cache/bundled-oleans-base}"
    fi
    while [[ "$cache_dir" == */ && "$cache_dir" != "/" ]]; do
      cache_dir="${cache_dir%/}"
    done
    if [[ -d "$cache_dir" && ! -L "$cache_dir" ]]; then
      resolved_cache="$(readlink -f "$cache_dir")"
      if [[ "$resolved_cache" != "/" \
        && "$resolved_cache" != "$resolved_pwd" \
        && "$resolved_cache" != "$resolved_pwd/"* \
        && "$resolved_pwd" != "$resolved_cache/"* ]]; then
        prebuilt_cache_args+=("$cache_flag" "$cache_dir")
      fi
    fi
  done

  ./ci/pack_omnibus_archive.sh \
    --platform linux \
    --anneal-root "$PWD" \
    --rust-toolchain "$rust_tc" \
    --lean-toolchain "$lean_tc" \
    --lean-exec "$stage_root/build-lean" \
    --rustc-capture-bin "$capture_target/release/anneal-rustc-capture" \
    --libz /opt/anneal-nix/runtime-libs/libz.so.1 \
    --libgcc-s /opt/anneal-nix/runtime-libs/libgcc_s.so.1 \
    --python /usr/bin/python3 \
    --work-dir "$stage_root/work" \
    --prebuild-jobs "${CARGO_BUILD_JOBS:-4}" \
    --zstd-jobs "${CARGO_BUILD_JOBS:-4}" \
    ${prebuilt_cache_args[@]+"${prebuilt_cache_args[@]}"} \
    "$mode_flag" "$target_path"

  rm -rf "$stage_root" "$capture_target"
}

build_omnibus_archive() {
  local out_archive="$1"
  prepare_omnibus_payload --output-archive "$out_archive"
}

# Stage the trimmed omnibus toolchain layout directly into `<install_root>`
# for `ws-test` shards without `zstd -12` compression, archive verification
# decompressions, or `bwrap` archive unpacking (`installed-smoke` exercises
# the full archive pack + `cargo-anneal setup --local-archive` path).
stage_ws_toolchain_root() {
  local install_root="$1"
  prepare_omnibus_payload --stage-dir "$install_root"
}

# Detect available host CPUs (falling back to 4 if `nproc` is unavailable or
# returns a non-positive value).
detect_host_cpus() {
  local cpus=""
  if command -v nproc >/dev/null 2>&1; then
    cpus="$(nproc 2>/dev/null || true)"
  fi
  if [[ "$cpus" =~ ^[1-9][0-9]*$ ]]; then
    echo "$cpus"
  else
    echo 4
  fi
}

# Resolve effective available memory in MiB as the minimum of host `MemTotal`
# and every finite Linux cgroup v2 `memory.max` limit along the process's
# cgroup ancestry. Emits empty when neither bound can be read.
detect_eff_mem_mib() {
  local meminfo_path="${1:-/proc/meminfo}"
  local cgroup_root="${2:-/sys/fs/cgroup}"
  local proc_cgroup_path="${3:-/proc/self/cgroup}"
  local eff_mib="" mem_kib="" line cg_rel="" cur cg_raw cg_mib

  if [[ -r "$meminfo_path" ]]; then
    while IFS= read -r line; do
      if [[ "$line" =~ ^MemTotal:[[:space:]]+([0-9]+)[[:space:]]+kB$ ]]; then
        mem_kib="${BASH_REMATCH[1]}"
        break
      fi
    done < "$meminfo_path"
    if [[ "$mem_kib" =~ ^[1-9][0-9]*$ ]]; then
      eff_mib=$(( mem_kib / 1024 ))
    fi
  fi

  if [[ -r "$proc_cgroup_path" && -d "$cgroup_root" ]]; then
    while IFS= read -r line; do
      if [[ "$line" == 0::* ]]; then
        cg_rel="${line#0::}"
        break
      fi
    done < "$proc_cgroup_path"
    if [[ -n "$cg_rel" && "$cg_rel" != *".."* ]]; then
      cg_rel="${cg_rel#/}"
      if [[ -n "$cg_rel" ]]; then
        cur="${cgroup_root%/}/${cg_rel}"
      else
        cur="${cgroup_root%/}"
      fi
      while :; do
        if [[ -r "$cur/memory.max" ]]; then
          cg_raw=""
          IFS= read -r cg_raw < "$cur/memory.max" || true
          if [[ "$cg_raw" =~ ^[0-9]+$ ]]; then
            cg_mib=$(( cg_raw / 1048576 ))
            if (( cg_mib == 0 )); then
              cg_mib=1
            fi
            if [[ -z "$eff_mib" ]] || (( cg_mib < eff_mib )); then
              eff_mib="$cg_mib"
            fi
          fi
        fi
        if [[ "$cur" == "${cgroup_root%/}" || "$cur" == "/" ]]; then
          break
        fi
        cur="${cur%/*}"
        if [[ -z "$cur" ]]; then
          cur="/"
        fi
        if [[ "$cur" != "${cgroup_root%/}" && "$cur" != "${cgroup_root%/}"/* ]]; then
          break
        fi
      done
    fi
  fi

  if [[ -n "$eff_mib" && "$eff_mib" =~ ^[1-9][0-9]*$ ]]; then
    echo "$eff_mib"
  fi
}

# Compute `ANNEAL_COMPILE_WORKERS` for `anneal-audit` Pass 2 (`-M4096` per
# worker) bounded by `min(6, floor(0.75 * EFF_MEM_MIB / 4096))` on hosts with
# `>= 8` CPUs. Leaves the variable unset on 4-core hosts or whenever the
# formula yields `<= 3` so `anneal-audit` falls back to its built-in
# `default_compile_workers(3)` ceiling.
resolve_audit_compile_workers() {
  local cpus="$1" eff_mem_mib="$2" workers
  if [[ ! "$cpus" =~ ^[1-9][0-9]*$ || ! "$eff_mem_mib" =~ ^[1-9][0-9]*$ ]]; then
    return 0
  fi
  if (( cpus < 8 )); then
    return 0
  fi
  workers=$(( (eff_mem_mib * 3) / (4 * 4096) ))
  if (( workers > 6 )); then
    workers=6
  fi
  if (( workers > cpus )); then
    workers="$cpus"
  fi
  if (( workers >= 4 )); then
    echo "$workers"
  fi
}

# Validate `AUDIT_SHARD` for `audit`: `all`, `correspondence`,
# `pass1-<index>/<total>` (`1 <= index <= total`), or `pass2-canaries`.
parse_audit_shard_spec() {
  local spec="$1"
  AUDIT_RUN_KIND=""
  AUDIT_PASS1_SHARD=""
  case "$spec" in
    all|correspondence|pass2-canaries)
      AUDIT_RUN_KIND="$spec"
      return 0
      ;;
    pass1-*)
      local pspec="${spec#pass1-}" idx total
      # Bound to <= 18 digits (< 10^18 < 2^63 - 1) so `(( idx > total ))`
      # never wraps 64-bit signed bash arithmetic on oversized specs.
      if [[ ! "$pspec" =~ ^([1-9][0-9]{0,17})/([1-9][0-9]{0,17})$ ]]; then
        echo "error: invalid AUDIT_SHARD pass1 slice: $spec" >&2
        return 1
      fi
      idx="${BASH_REMATCH[1]}"
      total="${BASH_REMATCH[2]}"
      if (( idx > total )); then
        echo "error: AUDIT_SHARD pass1 index exceeds total: $spec" >&2
        return 1
      fi
      AUDIT_RUN_KIND="pass1"
      AUDIT_PASS1_SHARD="$pspec"
      return 0
      ;;
    *)
      echo "error: invalid AUDIT_SHARD (expected all, correspondence, pass1-<i/n>, or pass2-canaries): $spec" >&2
      return 1
      ;;
  esac
}

# Validate `PASS1_THEORY_SHARD` for `pass1-theory`: `<index>/<total>`
# (`1 <= index <= total`, bounded to <= 18 digits).
parse_pass1_theory_shard_spec() {
  local spec="$1" idx total
  if [[ ! "$spec" =~ ^([1-9][0-9]{0,17})/([1-9][0-9]{0,17})$ ]]; then
    echo "error: invalid PASS1_THEORY_SHARD (expected <index>/<total>): $spec" >&2
    return 1
  fi
  idx="${BASH_REMATCH[1]}"
  total="${BASH_REMATCH[2]}"
  if (( idx > total )); then
    echo "error: PASS1_THEORY_SHARD index exceeds total: $spec" >&2
    return 1
  fi
}

# Select the first populated, checkout-disjoint, non-symlink prebuilt `.olean`
# cache directory carrying a regular `manifest.json` (`bundled-oleans` first,
# then `bundled-oleans-base` fallback). Emits empty on a cold miss.
resolve_pass1_prebuilt_cache() {
  local resolved_pwd cache_dir resolved_cache
  resolved_pwd="$(readlink -f "$PWD")"
  for cache_dir in \
    "${ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR:-/ci-cache/bundled-oleans}" \
    "${ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR:-/ci-cache/bundled-oleans-base}"; do
    while [[ "$cache_dir" == */ && "$cache_dir" != "/" ]]; do
      cache_dir="${cache_dir%/}"
    done
    if [[ -d "$cache_dir" && ! -L "$cache_dir" \
      && -f "$cache_dir/manifest.json" && ! -L "$cache_dir/manifest.json" ]]; then
      resolved_cache="$(readlink -f "$cache_dir")"
      if [[ "$resolved_cache" != "/" \
        && "$resolved_cache" != "$resolved_pwd" \
        && "$resolved_cache" != "$resolved_pwd/"* \
        && "$resolved_pwd" != "$resolved_cache/"* ]]; then
        echo "$cache_dir"
        return 0
      fi
    fi
  done
}

# Validate `SHARD_SPEC` for `ws-test`: either `<index>/<total>` (`1/1` runs all
# heavy workloads plus all non-heavy tests; `i/N` with `N > 1` runs only the
# duration-balanced LPT partition `i/N` of non-heavy tests) or one of the five
# dedicated heavy-workload shard names (`heavy-diff`, `heavy-corresp`,
# `heavy-cyclic`, `heavy-batch`, `heavy-kernel-physics`).
parse_ws_test_shard_spec() {
  local spec="$1"
  WS_SHARD_KIND=""
  WS_SHARD_INDEX=""
  WS_SHARD_TOTAL=""
  case "$spec" in
    heavy-diff|heavy-corresp|heavy-cyclic|heavy-batch|heavy-kernel-physics)
      WS_SHARD_KIND="$spec"
      return 0
      ;;
  esac
  if [[ ! "$spec" =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]]; then
    echo "error: invalid SHARD_SPEC (expected <index>/<total> or heavy-*): $spec" >&2
    return 1
  fi
  WS_SHARD_INDEX="${BASH_REMATCH[1]}"
  WS_SHARD_TOTAL="${BASH_REMATCH[2]}"
  if (( WS_SHARD_INDEX > WS_SHARD_TOTAL )); then
    echo "error: SHARD_SPEC index exceeds total: $spec" >&2
    return 1
  fi
  if (( WS_SHARD_TOTAL == 1 )); then
    WS_SHARD_KIND="all"
  else
    WS_SHARD_KIND="partition"
  fi
}

# Parse `<index>/<total>` (`1 <= index <= total`) for `ws-meta` sharding.
parse_ws_meta_shard_spec() {
  local spec="$1"
  if [[ ! "$spec" =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]]; then
    echo "error: invalid WS_META_SHARD_SPEC (expected <index>/<total>): $spec" >&2
    return 1
  fi
  WS_META_SHARD_INDEX="${BASH_REMATCH[1]}"
  WS_META_SHARD_TOTAL="${BASH_REMATCH[2]}"
  if (( WS_META_SHARD_INDEX > WS_META_SHARD_TOTAL )); then
    echo "error: WS_META_SHARD_SPEC index exceeds total: $spec" >&2
    return 1
  fi
}

# Validate `DOGFOOD_SHARD` for `dogfood-full`: `all`, `starnix-and-spec`, or
# `zerocopy-<index>/<total>` (`1 <= index <= total`).
parse_dogfood_shard_spec() {
  local spec="$1"
  DOGFOOD_RUN_STARNIX=0
  DOGFOOD_RUN_ZEROCOPY=0
  DOGFOOD_RUN_SPEC=0
  DOGFOOD_ZEROCOPY_SHARD=""
  case "$spec" in
    all)
      DOGFOOD_RUN_STARNIX=1
      DOGFOOD_RUN_ZEROCOPY=1
      DOGFOOD_RUN_SPEC=1
      return 0
      ;;
    starnix-and-spec)
      DOGFOOD_RUN_STARNIX=1
      DOGFOOD_RUN_SPEC=1
      return 0
      ;;
    zerocopy-*)
      local zspec="${spec#zerocopy-}" idx total
      if [[ ! "$zspec" =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]]; then
        echo "error: invalid DOGFOOD_SHARD zerocopy slice: $spec" >&2
        return 1
      fi
      idx="${BASH_REMATCH[1]}"
      total="${BASH_REMATCH[2]}"
      if (( idx > total )); then
        echo "error: DOGFOOD_SHARD zerocopy index exceeds total: $spec" >&2
        return 1
      fi
      DOGFOOD_RUN_ZEROCOPY=1
      DOGFOOD_ZEROCOPY_SHARD="$zspec"
      return 0
      ;;
    *)
      echo "error: invalid DOGFOOD_SHARD (expected all, starnix-and-spec, or zerocopy-<i/n>): $spec" >&2
      return 1
      ;;
  esac
}

verify_root_tcb_manifest

unset ANNEAL_MIRI_CACHE_DIR ANNEAL_TEST_ARCHIVE ANNEAL_TEST_CASE
HOST_CPUS="$(detect_host_cpus)"
DEFAULT_JOBS="$HOST_CPUS"
if (( DEFAULT_JOBS > 8 )); then
  DEFAULT_JOBS=8
fi
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-$DEFAULT_JOBS}"
export RUST_TEST_THREADS="${RUST_TEST_THREADS:-$DEFAULT_JOBS}"
export SCRATCH_ROOT="${HOME:-/scratch}"
export CARGO_NET_OFFLINE=true
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-${SCRATCH_ROOT}/anneal-target}"
mkdir -p "$CARGO_TARGET_DIR"

if [[ -d /opt/anneal-cargo-vendor ]]; then
  ANNEAL_CARGO_HOME="${SCRATCH_ROOT}/anneal-cargo-home"
  mkdir -p "$ANNEAL_CARGO_HOME"
  cat > "$ANNEAL_CARGO_HOME/config.toml" <<'EOF'
[source.crates-io]
replace-with = "anneal-vendor"

[source.anneal-vendor]
directory = "/opt/anneal-cargo-vendor"
EOF
  export CARGO_HOME="$ANNEAL_CARGO_HOME"
elif [[ -d /cargo-home && ( -z "${CARGO_HOME:-}" || "${CARGO_HOME}" == "/usr/local/cargo" ) ]]; then
  export CARGO_HOME="/cargo-home"
fi
guard_mounted_cargo_home "${CARGO_HOME:-}" /cargo-home
if [[ -x /opt/anneal-nix/build-rustc ]]; then
  export RUSTC="/opt/anneal-nix/build-rustc"
fi

HASH_OPT_ARGS=(
  --config 'profile.dev.package.cpufeatures.opt-level=3'
  --config 'profile.dev.package.digest.opt-level=3'
  --config 'profile.dev.package.sha2.opt-level=3'
)
FULL_OPT_ARGS=(
  "${HASH_OPT_ARGS[@]}"
  --config 'profile.dev.package.zstd-sys.opt-level=3'
)

case "$MODE" in
  flake-eval)
    rm -rf "${SCRATCH_ROOT}/nix-cache" "${SCRATCH_ROOT}/nix-upper" "${SCRATCH_ROOT}/nix-work"
    cp -a /opt/nix-cache "${SCRATCH_ROOT}/nix-cache"
    chmod -R u+w "${SCRATCH_ROOT}/nix-cache"
    mkdir -p "${SCRATCH_ROOT}/nix-upper" "${SCRATCH_ROOT}/nix-work"
    # Overlay a scratch upperdir onto read-only `/nix` inside a private mount
    # namespace so Nix preserves the pre-populated `/nix/var/nix/db/db.sqlite`
    # valid-path database while allowing `path:.` to copy into `/nix/store`.
    # shellcheck disable=SC2016
    unshare -Ur -m bash -euo pipefail -c '
      mount -t overlay overlay \
        -o "lowerdir=/nix,upperdir=${SCRATCH_ROOT}/nix-upper,workdir=${SCRATCH_ROOT}/nix-work" \
        /nix
      export XDG_CACHE_HOME="${SCRATCH_ROOT}/nix-cache"
      for output in packages devShells; do
        nix eval --offline --json "path:.#$output" \
          --apply "builtins.mapAttrs (_: builtins.mapAttrs (_: pkg: pkg.drvPath))" \
          >/dev/null
      done
    '
    ;;

  structure-lint)
    rg --version >/dev/null
    ./ci/check_todo.sh
    /usr/bin/python3 -I -B ci/check_experimental_isolation.py
    /usr/bin/python3 -I -B ci/check_unstable_registry.py
    /usr/bin/python3 -I -B ci/check_cartridges_lock.py
    /usr/bin/python3 -I -B ci/check_codeowners_boundary.py
    sha256sum --check --strict trusted/locks/verdict-locks.sha256
    /usr/bin/python3 -I -B ci/check_verdict_locks.py
    ;;

  ci-tests)
    export ANNEAL_CI_STRICT=1
    rg --version >/dev/null
    ./ci/check_todo.sh
    ./ci/check_non_stable_version.sh
    ./ci/check_actions.sh
    ./ci/check_job_dependencies.sh
    PY_BIN="/usr/bin/python3"
    if [[ -x /opt/anneal-nix/release-check-python/bin/python3 ]]; then
      PY_BIN="/opt/anneal-nix/release-check-python/bin/python3"
    fi
    "$PY_BIN" -I -B ./ci/check_minirust_pin.py \
      --repo-root . --check-lean --check-anchors
    "$PY_BIN" -I -B ./ci/check_pass2_canaries.py \
      --repo-root . --check-static
    "$PY_BIN" -I -B ./ci/check_phase0_tripwires.py --mode tree
    "$PY_BIN" -I -B ./ci/check_unstable_registry.py
    "$PY_BIN" -I -B ./ci/check_cartridges_lock.py
    "$PY_BIN" -I -B ./ci/check_codeowners_boundary.py
    "$PY_BIN" -I -B ./ci/check_verdict_locks.py
    "$PY_BIN" -I -B ./ci/check_experimental_isolation.py
    "$PY_BIN" -I -B ./ci/run_py_tests.py -s ci -p 'test_*.py' --jobs 4 -v
    site_out="$(mktemp -d "${TMPDIR:-/tmp}/anneal-site.XXXXXX")"
    trap 'rm -rf -- "$site_out"' EXIT
    "$PY_BIN" -I -B ./ci/build_site.py build --check \
      --base-url https://google.github.io/anneal \
      --output-dir "$site_out/site"
    ;;

  clippy)
    # Runs on `anneal-rust` (which installs `clippy` and
    # `wasm32-unknown-unknown`; `anneal-tc` omits them).
    if ! cargo clippy --version >/dev/null 2>&1; then
      echo "error: cargo clippy is required for mode 'clippy' (run on anneal-rust)" >&2
      exit 1
    fi
    cargo clippy --locked --offline --no-deps \
      -p cargo-anneal --no-default-features \
      --lib --bins \
      -- -A clippy::type_complexity -D warnings
    cargo clippy --locked --offline --no-deps \
      -p cargo-anneal-tests --no-default-features \
      --test cli --test inspect \
      -- -A clippy::type_complexity -D warnings
    RUSTFLAGS="-D warnings" cargo check --locked --offline \
      -p cargo-anneal --no-default-features \
      --lib --target wasm32-unknown-unknown
    ;;

  sandbox)
    # Runs on `anneal-arm64` (which installs `clippy`; `anneal-tc` omits it).
    if ! cargo clippy --version >/dev/null 2>&1; then
      echo "error: cargo clippy is required for mode 'sandbox' (run on anneal-arm64)" >&2
      exit 1
    fi
    verify_bwrap_sandbox
    SANDBOX_DIAG="${SCRATCH_ROOT}/sandbox-diag"
    rm -rf "$SANDBOX_DIAG"
    mkdir -p "$SANDBOX_DIAG"
    cargo clippy --locked --offline -p cargo-anneal \
      --lib -- -D warnings
    cargo clippy --locked --offline -p cargo-anneal-tests \
      --test sandbox_escape -- -D warnings
    cargo test --locked --offline -p cargo-anneal --lib sandbox:: \
      -- --list > "$SANDBOX_DIAG/sandbox-lib.stdout"
    test "$(grep -c ': test$' "$SANDBOX_DIAG/sandbox-lib.stdout")" -ge 1
    cargo test --locked --offline -p cargo-anneal --lib sandbox:: \
      -- --test-threads=1
    cargo test --locked --offline -p cargo-anneal-tests --test sandbox_escape \
      -- --list --exact \
      sandbox_escape_vectors_blocked_in_tier1_and_tier2 \
      wall_clock_timeout_kills_process_group_in_tier1_and_tier2 \
      tier1_as_pid1_prevents_post_exit_out_writes \
      > "$SANDBOX_DIAG/sandbox-selection.stdout"
    test "$(grep -c ': test$' "$SANDBOX_DIAG/sandbox-selection.stdout")" -eq 3
    cargo test --locked --offline -p cargo-anneal-tests --test sandbox_escape \
      -- --test-threads=1 --exact \
      sandbox_escape_vectors_blocked_in_tier1_and_tier2 \
      wall_clock_timeout_kills_process_group_in_tier1_and_tier2 \
      tier1_as_pid1_prevents_post_exit_out_writes
    ;;

  cargo-boundary)
    cargo "${HASH_OPT_ARGS[@]}" run --locked --offline -p anneal-audit -- \
      --cargo-boundary-only
    ;;

  audit)
    AUDIT_SHARD="${AUDIT_SHARD-all}"
    parse_audit_shard_spec "$AUDIT_SHARD"
    verify_bwrap_sandbox
    if [[ -z "${ANNEAL_COMPILE_WORKERS:-}" ]]; then
      EFF_MEM_MIB="$(detect_eff_mem_mib /proc/meminfo /sys/fs/cgroup /proc/self/cgroup)"
      AUDIT_WORKERS="$(resolve_audit_compile_workers "$HOST_CPUS" "$EFF_MEM_MIB")"
      if [[ -n "$AUDIT_WORKERS" ]]; then
        export ANNEAL_COMPILE_WORKERS="$AUDIT_WORKERS"
      fi
    fi
    LEAN_STAGE="${SCRATCH_ROOT}/anneal-lean-root"
    rm -rf "$LEAN_STAGE"
    mkdir -p "$LEAN_STAGE"
    cp -rL /opt/anneal-nix/lean-toolchain "$LEAN_STAGE/lean"
    chmod -R u+w "$LEAN_STAGE/lean"
    apply_bundle_env --root "$LEAN_STAGE" --lean-only
    MIRI_CACHE="${ANNEAL_CI_MIRI_CACHE_DIR:-/ci-cache/miri}"
    AUDIT_CACHE_ARGS=()
    CANARY_CACHE_ARGS=()
    if [[ "$AUDIT_RUN_KIND" != "pass1" ]]; then
      if [[ -d "$MIRI_CACHE" && -w "$MIRI_CACHE" ]]; then
        AUDIT_CACHE_ARGS=(--miri-cache-dir "$MIRI_CACHE")
        CANARY_CACHE_ARGS=(--miri-cache-dir "$MIRI_CACHE")
      elif [[ -d "$MIRI_CACHE" ]]; then
        SCRATCH_MIRI_CACHE="${SCRATCH_ROOT}/miri-cache"
        rm -rf "$SCRATCH_MIRI_CACHE"
        cp -a "$MIRI_CACHE" "$SCRATCH_MIRI_CACHE"
        chmod -R u+w "$SCRATCH_MIRI_CACHE"
        AUDIT_CACHE_ARGS=(--miri-cache-dir "$SCRATCH_MIRI_CACHE")
        CANARY_CACHE_ARGS=(--miri-cache-dir "$SCRATCH_MIRI_CACHE")
      fi
    fi
    if [[ "$AUDIT_RUN_KIND" == "all" ]]; then
      cargo "${HASH_OPT_ARGS[@]}" run --locked --offline -p anneal-audit -- \
        --lean "$ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean" \
        --require-correspondence \
        ${AUDIT_CACHE_ARGS[@]+"${AUDIT_CACHE_ARGS[@]}"}
      run_pass2_canaries_check \
        --lean "$ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean" \
        ${CANARY_CACHE_ARGS[@]+"${CANARY_CACHE_ARGS[@]}"}
    elif [[ "$AUDIT_RUN_KIND" == "pass1" ]]; then
      cargo "${HASH_OPT_ARGS[@]}" run --locked --offline -p anneal-audit -- \
        --lean "$ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean" \
        --pass1-theory-shard "$AUDIT_PASS1_SHARD"
    elif [[ "$AUDIT_RUN_KIND" == "correspondence" ]]; then
      cargo "${HASH_OPT_ARGS[@]}" run --locked --offline -p anneal-audit -- \
        --lean "$ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean" \
        --correspondence-only \
        --require-correspondence \
        ${AUDIT_CACHE_ARGS[@]+"${AUDIT_CACHE_ARGS[@]}"}
    elif [[ "$AUDIT_RUN_KIND" == "pass2-canaries" ]]; then
      run_pass2_canaries_check \
        --lean "$ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean" \
        ${CANARY_CACHE_ARGS[@]+"${CANARY_CACHE_ARGS[@]}"}
    fi
    ;;

  guard-mutation)
    GUARD_DIAG="${SCRATCH_ROOT}/guard-mutation"
    rm -rf "$GUARD_DIAG"
    mkdir -p "$GUARD_DIAG"
    GUARD_SHARD_ARGS=()
    if [[ -n "${GUARD_SHARD_SPEC:-}" ]]; then
      GUARD_SHARD_ARGS=(--shard "$GUARD_SHARD_SPEC")
    fi
    /usr/bin/python3 -I -B ci/check_guard_mutation.py \
      --lean-only \
      --lean /opt/anneal-nix/lean-toolchain/bin/lean \
      --jobs 4 \
      "${GUARD_SHARD_ARGS[@]}" \
      --json-out "$GUARD_DIAG/guard-mutation.json"
    ;;

  ws-meta)
    # `ws-meta` runs `regenerate_bundle --check`, `--no-default-features`
    # lib/bin/cli/inspect tests, `--workspace --doc`, Ring-0 crate tests,
    # `tools/anneal-stage-elab` tests (using the staged Lean binary), and
    # bare-`rustc` zero-dependency checks; none read `ANNEAL_CAPTURE` or
    # prebuilt `.olean`s. Stage only the Lean toolchain (for
    # `default_lean_path()`, `ANNEAL_LEAN`, and `anneal-stage-elab` tests) and
    # point Cargo / rustdoc at `/opt/anneal-nix/rust-toolchain` directly rather
    # than building `anneal-rustc-capture` and `prebuild_bundled_oleans.py` an
    # extra time; all `ws-test` shards and `installed-smoke` exercise the
    # trimmed omnibus layout.
    # Sharding splits the ~408 `cargo-anneal --no-default-features` unit tests
    # across `count:${WS_META_SHARD_SPEC}` via `cargo nextest` while assigning
    # `regenerate_bundle` + `cli`/`inspect` to shard `1` and `--doc` + Ring-0 +
    # standalone `rustc` checks to shard `N` (`1/1` runs everything).
    WS_META_SHARD_SPEC="${WS_META_SHARD_SPEC:-1/1}"
    parse_ws_meta_shard_spec "$WS_META_SHARD_SPEC"
    verify_bwrap_sandbox
    INSTALL_CACHE="${SCRATCH_ROOT}/anneal-ws-meta-toolchain"
    INSTALL_ROOT="$INSTALL_CACHE/anneal/toolchain/extracted"
    rm -rf "$INSTALL_CACHE"
    mkdir -p "$INSTALL_ROOT"
    LEAN_TC="$(readlink -f /opt/anneal-nix/lean-toolchain)"
    cp -r "$LEAN_TC" "$INSTALL_ROOT/lean"
    chmod -R u+w "$INSTALL_ROOT/lean"
    apply_bundle_env --cache-root "$INSTALL_CACHE" --root "$INSTALL_ROOT" --lean-only
    RUST_TC="$(readlink -f /opt/anneal-nix/rust-toolchain)"
    export XDG_CACHE_HOME="$INSTALL_CACHE"
    export ANNEAL_LEAN="$ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean"
    export ANNEAL_SYSROOT="$RUST_TC"
    export ANNEAL_TEST_RUST_SYSROOT="$RUST_TC"
    export RUSTDOC="$RUST_TC/bin/rustdoc"
    export LD_LIBRARY_PATH="$RUST_TC/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
    export RUSTFLAGS="-Lnative=$RUST_TC/lib -Clink-arg=-Wl,-rpath,$RUST_TC/lib"
    if (( WS_META_SHARD_INDEX == 1 )); then
      cargo run --locked --offline -p cargo-anneal --example regenerate_bundle \
        "${FULL_OPT_ARGS[@]}" \
        -- --root . --check
      cargo nextest run --locked --offline -p cargo-anneal-tests --no-default-features \
        "${FULL_OPT_ARGS[@]}" \
        --no-fail-fast --failure-output immediate \
        --test cli --test inspect
    fi
    cargo nextest run --locked --offline -p cargo-anneal --no-default-features \
      "${FULL_OPT_ARGS[@]}" \
      --no-fail-fast --failure-output immediate \
      --lib --bin cargo-anneal \
      --partition "count:${WS_META_SHARD_SPEC}"
    if (( WS_META_SHARD_INDEX == WS_META_SHARD_TOTAL )); then
      cargo test --workspace --locked --offline \
        "${FULL_OPT_ARGS[@]}" \
        --doc
      cargo test --locked --offline \
        -p anneal-core-verified -p anneal-mir-ir -p anneal-tcb-verify \
        --all-targets
      ANNEAL_REQUIRE_LEAN=1 cargo test --locked --offline \
        --manifest-path tools/anneal-stage-elab/Cargo.toml \
        --all-targets
      # Mechanically enforce the Ring-0 zero-external-crate contract by
      # compiling `core-verified`, `mir-ir` (all four feature combinations),
      # `anneal-stage-elab`, and `anneal-tcb-verify` directly with `rustc` (no
      # `-L` crates.io dependencies) and exercising the standalone binaries.
      STANDALONE_VERIFY_DIR="${SCRATCH_ROOT}/anneal-tcb-verify-standalone"
      rm -rf "$STANDALONE_VERIFY_DIR"
      mkdir -p "$STANDALONE_VERIFY_DIR"
      STANDALONE_RUSTC="${RUSTC:-rustc}"
      "$STANDALONE_RUSTC" --edition 2024 --crate-type lib \
        --crate-name anneal_core_verified -D warnings \
        trusted/core-verified/src/lib.rs \
        -o "$STANDALONE_VERIFY_DIR/libanneal_core_verified.rlib"
      "$STANDALONE_RUSTC" --edition 2024 --crate-type lib \
        --crate-name anneal_mir_ir -D warnings \
        --extern "anneal_core_verified=$STANDALONE_VERIFY_DIR/libanneal_core_verified.rlib" \
        trusted/mir-ir/src/lib.rs \
        -o "$STANDALONE_VERIFY_DIR/libanneal_mir_ir_none.rlib"
      "$STANDALONE_RUSTC" --edition 2024 --crate-type lib \
        --crate-name anneal_mir_ir -D warnings \
        --cfg 'feature="raw"' \
        --extern "anneal_core_verified=$STANDALONE_VERIFY_DIR/libanneal_core_verified.rlib" \
        trusted/mir-ir/src/lib.rs \
        -o "$STANDALONE_VERIFY_DIR/libanneal_mir_ir_raw.rlib"
      "$STANDALONE_RUSTC" --edition 2024 --crate-type lib \
        --crate-name anneal_mir_ir -D warnings \
        --cfg 'feature="ast"' \
        --extern "anneal_core_verified=$STANDALONE_VERIFY_DIR/libanneal_core_verified.rlib" \
        trusted/mir-ir/src/lib.rs \
        -o "$STANDALONE_VERIFY_DIR/libanneal_mir_ir_ast.rlib"
      "$STANDALONE_RUSTC" --edition 2024 --crate-type lib \
        --crate-name anneal_mir_ir -D warnings \
        --cfg 'feature="raw"' --cfg 'feature="ast"' \
        --extern "anneal_core_verified=$STANDALONE_VERIFY_DIR/libanneal_core_verified.rlib" \
        trusted/mir-ir/src/lib.rs \
        -o "$STANDALONE_VERIFY_DIR/libanneal_mir_ir.rlib"
      "$STANDALONE_RUSTC" --edition 2024 --crate-type lib \
        --crate-name anneal_stage_elab -D warnings \
        --extern "anneal_core_verified=$STANDALONE_VERIFY_DIR/libanneal_core_verified.rlib" \
        tools/anneal-stage-elab/src/lib.rs \
        -o "$STANDALONE_VERIFY_DIR/libanneal_stage_elab.rlib"
      "$STANDALONE_RUSTC" --edition 2024 --crate-type bin \
        --crate-name anneal_stage_elab -D warnings \
        --extern "anneal_core_verified=$STANDALONE_VERIFY_DIR/libanneal_core_verified.rlib" \
        --extern "anneal_stage_elab=$STANDALONE_VERIFY_DIR/libanneal_stage_elab.rlib" \
        tools/anneal-stage-elab/src/main.rs \
        -o "$STANDALONE_VERIFY_DIR/anneal-stage-elab"
      "$STANDALONE_VERIFY_DIR/anneal-stage-elab" --help >/dev/null
      "$STANDALONE_RUSTC" --edition 2024 --crate-type lib \
        --crate-name anneal_tcb_verify -D warnings \
        --extern "anneal_core_verified=$STANDALONE_VERIFY_DIR/libanneal_core_verified.rlib" \
        trusted/anneal-tcb-verify/src/lib.rs \
        -o "$STANDALONE_VERIFY_DIR/libanneal_tcb_verify.rlib"
      "$STANDALONE_RUSTC" --edition 2024 --crate-type bin \
        --crate-name anneal_tcb_verify -D warnings \
        --extern "anneal_core_verified=$STANDALONE_VERIFY_DIR/libanneal_core_verified.rlib" \
        --extern "anneal_tcb_verify=$STANDALONE_VERIFY_DIR/libanneal_tcb_verify.rlib" \
        trusted/anneal-tcb-verify/src/main.rs \
        -o "$STANDALONE_VERIFY_DIR/anneal-tcb-verify"
      if [[ -f trusted/locks/cartridges.lock.json ]]; then
        "$STANDALONE_VERIFY_DIR/anneal-tcb-verify" lock-seal \
          --cartridges trusted/locks/cartridges.lock.json
      fi
      printf '%s\n' \
        '{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":true,"candidate_features":["refinement"]}' \
        > "$STANDALONE_VERIFY_DIR/smoke_receipt.json"
      if "$STANDALONE_VERIFY_DIR/anneal-tcb-verify" check-unstable-channel \
        --receipt "$STANDALONE_VERIFY_DIR/smoke_receipt.json" >/dev/null; then
        echo "error: standalone anneal-tcb-verify failed to reject unallowed candidate_features" >&2
        exit 1
      fi
      "$STANDALONE_VERIFY_DIR/anneal-tcb-verify" check-unstable-channel \
        --receipt "$STANDALONE_VERIFY_DIR/smoke_receipt.json" \
        --allow-anneal-unstable=refinement >/dev/null
      rm -rf "$STANDALONE_VERIFY_DIR"
    fi
    ;;

  rustc-capture-ops)
    # Run `tests/rustc-capture/tests/typed_capture.rs` (all `tests/ops/*`
    # capture and negative refusal suites) on Tier-A PR CI so newly admitted
    # MIR constructs never surprise Tier-B merge-queue runs with stale refusal
    # tests.
    verify_bwrap_sandbox
    INSTALL_CACHE="${SCRATCH_ROOT}/anneal-rustc-capture-ops-toolchain"
    INSTALL_ROOT="$INSTALL_CACHE/anneal/toolchain/extracted"
    rm -rf "$INSTALL_CACHE"
    mkdir -p "$INSTALL_ROOT"
    LEAN_TC="$(readlink -f /opt/anneal-nix/lean-toolchain)"
    cp -r "$LEAN_TC" "$INSTALL_ROOT/lean"
    chmod -R u+w "$INSTALL_ROOT/lean"
    apply_bundle_env --cache-root "$INSTALL_CACHE" --root "$INSTALL_ROOT" --lean-only
    RUST_TC="$(readlink -f /opt/anneal-nix/rust-toolchain)"
    export XDG_CACHE_HOME="$INSTALL_CACHE"
    export ANNEAL_LEAN="$ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean"
    export ANNEAL_SYSROOT="$RUST_TC"
    export ANNEAL_TEST_RUST_SYSROOT="$RUST_TC"
    export LD_LIBRARY_PATH="$RUST_TC/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
    export RUSTFLAGS="-Lnative=$RUST_TC/lib -Clink-arg=-Wl,-rpath,$RUST_TC/lib"
    cargo nextest run --locked --offline -p anneal-rustc-capture-tests \
      "${FULL_OPT_ARGS[@]}" \
      --no-fail-fast --failure-output immediate \
      --test typed_capture
    ;;

  pass1-theory)
    # Run sharded Pass 1 `trusted/lean/` + `theory/` compilation and kernel
    # replay on Tier-A PR CI while reusing cached `Trusted.*` / inspector
    # `.olean`s from `anneal-bundled-oleans-v1` (with `bundled-oleans-base-v1`
    # partial-hit fallback) so `theory/` regressions (such as unbundled
    # `ValRefLemmas` / `MirTyEq`) are caught before entering the merge queue.
    PASS1_THEORY_SHARD="${PASS1_THEORY_SHARD-1/1}"
    parse_pass1_theory_shard_spec "$PASS1_THEORY_SHARD"
    verify_bwrap_sandbox
    if [[ -z "${ANNEAL_COMPILE_WORKERS:-}" ]]; then
      EFF_MEM_MIB="$(detect_eff_mem_mib /proc/meminfo /sys/fs/cgroup /proc/self/cgroup)"
      AUDIT_WORKERS="$(resolve_audit_compile_workers "$HOST_CPUS" "$EFF_MEM_MIB")"
      if [[ -n "$AUDIT_WORKERS" ]]; then
        export ANNEAL_COMPILE_WORKERS="$AUDIT_WORKERS"
      fi
    fi
    LEAN_STAGE="${SCRATCH_ROOT}/anneal-pass1-lean-root"
    PREBUILT_STAGE="${SCRATCH_ROOT}/anneal-pass1-prebuilt"
    rm -rf "$LEAN_STAGE" "$PREBUILT_STAGE"
    mkdir -p "$LEAN_STAGE"
    cp -rL /opt/anneal-nix/lean-toolchain "$LEAN_STAGE/lean"
    chmod -R u+w "$LEAN_STAGE/lean"
    apply_bundle_env --root "$LEAN_STAGE" --lean-only
    PASS1_PREBUILT_SRC="$(resolve_pass1_prebuilt_cache)"
    PASS1_PREBUILT_ARGS=()
    if [[ -n "$PASS1_PREBUILT_SRC" ]]; then
      mkdir -p "$PREBUILT_STAGE"
      cp -a "$PASS1_PREBUILT_SRC/." "$PREBUILT_STAGE/"
      chmod -R u+w,go-w "$PREBUILT_STAGE"
      PASS1_PREBUILT_ARGS=(--prebuilt-dir "$PREBUILT_STAGE")
    fi
    unset ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR ANNEAL_AUDIT_PREBUILT_DIR
    cargo "${HASH_OPT_ARGS[@]}" run --locked --offline -p anneal-audit -- \
      --lean "$ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean" \
      ${PASS1_PREBUILT_ARGS[@]+"${PASS1_PREBUILT_ARGS[@]}"} \
      --pass1-theory-shard "$PASS1_THEORY_SHARD"
    rm -rf "$PREBUILT_STAGE" "$LEAN_STAGE"
    ;;

  zerocopy-smoke)
    # Run a fast, cached 3-unit `verify_zerocopy.py` canary on Tier-A PR CI
    # (Profile v1 + Profile v2 slice + Profile v2 enum/hValid projection units)
    # using `stage_ws_toolchain_root` (reusing `bundled-oleans`,
    # `bundled-oleans-base`, and `rustc-capture` caches without `zstd -12`
    # archive packing or `cargo package`) so zerocopy regressions fail before
    # entering the merge queue.
    export ANNEAL_TEST_JOBS="4"
    export ANNEAL_TEST_TIMEOUT_SECS="120"
    verify_bwrap_sandbox
    DIAG="${SCRATCH_ROOT}/zerocopy-smoke-diag"
    TOOLS_ROOT="${SCRATCH_ROOT}/anneal-tools"
    BOOT_TARGET="${SCRATCH_ROOT}/anneal-bootstrap-target"
    INSTALL_CACHE="${SCRATCH_ROOT}/anneal-zerocopy-smoke-toolchain"
    INSTALL_ROOT="$INSTALL_CACHE/anneal/toolchain/extracted"
    rm -rf "$DIAG" "$TOOLS_ROOT" "$BOOT_TARGET" "$INSTALL_CACHE"
    mkdir -p "$DIAG" "$TOOLS_ROOT" "$BOOT_TARGET" "$INSTALL_ROOT"
    export ANNEAL_TEST_DIAGNOSTICS="$DIAG"

    stage_ws_toolchain_root "$INSTALL_ROOT"
    unset ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR ANNEAL_CI_RUSTC_CAPTURE_CACHE_DIR

    cargo install --locked --offline --debug --path trusted/cargo-anneal \
      "${FULL_OPT_ARGS[@]}" \
      --target-dir "$BOOT_TARGET" --root "$TOOLS_ROOT"
    rm -rf "$BOOT_TARGET"
    export ANNEAL_TEST_CARGO_ANNEAL="$TOOLS_ROOT/bin/cargo-anneal"
    export ANNEAL_TEST_TOOLS_ROOT="$TOOLS_ROOT"

    apply_bundle_env \
      --cache-root "$INSTALL_CACHE" \
      --root "$INSTALL_ROOT"

    REPO_ROOT="$PWD"
    ZEROCOPY_ROOT="${ANNEAL_ZEROCOPY_ROOT:-/opt/zerocopy-dogfood/zerocopy}"
    ZC_SMOKE_OUT="${SCRATCH_ROOT}/zerocopy-smoke-run"
    rm -rf "$ZC_SMOKE_OUT"
    mkdir -p "$ZC_SMOKE_OUT"
    bwrap --unshare-all --die-with-parent --new-session \
      --clearenv --cap-drop ALL --tmpfs / --dev /dev --proc /proc \
      --tmpfs /tmp --dir /tmp/home --chdir "$PWD" \
      --setenv HOME /tmp/home --setenv TMPDIR /tmp \
      --setenv PATH /usr/bin:/bin \
      --setenv LD_LIBRARY_PATH "$ANNEAL_SYSROOT/lib" \
      --ro-bind /usr /usr \
      --ro-bind-try /bin /bin --ro-bind-try /lib /lib \
      --ro-bind-try /lib64 /lib64 --ro-bind-try /etc /etc \
      --ro-bind-try /nix/store /nix/store \
      --ro-bind "$REPO_ROOT" "$REPO_ROOT" \
      --ro-bind "$ANNEAL_TEST_INSTALL_ROOT" "$ANNEAL_TEST_INSTALL_ROOT" \
      --ro-bind "$ANNEAL_TEST_TOOLS_ROOT" "$ANNEAL_TEST_TOOLS_ROOT" \
      --ro-bind-try /opt/zerocopy-dogfood /opt/zerocopy-dogfood \
      --ro-bind "$ZEROCOPY_ROOT" "$ZEROCOPY_ROOT" \
      --setenv ANNEAL_ZEROCOPY_ROOT "$ZEROCOPY_ROOT" \
      --bind "$ZC_SMOKE_OUT" "$ZC_SMOKE_OUT" \
      -- /usr/bin/python3 -I -B ci/verify_zerocopy.py \
      --proofs-dir "$ZEROCOPY_ROOT/proofs" \
      --src-dir "$ZEROCOPY_ROOT/src" \
      --unit 01_usize_pointer_metadata \
      --unit 08_byte_slice_split_at_unchecked \
      --unit 16_enum_impls_and_pointer_to_metadata \
      --cli "$ANNEAL_TEST_CARGO_ANNEAL" \
      --capture "$ANNEAL_CAPTURE" \
      --sysroot "$ANNEAL_SYSROOT" \
      --lean "$ANNEAL_LEAN" \
      --prebuilt-dir "$ANNEAL_TEST_INSTALL_ROOT/share/anneal/prebuilt" \
      --artifacts-dir "$ZC_SMOKE_OUT/zerocopy-evidence" \
      --jobs "$ANNEAL_TEST_JOBS"
    ;;

  ws-test)
    : "${SHARD_SPEC:?}"
    parse_ws_test_shard_spec "$SHARD_SPEC"
    verify_bwrap_sandbox
    INSTALL_CACHE="${SCRATCH_ROOT}/anneal-ws-toolchain"
    INSTALL_ROOT="$INSTALL_CACHE/anneal/toolchain/extracted"
    rm -rf "$INSTALL_CACHE"
    mkdir -p "$INSTALL_ROOT"
    stage_ws_toolchain_root "$INSTALL_ROOT"
    unset ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR ANNEAL_CI_RUSTC_CAPTURE_CACHE_DIR
    if [[ "$WS_SHARD_KIND" == "heavy-diff" || "$WS_SHARD_KIND" == "partition" || "$WS_SHARD_KIND" == "all" ]]; then
      RUST_TC="$(readlink -f /opt/anneal-nix/rust-toolchain)"
      MIRI_OVERLAY_PATH="${SCRATCH_ROOT}/anneal-miri-overlay.tar"
      rm -f "$MIRI_OVERLAY_PATH"
      tar --mode='u+w' --hard-dereference --sort=name --mtime=@0 \
        --owner=0 --group=0 --numeric-owner \
        --transform='flags=r;s|^|rust/|' \
        -C "$RUST_TC" \
        -cf "$MIRI_OVERLAY_PATH" \
        bin/miri bin/cargo-miri lib/rustlib/src
      bwrap --unshare-all --die-with-parent --new-session --clearenv \
        --cap-drop ALL --tmpfs / --dev /dev --proc /proc \
        --setenv PATH /usr/bin:/bin \
        --ro-bind /usr /usr \
        --ro-bind-try /bin /bin \
        --ro-bind-try /lib /lib \
        --ro-bind-try /lib64 /lib64 \
        --ro-bind-try /etc/ld.so.cache /etc/ld.so.cache \
        --ro-bind "$MIRI_OVERLAY_PATH" /miri-overlay.tar \
        --bind "$INSTALL_ROOT" /out \
        -- tar --no-same-owner -xf /miri-overlay.tar -C /out
      rm -f "$MIRI_OVERLAY_PATH"
      apply_bundle_env \
        --cache-root "$INSTALL_CACHE" \
        --root "$INSTALL_ROOT" \
        --require-miri
    else
      apply_bundle_env \
        --cache-root "$INSTALL_CACHE" \
        --root "$INSTALL_ROOT"
    fi
    # Run the four 4-thread-exclusive nextest groups (mirroring
    # `.config/nextest.toml`) and `check_mir_differential.py` on dedicated
    # `heavy-*` shards so none of them double-stack onto a partition shard.
    # Single-shard `SHARD_SPEC=1/1` (`WS_SHARD_KIND=all`) runs every heavy
    # workload plus all non-heavy tests for local convenience.
    WS_HEAVY_CORRESP='binary(boundary_audit) & test(/pass2_module_isolation::correspondence/)'
    WS_HEAVY_CYCLIC='test(/sharded_cyclic_crate_verifies_cross_shard_dag_id_tree_and_incremental_cache/)'
    WS_HEAVY_BATCH='binary(batch_verify)'
    WS_HEAVY_KERNEL_PHYSICS='binary(kernel_physics)'
    WS_HEAVY_ALL="(${WS_HEAVY_CORRESP}) | (${WS_HEAVY_CYCLIC}) | (${WS_HEAVY_BATCH}) | (${WS_HEAVY_KERNEL_PHYSICS})"
    WS_ARCHIVE_CACHE_DIR=""
    WS_ARCHIVE_RAW_CACHE="${ANNEAL_CI_WS_ARCHIVE_CACHE_DIR:-/ci-cache/ws-nextest-archive}"
    unset ANNEAL_CI_WS_ARCHIVE_CACHE_DIR
    while [[ "$WS_ARCHIVE_RAW_CACHE" == */ && "$WS_ARCHIVE_RAW_CACHE" != "/" ]]; do
      WS_ARCHIVE_RAW_CACHE="${WS_ARCHIVE_RAW_CACHE%/}"
    done
    if [[ -d "$WS_ARCHIVE_RAW_CACHE" && ! -L "$WS_ARCHIVE_RAW_CACHE" ]]; then
      WS_ARCHIVE_PWD="$(readlink -f "$PWD")"
      WS_ARCHIVE_RES="$(readlink -f "$WS_ARCHIVE_RAW_CACHE")"
      if [[ "$WS_ARCHIVE_RES" != "/" \
        && "$WS_ARCHIVE_RES" != "$WS_ARCHIVE_PWD" \
        && "$WS_ARCHIVE_RES" != "$WS_ARCHIVE_PWD/"* \
        && "$WS_ARCHIVE_PWD" != "$WS_ARCHIVE_RES/"* ]]; then
        WS_ARCHIVE_CACHE_DIR="$WS_ARCHIVE_RAW_CACHE"
      fi
    fi
    WS_ARCHIVE_FILE="${SCRATCH_ROOT}/ws-nextest-archive.tar.zst"
    WS_ARCHIVE_EXTRACT="${SCRATCH_ROOT}/ws-nextest-extracted"
    WS_ARCHIVE_TARGET_DIR="${WS_ARCHIVE_EXTRACT}/target"
    rm -rf "$WS_ARCHIVE_FILE" "$WS_ARCHIVE_EXTRACT"
    WS_ARCHIVE_READY=0
    WS_NEXTEST_BIN=""
    if command -v cargo-nextest >/dev/null 2>&1; then
      WS_NEXTEST_BIN="$(command -v cargo-nextest)"
    fi
    WS_CARGO_BIN=""
    if command -v cargo >/dev/null 2>&1; then
      WS_CARGO_BIN="$(command -v cargo)"
    fi
    WS_ARCHIVE_CARGO_ARGS=(--cargo-arg=--workspace --cargo-arg=--locked --cargo-arg=--offline)
    for opt_arg in "${FULL_OPT_ARGS[@]}"; do
      WS_ARCHIVE_CARGO_ARGS+=(--cargo-arg="$opt_arg")
    done
    if [[ -n "$WS_ARCHIVE_CACHE_DIR" \
      && -n "$WS_NEXTEST_BIN" \
      && -n "$WS_CARGO_BIN" \
      && -n "${ANNEAL_SYSROOT:-}" \
      && -n "${RUSTC:-}" \
      && "$WS_SHARD_KIND" != "heavy-diff" ]]; then
      WS_ARCHIVE_STATUS="$(/usr/bin/python3 -I -B ci/ws_build_cache.py \
        restore-ws-archive \
        --anneal-root "$PWD" \
        --rust-toolchain "$ANNEAL_SYSROOT" \
        --rustc-exec "$RUSTC" \
        --cargo-bin "$WS_CARGO_BIN" \
        --nextest-bin "$WS_NEXTEST_BIN" \
        --target-dir "$WS_ARCHIVE_TARGET_DIR" \
        --profile test \
        --rustflags="${RUSTFLAGS:-}" \
        "${WS_ARCHIVE_CARGO_ARGS[@]}" \
        --cache-dir "$WS_ARCHIVE_CACHE_DIR" \
        --output "$WS_ARCHIVE_FILE" \
        --purge-corrupt)"
      if [[ "$WS_ARCHIVE_STATUS" == "hit" ]]; then
        WS_ARCHIVE_READY=1
      elif [[ "$WS_SHARD_KIND" == "partition" \
        && "${WS_SHARD_INDEX:-0}" -eq 1 \
        && -w "$WS_ARCHIVE_CACHE_DIR" ]]; then
        # Build with `CARGO_TARGET_DIR` set to the exact extraction target dir
        # so compile-time `env!("CARGO_BIN_EXE_*")` paths match on every warm
        # shard, then delete the build dir before running shard 1/20 from the
        # archive so shard 1/20 exercises clean extraction too.
        rm -rf "$WS_ARCHIVE_EXTRACT"
        CARGO_TARGET_DIR="$WS_ARCHIVE_TARGET_DIR" \
        cargo nextest archive --workspace --locked --offline \
          "${FULL_OPT_ARGS[@]}" \
          --archive-file "$WS_ARCHIVE_FILE"
        /usr/bin/python3 -I -B ci/ws_build_cache.py \
          store-ws-archive \
          --anneal-root "$PWD" \
          --rust-toolchain "$ANNEAL_SYSROOT" \
          --rustc-exec "$RUSTC" \
          --cargo-bin "$WS_CARGO_BIN" \
          --nextest-bin "$WS_NEXTEST_BIN" \
          --target-dir "$WS_ARCHIVE_TARGET_DIR" \
          --profile test \
          --rustflags="${RUSTFLAGS:-}" \
          "${WS_ARCHIVE_CARGO_ARGS[@]}" \
          --cache-dir "$WS_ARCHIVE_CACHE_DIR" \
          --source "$WS_ARCHIVE_FILE" \
          --best-effort-store
        rm -rf "$WS_ARCHIVE_EXTRACT"
        WS_ARCHIVE_READY=1
      fi
    fi
    if [[ "$WS_SHARD_KIND" == "heavy-diff" || "$WS_SHARD_KIND" == "all" ]]; then
      cargo build --locked --offline -p anneal-differential-tests \
        --bin anneal-diff \
        "${FULL_OPT_ARGS[@]}"
      DIFF_DIAG="${SCRATCH_ROOT}/mir-differential"
      rm -rf "$DIFF_DIAG"
      mkdir -p "$DIFF_DIAG"
      DIFF_CHECK_ARGS=()
      build_differential_check_args \
        "$CARGO_TARGET_DIR/debug/anneal-diff" \
        "$DIFF_DIAG"
      /usr/bin/python3 -I -B ci/check_mir_differential.py \
        --expect-capture-source env_anneal_capture \
        "${DIFF_CHECK_ARGS[@]}"
    fi
    if [[ "$WS_SHARD_KIND" == "heavy-corresp" || "$WS_SHARD_KIND" == "all" ]]; then
      if (( WS_ARCHIVE_READY )); then
        rm -rf "$WS_ARCHIVE_EXTRACT"
        mkdir -p "$WS_ARCHIVE_EXTRACT"
        cargo nextest run \
          --archive-file "$WS_ARCHIVE_FILE" \
          --workspace-remap . \
          --extract-to "$WS_ARCHIVE_EXTRACT" \
          --no-fail-fast --failure-output immediate \
          -E "${WS_HEAVY_CORRESP}"
        rm -rf "$WS_ARCHIVE_EXTRACT"
      else
        cargo nextest run --locked --offline -p anneal-audit-tests \
          --test boundary_audit \
          "${FULL_OPT_ARGS[@]}" \
          --no-fail-fast --failure-output immediate \
          -E "${WS_HEAVY_CORRESP}"
      fi
    fi
    if [[ "$WS_SHARD_KIND" == "heavy-cyclic" || "$WS_SHARD_KIND" == "all" ]]; then
      if (( WS_ARCHIVE_READY )); then
        rm -rf "$WS_ARCHIVE_EXTRACT"
        mkdir -p "$WS_ARCHIVE_EXTRACT"
        cargo nextest run \
          --archive-file "$WS_ARCHIVE_FILE" \
          --workspace-remap . \
          --extract-to "$WS_ARCHIVE_EXTRACT" \
          --no-fail-fast --failure-output immediate \
          -E "${WS_HEAVY_CYCLIC}"
        rm -rf "$WS_ARCHIVE_EXTRACT"
      else
        cargo nextest run --locked --offline -p cargo-anneal-tests \
          --test suite \
          "${FULL_OPT_ARGS[@]}" \
          --no-fail-fast --failure-output immediate \
          -E "${WS_HEAVY_CYCLIC}"
      fi
    fi
    if [[ "$WS_SHARD_KIND" == "heavy-batch" || "$WS_SHARD_KIND" == "all" ]]; then
      if (( WS_ARCHIVE_READY )); then
        rm -rf "$WS_ARCHIVE_EXTRACT"
        mkdir -p "$WS_ARCHIVE_EXTRACT"
        cargo nextest run \
          --archive-file "$WS_ARCHIVE_FILE" \
          --workspace-remap . \
          --extract-to "$WS_ARCHIVE_EXTRACT" \
          --no-fail-fast --failure-output immediate \
          -E "${WS_HEAVY_BATCH}"
        rm -rf "$WS_ARCHIVE_EXTRACT"
      else
        cargo nextest run --locked --offline -p cargo-anneal-tests \
          --test batch_verify \
          "${FULL_OPT_ARGS[@]}" \
          --no-fail-fast --failure-output immediate \
          -E "${WS_HEAVY_BATCH}"
      fi
    fi
    if [[ "$WS_SHARD_KIND" == "heavy-kernel-physics" || "$WS_SHARD_KIND" == "all" ]]; then
      if (( WS_ARCHIVE_READY )); then
        rm -rf "$WS_ARCHIVE_EXTRACT"
        mkdir -p "$WS_ARCHIVE_EXTRACT"
        cargo nextest run \
          --archive-file "$WS_ARCHIVE_FILE" \
          --workspace-remap . \
          --extract-to "$WS_ARCHIVE_EXTRACT" \
          --no-fail-fast --failure-output immediate \
          -E "${WS_HEAVY_KERNEL_PHYSICS}"
        rm -rf "$WS_ARCHIVE_EXTRACT"
      else
        cargo nextest run --locked --offline -p anneal-audit-tests \
          --test kernel_physics \
          "${FULL_OPT_ARGS[@]}" \
          --no-fail-fast --failure-output immediate \
          -E "${WS_HEAVY_KERNEL_PHYSICS}"
      fi
    fi
    if [[ "$WS_SHARD_KIND" == "partition" ]]; then
      WS_LIST_JSON="${SCRATCH_ROOT}/ws-nextest-list.json"
      rm -f "$WS_LIST_JSON"
      if (( WS_ARCHIVE_READY )); then
        rm -rf "$WS_ARCHIVE_EXTRACT"
        mkdir -p "$WS_ARCHIVE_EXTRACT"
        cargo nextest list \
          --archive-file "$WS_ARCHIVE_FILE" \
          --workspace-remap . \
          --extract-to "$WS_ARCHIVE_EXTRACT" \
          -E "not (${WS_HEAVY_ALL})" \
          --message-format json > "$WS_LIST_JSON"
      else
        cargo nextest list --workspace --locked --offline \
          "${FULL_OPT_ARGS[@]}" \
          -E "not (${WS_HEAVY_ALL})" \
          --message-format json > "$WS_LIST_JSON"
      fi
      WS_PARTITION_OUTPUT="$(/usr/bin/python3 -I -B ci/anneal_ci_lib.py \
        ws-partition \
        --nextest-list "$WS_LIST_JSON" \
        --nextest-toml .config/nextest.toml \
        --shard "${WS_SHARD_INDEX}/${WS_SHARD_TOTAL}")"
      rm -f "$WS_LIST_JSON"
      WS_PARTITION_FILTER_ARGS=()
      while IFS= read -r line; do
        [[ -n "$line" ]] || continue
        WS_PARTITION_FILTER_ARGS+=(-E "$line")
      done <<< "$WS_PARTITION_OUTPUT"
      if (( ${#WS_PARTITION_FILTER_ARGS[@]} == 0 )); then
        echo "error: ws-partition produced no filter for ${WS_SHARD_INDEX}/${WS_SHARD_TOTAL}" >&2
        exit 1
      fi
      if [[ "$WS_PARTITION_OUTPUT" != "none()" ]]; then
        if (( WS_ARCHIVE_READY )); then
          cargo nextest run \
            --binaries-metadata "$WS_ARCHIVE_EXTRACT/target/nextest/binaries-metadata.json" \
            --cargo-metadata "$WS_ARCHIVE_EXTRACT/target/nextest/cargo-metadata.json" \
            --target-dir-remap "$WS_ARCHIVE_EXTRACT/target" \
            --workspace-remap . \
            --no-fail-fast --failure-output immediate \
            "${WS_PARTITION_FILTER_ARGS[@]}"
        else
          cargo nextest run --workspace --locked --offline \
            "${FULL_OPT_ARGS[@]}" \
            --no-fail-fast --failure-output immediate \
            "${WS_PARTITION_FILTER_ARGS[@]}"
        fi
      fi
    elif [[ "$WS_SHARD_KIND" == "all" ]]; then
      if (( WS_ARCHIVE_READY )); then
        rm -rf "$WS_ARCHIVE_EXTRACT"
        mkdir -p "$WS_ARCHIVE_EXTRACT"
        cargo nextest run \
          --archive-file "$WS_ARCHIVE_FILE" \
          --workspace-remap . \
          --extract-to "$WS_ARCHIVE_EXTRACT" \
          --no-fail-fast --failure-output immediate \
          -E "not (${WS_HEAVY_ALL})" \
          --partition "count:${SHARD_SPEC}"
      else
        cargo nextest run --workspace --locked --offline \
          "${FULL_OPT_ARGS[@]}" \
          --no-fail-fast --failure-output immediate \
          -E "not (${WS_HEAVY_ALL})" \
          --partition "count:${SHARD_SPEC}"
      fi
    fi
    rm -rf "$WS_ARCHIVE_FILE" "$WS_ARCHIVE_EXTRACT"
    ;;

  installed-smoke)
    export ANNEAL_TEST_JOBS="4"
    export ANNEAL_TEST_TIMEOUT_SECS="120"
    verify_bwrap_sandbox
    DIAG="${SCRATCH_ROOT}/installed-smoke-diag"
    TOOLS_ROOT="${SCRATCH_ROOT}/anneal-tools"
    BOOT_TARGET="${SCRATCH_ROOT}/anneal-bootstrap-target"
    ARCHIVE_PATH="${SCRATCH_ROOT}/anneal-exocrate.tar.zst"
    rm -rf "$DIAG" "$TOOLS_ROOT" "$BOOT_TARGET" "$ARCHIVE_PATH"
    mkdir -p "$DIAG" "$TOOLS_ROOT" "$BOOT_TARGET"
    export ANNEAL_TEST_DIAGNOSTICS="$DIAG"

    if [[ -z "${ANNEAL_TEST_SOURCE_REVISION:-}" ]]; then
      if git rev-parse --verify HEAD >/dev/null 2>&1; then
        ANNEAL_TEST_SOURCE_REVISION="$(git rev-parse HEAD)"
      else
        MANIFEST_DIGEST="$(sha256sum trusted/root-manifest.sha256 | awk '{print $1}')"
        ANNEAL_TEST_SOURCE_REVISION="manifest-sha256:${MANIFEST_DIGEST}"
      fi
    fi
    if [[ -z "$ANNEAL_TEST_SOURCE_REVISION" ]]; then
      echo "error: failed to resolve non-empty ANNEAL_TEST_SOURCE_REVISION" >&2
      exit 1
    fi
    export ANNEAL_TEST_SOURCE_REVISION

    build_omnibus_archive "$ARCHIVE_PATH"
    unset ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR ANNEAL_CI_RUSTC_CAPTURE_CACHE_DIR

    cargo install --locked --offline --debug --path trusted/cargo-anneal \
      "${FULL_OPT_ARGS[@]}" \
      --target-dir "$BOOT_TARGET" --root "$TOOLS_ROOT"
    rm -rf "$BOOT_TARGET"
    export ANNEAL_TEST_CARGO_ANNEAL="$TOOLS_ROOT/bin/cargo-anneal"
    export ANNEAL_TEST_TOOLS_ROOT="$TOOLS_ROOT"

    INSTALL_CACHE="${SCRATCH_ROOT}/anneal-smoke-toolchain"
    SETUP_PROJECT="${SCRATCH_ROOT}/anneal-setup-project"
    rm -rf "$INSTALL_CACHE" "$SETUP_PROJECT"
    mkdir -p "$INSTALL_CACHE" "$SETUP_PROJECT/src"
    export XDG_CACHE_HOME="$INSTALL_CACHE"
    printf '%s\n' \
      '[package]' \
      'name = "anneal-setup-smoke"' \
      'version = "0.0.0"' \
      'edition = "2024"' \
      > "$SETUP_PROJECT/Cargo.toml"
    touch "$SETUP_PROJECT/src/lib.rs"
    (
      cd "$SETUP_PROJECT"
      "$ANNEAL_TEST_CARGO_ANNEAL" setup --local-archive "$ARCHIVE_PATH"
    )
    rm -f "$ARCHIVE_PATH"

    apply_bundle_env \
      --cache-root "$XDG_CACHE_HOME" \
      --discover-single \
      --diagnostics "$DIAG/installation.json" \
      --source-revision "$ANNEAL_TEST_SOURCE_REVISION"

    DRIVER_PROBE="${SCRATCH_ROOT}/anneal-driver-probe"
    rm -rf "$DRIVER_PROBE"
    mkdir -p "$DRIVER_PROBE"
    printf '%s\n' 'pub fn identity(n: u32) -> u32 { n }' > "$DRIVER_PROBE/probe.rs"
    (
      cd "$DRIVER_PROBE"
      env -i "$ANNEAL_TEST_INSTALL_ROOT/bin/anneal-rustc-capture" \
        --edition=2024 --crate-type=lib --emit=metadata \
        probe.rs -o probe.rmeta
    ) > "$DIAG/driver.stdout" 2> "$DIAG/driver.stderr"
    test -s "$DRIVER_PROBE/probe.rmeta"
    test ! -s "$DIAG/driver.stdout"
    grep -Fx 'note: anneal-rustc-capture: compiler analysis callback reached; verification not performed' \
      "$DIAG/driver.stderr"

    cargo install --locked --offline --debug --path trusted/audit \
      "${FULL_OPT_ARGS[@]}" \
      --root "$TOOLS_ROOT"
    export ANNEAL_TEST_AUDITOR="$TOOLS_ROOT/bin/anneal-audit"

    bwrap --unshare-all --die-with-parent --new-session --clearenv \
      --cap-drop ALL --tmpfs / --dev /dev --proc /proc --tmpfs /tmp \
      --dir /tmp/home --chdir /tmp \
      --setenv HOME /tmp/home --setenv PATH /usr/bin:/bin \
      --setenv XDG_CACHE_HOME /toolchain-cache \
      --ro-bind /usr /usr \
      --ro-bind-try /bin /bin --ro-bind-try /lib /lib \
      --ro-bind-try /lib64 /lib64 \
      --ro-bind-try /etc/ld.so.cache /etc/ld.so.cache \
      --ro-bind "$XDG_CACHE_HOME" /toolchain-cache \
      --ro-bind "$ANNEAL_TEST_CARGO_ANNEAL" /cargo-anneal \
      --ro-bind "$PWD/ci/probe_alpha.py" /anneal/ci/probe_alpha.py \
      --ro-bind "$PWD/trusted/cargo-anneal/assets/scalar" \
        /anneal/trusted/cargo-anneal/assets/scalar \
      -- /usr/bin/python3 -I -B /anneal/ci/probe_alpha.py --cli /cargo-anneal

    REPO_ROOT="$PWD"
    ZEROCOPY_ROOT="${ANNEAL_ZEROCOPY_ROOT:-/opt/zerocopy-dogfood/zerocopy}"
    ZC_CANARY_OUT="${SCRATCH_ROOT}/zerocopy-canary-run"
    rm -rf "$ZC_CANARY_OUT"
    mkdir -p "$ZC_CANARY_OUT"
    bwrap --unshare-all --die-with-parent --new-session \
      --clearenv --cap-drop ALL --tmpfs / --dev /dev --proc /proc \
      --tmpfs /tmp --dir /tmp/home --chdir "$PWD" \
      --setenv HOME /tmp/home --setenv TMPDIR /tmp \
      --setenv PATH /usr/bin:/bin \
      --setenv LD_LIBRARY_PATH "$ANNEAL_SYSROOT/lib" \
      --ro-bind /usr /usr \
      --ro-bind-try /bin /bin --ro-bind-try /lib /lib \
      --ro-bind-try /lib64 /lib64 --ro-bind-try /etc /etc \
      --ro-bind-try /nix/store /nix/store \
      --ro-bind "$REPO_ROOT" "$REPO_ROOT" \
      --ro-bind "$ANNEAL_TEST_INSTALL_ROOT" "$ANNEAL_TEST_INSTALL_ROOT" \
      --ro-bind "$ANNEAL_TEST_TOOLS_ROOT" "$ANNEAL_TEST_TOOLS_ROOT" \
      --ro-bind-try /opt/zerocopy-dogfood /opt/zerocopy-dogfood \
      --ro-bind "$ZEROCOPY_ROOT" "$ZEROCOPY_ROOT" \
      --setenv ANNEAL_ZEROCOPY_ROOT "$ZEROCOPY_ROOT" \
      --bind "$ZC_CANARY_OUT" "$ZC_CANARY_OUT" \
      -- /usr/bin/python3 -I -B ci/verify_zerocopy.py \
      --proofs-dir "$ZEROCOPY_ROOT/proofs" \
      --src-dir "$ZEROCOPY_ROOT/src" \
      --unit 01_usize_pointer_metadata \
      --unit 08_byte_slice_split_at_unchecked \
      --cli "$ANNEAL_TEST_CARGO_ANNEAL" \
      --capture "$ANNEAL_CAPTURE" \
      --sysroot "$ANNEAL_SYSROOT" \
      --lean "$ANNEAL_LEAN" \
      --prebuilt-dir "$ANNEAL_TEST_INSTALL_ROOT/share/anneal/prebuilt" \
      --artifacts-dir "$ZC_CANARY_OUT/zerocopy-evidence" \
      --jobs "$ANNEAL_TEST_JOBS"

    # `cargo package` archives only the crate directory, so the packaged build
    # script needs staged `packaged/{bundled_resources.rs,bundled_theory.json}`
    # snapshots. The checkout is read-only here, so stage them in a scratch
    # copy.
    PKG_SRC="${SCRATCH_ROOT}/package-src"
    rm -rf "$PKG_SRC"
    mkdir -p "$PKG_SRC"
    cp -a . "$PKG_SRC/anneal"
    chmod -R u+w "$PKG_SRC/anneal"
    (
      cd "$PKG_SRC/anneal"
      test ! -e trusted/cargo-anneal/packaged
      cargo run --locked --offline -p cargo-anneal --example regenerate_bundle \
        "${FULL_OPT_ARGS[@]}" \
        -- --root . --stage-package
      staged="$(cd trusted/cargo-anneal/packaged && find . -mindepth 1 | LC_ALL=C sort)"
      expected_staged="$(printf './bundled_resources.rs\n./bundled_theory.json')"
      test "$staged" = "$expected_staged"
      cargo metadata --locked --offline --format-version 1 --no-deps \
        > "$DIAG/package-metadata.json"
      cargo package --allow-dirty --no-verify --offline --registry crates-io \
        -p cargo-anneal "${FULL_OPT_ARGS[@]}"
    )
    rm -rf "$PKG_SRC"
    PREPARED_MANIFEST="$(/usr/bin/python3 -I -B - <<'PY'
import json
import os
from pathlib import Path
import shutil
import tarfile

diagnostics = Path(os.environ["ANNEAL_TEST_DIAGNOSTICS"])
metadata = json.loads((diagnostics / "package-metadata.json").read_text())
packages = [p for p in metadata["packages"] if p["name"] == "cargo-anneal"]
if len(packages) != 1:
    raise SystemExit("expected exactly one cargo-anneal package")
package = packages[0]
slug = f"{package['name']}-{package['version']}"
prepared = Path(os.environ["CARGO_TARGET_DIR"]) / "package"
archive = prepared / f"{slug}.crate"
if not archive.is_file():
    raise SystemExit(f"packaged .crate archive is missing: {archive}")
# Remove any extraction left by an earlier run on a reused target dir so
# files dropped from the new `.crate` cannot satisfy the build below.
extracted = prepared / slug
if extracted.is_dir() and not extracted.is_symlink():
    shutil.rmtree(extracted)
elif extracted.exists() or extracted.is_symlink():
    extracted.unlink()
if extracted.exists() or extracted.is_symlink():
    raise SystemExit(f"stale extracted crate dir survived removal: {extracted}")
with tarfile.open(archive, "r:gz") as tf:
    tf.extractall(prepared, filter="data")
manifest = extracted / "Cargo.toml"
if not manifest.is_file():
    raise SystemExit(f"prepared crate manifest is missing: {manifest}")
print(manifest)
PY
    )"
    cargo build --locked --offline --manifest-path "$PREPARED_MANIFEST" \
      --lib --bins "${FULL_OPT_ARGS[@]}"
    cargo test --locked --offline --manifest-path "$PREPARED_MANIFEST" --no-run \
      "${FULL_OPT_ARGS[@]}"

    cargo test --locked --offline -p cargo-anneal-tests --test installed_smoke \
      "${FULL_OPT_ARGS[@]}" \
      -- --ignored --exact installed_smoke --list \
      > "$DIAG/installed-smoke-selection.stdout"
    grep -Fx 'installed_smoke: test' "$DIAG/installed-smoke-selection.stdout"
    cargo test --locked --offline -p cargo-anneal-tests --test installed_smoke \
      "${FULL_OPT_ARGS[@]}" \
      -- --ignored --exact installed_smoke --nocapture
    ;;

  dogfood-full)
    DOGFOOD_SHARD="${DOGFOOD_SHARD:-all}"
    parse_dogfood_shard_spec "$DOGFOOD_SHARD"
    export ANNEAL_TEST_JOBS="4"
    export ANNEAL_TEST_TIMEOUT_SECS="120"
    verify_bwrap_sandbox
    DIAG="${SCRATCH_ROOT}/dogfood-full-diag"
    TOOLS_ROOT="${SCRATCH_ROOT}/anneal-tools"
    BOOT_TARGET="${SCRATCH_ROOT}/anneal-bootstrap-target"
    INSTALL_CACHE="${SCRATCH_ROOT}/anneal-dogfood-toolchain"
    INSTALL_ROOT="$INSTALL_CACHE/anneal/toolchain/extracted"
    rm -rf "$DIAG" "$TOOLS_ROOT" "$BOOT_TARGET" "$INSTALL_CACHE"
    mkdir -p "$DIAG" "$TOOLS_ROOT" "$BOOT_TARGET" "$INSTALL_ROOT"
    export ANNEAL_TEST_DIAGNOSTICS="$DIAG"

    stage_ws_toolchain_root "$INSTALL_ROOT"
    unset ANNEAL_CI_PREBUILT_OLEANS_CACHE_DIR ANNEAL_CI_PREBUILT_OLEANS_BASE_CACHE_DIR ANNEAL_CI_RUSTC_CAPTURE_CACHE_DIR

    cargo install --locked --offline --debug --path trusted/cargo-anneal \
      "${FULL_OPT_ARGS[@]}" \
      --target-dir "$BOOT_TARGET" --root "$TOOLS_ROOT"
    rm -rf "$BOOT_TARGET"
    export ANNEAL_TEST_CARGO_ANNEAL="$TOOLS_ROOT/bin/cargo-anneal"
    export ANNEAL_TEST_TOOLS_ROOT="$TOOLS_ROOT"

    apply_bundle_env \
      --cache-root "$INSTALL_CACHE" \
      --root "$INSTALL_ROOT"

    REPO_ROOT="$PWD"
    ZEROCOPY_ROOT="${ANNEAL_ZEROCOPY_ROOT:-/opt/zerocopy-dogfood/zerocopy}"

    if (( DOGFOOD_RUN_STARNIX )); then
      STARNIX_SRC="${ANNEAL_STARNIX_SOURCE_DIR:-/opt/starnix-ebpf-src}"
      if [[ ! -d "$STARNIX_SRC" ]]; then
        echo "error: missing Starnix pinned source directory: $STARNIX_SRC" >&2
        exit 1
      fi
      STARNIX_OUT="${SCRATCH_ROOT}/starnix-run"
      rm -rf "$STARNIX_OUT"
      mkdir -p "$STARNIX_OUT"
      bwrap --unshare-all --die-with-parent --new-session \
        --clearenv --cap-drop ALL --tmpfs / --dev /dev --proc /proc \
        --tmpfs /tmp --dir /tmp/home --chdir "$PWD" \
        --setenv HOME /tmp/home --setenv TMPDIR /tmp \
        --setenv PATH /usr/bin:/bin \
        --setenv LD_LIBRARY_PATH "$ANNEAL_SYSROOT/lib" \
        --ro-bind /usr /usr \
        --ro-bind-try /bin /bin --ro-bind-try /lib /lib \
        --ro-bind-try /lib64 /lib64 --ro-bind-try /etc /etc \
        --ro-bind-try /nix/store /nix/store \
        --ro-bind "$REPO_ROOT" "$REPO_ROOT" \
        --ro-bind "$ANNEAL_TEST_INSTALL_ROOT" "$ANNEAL_TEST_INSTALL_ROOT" \
        --ro-bind "$ANNEAL_TEST_TOOLS_ROOT" "$ANNEAL_TEST_TOOLS_ROOT" \
        --ro-bind "$STARNIX_SRC" "$STARNIX_SRC" \
        --bind "$STARNIX_OUT" "$STARNIX_OUT" \
        -- /usr/bin/python3 -I -B ci/verify_starnix_e2e.py \
        --source-dir "$STARNIX_SRC" \
        --cli "$ANNEAL_TEST_CARGO_ANNEAL" \
        --capture "$ANNEAL_CAPTURE" \
        --sysroot "$ANNEAL_SYSROOT" \
        --lean "$ANNEAL_LEAN" \
        --prebuilt-dir "$ANNEAL_TEST_INSTALL_ROOT/share/anneal/prebuilt" \
        --artifacts-dir "$STARNIX_OUT/starnix-evidence"
    fi

    if (( DOGFOOD_RUN_ZEROCOPY )); then
      ZC_OUT="${SCRATCH_ROOT}/zerocopy-run"
      rm -rf "$ZC_OUT"
      mkdir -p "$ZC_OUT"
      ZC_SHARD_ARGS=()
      if [[ -n "$DOGFOOD_ZEROCOPY_SHARD" ]]; then
        ZC_SHARD_ARGS=(--shard "$DOGFOOD_ZEROCOPY_SHARD")
      fi
      bwrap --unshare-all --die-with-parent --new-session \
        --clearenv --cap-drop ALL --tmpfs / --dev /dev --proc /proc \
        --tmpfs /tmp --dir /tmp/home --chdir "$PWD" \
        --setenv HOME /tmp/home --setenv TMPDIR /tmp \
        --setenv PATH /usr/bin:/bin \
        --setenv LD_LIBRARY_PATH "$ANNEAL_SYSROOT/lib" \
        --ro-bind /usr /usr \
        --ro-bind-try /bin /bin --ro-bind-try /lib /lib \
        --ro-bind-try /lib64 /lib64 --ro-bind-try /etc /etc \
        --ro-bind-try /nix/store /nix/store \
        --ro-bind "$REPO_ROOT" "$REPO_ROOT" \
        --ro-bind "$ANNEAL_TEST_INSTALL_ROOT" "$ANNEAL_TEST_INSTALL_ROOT" \
        --ro-bind "$ANNEAL_TEST_TOOLS_ROOT" "$ANNEAL_TEST_TOOLS_ROOT" \
        --ro-bind-try /opt/zerocopy-dogfood /opt/zerocopy-dogfood \
        --ro-bind "$ZEROCOPY_ROOT" "$ZEROCOPY_ROOT" \
        --setenv ANNEAL_ZEROCOPY_ROOT "$ZEROCOPY_ROOT" \
        --bind "$ZC_OUT" "$ZC_OUT" \
        -- /usr/bin/python3 -I -B ci/verify_zerocopy.py \
        --proofs-dir "$ZEROCOPY_ROOT/proofs" \
        --src-dir "$ZEROCOPY_ROOT/src" \
        --cli "$ANNEAL_TEST_CARGO_ANNEAL" \
        --capture "$ANNEAL_CAPTURE" \
        --sysroot "$ANNEAL_SYSROOT" \
        --lean "$ANNEAL_LEAN" \
        --prebuilt-dir "$ANNEAL_TEST_INSTALL_ROOT/share/anneal/prebuilt" \
        --artifacts-dir "$ZC_OUT/zerocopy-evidence" \
        --jobs "$ANNEAL_TEST_JOBS" \
        ${ZC_SHARD_ARGS[@]+"${ZC_SHARD_ARGS[@]}"}
    fi

    if (( DOGFOOD_RUN_SPEC )); then
      # Untrusted `tools/anneal-spec`: build `anneal-spec-lower` from its own
      # locked workspace, then verify its `zerocopy` units and the mutated-spec
      # and mismatched-signature negative controls against the workspace-staged
      # toolchain (`stage_ws_toolchain_root`). `tools/` may contain proc-macro
      # crates, so the build runs in a fresh sandbox that sees only the
      # read-only checkout, the toolchain, the vendored sources, and its own
      # Cargo home and target directory. Its lockfile pins a subset of
      # `Cargo.lock`, so the vendored sources cover it offline.
      # `apply_bundle_env` has pointed `RUSTC` into the workspace-staged
      # bundle, which this sandbox does not mount, so the build names the
      # image's build toolchain explicitly.
      SPEC_TARGET="${SCRATCH_ROOT}/anneal-spec-target"
      SPEC_CARGO_HOME="${SCRATCH_ROOT}/anneal-spec-cargo-home"
      SPEC_OUT="${SCRATCH_ROOT}/anneal-spec-run"
      rm -rf "$SPEC_TARGET" "$SPEC_CARGO_HOME" "$SPEC_OUT"
      mkdir -p "$SPEC_TARGET" "$SPEC_CARGO_HOME" "$SPEC_OUT"
      SPEC_RUSTC=/opt/anneal-nix/build-rustc
      SPEC_CARGO=/opt/anneal-nix/rust-toolchain/bin/cargo
      if [[ ! -d /opt/anneal-cargo-vendor || ! -x "$SPEC_RUSTC" \
          || ! -x "$SPEC_CARGO" ]]; then
        echo "error: building tools/anneal-spec requires /opt/anneal-cargo-vendor," \
          "$SPEC_RUSTC, and $SPEC_CARGO" >&2
        exit 1
      fi
      cp "$ANNEAL_CARGO_HOME/config.toml" "$SPEC_CARGO_HOME/config.toml"
      bwrap --unshare-all --die-with-parent --new-session \
        --clearenv --cap-drop ALL --tmpfs / --dev /dev --proc /proc \
        --tmpfs /tmp --dir /tmp/home --chdir "$PWD/tools/anneal-spec" \
        --setenv HOME /tmp/home --setenv TMPDIR /tmp \
        --setenv PATH /usr/bin:/bin \
        --setenv CARGO_HOME /cargo-home --setenv CARGO_TARGET_DIR /target \
        --setenv CARGO_NET_OFFLINE true \
        --setenv RUSTC "$SPEC_RUSTC" \
        --ro-bind /usr /usr \
        --ro-bind-try /bin /bin --ro-bind-try /lib /lib \
        --ro-bind-try /lib64 /lib64 --ro-bind-try /etc /etc \
        --ro-bind-try /nix /nix \
        --ro-bind /opt/anneal-nix /opt/anneal-nix \
        --ro-bind /opt/anneal-cargo-vendor /opt/anneal-cargo-vendor \
        --ro-bind "$REPO_ROOT" "$REPO_ROOT" \
        --bind "$SPEC_CARGO_HOME" /cargo-home \
        --bind "$SPEC_TARGET" /target \
        -- "$SPEC_CARGO" build --locked --offline -p anneal-spec-lower
      bwrap --unshare-all --die-with-parent --new-session \
        --clearenv --cap-drop ALL --tmpfs / --dev /dev --proc /proc \
        --tmpfs /tmp --dir /tmp/home --chdir "$PWD" \
        --setenv HOME /tmp/home --setenv TMPDIR /tmp \
        --setenv PATH /usr/bin:/bin \
        --setenv LD_LIBRARY_PATH "$ANNEAL_SYSROOT/lib" \
        --ro-bind /usr /usr \
        --ro-bind-try /bin /bin --ro-bind-try /lib /lib \
        --ro-bind-try /lib64 /lib64 --ro-bind-try /etc /etc \
        --ro-bind-try /nix/store /nix/store \
        --ro-bind "$REPO_ROOT" "$REPO_ROOT" \
        --ro-bind "$ANNEAL_TEST_INSTALL_ROOT" "$ANNEAL_TEST_INSTALL_ROOT" \
        --ro-bind "$ANNEAL_TEST_TOOLS_ROOT" "$ANNEAL_TEST_TOOLS_ROOT" \
        --ro-bind "$SPEC_TARGET" "$SPEC_TARGET" \
        --ro-bind-try /opt/zerocopy-dogfood /opt/zerocopy-dogfood \
        --ro-bind "$ZEROCOPY_ROOT" "$ZEROCOPY_ROOT" \
        --setenv ANNEAL_ZEROCOPY_ROOT "$ZEROCOPY_ROOT" \
        --bind "$SPEC_OUT" "$SPEC_OUT" \
        -- /usr/bin/python3 -I -B ci/verify_anneal_spec_zerocopy.py \
        --zerocopy-proofs-dir "$ZEROCOPY_ROOT/proofs" \
        --src-dir "$ZEROCOPY_ROOT/src" \
        --cli "$ANNEAL_TEST_CARGO_ANNEAL" \
        --capture "$ANNEAL_CAPTURE" \
        --sysroot "$ANNEAL_SYSROOT" \
        --lean "$ANNEAL_LEAN" \
        --prebuilt-dir "$ANNEAL_TEST_INSTALL_ROOT/share/anneal/prebuilt" \
        --lower "$SPEC_TARGET/debug/anneal-spec-lower" \
        --artifacts-dir "$SPEC_OUT/evidence" \
        --jobs "$ANNEAL_TEST_JOBS"
      rm -rf "$SPEC_TARGET" "$SPEC_CARGO_HOME"
    fi
    ;;

  *)
    echo "error: unknown mode: $MODE" >&2
    exit 2
    ;;
esac
