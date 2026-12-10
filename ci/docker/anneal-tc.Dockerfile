# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

# Multi-stage toolchain OCI image for `anneal-ws-meta`, `anneal-ws-test`,
# `anneal-installed-smoke`, and `anneal-dogfood-full`.
#
# Stage 1 (`builder`) uses pinned Nix (`flake.nix` + `flake.lock`) to realize
# and hash-verify `lean-toolchain` (against `trusted/lean/foundation-lock.json`)
# and `rust-toolchain` (against `flake.nix`'s `rustSha256`), vendor Cargo
# crates offline, and fetch the pinned Starnix and trimmed `zerocopy` dogfood
# sources. It then prunes the same unused Lean/Rust payloads excluded by
# `ci/pack_omnibus_archive.sh` (keeping `bin/miri`, `bin/cargo-miri`, and
# `lib/rustlib/src` for `ws-test`, and keeping all four `library-lock.json`
# `Init`/`Std` trees untouched) and deduplicates byte-identical
# `libLLVM`/`librustc_driver` copies in target `rustlib`.
#
# Stage 2 copies only the trimmed runtime directories onto the pinned Ubuntu
# 24.04 base, dropping `/nix` (and its build-time `stdenv`/`nixpkgs`/archive
# store closure), `/opt/nix-cache`, `release-check-python`, and unused CI/site
# binaries (`action-validator`, `yq`, `zola`). `anneal-flake-eval` runs on its
# own dedicated minimal `anneal-flake-eval` image.

FROM docker.io/library/ubuntu:24.04@sha256:9a04f13b3f80ef056361e30868593b1cfd2279fe19e4081cb93a90bf56819d6a AS builder

SHELL ["/bin/bash", "-euo", "pipefail", "-c"]

ENV PATH="/nix/var/nix/profiles/default/bin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin" \
    NIX_CONFIG="experimental-features = nix-command flakes"

RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates \
    curl \
    python3 \
    xz-utils \
    zlib1g \
    && rm -rf /var/lib/apt/lists/*

RUN mkdir -p /tmp/dl && \
    curl -fsSL --retry 3 -o /tmp/dl/nix.tar.xz \
      "https://releases.nixos.org/nix/nix-2.26.3/nix-2.26.3-x86_64-linux.tar.xz" && \
    echo "d378a057253fb98f05c3e7c431c1852cca6afae3376f5853a9fcb7ae423a05ad  /tmp/dl/nix.tar.xz" | sha256sum --check --strict - && \
    mkdir -p /tmp/dl/nix-unpack && \
    tar -xJf /tmp/dl/nix.tar.xz -C /tmp/dl/nix-unpack --strip-components=1 && \
    mkdir -p /etc/nix && \
    mkdir -m 0755 -p /nix && \
    printf 'sandbox = false\nexperimental-features = nix-command flakes\nbuild-users-group =\n' > /etc/nix/nix.conf && \
    USER=root HOME=/root /tmp/dl/nix-unpack/install --no-daemon --no-modify-profile && \
    ln -snf "$(readlink -f /root/.nix-profile)" /nix/var/nix/profiles/default && \
    curl -fsSL --retry 3 -o /tmp/dl/nextest.tar.gz "https://get.nexte.st/0.9.152/linux" && \
    echo "d039b43c3e0958441b6ad0a39c8884d018b3d2e8fb9928f209074b1100b5e17a  /tmp/dl/nextest.tar.gz" | sha256sum --check --strict - && \
    tar -xzf /tmp/dl/nextest.tar.gz -C /usr/local/bin cargo-nextest && \
    chmod 0755 /usr/local/bin/cargo-nextest && \
    rm -rf /tmp/dl

COPY flake.nix /tmp/anneal-seed/anneal/flake.nix
COPY flake.lock /tmp/anneal-seed/anneal/flake.lock
COPY Cargo.toml /tmp/anneal-seed/anneal/Cargo.toml
COPY Cargo.lock /tmp/anneal-seed/anneal/Cargo.lock
COPY trusted/anneal-tcb-verify/Cargo.toml /tmp/anneal-seed/anneal/trusted/anneal-tcb-verify/Cargo.toml
COPY trusted/audit/Cargo.toml /tmp/anneal-seed/anneal/trusted/audit/Cargo.toml
COPY trusted/cargo-anneal/Cargo.toml /tmp/anneal-seed/anneal/trusted/cargo-anneal/Cargo.toml
COPY trusted/core-verified/Cargo.toml /tmp/anneal-seed/anneal/trusted/core-verified/Cargo.toml
COPY trusted/mir-ir/Cargo.toml /tmp/anneal-seed/anneal/trusted/mir-ir/Cargo.toml
COPY trusted/rustc-capture/Cargo.toml /tmp/anneal-seed/anneal/trusted/rustc-capture/Cargo.toml
COPY tests/testkit/Cargo.toml /tmp/anneal-seed/anneal/tests/testkit/Cargo.toml
COPY tests/audit/Cargo.toml /tmp/anneal-seed/anneal/tests/audit/Cargo.toml
COPY tests/cargo-anneal/Cargo.toml /tmp/anneal-seed/anneal/tests/cargo-anneal/Cargo.toml
COPY tests/differential/Cargo.toml /tmp/anneal-seed/anneal/tests/differential/Cargo.toml
COPY tests/rustc-capture/Cargo.toml /tmp/anneal-seed/anneal/tests/rustc-capture/Cargo.toml
COPY tests/itree_diff/Cargo.toml /tmp/anneal-seed/anneal/tests/itree_diff/Cargo.toml
COPY trusted/lean/lean-toolchain /tmp/anneal-seed/anneal/trusted/lean/lean-toolchain
COPY trusted/lean/foundation-lock.json /tmp/anneal-seed/anneal/trusted/lean/foundation-lock.json
COPY ci/verify_starnix_e2e.py /tmp/anneal-seed/anneal/ci/verify_starnix_e2e.py
COPY tests/cargo-anneal/tests/fixtures/starnix/source.json /tmp/anneal-seed/anneal/tests/cargo-anneal/tests/fixtures/starnix/source.json

RUN mkdir -p /opt/anneal-nix/lean-toolchain /opt/anneal-nix/rust-toolchain \
      /opt/anneal-nix/runtime-libs /opt/anneal-cargo-vendor /opt/starnix-ebpf-src \
      /tmp/anneal-seed/anneal/ci \
      /tmp/anneal-seed/anneal/correspondence \
      /tmp/anneal-seed/anneal/theory \
      /tmp/anneal-seed/anneal/trusted/anneal-tcb-verify/src \
      /tmp/anneal-seed/anneal/trusted/audit/TrustedBoundary \
      /tmp/anneal-seed/anneal/trusted/audit/src \
      /tmp/anneal-seed/anneal/trusted/cargo-anneal/examples \
      /tmp/anneal-seed/anneal/trusted/cargo-anneal/src \
      /tmp/anneal-seed/anneal/trusted/core-verified/src \
      /tmp/anneal-seed/anneal/trusted/mir-ir/src \
      /tmp/anneal-seed/anneal/trusted/correspondence \
      /tmp/anneal-seed/anneal/trusted/rustc-capture/src \
      /tmp/anneal-seed/anneal/vendor/lean-miri \
      /tmp/anneal-seed/anneal/vendor/minirust \
      /tmp/anneal-seed/anneal/tests/testkit/src \
      /tmp/anneal-seed/anneal/tests/audit/src/bin \
      /tmp/anneal-seed/anneal/tests/cargo-anneal/src/bin \
      /tmp/anneal-seed/anneal/tests/differential/src/bin \
      /tmp/anneal-seed/anneal/tests/rustc-capture/src/bin \
      /tmp/anneal-seed/anneal/tests/itree_diff/src/bin; \
    touch /tmp/anneal-seed/anneal/ci/pack_omnibus_archive.sh \
      /tmp/anneal-seed/anneal/ci/prebuild_bundled_oleans.py \
      /tmp/anneal-seed/anneal/ci/render_correspondence_provenance.py \
      /tmp/anneal-seed/anneal/trusted/audit/SpecPreflight.lean \
      /tmp/anneal-seed/anneal/trusted/audit/TrustedBoundary.lean \
      /tmp/anneal-seed/anneal/trusted/audit/library-lock.json \
      /tmp/anneal-seed/anneal/trusted/anneal-tcb-verify/src/lib.rs \
      /tmp/anneal-seed/anneal/trusted/anneal-tcb-verify/src/main.rs \
      /tmp/anneal-seed/anneal/trusted/audit/src/lib.rs \
      /tmp/anneal-seed/anneal/trusted/audit/src/main.rs \
      /tmp/anneal-seed/anneal/trusted/cargo-anneal/examples/regenerate_bundle.rs \
      /tmp/anneal-seed/anneal/trusted/cargo-anneal/src/lib.rs \
      /tmp/anneal-seed/anneal/trusted/cargo-anneal/src/main.rs \
      /tmp/anneal-seed/anneal/trusted/cargo-anneal/src/trusted_bundle.rs \
      /tmp/anneal-seed/anneal/trusted/core-verified/src/lib.rs \
      /tmp/anneal-seed/anneal/trusted/mir-ir/src/lib.rs \
      /tmp/anneal-seed/anneal/trusted/rustc-capture/src/lib.rs \
      /tmp/anneal-seed/anneal/trusted/rustc-capture/src/main.rs \
      /tmp/anneal-seed/anneal/tests/testkit/src/lib.rs \
      /tmp/anneal-seed/anneal/tests/audit/src/bin/anneal-audit-test-bin.rs \
      /tmp/anneal-seed/anneal/tests/cargo-anneal/src/bin/cargo-anneal-test-bin.rs \
      /tmp/anneal-seed/anneal/tests/differential/src/lib.rs \
      /tmp/anneal-seed/anneal/tests/differential/src/bin/anneal-diff.rs \
      /tmp/anneal-seed/anneal/tests/differential/src/bin/anneal-diff-capture-test-bin.rs \
      /tmp/anneal-seed/anneal/tests/rustc-capture/src/bin/anneal-rustc-capture-test-bin.rs \
      /tmp/anneal-seed/anneal/tests/itree_diff/src/lib.rs \
      /tmp/anneal-seed/anneal/tests/itree_diff/src/bin/itree_diff.rs \
      /tmp/anneal-seed/anneal/vendor/lean-miri/UPSTREAM_PIN.json \
      /tmp/anneal-seed/anneal/vendor/minirust/UPSTREAM_PIN.json; \
    export HOME=/root; \
    nix build --no-link --print-out-paths \
      "path:/tmp/anneal-seed/anneal#lean-toolchain" \
      > /tmp/lean-out; \
    nix build --no-link --print-out-paths \
      "path:/tmp/anneal-seed/anneal#rust-toolchain" \
      > /tmp/rust-out; \
    ZLIB_PATH="$(nix eval --raw --impure --expr '(builtins.getFlake "path:/tmp/anneal-seed/anneal").inputs.nixpkgs.legacyPackages.x86_64-linux.zlib.outPath')"; \
    GCC_LIB_PATH="$(nix eval --raw --impure --expr '(builtins.getFlake "path:/tmp/anneal-seed/anneal").inputs.nixpkgs.legacyPackages.x86_64-linux.stdenv.cc.cc.lib.outPath')"; \
    nix build --no-link "$ZLIB_PATH" "$GCC_LIB_PATH"; \
    cp -L "$ZLIB_PATH/lib/libz.so.1" /opt/anneal-nix/runtime-libs/libz.so.1; \
    cp -L "$GCC_LIB_PATH/lib/libgcc_s.so.1" /opt/anneal-nix/runtime-libs/libgcc_s.so.1; \
    cp -a "$(cat /tmp/lean-out)/." /opt/anneal-nix/lean-toolchain/; \
    cp -a "$(cat /tmp/rust-out)/." /opt/anneal-nix/rust-toolchain/; \
    chmod -R u+w /opt/anneal-nix/lean-toolchain /opt/anneal-nix/rust-toolchain; \
    rm -rf \
      /opt/anneal-nix/lean-toolchain/include \
      /opt/anneal-nix/lean-toolchain/bin/lake \
      /opt/anneal-nix/lean-toolchain/bin/leanchecker* \
      /opt/anneal-nix/lean-toolchain/bin/clang* \
      /opt/anneal-nix/lean-toolchain/bin/ld.lld \
      /opt/anneal-nix/lean-toolchain/bin/lld* \
      /opt/anneal-nix/lean-toolchain/bin/llvm-* \
      /opt/anneal-nix/lean-toolchain/bin/leanc \
      /opt/anneal-nix/lean-toolchain/bin/leanir \
      /opt/anneal-nix/lean-toolchain/bin/leantar \
      /opt/anneal-nix/lean-toolchain/bin/cadical \
      /opt/anneal-nix/lean-toolchain/bin/leanmake \
      /opt/anneal-nix/lean-toolchain/lib/clang \
      /opt/anneal-nix/lean-toolchain/lib/libLLVM* \
      /opt/anneal-nix/lean-toolchain/lib/libclang* \
      /opt/anneal-nix/lean-toolchain/lib/*.a \
      /opt/anneal-nix/lean-toolchain/lib/lean/*.a \
      /opt/anneal-nix/lean-toolchain/lib/lean/Init.ilean \
      /opt/anneal-nix/lean-toolchain/lib/lean/Std.ilean \
      /opt/anneal-nix/lean-toolchain/lib/lean/Lean.ilean \
      /opt/anneal-nix/lean-toolchain/lib/lean/Lake \
      /opt/anneal-nix/lean-toolchain/lib/lean/Lake.* \
      /opt/anneal-nix/lean-toolchain/lib/lean/LakeMain.* \
      /opt/anneal-nix/lean-toolchain/lib/lean/LeanIR \
      /opt/anneal-nix/lean-toolchain/lib/lean/LeanIR.* \
      /opt/anneal-nix/lean-toolchain/lib/lean/LeanChecker* \
      /opt/anneal-nix/lean-toolchain/lib/lean/Leanc* \
      /opt/anneal-nix/lean-toolchain/src/lean/lake \
      /opt/anneal-nix/lean-toolchain/src/lean/Lean \
      /opt/anneal-nix/lean-toolchain/src/lean/Lean.lean \
      /opt/anneal-nix/lean-toolchain/src/lean/Std.lean \
      /opt/anneal-nix/lean-toolchain/src/lean/LeanChecker.lean \
      /opt/anneal-nix/lean-toolchain/src/lean/LeanExport \
      /opt/anneal-nix/lean-toolchain/src/lean/LeanExport.lean \
      /opt/anneal-nix/lean-toolchain/src/lean/LeanIR.lean \
      /opt/anneal-nix/lean-toolchain/src/lean/Leanc.lean; \
    find /opt/anneal-nix/lean-toolchain/lib/lean/Lean -name '*.ilean' -delete; \
    rm -rf \
      /opt/anneal-nix/rust-toolchain/share \
      /opt/anneal-nix/rust-toolchain/etc \
      /opt/anneal-nix/rust-toolchain/manifest.in \
      /opt/anneal-nix/rust-toolchain/libexec \
      /opt/anneal-nix/rust-toolchain/bin/rust-gdb* \
      /opt/anneal-nix/rust-toolchain/bin/rust-lldb \
      /opt/anneal-nix/rust-toolchain/lib/rustlib/rustc-src \
      /opt/anneal-nix/rust-toolchain/lib/rustlib/etc \
      /opt/anneal-nix/rust-toolchain/lib/rustlib/x86_64-unknown-linux-gnu/lib/librustc-*_rt.*.a \
      /opt/anneal-nix/rust-toolchain/lib/rustlib/x86_64-unknown-linux-gnu/bin/llc \
      /opt/anneal-nix/rust-toolchain/lib/rustlib/x86_64-unknown-linux-gnu/bin/llvm-* \
      /opt/anneal-nix/rust-toolchain/lib/rustlib/x86_64-unknown-linux-gnu/bin/opt \
      /opt/anneal-nix/rust-toolchain/lib/rustlib/x86_64-unknown-linux-gnu/bin/wasm-component-ld \
      /opt/anneal-nix/rust-toolchain/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-objcopy; \
    rust_target_lib="/opt/anneal-nix/rust-toolchain/lib/rustlib/x86_64-unknown-linux-gnu/lib"; \
    for prefix in libLLVM librustc_driver-; do \
      for lib_path in /opt/anneal-nix/rust-toolchain/lib/"$prefix"*; do \
        [[ -f "$lib_path" && ! -L "$lib_path" ]] || continue; \
        lib_name="$(basename "$lib_path")" || exit 1; \
        dup_path="$rust_target_lib/$lib_name"; \
        if [[ -f "$dup_path" && ! -L "$dup_path" ]] && cmp -s "$lib_path" "$dup_path"; then \
          ln -snf "../../../$lib_name" "$dup_path" || exit 1; \
        fi; \
      done; \
    done; \
    printf '%s\n' \
      '#!/usr/bin/env bash' \
      'export LD_LIBRARY_PATH="/opt/anneal-nix/rust-toolchain/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"' \
      'exec /opt/anneal-nix/rust-toolchain/bin/rustc --sysroot /opt/anneal-nix/rust-toolchain -Clinker-features=-lld "$@"' \
      > /opt/anneal-nix/build-rustc; \
    chmod 0755 /opt/anneal-nix/build-rustc; \
    RUSTC=/opt/anneal-nix/build-rustc /opt/anneal-nix/rust-toolchain/bin/cargo vendor --locked --versioned-dirs \
      --manifest-path /tmp/anneal-seed/anneal/Cargo.toml \
      /opt/anneal-cargo-vendor >/dev/null; \
    /usr/bin/python3 -I -B /tmp/anneal-seed/anneal/ci/verify_starnix_e2e.py \
      --fetch-only /opt/starnix-ebpf-src; \
    rm -rf /tmp/anneal-seed /tmp/*-out /root/.cargo; \
    chmod -R a+rX /opt/anneal-nix /opt/anneal-cargo-vendor /opt/starnix-ebpf-src

COPY ci/pins/zerocopy-dogfood.json /tmp/zerocopy-dogfood.json
COPY ci/scripts/fetch_zerocopy_dogfood.py /tmp/fetch_zerocopy_dogfood.py
RUN python3 -I -B /tmp/fetch_zerocopy_dogfood.py /tmp/zerocopy-dogfood.json /opt/zerocopy-dogfood && \
    rm -f /tmp/zerocopy-dogfood.json /tmp/fetch_zerocopy_dogfood.py && \
    chmod -R a+rX /opt/zerocopy-dogfood

FROM docker.io/library/ubuntu:24.04@sha256:9a04f13b3f80ef056361e30868593b1cfd2279fe19e4081cb93a90bf56819d6a

SHELL ["/bin/bash", "-euo", "pipefail", "-c"]

ENV PATH="/opt/anneal-nix/rust-toolchain/bin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin" \
    CARGO_TERM_COLOR=always

RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates \
    curl \
    xz-utils \
    zstd \
    jq \
    git \
    ripgrep \
    bubblewrap \
    python3 \
    build-essential \
    pkg-config \
    patchelf \
    zlib1g \
    && rm -rf /var/lib/apt/lists/*

COPY --from=builder /usr/local/bin/cargo-nextest /usr/local/bin/cargo-nextest
COPY --from=builder /opt/anneal-nix /opt/anneal-nix
COPY --from=builder /opt/anneal-cargo-vendor /opt/anneal-cargo-vendor
COPY --from=builder /opt/starnix-ebpf-src /opt/starnix-ebpf-src
COPY --from=builder /opt/zerocopy-dogfood /opt/zerocopy-dogfood

RUN /opt/anneal-nix/lean-toolchain/bin/lean --version >/dev/null; \
    /opt/anneal-nix/build-rustc --version >/dev/null; \
    CARGO_HOME=/tmp cargo --version >/dev/null; \
    cargo-nextest --version >/dev/null; \
    test -x /opt/anneal-nix/rust-toolchain/bin/miri; \
    test -x /opt/anneal-nix/rust-toolchain/bin/cargo-miri; \
    test -d /opt/anneal-nix/rust-toolchain/lib/rustlib/src; \
    test -f /opt/anneal-nix/runtime-libs/libz.so.1; \
    test -f /opt/anneal-nix/runtime-libs/libgcc_s.so.1; \
    for prefix in libLLVM librustc_driver-; do \
      found=0; \
      for entry in /opt/anneal-nix/rust-toolchain/lib/rustlib/x86_64-unknown-linux-gnu/lib/"$prefix"*; do \
        [[ -L "$entry" || -e "$entry" ]] || continue; \
        found=1; \
        test -f "$entry" || exit 1; \
      done; \
      test "$found" -eq 1 || exit 1; \
    done; \
    test ! -e /nix; \
    test -f /opt/zerocopy-dogfood/zerocopy/Cargo.toml; \
    test -f /opt/zerocopy-dogfood/zerocopy/src/lib.rs; \
    test -d /opt/zerocopy-dogfood/zerocopy/proofs; \
    test ! -e /opt/zerocopy-dogfood/zerocopy/vendor
