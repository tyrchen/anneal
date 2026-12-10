# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

# Multi-stage lightweight Lean + minimal stable Rust OCI image for
# `anneal-audit`. Bakes read-only vendored Cargo crates at
# `/opt/anneal-cargo-vendor` (like `anneal-tc`) so `anneal-audit` never mounts
# a writable, publishable Cargo cache alongside unsandboxed Pass 1 `theory/`
# elaboration, while stripping `/nix` and omitting the nightly Rust sysroot,
# Starnix sources, `zerocopy` dogfood checkout, and site/CI tools to cut OCI
# pull latency.

FROM docker.io/library/ubuntu:24.04@sha256:9a04f13b3f80ef056361e30868593b1cfd2279fe19e4081cb93a90bf56819d6a AS builder

SHELL ["/bin/bash", "-euo", "pipefail", "-c"]

ARG PIN_RUST_TOOLCHAINS__STABLE

ENV CARGO_NET_RETRY=10 \
    RUSTUP_MAX_RETRIES=10 \
    RUSTUP_HOME=/usr/local/rustup \
    CARGO_HOME=/usr/local/cargo \
    CARGO_TERM_COLOR=always \
    PATH="/usr/local/cargo/bin:/usr/local/bin:/nix/var/nix/profiles/default/bin:/usr/sbin:/usr/bin:/sbin:/bin" \
    NIX_CONFIG="experimental-features = nix-command flakes"

RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    build-essential \
    ca-certificates \
    curl \
    pkg-config \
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
    rm -rf /tmp/dl

RUN curl -fsSL --retry 3 -o /tmp/rustup-init \
      "https://static.rust-lang.org/rustup/archive/1.29.3/x86_64-unknown-linux-gnu/rustup-init" && \
    echo "b1c8cb14e30889e7e2999e6b69e62d9e9b9ffc0f4df8180564d306d9680e6c55  /tmp/rustup-init" | sha256sum --check --strict - && \
    chmod 0755 /tmp/rustup-init && \
    /tmp/rustup-init -y --default-toolchain "${PIN_RUST_TOOLCHAINS__STABLE}" --profile minimal --no-modify-path && \
    rm -f /tmp/rustup-init && \
    rm -rf /usr/local/cargo/registry /usr/local/cargo/git \
      /usr/local/rustup/downloads /usr/local/rustup/tmp \
      /usr/local/rustup/toolchains/*/share/doc /usr/local/rustup/toolchains/*/share/man && \
    chmod -R a+rX /usr/local/rustup /usr/local/cargo

COPY flake.nix /tmp/anneal-seed/anneal/flake.nix
COPY flake.lock /tmp/anneal-seed/anneal/flake.lock
COPY trusted/lean/lean-toolchain /tmp/anneal-seed/anneal/trusted/lean/lean-toolchain
COPY trusted/lean/foundation-lock.json /tmp/anneal-seed/anneal/trusted/lean/foundation-lock.json

RUN mkdir -p /opt/anneal-nix/lean-toolchain /opt/anneal-nix/runtime-libs && \
    export HOME=/root && \
    nix build --no-link --print-out-paths \
      "path:/tmp/anneal-seed/anneal#lean-toolchain" \
      > /tmp/lean-out && \
    ZLIB_PATH="$(nix eval --raw --impure --expr '(builtins.getFlake "path:/tmp/anneal-seed/anneal").inputs.nixpkgs.legacyPackages.x86_64-linux.zlib.outPath')" && \
    GCC_LIB_PATH="$(nix eval --raw --impure --expr '(builtins.getFlake "path:/tmp/anneal-seed/anneal").inputs.nixpkgs.legacyPackages.x86_64-linux.stdenv.cc.cc.lib.outPath')" && \
    nix build --no-link "$ZLIB_PATH" "$GCC_LIB_PATH" && \
    cp -L "$ZLIB_PATH/lib/libz.so.1" /opt/anneal-nix/runtime-libs/libz.so.1 && \
    cp -L "$GCC_LIB_PATH/lib/libgcc_s.so.1" /opt/anneal-nix/runtime-libs/libgcc_s.so.1 && \
    cp -a "$(cat /tmp/lean-out)/." /opt/anneal-nix/lean-toolchain/ && \
    chmod -R u+w /opt/anneal-nix/lean-toolchain && \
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
      /opt/anneal-nix/lean-toolchain/src/lean/Leanc.lean && \
    find /opt/anneal-nix/lean-toolchain/lib/lean/Lean -name '*.ilean' -delete && \
    rm -rf /tmp/anneal-seed /tmp/*-out /root/.cache && \
    chmod -R a+rX /opt/anneal-nix

COPY Cargo.toml /tmp/anneal-cargo-seed/Cargo.toml
COPY Cargo.lock /tmp/anneal-cargo-seed/Cargo.lock
COPY trusted/anneal-tcb-verify/Cargo.toml /tmp/anneal-cargo-seed/trusted/anneal-tcb-verify/Cargo.toml
COPY trusted/audit/Cargo.toml /tmp/anneal-cargo-seed/trusted/audit/Cargo.toml
COPY trusted/cargo-anneal/Cargo.toml /tmp/anneal-cargo-seed/trusted/cargo-anneal/Cargo.toml
COPY trusted/core-verified/Cargo.toml /tmp/anneal-cargo-seed/trusted/core-verified/Cargo.toml
COPY trusted/mir-ir/Cargo.toml /tmp/anneal-cargo-seed/trusted/mir-ir/Cargo.toml
COPY trusted/rustc-capture/Cargo.toml /tmp/anneal-cargo-seed/trusted/rustc-capture/Cargo.toml
COPY tests/testkit/Cargo.toml /tmp/anneal-cargo-seed/tests/testkit/Cargo.toml
COPY tests/audit/Cargo.toml /tmp/anneal-cargo-seed/tests/audit/Cargo.toml
COPY tests/cargo-anneal/Cargo.toml /tmp/anneal-cargo-seed/tests/cargo-anneal/Cargo.toml
COPY tests/differential/Cargo.toml /tmp/anneal-cargo-seed/tests/differential/Cargo.toml
COPY tests/rustc-capture/Cargo.toml /tmp/anneal-cargo-seed/tests/rustc-capture/Cargo.toml
COPY tests/itree_diff/Cargo.toml /tmp/anneal-cargo-seed/tests/itree_diff/Cargo.toml

RUN mkdir -p /opt/anneal-cargo-vendor /tmp/vendor-cargo-home \
      /tmp/anneal-cargo-seed/trusted/anneal-tcb-verify/src \
      /tmp/anneal-cargo-seed/trusted/audit/src \
      /tmp/anneal-cargo-seed/trusted/cargo-anneal/examples \
      /tmp/anneal-cargo-seed/trusted/cargo-anneal/src \
      /tmp/anneal-cargo-seed/trusted/core-verified/src \
      /tmp/anneal-cargo-seed/trusted/mir-ir/src \
      /tmp/anneal-cargo-seed/trusted/rustc-capture/src \
      /tmp/anneal-cargo-seed/tests/testkit/src \
      /tmp/anneal-cargo-seed/tests/audit/src/bin \
      /tmp/anneal-cargo-seed/tests/cargo-anneal/src/bin \
      /tmp/anneal-cargo-seed/tests/differential/src/bin \
      /tmp/anneal-cargo-seed/tests/rustc-capture/src/bin \
      /tmp/anneal-cargo-seed/tests/itree_diff/src/bin && \
    touch /tmp/anneal-cargo-seed/trusted/anneal-tcb-verify/src/lib.rs \
      /tmp/anneal-cargo-seed/trusted/anneal-tcb-verify/src/main.rs \
      /tmp/anneal-cargo-seed/trusted/audit/src/lib.rs \
      /tmp/anneal-cargo-seed/trusted/audit/src/main.rs \
      /tmp/anneal-cargo-seed/trusted/cargo-anneal/examples/regenerate_bundle.rs \
      /tmp/anneal-cargo-seed/trusted/cargo-anneal/src/lib.rs \
      /tmp/anneal-cargo-seed/trusted/cargo-anneal/src/main.rs \
      /tmp/anneal-cargo-seed/trusted/core-verified/src/lib.rs \
      /tmp/anneal-cargo-seed/trusted/mir-ir/src/lib.rs \
      /tmp/anneal-cargo-seed/trusted/rustc-capture/src/lib.rs \
      /tmp/anneal-cargo-seed/trusted/rustc-capture/src/main.rs \
      /tmp/anneal-cargo-seed/tests/testkit/src/lib.rs \
      /tmp/anneal-cargo-seed/tests/audit/src/bin/anneal-audit-test-bin.rs \
      /tmp/anneal-cargo-seed/tests/cargo-anneal/src/bin/cargo-anneal-test-bin.rs \
      /tmp/anneal-cargo-seed/tests/differential/src/lib.rs \
      /tmp/anneal-cargo-seed/tests/differential/src/bin/anneal-diff.rs \
      /tmp/anneal-cargo-seed/tests/differential/src/bin/anneal-diff-capture-test-bin.rs \
      /tmp/anneal-cargo-seed/tests/rustc-capture/src/bin/anneal-rustc-capture-test-bin.rs \
      /tmp/anneal-cargo-seed/tests/itree_diff/src/lib.rs \
      /tmp/anneal-cargo-seed/tests/itree_diff/src/bin/itree_diff.rs && \
    CARGO_HOME=/tmp/vendor-cargo-home cargo vendor --locked --versioned-dirs \
      --manifest-path /tmp/anneal-cargo-seed/Cargo.toml \
      /opt/anneal-cargo-vendor >/dev/null && \
    rm -rf /tmp/anneal-cargo-seed /tmp/vendor-cargo-home /root/.cargo && \
    chmod -R a+rX /opt/anneal-cargo-vendor

FROM docker.io/library/ubuntu:24.04@sha256:9a04f13b3f80ef056361e30868593b1cfd2279fe19e4081cb93a90bf56819d6a

SHELL ["/bin/bash", "-euo", "pipefail", "-c"]

ENV CARGO_NET_RETRY=10 \
    RUSTUP_MAX_RETRIES=10 \
    RUSTUP_HOME=/usr/local/rustup \
    CARGO_HOME=/usr/local/cargo \
    CARGO_TERM_COLOR=always \
    PATH="/usr/local/cargo/bin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"

RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    bubblewrap \
    build-essential \
    ca-certificates \
    curl \
    pkg-config \
    python3 \
    xz-utils \
    zlib1g \
    && rm -rf /var/lib/apt/lists/* \
    && python3 -m compileall -f -q --invalidation-mode=checked-hash /usr/lib/python3.12 /usr/lib/python3

COPY --from=builder /opt/anneal-nix /opt/anneal-nix
COPY --from=builder /opt/anneal-cargo-vendor /opt/anneal-cargo-vendor
COPY --from=builder /usr/local/rustup /usr/local/rustup
COPY --from=builder /usr/local/cargo /usr/local/cargo

RUN /opt/anneal-nix/lean-toolchain/bin/lean --version >/dev/null && \
    cargo --version >/dev/null && \
    bwrap --version >/dev/null && \
    test -f /opt/anneal-nix/runtime-libs/libz.so.1 && \
    test -f /opt/anneal-nix/runtime-libs/libgcc_s.so.1 && \
    test ! -e /nix
