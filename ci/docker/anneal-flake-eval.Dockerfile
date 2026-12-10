# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

# Minimal single-user Nix OCI image for `anneal-flake-eval`. Pre-populates
# `/nix` and `/opt/nix-cache` with the pinned `nixpkgs` flake evaluation cache
# while omitting the realized Lean/Rust toolchains, vendored Cargo crates,
# Starnix sources, `zerocopy` dogfood checkout, and CI/site tools to cut OCI
# pull latency and keep `/nix` out of the `anneal-tc` runtime image.

FROM docker.io/library/ubuntu:24.04@sha256:9a04f13b3f80ef056361e30868593b1cfd2279fe19e4081cb93a90bf56819d6a

SHELL ["/bin/bash", "-euo", "pipefail", "-c"]

ENV PATH="/nix/var/nix/profiles/default/bin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin" \
    NIX_CONFIG="experimental-features = nix-command flakes"

RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    bubblewrap \
    ca-certificates \
    curl \
    xz-utils \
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

COPY flake.nix /tmp/anneal-seed/anneal/flake.nix
COPY flake.lock /tmp/anneal-seed/anneal/flake.lock
COPY Cargo.lock /tmp/anneal-seed/anneal/Cargo.lock
COPY trusted/rustc-capture/Cargo.toml /tmp/anneal-seed/anneal/trusted/rustc-capture/Cargo.toml
COPY trusted/lean/lean-toolchain /tmp/anneal-seed/anneal/trusted/lean/lean-toolchain
COPY trusted/lean/foundation-lock.json /tmp/anneal-seed/anneal/trusted/lean/foundation-lock.json

RUN mkdir -p /opt/nix-cache \
      /tmp/anneal-seed/anneal/ci \
      /tmp/anneal-seed/anneal/correspondence \
      /tmp/anneal-seed/anneal/theory \
      /tmp/anneal-seed/anneal/trusted/audit/TrustedBoundary \
      /tmp/anneal-seed/anneal/trusted/cargo-anneal/src \
      /tmp/anneal-seed/anneal/trusted/correspondence \
      /tmp/anneal-seed/anneal/trusted/rustc-capture/src \
      /tmp/anneal-seed/anneal/vendor/lean-miri \
      /tmp/anneal-seed/anneal/vendor/minirust; \
    touch /tmp/anneal-seed/anneal/ci/pack_omnibus_archive.sh \
      /tmp/anneal-seed/anneal/ci/prebuild_bundled_oleans.py \
      /tmp/anneal-seed/anneal/ci/render_correspondence_provenance.py \
      /tmp/anneal-seed/anneal/trusted/audit/SpecPreflight.lean \
      /tmp/anneal-seed/anneal/trusted/audit/TrustedBoundary.lean \
      /tmp/anneal-seed/anneal/trusted/audit/library-lock.json \
      /tmp/anneal-seed/anneal/trusted/cargo-anneal/src/trusted_bundle.rs \
      /tmp/anneal-seed/anneal/trusted/rustc-capture/src/lib.rs \
      /tmp/anneal-seed/anneal/trusted/rustc-capture/src/main.rs \
      /tmp/anneal-seed/anneal/vendor/lean-miri/UPSTREAM_PIN.json \
      /tmp/anneal-seed/anneal/vendor/minirust/UPSTREAM_PIN.json; \
    export XDG_CACHE_HOME=/opt/nix-cache HOME=/root; \
    for output in packages devShells; do \
      nix eval --json "path:/tmp/anneal-seed/anneal#$output" \
        --apply 'builtins.mapAttrs (_: builtins.mapAttrs (_: pkg: pkg.drvPath))' >/dev/null || exit 1; \
      nix eval --offline --json "path:/tmp/anneal-seed/anneal#$output" \
        --apply 'builtins.mapAttrs (_: builtins.mapAttrs (_: pkg: pkg.drvPath))' >/dev/null || exit 1; \
    done; \
    rm -rf /tmp/anneal-seed; \
    chmod -R a+rX /nix /opt/nix-cache
