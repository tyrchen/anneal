#!/bin/sh
# Anneal multi-platform one-line installer (macOS Apple Silicon + Linux).
# - macOS ARM64 (Darwin arm64): downloads verified prebuilt CLI + slim 660 MiB toolchain
#   from https://github.com/tyrchen/anneal/releases
# - Linux (x86_64 / aarch64): builds cargo-anneal from source tag and guides upstream
#   `cargo anneal setup` for the pinned Linux toolchain.
set -eu

REPO="tyrchen/anneal"
DEFAULT_VERSION="v0.1.0-scan.12"
VERSION="${ANNEAL_VERSION:-$DEFAULT_VERSION}"
DEFAULT_TOOLCHAIN_VERSION="v0.1.0-scan.11"
TOOLCHAIN_VERSION="${ANNEAL_TOOLCHAIN_VERSION:-$DEFAULT_TOOLCHAIN_VERSION}"
BIN_DIR="${ANNEAL_BIN_DIR:-$HOME/.cargo/bin}"
TOOLCHAIN_SLUG="508df05c03b44c6e3be20f26cba2f6f63eded2232fe376fbfb3bc8dc1415fa15"
TOOLCHAIN_ROOT="$HOME/Library/Caches/anneal/toolchain"
SKIP_TOOLCHAIN="${ANNEAL_SKIP_TOOLCHAIN:-0}"
FORCE_TOOLCHAIN="${ANNEAL_FORCE_TOOLCHAIN:-0}"

say() {
  printf '%s\n' "$*"
}

err() {
  printf 'error: %s\n' "$*" >&2
  exit 1
}

need_cmd() {
  if ! command -v "$1" >/dev/null 2>&1; then
    err "required command not found: $1"
  fi
}

resolve_version() {
  if [ "$VERSION" = "latest" ]; then
    say "==> Resolving latest release tag from GitHub ..."
    VERSION="$(curl -fsSL "https://api.github.com/repos/$REPO/releases/latest" \
      | sed -n 's/.*"tag_name"[[:space:]]*:[[:space:]]*"\([^"]*\)".*/\1/p' \
      | head -n 1)"
    [ -n "$VERSION" ] || err "failed to resolve latest release tag from GitHub API"
  fi
}

install_macos_arm64() {
  need_cmd curl
  need_cmd tar
  need_cmd shasum
  resolve_version

  BASE_URL="https://github.com/$REPO/releases/download/$VERSION"
  TMP_DIR="$(mktemp -d)"
  trap 'rm -rf "$TMP_DIR"' EXIT

  # 1. Download & install cargo-anneal CLI binary (~6.7 MB)
  BIN_ARCHIVE="cargo-anneal-${VERSION}-aarch64-apple-darwin.tar.gz"
  say "==> Downloading $BIN_ARCHIVE ..."
  curl -fL --progress-bar "$BASE_URL/$BIN_ARCHIVE" -o "$TMP_DIR/$BIN_ARCHIVE"
  curl -fsSL "$BASE_URL/${BIN_ARCHIVE}.sha256" -o "$TMP_DIR/${BIN_ARCHIVE}.sha256"

  say "==> Verifying SHA-256 for $BIN_ARCHIVE ..."
  (cd "$TMP_DIR" && shasum -a 256 -c "${BIN_ARCHIVE}.sha256")

  mkdir -p "$BIN_DIR"
  tar -xzf "$TMP_DIR/$BIN_ARCHIVE" -C "$TMP_DIR"
  install -m 755 "$TMP_DIR/cargo-anneal" "$BIN_DIR/cargo-anneal.tmp"
  mv -f "$BIN_DIR/cargo-anneal.tmp" "$BIN_DIR/cargo-anneal"
  if command -v xattr >/dev/null 2>&1; then
    xattr -dr com.apple.quarantine "$BIN_DIR/cargo-anneal" 2>/dev/null || true
  fi
  say "    Installed: $BIN_DIR/cargo-anneal"

  # 2. Download & unpack slim prebuilt macOS ARM64 toolchain bundle (~660 MiB)
  if [ "$SKIP_TOOLCHAIN" = "1" ]; then
    say "==> Skipping toolchain bundle (ANNEAL_SKIP_TOOLCHAIN=1)."
  elif [ -x "$TOOLCHAIN_ROOT/$TOOLCHAIN_SLUG/lean/bin/lean" ] \
    && [ -x "$TOOLCHAIN_ROOT/$TOOLCHAIN_SLUG/bin/anneal-rustc-capture" ] \
    && [ "$FORCE_TOOLCHAIN" != "1" ]; then
    say "==> Prebuilt macOS ARM64 toolchain already installed at:"
    say "    $TOOLCHAIN_ROOT/$TOOLCHAIN_SLUG"
    say "    (Set ANNEAL_FORCE_TOOLCHAIN=1 to re-download.)"
  else
    if ! command -v zstd >/dev/null 2>&1; then
      err "zstd is required to unpack the toolchain bundle. Install it with: brew install zstd"
    fi
    TC_BASE_URL="https://github.com/$REPO/releases/download/$TOOLCHAIN_VERSION"
    TC_ARCHIVE="anneal-toolchain-${TOOLCHAIN_VERSION}-aarch64-apple-darwin.tar.zst"
    say "==> Downloading slim macOS ARM64 toolchain ($TC_ARCHIVE, ~660 MiB) ..."
    curl -fL --progress-bar "$TC_BASE_URL/$TC_ARCHIVE" -o "$TMP_DIR/$TC_ARCHIVE"
    curl -fsSL "$TC_BASE_URL/${TC_ARCHIVE}.sha256" -o "$TMP_DIR/${TC_ARCHIVE}.sha256"

    say "==> Verifying SHA-256 for $TC_ARCHIVE ..."
    (cd "$TMP_DIR" && shasum -a 256 -c "${TC_ARCHIVE}.sha256")

    say "==> Extracting toolchain to $TOOLCHAIN_ROOT ..."
    mkdir -p "$TOOLCHAIN_ROOT"
    rm -rf "$TOOLCHAIN_ROOT/$TOOLCHAIN_SLUG"
    zstd -dc "$TMP_DIR/$TC_ARCHIVE" | tar -xf - -C "$TOOLCHAIN_ROOT"
    if command -v xattr >/dev/null 2>&1; then
      xattr -dr com.apple.quarantine "$TOOLCHAIN_ROOT/$TOOLCHAIN_SLUG" 2>/dev/null || true
    fi
    say "    Installed toolchain: $TOOLCHAIN_ROOT/$TOOLCHAIN_SLUG"
  fi
}

install_linux() {
  ARCH="$1"
  need_cmd curl
  need_cmd cargo
  need_cmd git
  resolve_version

  say "==> Detected Linux ($ARCH)."
  say "==> Building cargo-anneal ($VERSION) from source via cargo install ..."
  cargo install \
    --git "https://github.com/$REPO.git" \
    --tag "$VERSION" \
    --locked \
    --force \
    cargo-anneal

  if [ "$SKIP_TOOLCHAIN" = "1" ]; then
    say "==> Skipping Linux toolchain setup (ANNEAL_SKIP_TOOLCHAIN=1)."
  else
    say "==> Bootstrapping pinned Linux Anneal toolchain via upstream 'cargo anneal setup' ..."
    if [ "$ARCH" = "x86_64" ]; then
      "$BIN_DIR/cargo-anneal" anneal setup || {
        say "warning: 'cargo anneal setup' did not complete automatically."
        say "         Run 'cargo anneal setup' manually to install the pinned Linux toolchain."
      }
    else
      say "Note: upstream prebuilt Linux bundles target x86_64; on Linux $ARCH,"
      say "      build the Lean + capture toolchain from https://github.com/$REPO or run in an x86_64 container."
    fi
  fi
}

OS="$(uname -s)"
ARCH="$(uname -m)"

case "${OS}:${ARCH}" in
  Darwin:arm64)
    install_macos_arm64
    ;;
  Linux:x86_64|Linux:aarch64)
    install_linux "$ARCH"
    ;;
  Darwin:x86_64)
    err "Intel macOS (Darwin x86_64) prebuilt bundles are not shipped. Use Apple Silicon (arm64) or Linux x86_64."
    ;;
  *)
    err "unsupported platform: $OS $ARCH. Supported: macOS Apple Silicon (Darwin arm64), Linux (x86_64 / aarch64)."
    ;;
esac

say ""
say "======================================================================"
say "Anneal ($VERSION) installed successfully!"
say "======================================================================"
case ":$PATH:" in
  *":$BIN_DIR:"*) ;;
  *)
    say "Note: add $BIN_DIR to your PATH:"
    say "  export PATH=\"$BIN_DIR:\$PATH\""
    ;;
esac
say ""
say "Quick Start:"
say "  cargo anneal scan /path/to/your/rust-repo"
say "  cargo anneal scan /path/to/your/rust-repo --diff main --sarif-out anneal.sarif"
say "  cargo anneal scan /path/to/your/rust-repo --ai-prove --emit-kani tests/anneal_kani.rs"
say ""
say "Docs (EN / 中文): https://tyrchen.github.io/anneal/"
