#!/bin/sh
# Anneal (macOS ARM64 + cargo anneal scan) one-line installer.
# Downloads verified release assets from https://github.com/tyrchen/anneal/releases
set -eu

REPO="tyrchen/anneal"
DEFAULT_VERSION="v0.1.0-scan.2"
VERSION="${ANNEAL_VERSION:-$DEFAULT_VERSION}"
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

OS="$(uname -s)"
ARCH="$(uname -m)"
if [ "$OS" != "Darwin" ] || [ "$ARCH" != "arm64" ]; then
  err "prebuilt binaries currently target macOS Apple Silicon (Darwin arm64); detected $OS $ARCH. See https://github.com/$REPO for building from source."
fi

need_cmd curl
need_cmd tar
need_cmd shasum

if [ "$VERSION" = "latest" ]; then
  say "==> Resolving latest release tag from GitHub ..."
  VERSION="$(curl -fsSL "https://api.github.com/repos/$REPO/releases/latest" \
    | sed -n 's/.*"tag_name"[[:space:]]*:[[:space:]]*"\([^"]*\)".*/\1/p' \
    | head -n 1)"
  [ -n "$VERSION" ] || err "failed to resolve latest release tag from GitHub API"
fi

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
  TC_ARCHIVE="anneal-toolchain-${VERSION}-aarch64-apple-darwin.tar.zst"
  say "==> Downloading slim macOS ARM64 toolchain ($TC_ARCHIVE, ~660 MiB) ..."
  curl -fL --progress-bar "$BASE_URL/$TC_ARCHIVE" -o "$TMP_DIR/$TC_ARCHIVE"
  curl -fsSL "$BASE_URL/${TC_ARCHIVE}.sha256" -o "$TMP_DIR/${TC_ARCHIVE}.sha256"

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
say "  cargo anneal scan /path/to/your/rust-repo --diff main"
say "  cargo anneal scan /path/to/your/rust-repo --receipts-dir ./receipts"
say ""
say "Docs (EN / 中文): https://tyrchen.github.io/anneal/"
