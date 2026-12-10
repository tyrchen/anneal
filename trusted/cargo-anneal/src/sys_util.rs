// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Shared OS filesystem, atomic-staging, process-environment, and ELF loader
//! sanitization substrate for `cargo-anneal` and `anneal-audit`.

#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt as _, PermissionsExt as _};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, Read as _, Seek as _, SeekFrom, Write as _},
    path::{Component, Path, PathBuf},
    process,
    sync::atomic::{AtomicU64, Ordering},
};

use sha2::{Digest as _, Sha256};
#[cfg(unix)]
use walkdir::WalkDir;

use crate::core::{
    digest::{digest_to_hex, sha256_bytes},
    elf::{
        decode_pt_interp_cstr, find_elf64_pt_interp, parse_elf64_ehdr, reject_forbidden_loader_env,
    },
    error::Failure,
};

const MAX_TEMP_ATTEMPTS: usize = 128;
/// Maximum symlink hops followed while resolving an ELF `PT_INTERP` path
/// (matching Linux's `MAXSYMLINKS` bound to fail closed on symlink loops and
/// excessive chains).
pub const MAX_PT_INTERP_SYMLINK_HOPS: usize = 40;
static NEXT_TEMP_ID: AtomicU64 = AtomicU64::new(0);

/// Convert an [`io::Error`] into an operational [`Failure`] preserving
/// `io::ErrorKind` and Unix `EROFS` detection.
pub fn failure_from_io(phase: &str, message: impl Into<String>, err: &io::Error) -> Failure {
    #[cfg(unix)]
    let read_only_fs = err.raw_os_error() == Some(libc::EROFS);
    #[cfg(not(unix))]
    let read_only_fs = false;
    Failure::operational_io_kind(phase, message, err.kind(), read_only_fs)
}

/// Removes an unpublished sibling temporary file on drop unless disarmed after
/// atomic publication.
pub struct TempFileGuard {
    path: PathBuf,
    armed: bool,
}

impl TempFileGuard {
    /// Wrap `path` in a drop guard that deletes it unless [`Self::disarm`] is
    /// called.
    pub fn new(path: PathBuf) -> Self {
        Self { path, armed: true }
    }

    /// Return the guarded temporary file path.
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Disarm the drop guard once the temporary file has been atomically
    /// published.
    pub fn disarm(mut self) {
        self.armed = false;
    }
}

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        if self.armed {
            let _ = fs::remove_file(&self.path);
        }
    }
}

/// Symlink-safe, non-blocking, size-bounded filesystem operations shared across
/// Anneal trusted binaries.
pub struct SafeFs;

impl SafeFs {
    fn open_regular_nofollow_nonblock_with_code(
        path: &Path,
        phase: &str,
        non_regular_code: i32,
    ) -> Result<fs::File, Failure> {
        #[cfg(not(unix))]
        {
            let pre_meta = fs::symlink_metadata(path).map_err(|e| {
                failure_from_io(phase, format!("cannot inspect {}: {e}", path.display()), &e)
            })?;
            if pre_meta.file_type().is_symlink() || !pre_meta.file_type().is_file() {
                return Err(Failure::new(
                    non_regular_code,
                    phase,
                    format!("expected a regular file: {}", path.display()),
                ));
            }
        }
        let mut opts = fs::OpenOptions::new();
        opts.read(true);
        #[cfg(unix)]
        opts.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
        let file = opts.open(path).map_err(|e| {
            failure_from_io(phase, format!("cannot read {}: {e}", path.display()), &e)
        })?;
        let meta = file.metadata().map_err(|e| {
            failure_from_io(phase, format!("cannot inspect {}: {e}", path.display()), &e)
        })?;
        if !meta.is_file() {
            return Err(Failure::new(
                non_regular_code,
                phase,
                format!("expected a regular file: {}", path.display()),
            ));
        }
        Ok(file)
    }

    /// Open `path` for reading without following symlinks or blocking on FIFOs
    /// or device nodes (`O_NOFOLLOW | O_NONBLOCK` on Unix; pre-open
    /// `symlink_metadata` check on non-Unix), and verify the opened file
    /// descriptor refers to a regular file.
    pub fn open_regular_nofollow_nonblock(path: &Path, phase: &str) -> Result<fs::File, Failure> {
        Self::open_regular_nofollow_nonblock_with_code(path, phase, 1)
    }

    /// Inspect `path` without following symlinks, returning `Ok(None)` only on
    /// `io::ErrorKind::NotFound` and failing closed on all other metadata
    /// errors.
    pub fn probe_symlink_metadata(
        path: &Path,
        phase: &str,
    ) -> Result<Option<fs::Metadata>, Failure> {
        match fs::symlink_metadata(path) {
            Ok(meta) => Ok(Some(meta)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(e) => {
                Err(failure_from_io(phase, format!("cannot inspect {}: {e}", path.display()), &e))
            }
        }
    }

    /// Verify that `path` exists and is a regular file (never a symlink,
    /// directory, FIFO, or device node) using `symlink_metadata`.
    pub fn regular(path: &Path, phase: &str) -> Result<(), Failure> {
        let meta = fs::symlink_metadata(path).map_err(|e| {
            failure_from_io(phase, format!("cannot inspect {}: {e}", path.display()), &e)
        })?;
        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
            return Err(Failure::new(
                1,
                phase,
                format!("expected a regular file: {}", path.display()),
            ));
        }
        Ok(())
    }

    fn read_regular_file_deref_with_code(
        path: &Path,
        phase: &str,
        non_regular_code: i32,
    ) -> Result<(Vec<u8>, String), Failure> {
        let canon = fs::canonicalize(path).map_err(|e| {
            failure_from_io(phase, format!("cannot inspect {}: {e}", path.display()), &e)
        })?;
        let pre_meta = fs::metadata(&canon).map_err(|e| {
            failure_from_io(phase, format!("cannot inspect {}: {e}", path.display()), &e)
        })?;
        if !pre_meta.is_file() {
            return Err(Failure::new(
                non_regular_code,
                phase,
                format!("expected a regular file: {}", path.display()),
            ));
        }
        let mut file =
            Self::open_regular_nofollow_nonblock_with_code(&canon, phase, non_regular_code)?;
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes).map_err(|e| {
            failure_from_io(phase, format!("cannot read {}: {e}", path.display()), &e)
        })?;
        let after = fs::canonicalize(path).map_err(|e| {
            failure_from_io(phase, format!("cannot inspect {}: {e}", path.display()), &e)
        })?;
        if after != canon {
            return Err(Failure::operational(
                phase,
                format!("path changed during read: {}", path.display()),
            ));
        }
        let sha = sha256_bytes(&bytes);
        Ok((bytes, sha))
    }

    /// Read and SHA-256 hash a regular file, dereferencing symlinks while
    /// guarding against non-regular targets (FIFOs, sockets, devices) and
    /// TOCTOU swaps.
    pub fn read_regular_file_deref(path: &Path, phase: &str) -> Result<(Vec<u8>, String), Failure> {
        Self::read_regular_file_deref_with_code(path, phase, 1)
    }

    /// Read and return `(bytes, raw_sha256_digest)` for a regular file while
    /// rejecting symlinks and non-regular files, verifying the open fd and
    /// post-read canonical path.
    pub fn read_regular_file_strict_raw(
        path: &Path,
        expected_canon: Option<&Path>,
        phase: &str,
    ) -> Result<(Vec<u8>, [u8; 32]), Failure> {
        Self::regular(path, phase)?;
        let mut file = Self::open_regular_nofollow_nonblock(path, phase)?;
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes).map_err(|e| {
            failure_from_io(phase, format!("cannot read {}: {e}", path.display()), &e)
        })?;
        Self::regular(path, phase)?;
        if let Some(expected) = expected_canon {
            let canon = fs::canonicalize(path).map_err(|e| {
                failure_from_io(phase, format!("cannot inspect {}: {e}", path.display()), &e)
            })?;
            if canon != expected {
                return Err(Failure::policy(
                    phase,
                    format!("expected a regular file: {}", path.display()),
                ));
            }
        }
        let digest: [u8; 32] = Sha256::digest(&bytes).into();
        Ok((bytes, digest))
    }

    /// Read and SHA-256 hash a regular file while rejecting symlinks and
    /// non-regular files, verifying the open fd and post-read canonical path.
    pub fn read_regular_file_strict(
        path: &Path,
        expected_canon: Option<&Path>,
        phase: &str,
    ) -> Result<(Vec<u8>, String), Failure> {
        let (bytes, digest) = Self::read_regular_file_strict_raw(path, expected_canon, phase)?;
        Ok((bytes, digest_to_hex(&digest)))
    }

    /// Read at most `max_bytes` from a non-symlink regular file opened with
    /// `O_NOFOLLOW | O_NONBLOCK`, checking both initial metadata and bounded
    /// stream length (`take(max_bytes + 1)`).
    pub fn read_regular_nofollow_capped(
        path: &Path,
        max_bytes: u64,
        phase: &str,
    ) -> Result<Vec<u8>, Failure> {
        let file = Self::open_regular_nofollow_nonblock_with_code(path, phase, 2)?;
        let meta = file.metadata().map_err(|e| {
            failure_from_io(phase, format!("cannot inspect {}: {e}", path.display()), &e)
        })?;
        if meta.len() > max_bytes {
            return Err(Failure::operational(
                phase,
                format!("regular file exceeds {max_bytes}-byte limit: {}", path.display()),
            ));
        }
        let mut buf = Vec::with_capacity(meta.len().min(64 * 1024) as usize);
        let limit = max_bytes.saturating_add(1);
        file.take(limit).read_to_end(&mut buf).map_err(|e| {
            failure_from_io(phase, format!("cannot read {}: {e}", path.display()), &e)
        })?;
        if (buf.len() as u64) > max_bytes {
            return Err(Failure::operational(
                phase,
                format!("regular file exceeded {max_bytes}-byte limit: {}", path.display()),
            ));
        }
        Ok(buf)
    }

    /// Read at most `max_bytes` UTF-8 text from a non-symlink regular file.
    pub fn read_regular_string_capped(
        path: &Path,
        max_bytes: u64,
        phase: &str,
    ) -> Result<String, Failure> {
        let bytes = Self::read_regular_nofollow_capped(path, max_bytes, phase)?;
        String::from_utf8(bytes).map_err(|e| {
            Failure::operational(phase, format!("{} is not valid UTF-8: {e}", path.display()))
        })
    }

    /// Verify that `path` is a regular file and return its lowercase hex
    /// SHA-256 digest.
    pub fn sha256_file(path: &Path, phase: &str) -> Result<String, Failure> {
        Self::read_regular_file_strict(path, None, phase).map(|(_, sha)| sha)
    }

    /// Hash a file, dereferencing symlinks (for sysroot libraries/sources and
    /// tool binaries).
    pub fn sha256_file_deref(path: &Path, phase: &str) -> Result<String, Failure> {
        Self::read_regular_file_deref(path, phase).map(|(_, sha)| sha)
    }

    /// Copy a regular source file `src` to `dst`, creating parent directories
    /// as needed, and return the SHA-256 digest of the copied bytes.
    pub fn stage_regular_file(src: &Path, dst: &Path, phase: &str) -> Result<String, Failure> {
        let (bytes, sha) = Self::read_regular_file_strict(src, None, phase)?;
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent).map_err(|e| {
                failure_from_io(phase, format!("cannot create {}: {e}", parent.display()), &e)
            })?;
        }
        fs::write(dst, &bytes).map_err(|e| {
            failure_from_io(phase, format!("cannot write {}: {e}", dst.display()), &e)
        })?;
        Ok(sha)
    }

    /// Create a directory (and parents if needed) with an explicit Unix mode.
    pub fn create_dir_mode(path: &Path, mode: u32, phase: &str) -> Result<(), Failure> {
        fs::create_dir_all(path).map_err(|e| {
            failure_from_io(phase, format!("cannot create {}: {e}", path.display()), &e)
        })?;
        Self::set_mode(path, mode, phase)
    }

    /// Set Unix file or directory mode bits; no-op on non-Unix targets.
    pub fn set_mode(path: &Path, mode: u32, phase: &str) -> Result<(), Failure> {
        #[cfg(unix)]
        {
            fs::set_permissions(path, fs::Permissions::from_mode(mode)).map_err(|e| {
                failure_from_io(
                    phase,
                    format!("cannot set mode {:o} on {}: {e}", mode, path.display()),
                    &e,
                )
            })?;
        }
        #[cfg(not(unix))]
        {
            let _ = (path, mode, phase);
        }
        Ok(())
    }

    /// Restore owner write/execute permissions recursively across `root`
    /// without following symlinks so read-only staging trees can be removed.
    pub fn make_tree_writable(root: &Path) {
        #[cfg(unix)]
        {
            for entry in WalkDir::new(root).follow_links(false).into_iter().flatten() {
                let ft = entry.file_type();
                if ft.is_symlink() {
                    continue;
                }
                let mode = if ft.is_dir() { 0o700 } else { 0o600 };
                let _ = fs::set_permissions(entry.path(), fs::Permissions::from_mode(mode));
            }
        }
        #[cfg(not(unix))]
        {
            let _ = root;
        }
    }

    /// Physically copy a regular file (dereferencing admitted host/Nix
    /// symlinks cleanly while checking regular-file and TOCTOU invariants,
    /// never hardlinking) and, on Unix, mark the non-symlink destination
    /// read-only (`0o444` via descriptor `fchmod`; non-Unix permission bits
    /// are left untouched, matching [`Self::set_mode`] and
    /// [`Self::make_tree_writable`]).
    pub fn copy_readonly_file(src: &Path, dest: &Path, phase: &str) -> Result<(), Failure> {
        let (bytes, _) = Self::read_regular_file_deref_with_code(src, phase, 2)?;
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).map_err(|e| {
                failure_from_io(phase, format!("cannot create {}: {e}", parent.display()), &e)
            })?;
        }
        #[cfg(not(unix))]
        if let Ok(meta) = fs::symlink_metadata(dest)
            && meta.file_type().is_symlink()
        {
            return Err(Failure::operational(
                phase,
                format!("refusing to follow symlink destination: {}", dest.display()),
            ));
        }
        let mut opts = fs::OpenOptions::new();
        opts.write(true).create(true).truncate(true);
        #[cfg(unix)]
        opts.mode(0o600).custom_flags(libc::O_NOFOLLOW);
        let mut out = opts.open(dest).map_err(|e| {
            failure_from_io(phase, format!("cannot write {}: {e}", dest.display()), &e)
        })?;
        out.write_all(&bytes).map_err(|e| {
            failure_from_io(phase, format!("cannot write {}: {e}", dest.display()), &e)
        })?;
        #[cfg(unix)]
        {
            out.set_permissions(fs::Permissions::from_mode(0o444)).map_err(|e| {
                failure_from_io(
                    phase,
                    format!("cannot set mode 444 on {}: {e}", dest.display()),
                    &e,
                )
            })?;
        }
        Ok(())
    }

    /// Create a unique sibling temporary file in `parent` using
    /// `create_new(true)` (`O_CREAT | O_EXCL`) and private `0o600` permissions
    /// on Unix.
    ///
    /// POSIX guarantees `O_CREAT | O_EXCL` never follows a trailing symlink,
    /// failing with `EEXIST` instead; retrying across bounded sequence numbers
    /// recovers from stale or external filename collisions without exposing a
    /// writable symlink.
    pub fn create_unique_temp(
        parent: &Path,
        dst_name: &str,
        phase: &str,
    ) -> Result<(TempFileGuard, fs::File), Failure> {
        let pid = process::id();
        for _ in 0..MAX_TEMP_ATTEMPTS {
            let seq = NEXT_TEMP_ID.fetch_add(1, Ordering::Relaxed);
            let prefix = format!(".tmp-{pid}-{seq}-");
            let name = if prefix.len() + dst_name.len() <= 240 {
                format!("{prefix}{dst_name}")
            } else {
                format!(".tmp-{pid}-{seq}")
            };
            let tmp_path = parent.join(name);
            let mut opts = fs::OpenOptions::new();
            opts.write(true).create_new(true);
            #[cfg(unix)]
            opts.mode(0o600);
            match opts.open(&tmp_path) {
                Ok(file) => return Ok((TempFileGuard::new(tmp_path), file)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(failure_from_io(
                        phase,
                        format!("cannot create temporary cache entry {}: {e}", tmp_path.display()),
                        &e,
                    ));
                }
            }
        }
        Err(Failure::operational(
            phase,
            format!(
                "exhausted {MAX_TEMP_ATTEMPTS} attempts creating temporary cache entry in {}",
                parent.display()
            ),
        ))
    }
}

/// Process-environment and ELF loader sanitization helpers shared across
/// sandboxed execution boundaries.
pub struct SysSanitizer;

impl SysSanitizer {
    /// Refuse any dynamic-linker environment variable (`LD_*`, `DYLD_*`) in a
    /// child environment override map before spawning a process.
    pub fn reject_forbidden_loader_env(
        extra_env: &BTreeMap<String, String>,
    ) -> Result<(), Failure> {
        reject_forbidden_loader_env(extra_env)
    }

    /// Parse an ELF64 little-endian binary's `PT_INTERP` dynamic linker path.
    /// Returns `Ok(None)` for static ELF64 binaries and `Err` for non-ELF or
    /// malformed binaries.
    pub fn parse_elf64_pt_interp(path: &Path) -> Result<Option<PathBuf>, String> {
        let mut file = fs::File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
        let file_len = file.metadata().map_err(|e| format!("stat {}: {e}", path.display()))?.len();
        if file_len < 64 {
            return Err(format!("{} is smaller than an ELF64 header", path.display()));
        }
        let mut ehdr = [0u8; 64];
        file.read_exact(&mut ehdr)
            .map_err(|e| format!("read ELF header {}: {e}", path.display()))?;
        let label = path.display().to_string();
        let Some(phdr_info) = parse_elf64_ehdr(&ehdr, file_len, &label)? else {
            return Ok(None);
        };
        file.seek(SeekFrom::Start(phdr_info.e_phoff))
            .map_err(|e| format!("seek phdr table: {e}"))?;
        let mut table = vec![0u8; phdr_info.table_bytes];
        file.read_exact(&mut table).map_err(|e| format!("read phdr table: {e}"))?;
        let Some((p_offset, p_filesz)) = find_elf64_pt_interp(&table, phdr_info, file_len)? else {
            return Ok(None);
        };
        file.seek(SeekFrom::Start(p_offset)).map_err(|e| format!("seek PT_INTERP: {e}"))?;
        let mut raw = vec![0u8; p_filesz];
        file.read_exact(&mut raw).map_err(|e| format!("read PT_INTERP: {e}"))?;
        let s = decode_pt_interp_cstr(&raw)?;
        Ok(Some(PathBuf::from(s)))
    }

    /// Resolve the declared `PT_INTERP` path, every intermediate symlink hop
    /// (up to [`MAX_PT_INTERP_SYMLINK_HOPS`]), and the final canonicalized
    /// target.
    pub fn resolve_pt_interp_paths(exec_bin: &Path) -> Result<Vec<PathBuf>, String> {
        let Some(interp) = Self::parse_elf64_pt_interp(exec_bin)? else {
            return Ok(Vec::new());
        };
        if !interp.is_absolute() {
            return Err(format!("refusing non-absolute PT_INTERP {}", interp.display()));
        }
        if interp.components().any(|c| matches!(c, Component::CurDir | Component::ParentDir)) {
            return Err(format!("refusing non-normalized PT_INTERP {}", interp.display()));
        }
        let mut paths = vec![interp.clone()];
        let mut seen = BTreeSet::from([interp.clone()]);
        let mut current = interp.clone();
        let mut hops = 0usize;
        loop {
            match fs::symlink_metadata(&current) {
                Ok(meta) if meta.file_type().is_symlink() => {
                    if hops >= MAX_PT_INTERP_SYMLINK_HOPS {
                        return Err(format!(
                            "PT_INTERP symlink chain exceeded {MAX_PT_INTERP_SYMLINK_HOPS} hops \
                             starting at {}",
                            interp.display()
                        ));
                    }
                    let target = fs::read_link(&current)
                        .map_err(|e| format!("read_link PT_INTERP {}: {e}", current.display()))?;
                    let next = resolve_pt_interp_symlink_target(&current, &target)?;
                    hops += 1;
                    if !seen.insert(next.clone()) {
                        return Err(format!(
                            "PT_INTERP symlink loop detected at {} (starting from {})",
                            next.display(),
                            interp.display()
                        ));
                    }
                    paths.push(next.clone());
                    current = next;
                }
                Ok(_) => break,
                Err(e) if e.kind() == io::ErrorKind::NotFound => break,
                Err(e) => {
                    return Err(format!("cannot inspect PT_INTERP {}: {e}", current.display()));
                }
            }
        }
        match fs::canonicalize(&current) {
            Ok(canon) => {
                if seen.insert(canon.clone()) {
                    paths.push(canon);
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(format!("cannot canonicalize PT_INTERP {}: {e}", current.display()));
            }
        }
        Ok(paths)
    }
}

/// Resolve a single symlink target encountered while walking a `PT_INTERP`
/// chain, normalizing `.` and `..` components against the canonical parent
/// directory to match kernel path lookup semantics.
fn resolve_pt_interp_symlink_target(link_path: &Path, target: &Path) -> Result<PathBuf, String> {
    if target.as_os_str().is_empty() {
        return Err(format!("empty PT_INTERP symlink target at {}", link_path.display()));
    }
    let mut acc = if target.is_absolute() {
        PathBuf::from("/")
    } else {
        let base_dir = link_path.parent().unwrap_or_else(|| Path::new("/"));
        fs::canonicalize(base_dir).map_err(|e| {
            format!("cannot canonicalize PT_INTERP parent directory {}: {e}", base_dir.display())
        })?
    };
    for comp in target.components() {
        match comp {
            Component::RootDir => {
                acc = PathBuf::from("/");
            }
            Component::CurDir => {}
            Component::ParentDir => {
                let canon = fs::canonicalize(&acc).map_err(|e| {
                    format!(
                        "cannot canonicalize PT_INTERP symlink component {}: {e}",
                        acc.display()
                    )
                })?;
                if !fs::metadata(&canon).is_ok_and(|m| m.is_dir()) {
                    return Err(format!(
                        "PT_INTERP symlink component {} is not a directory",
                        canon.display()
                    ));
                }
                acc = canon;
                acc.pop();
            }
            Component::Normal(seg) => {
                acc.push(seg);
            }
            Component::Prefix(prefix) => {
                acc.push(prefix.as_os_str());
            }
        }
    }
    Ok(acc)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capped_reads_and_copy_preserve_operational_code_and_readonly_fd_mode() {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("src.txt");
        fs::write(&src, b"hello").unwrap();
        let dst = dir.path().join("dst.txt");
        SafeFs::copy_readonly_file(&src, &dst, "copy-test").unwrap();
        assert_eq!(fs::read(&dst).unwrap(), b"hello");

        #[cfg(unix)]
        {
            use std::{os::unix::fs::symlink, process::Command};

            let mode = fs::symlink_metadata(&dst).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o444);

            let link_dst = dir.path().join("link_dst.txt");
            symlink(dir.path().join("missing"), &link_dst).unwrap();
            let err_link = SafeFs::copy_readonly_file(&src, &link_dst, "copy-test").unwrap_err();
            assert_eq!(err_link.code, 2, "unexpected symlink dest error: {err_link}");

            let fifo = dir.path().join("pipe");
            assert!(Command::new("mkfifo").arg(&fifo).status().unwrap().success());
            let err_capped =
                SafeFs::read_regular_nofollow_capped(&fifo, 1024, "olean-cache").unwrap_err();
            assert_eq!(err_capped.code, 2, "expected operational code 2 on FIFO: {err_capped}");
            let err_copy_fifo =
                SafeFs::copy_readonly_file(&fifo, &dir.path().join("out"), "stage").unwrap_err();
            assert_eq!(
                err_copy_fifo.code, 2,
                "expected operational code 2 on FIFO src: {err_copy_fifo}"
            );
        }
    }

    #[cfg(unix)]
    fn write_minimal_elf64_with_pt_interp(path: &Path, interp: &Path) {
        let interp_bytes = interp.as_os_str().as_encoded_bytes();
        let p_offset: u64 = 64 + 56;
        let p_filesz: u64 = (interp_bytes.len() + 1) as u64;
        let mut buf = Vec::with_capacity((p_offset + p_filesz) as usize);
        let mut ehdr = [0u8; 64];
        ehdr[0..4].copy_from_slice(b"\x7fELF");
        ehdr[4] = 2; // ELFCLASS64
        ehdr[5] = 1; // ELFDATA2LSB
        ehdr[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        ehdr[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        ehdr[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
        buf.extend_from_slice(&ehdr);

        let mut phdr = [0u8; 56];
        phdr[0..4].copy_from_slice(&3u32.to_le_bytes()); // PT_INTERP
        phdr[8..16].copy_from_slice(&p_offset.to_le_bytes());
        phdr[32..40].copy_from_slice(&p_filesz.to_le_bytes());
        buf.extend_from_slice(&phdr);

        buf.extend_from_slice(interp_bytes);
        buf.push(0);
        fs::write(path, buf).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn resolve_pt_interp_paths_walks_intermediate_hops_and_enforces_loop_and_hop_cap() {
        use std::os::unix::fs::symlink;

        let dir = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(dir.path()).unwrap();

        // 1. Multi-hop chain mixing absolute and relative (`../`) symlinks
        //    retains every intermediate hop path plus the final target.
        let d1 = base.join("hop1");
        let d2 = base.join("hop2");
        let d3 = base.join("hop3");
        for d in [&d1, &d2, &d3] {
            fs::create_dir_all(d).unwrap();
        }
        let real_ld = d3.join("ld-real.so");
        fs::write(&real_ld, b"loader").unwrap();
        let link2 = d2.join("ld-mid.so");
        symlink(Path::new("../hop3/ld-real.so"), &link2).unwrap();
        let link1 = d1.join("ld-entry.so");
        symlink(&link2, &link1).unwrap();

        let elf = base.join("helper.elf");
        write_minimal_elf64_with_pt_interp(&elf, &link1);
        let resolved = SysSanitizer::resolve_pt_interp_paths(&elf).unwrap();
        assert_eq!(resolved, vec![link1, link2, real_ld]);

        // 2. Symlink loop fails closed.
        let loop_a = base.join("loop-a");
        let loop_b = base.join("loop-b");
        symlink(&loop_b, &loop_a).unwrap();
        symlink(&loop_a, &loop_b).unwrap();
        let loop_elf = base.join("loop.elf");
        write_minimal_elf64_with_pt_interp(&loop_elf, &loop_a);
        let loop_err = SysSanitizer::resolve_pt_interp_paths(&loop_elf).unwrap_err();
        assert!(loop_err.contains("loop"), "unexpected loop error: {loop_err}");

        // 3. Exact hop-cap boundary (`MAX_PT_INTERP_SYMLINK_HOPS` succeeds;
        //    `MAX_PT_INTERP_SYMLINK_HOPS + 1` fails closed).
        let chain_dir = base.join("chain");
        fs::create_dir_all(&chain_dir).unwrap();
        let target = chain_dir.join("target.so");
        fs::write(&target, b"loader").unwrap();
        let mut prev = target.clone();
        for i in 1..=(MAX_PT_INTERP_SYMLINK_HOPS + 1) {
            let link = chain_dir.join(format!("hop-{i}"));
            symlink(&prev, &link).unwrap();
            prev = link;
        }
        let at_cap_elf = base.join("at-cap.elf");
        write_minimal_elf64_with_pt_interp(
            &at_cap_elf,
            &chain_dir.join(format!("hop-{MAX_PT_INTERP_SYMLINK_HOPS}")),
        );
        let at_cap_paths = SysSanitizer::resolve_pt_interp_paths(&at_cap_elf).unwrap();
        assert_eq!(at_cap_paths.len(), MAX_PT_INTERP_SYMLINK_HOPS + 1);
        assert_eq!(at_cap_paths.last(), Some(&target));

        let over_cap_elf = base.join("over-cap.elf");
        write_minimal_elf64_with_pt_interp(&over_cap_elf, &prev);
        let cap_err = SysSanitizer::resolve_pt_interp_paths(&over_cap_elf).unwrap_err();
        assert!(cap_err.contains("exceeded"), "unexpected hop-cap error: {cap_err}");

        // 4. Relative `PT_INTERP`, unnormalized `..` `PT_INTERP`, and symlink
        //    targets traversing missing or non-directory components before `..`
        //    must fail closed.
        let rel_elf = base.join("rel.elf");
        write_minimal_elf64_with_pt_interp(&rel_elf, Path::new("relative/ld.so"));
        let rel_err = SysSanitizer::resolve_pt_interp_paths(&rel_elf).unwrap_err();
        assert!(rel_err.contains("non-absolute"), "unexpected relative error: {rel_err}");

        let dotdot_elf = base.join("dotdot.elf");
        write_minimal_elf64_with_pt_interp(&dotdot_elf, Path::new("/lib64/../../tmp/ld.so"));
        let dotdot_err = SysSanitizer::resolve_pt_interp_paths(&dotdot_elf).unwrap_err();
        assert!(dotdot_err.contains("non-normalized"), "unexpected dotdot error: {dotdot_err}");

        let missing_dotdot_link = d1.join("missing-parent-hop.so");
        symlink(Path::new("no-such-dir/../hop3/ld-real.so"), &missing_dotdot_link).unwrap();
        let missing_dotdot_elf = base.join("missing-dotdot.elf");
        write_minimal_elf64_with_pt_interp(&missing_dotdot_elf, &missing_dotdot_link);
        assert!(SysSanitizer::resolve_pt_interp_paths(&missing_dotdot_elf).is_err());

        let file_not_dir = d1.join("regular-file");
        fs::write(&file_not_dir, b"x").unwrap();
        let nondir_dotdot_link = d1.join("nondir-parent-hop.so");
        symlink(Path::new("regular-file/../hop3/ld-real.so"), &nondir_dotdot_link).unwrap();
        let nondir_dotdot_elf = base.join("nondir-dotdot.elf");
        write_minimal_elf64_with_pt_interp(&nondir_dotdot_elf, &nondir_dotdot_link);
        let nondir_err = SysSanitizer::resolve_pt_interp_paths(&nondir_dotdot_elf).unwrap_err();
        assert!(nondir_err.contains("not a directory"), "unexpected non-dir error: {nondir_err}");
    }
}
