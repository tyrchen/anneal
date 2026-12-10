// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure FIPS 180-4 SHA-256 helpers shared across host and `wasm32` targets.
//!
//! `src/trusted_bundle.rs` keeps standalone copies of `sha256_bytes` and
//! `is_sha256_hex` because `build.rs` includes it directly via `#[path]`
//! outside the `cargo-anneal` crate.

use std::{collections::BTreeMap, fmt::Write as _};

use serde::Serialize;
use sha2::{Digest as _, Sha256};

/// Format raw digest bytes as lowercase hexadecimal.
pub fn digest_to_hex(bytes: &[u8]) -> String {
    let mut hex = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        let _ = write!(&mut hex, "{byte:02x}");
    }
    hex
}

/// Compute the lowercase hex-encoded FIPS 180-4 SHA-256 digest of `data`.
pub fn sha256_bytes(data: &[u8]) -> String {
    digest_to_hex(Sha256::digest(data).as_ref())
}

/// Return `true` if `s` is a 64-character lowercase ASCII hex digest.
pub fn is_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Current format version of `specification_manifest_sha256` on Receipt v3
/// documents (`2` = declaration-bound sorted-map JSON object).
pub const SPECIFICATION_MANIFEST_VERSION: u64 = 2;

/// Compute the canonical `specification_manifest_sha256` digest binding the
/// target specification declaration name and the sorted map of specification
/// `(module, source_sha256)` pairs.
///
/// Sorting specification modules via [`BTreeMap`] keeps `--request` receipts
/// invariant to JSON source-array order, while binding `specification` ensures
/// switching target declarations within the same specification file changes the
/// digest. Field order (`sources`, then `specification`) matches canonical
/// alphabetical JSON object key order (`serde_json::Map` / `sort_keys=True`).
pub fn specification_manifest_sha256(
    specification: &str,
    spec_sources: &BTreeMap<String, String>,
) -> Result<String, serde_json::Error> {
    #[derive(Serialize)]
    struct SpecificationManifest<'a> {
        sources: &'a BTreeMap<String, String>,
        specification: &'a str,
    }
    let encoded =
        serde_json::to_vec_pretty(&SpecificationManifest { sources: spec_sources, specification })?;
    Ok(sha256_bytes(&encoded))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_bytes_and_hex_validation() {
        let empty = sha256_bytes(b"");
        assert_eq!(empty, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert!(is_sha256_hex(&empty));
        assert!(!is_sha256_hex(&empty.to_ascii_uppercase()));
        assert!(!is_sha256_hex(&format!("A{}", &empty[1..])));
        assert!(!is_sha256_hex(&empty[..63]));
        assert!(!is_sha256_hex(&format!("{}z", &empty[..63])));
    }

    #[test]
    fn specification_manifest_binds_decl_and_is_order_independent() {
        // Golden vector shared with `tools/anneal-spec/obligations` so any
        // formula drift between `cargo-anneal` and `anneal-obligations` fails
        // hermetically in both workspaces.
        let single = specification_manifest_sha256(
            "Spec.specs",
            &BTreeMap::from([("Spec".to_owned(), sha256_bytes(b"-- spec\n"))]),
        )
        .unwrap();
        assert_eq!(single, "546663c89af02b9e993aaef39b1ba77b29fb913d80b38c27b4da1d09a3fe1e78");

        let h1 = "1".repeat(64);
        let h2 = "2".repeat(64);
        let mut ab = BTreeMap::new();
        ab.insert("Spec.A".to_owned(), h1.clone());
        ab.insert("Spec.B".to_owned(), h2.clone());
        let mut ba = BTreeMap::new();
        ba.insert("Spec.B".to_owned(), h2);
        ba.insert("Spec.A".to_owned(), h1);
        let d_ab = specification_manifest_sha256("Spec.A.specs", &ab).unwrap();
        let d_ba = specification_manifest_sha256("Spec.A.specs", &ba).unwrap();
        assert_eq!(d_ab, d_ba);
        let d_other = specification_manifest_sha256("Spec.A.trivial", &ab).unwrap();
        assert_ne!(d_ab, d_other);
    }
}
