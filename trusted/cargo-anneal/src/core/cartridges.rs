// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure Ring-0 `trusted/locks/cartridges.lock.json` parser, structural
//! validator, and runtime cross-checker for loaded `Trusted.*` Lean modules.
//!
//! Mirrors the structural lock invariants enforced by `anneal-tcb-verify` and
//! `ci/check_cartridges_lock.py`, and verifies at runtime that every bundled or
//! reached `Trusted.*` Lean module matches its locked cartridge stability,
//! cross-cartridge parent graph, and mutual-compatibility constraints.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use serde_json::Value;

use crate::core::{
    digest::is_sha256_hex, identifiers::is_feature_name, inspect::strict_json::StrictJsonDom,
};

/// Maximum number of cartridges permitted in a single `cartridges.lock.json`
/// document (matching `anneal_tcb_verify::MAX_CARTRIDGES`).
pub const MAX_CARTRIDGES: usize = 4096;

/// Root Lean namespace prefix covered by the vetted root cartridge.
const ROOT_NAMESPACE: &str = "Trusted";

/// Cartridge stability classification inside `cartridges.lock.json`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CartridgeStability {
    Vetted,
    Candidate(String),
}

impl CartridgeStability {
    /// Render canonical wire form (`"vetted"` or `"candidate:<feature>"`).
    pub fn render(&self) -> String {
        match self {
            Self::Vetted => "vetted".to_owned(),
            Self::Candidate(feat) => format!("candidate:{feat}"),
        }
    }
}

/// One validated cartridge declaration in `cartridges.lock.json`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CartridgeEntry {
    pub id: String,
    pub namespace_prefix: String,
    pub stability: CartridgeStability,
    pub parents: Vec<String>,
    pub incompatible_with: Vec<String>,
    pub stage_l_required: bool,
    pub required_semantic_epoch: Option<u64>,
    pub decl_map_sha256: Option<String>,
}

/// Validated Ring-0 `cartridges.lock.json` registry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CartridgesLock {
    reference_lean_id: String,
    polarized_bridge_rustc_commit: Option<String>,
    cartridges: BTreeMap<String, CartridgeEntry>,
    root_cartridge_id: String,
}

impl CartridgesLock {
    /// Strictly parse and validate a `cartridges.lock.json` UTF-8 document,
    /// rejecting duplicate object keys, excessive nesting, trailing tokens,
    /// invalid schema fields, cycles, vetted-on-candidate edges, domain
    /// chaining violations, and asymmetric or ancestral incompatibilities.
    pub fn parse_str(raw: &str) -> Result<Self, String> {
        let val = StrictJsonDom::parse(raw.as_bytes())
            .map_err(|e| format!("invalid cartridges.lock.json: {e}"))?;
        Self::from_json_value(&val)
    }

    /// Validate a parsed `cartridges.lock.json` JSON value.
    pub fn from_json_value(val: &Value) -> Result<Self, String> {
        const ALLOWED_TOP_KEYS: &[&str] =
            &["schema_version", "reference_lean_id", "polarized_bridge_rustc_commit", "cartridges"];
        const ALLOWED_CARTRIDGE_KEYS: &[&str] = &[
            "id",
            "namespace_prefix",
            "stability",
            "parents",
            "incompatible_with",
            "stage_l_required",
            "required_semantic_epoch",
            "decl_map_sha256",
        ];

        let root =
            val.as_object().ok_or_else(|| "cartridges.lock.json must be an object".to_owned())?;
        for key in root.keys() {
            if !ALLOWED_TOP_KEYS.contains(&key.as_str()) {
                return Err(format!("unexpected top-level key `{key}` in cartridges.lock.json"));
            }
        }
        let schema_ver = root
            .get("schema_version")
            .and_then(Value::as_u64)
            .ok_or_else(|| "missing integer `schema_version`".to_owned())?;
        if schema_ver != 1 {
            return Err(format!("unsupported cartridges.lock schema_version `{schema_ver}`"));
        }
        let reference_lean_id = root
            .get("reference_lean_id")
            .and_then(Value::as_str)
            .filter(|s| !s.trim_matches(is_python_whitespace).is_empty())
            .ok_or_else(|| "missing non-empty `reference_lean_id`".to_owned())?
            .to_owned();
        let polarized_bridge_rustc_commit = match root.get("polarized_bridge_rustc_commit") {
            None | Some(Value::Null) => None,
            Some(Value::String(s)) if is_lower_hex(s, 40) => Some(s.clone()),
            _ => {
                return Err(
                    "`polarized_bridge_rustc_commit` must be a 40-char lowercase hex SHA or null"
                        .to_owned(),
                );
            }
        };
        let raw_list = root
            .get("cartridges")
            .and_then(Value::as_array)
            .ok_or_else(|| "missing `cartridges` array".to_owned())?;
        if raw_list.is_empty() {
            return Err("`cartridges` must be non-empty".to_owned());
        }
        if raw_list.len() > MAX_CARTRIDGES {
            return Err(format!(
                "`cartridges` count {} exceeds maximum {MAX_CARTRIDGES}",
                raw_list.len()
            ));
        }

        let mut cartridges = BTreeMap::new();
        let mut prefixes = BTreeSet::new();
        let mut root_cartridge_id: Option<String> = None;

        for item in raw_list {
            let obj =
                item.as_object().ok_or_else(|| "cartridge entry must be an object".to_owned())?;
            for key in obj.keys() {
                if !ALLOWED_CARTRIDGE_KEYS.contains(&key.as_str()) {
                    return Err(format!("unexpected cartridge key `{key}`"));
                }
            }
            let id = obj
                .get("id")
                .and_then(Value::as_str)
                .filter(|s| is_valid_cartridge_id(s))
                .ok_or_else(|| "cartridge missing or invalid `id`".to_owned())?
                .to_owned();
            let namespace_prefix = obj
                .get("namespace_prefix")
                .and_then(Value::as_str)
                .filter(|s| is_valid_namespace_prefix(s))
                .ok_or_else(|| format!("cartridge `{id}` invalid `namespace_prefix`"))?
                .to_owned();
            if !prefixes.insert(namespace_prefix.clone()) {
                return Err(format!("duplicate `namespace_prefix` `{namespace_prefix}`"));
            }
            if namespace_prefix == ROOT_NAMESPACE {
                root_cartridge_id = Some(id.clone());
            }
            let stab_raw = obj
                .get("stability")
                .and_then(Value::as_str)
                .ok_or_else(|| format!("cartridge `{id}` missing `stability`"))?;
            let stability = if stab_raw == "vetted" {
                CartridgeStability::Vetted
            } else if let Some(fid) = stab_raw.strip_prefix("candidate:") {
                if !is_valid_feature_id(fid) {
                    return Err(format!("cartridge `{id}` invalid candidate ID `{fid}`"));
                }
                CartridgeStability::Candidate(fid.to_owned())
            } else {
                return Err(format!("cartridge `{id}` invalid stability `{stab_raw}`"));
            };
            let parents = parse_unique_cartridge_id_array(
                obj.get("parents"),
                &format!("cartridge `{id}` parents"),
            )?;
            let incompatible_with = match obj.get("incompatible_with") {
                Some(v) => parse_unique_cartridge_id_array(
                    Some(v),
                    &format!("cartridge `{id}` incompatible_with"),
                )?,
                None => Vec::new(),
            };
            let stage_l_required = obj
                .get("stage_l_required")
                .and_then(Value::as_bool)
                .ok_or_else(|| format!("cartridge `{id}` missing boolean `stage_l_required`"))?;
            let required_semantic_epoch = match obj.get("required_semantic_epoch") {
                None | Some(Value::Null) => None,
                Some(v) => match v.as_u64() {
                    Some(n) if n >= 1 => Some(n),
                    _ => return Err(format!("cartridge `{id}` invalid `required_semantic_epoch`")),
                },
            };
            if stage_l_required && required_semantic_epoch.is_none() {
                return Err(format!(
                    "cartridge `{id}` requires positive `required_semantic_epoch` when stage_l_required"
                ));
            }
            let decl_map_sha256 = match obj.get("decl_map_sha256") {
                None | Some(Value::Null) => None,
                Some(Value::String(s)) if is_sha256_hex(s) => Some(s.clone()),
                _ => {
                    return Err(format!(
                        "cartridge `{id}` `decl_map_sha256` must be a 64-char lowercase hex SHA-256 or null"
                    ));
                }
            };
            let entry = CartridgeEntry {
                id: id.clone(),
                namespace_prefix,
                stability,
                parents,
                incompatible_with,
                stage_l_required,
                required_semantic_epoch,
                decl_map_sha256,
            };
            if cartridges.insert(id.clone(), entry).is_some() {
                return Err(format!("duplicate cartridge id `{id}`"));
            }
        }

        let Some(root_cartridge_id) = root_cartridge_id else {
            return Err(format!(
                "cartridges.lock.json missing required root `{ROOT_NAMESPACE}` cartridge"
            ));
        };

        // Root `Trusted` / `Trusted.Core` cartridges must be vetted with no
        // parents.
        for (id, entry) in &cartridges {
            if id == "Trusted.Core"
                || entry.namespace_prefix == ROOT_NAMESPACE
                || entry.namespace_prefix == "Trusted.Core"
            {
                if entry.stability != CartridgeStability::Vetted {
                    return Err(format!(
                        "core cartridge `{id}` ({}) must be vetted",
                        entry.namespace_prefix
                    ));
                }
                if !entry.parents.is_empty() {
                    return Err(format!(
                        "core cartridge `{id}` ({}) must not declare parents",
                        entry.namespace_prefix
                    ));
                }
            }
        }

        for (id, entry) in &cartridges {
            for p in &entry.parents {
                let parent = cartridges
                    .get(p)
                    .ok_or_else(|| format!("cartridge `{id}` references unknown parent `{p}`"))?;
                if entry.stability == CartridgeStability::Vetted
                    && parent.stability != CartridgeStability::Vetted
                {
                    return Err(format!(
                        "vetted cartridge `{id}` may not depend on candidate parent `{p}`"
                    ));
                }
            }
        }

        let ids: Vec<&str> = cartridges.keys().map(String::as_str).collect();
        let idx_by_id: BTreeMap<&str, usize> =
            ids.iter().enumerate().map(|(i, &id)| (id, i)).collect();
        let (anc_bits, topo_order) = compute_ancestors_iterative(&ids, &idx_by_id, &cartridges)?;

        // Sub-namespace domain chaining.
        for (id, entry) in &cartridges {
            let id_idx = idx_by_id[id.as_str()];
            let strict_containers: Vec<&CartridgeEntry> = cartridges
                .values()
                .filter(|other| {
                    other.id != *id
                        && prefix_contains(&other.namespace_prefix, &entry.namespace_prefix)
                        && other.namespace_prefix != entry.namespace_prefix
                })
                .collect();
            if strict_containers.is_empty() {
                continue;
            }
            if entry.stability == CartridgeStability::Vetted {
                for enc in &strict_containers {
                    if enc.stability != CartridgeStability::Vetted {
                        return Err(format!(
                            "vetted cartridge `{id}` ({}) may not nest inside candidate cartridge `{}` ({})",
                            entry.namespace_prefix, enc.id, enc.namespace_prefix
                        ));
                    }
                }
                continue;
            }
            for enc in &strict_containers {
                let enc_idx = idx_by_id[enc.id.as_str()];
                if !bitset_contains(&anc_bits[id_idx], enc_idx) {
                    return Err(format!(
                        "candidate refinement `{id}` ({}) must declare enclosing domain `{}` ({}) as an ancestor",
                        entry.namespace_prefix, enc.id, enc.namespace_prefix
                    ));
                }
            }
            let domain = strict_containers
                .iter()
                .copied()
                .max_by_key(|enc| enc.namespace_prefix.len())
                .expect("strict_containers is non-empty");
            let domain_idx = idx_by_id[domain.id.as_str()];
            for parent_id in &entry.parents {
                let parent_idx = idx_by_id[parent_id.as_str()];
                let p_prefix = &cartridges[parent_id].namespace_prefix;
                let in_domain = prefix_contains(&domain.namespace_prefix, p_prefix);
                if !in_domain && !bitset_contains(&anc_bits[domain_idx], parent_idx) {
                    return Err(format!(
                        "candidate refinement `{id}` may not declare cross-domain parent `{parent_id}` outside `{}`",
                        domain.id
                    ));
                }
            }
        }

        // Incompatibility adjacency & ancestor-closure checks.
        let n = ids.len();
        let words = n.div_ceil(64);
        let mut incompat_bits: Vec<Vec<u64>> = vec![vec![0u64; words]; n];
        for (id_idx, &id) in ids.iter().enumerate() {
            for other in &cartridges[id].incompatible_with {
                if other == id {
                    return Err(format!("cartridge `{id}` cannot be incompatible with itself"));
                }
                let &other_idx = idx_by_id.get(other.as_str()).ok_or_else(|| {
                    format!("cartridge `{id}` lists unknown incompatible cartridge `{other}`")
                })?;
                if bitset_contains(&anc_bits[id_idx], other_idx)
                    || bitset_contains(&anc_bits[other_idx], id_idx)
                {
                    return Err(format!(
                        "cartridge `{id}` cannot be incompatible with ancestor/descendant `{other}`"
                    ));
                }
                bitset_insert(&mut incompat_bits[id_idx], other_idx);
            }
        }
        for (id_idx, &id) in ids.iter().enumerate() {
            for other in &cartridges[id].incompatible_with {
                let other_idx = idx_by_id[other.as_str()];
                if !bitset_contains(&incompat_bits[other_idx], id_idx) {
                    return Err(format!(
                        "asymmetric `incompatible_with` between `{id}` and `{other}`"
                    ));
                }
            }
        }

        let mut forbidden_anc: Vec<Vec<u64>> = vec![vec![0u64; words]; n];
        for &child_idx in &topo_order {
            for p in &cartridges[ids[child_idx]].parents {
                let p_idx = idx_by_id[p.as_str()];
                let (p_forb, child_forb) = if p_idx < child_idx {
                    let (left, right) = forbidden_anc.split_at_mut(child_idx);
                    (&left[p_idx], &mut right[0])
                } else {
                    let (left, right) = forbidden_anc.split_at_mut(p_idx);
                    (&right[0], &mut left[child_idx])
                };
                for ((dst, &pf), &pi) in
                    child_forb.iter_mut().zip(p_forb.iter()).zip(incompat_bits[p_idx].iter())
                {
                    *dst |= pf | pi;
                }
            }
        }
        for (idx, &id) in ids.iter().enumerate() {
            for (w, (&anc_w, &forb_w)) in
                anc_bits[idx].iter().zip(forbidden_anc[idx].iter()).enumerate()
            {
                let hit = anc_w & forb_w;
                if hit != 0 {
                    let v = w * 64 + hit.trailing_zeros() as usize;
                    let u = (0..n)
                        .find(|&cand| {
                            bitset_contains(&anc_bits[idx], cand)
                                && bitset_contains(&incompat_bits[cand], v)
                        })
                        .expect("forbidden_anc bit implies an incompatible ancestor");
                    let (lo, hi) = if u < v { (u, v) } else { (v, u) };
                    return Err(format!(
                        "cartridge `{id}` depends on mutually incompatible ancestors `{}` and `{}`",
                        ids[lo], ids[hi]
                    ));
                }
            }
        }

        Ok(Self { reference_lean_id, polarized_bridge_rustc_commit, cartridges, root_cartridge_id })
    }

    /// Return the pinned reference Lean toolchain identifier.
    pub fn reference_lean_id(&self) -> &str {
        &self.reference_lean_id
    }

    /// Return the optional 40-hex polarized-bridge `rustc` commit SHA.
    pub fn polarized_bridge_rustc_commit(&self) -> Option<&str> {
        self.polarized_bridge_rustc_commit.as_deref()
    }

    /// Return all validated cartridge entries keyed by cartridge ID.
    pub fn cartridges(&self) -> &BTreeMap<String, CartridgeEntry> {
        &self.cartridges
    }

    /// Resolve the owning cartridge for a `Trusted` / `Trusted.*` Lean module.
    ///
    /// Matches `ci/check_cartridges_lock.py`: the exact root module `"Trusted"`
    /// belongs to the root `"Trusted"` cartridge; every submodule `"Trusted.*"`
    /// must match a **more specific** non-root cartridge prefix (longest prefix
    /// wins) so an unregistered submodule can never inherit `vetted` from the
    /// root cartridge.
    pub fn owning_cartridge(&self, module: &str) -> Result<&CartridgeEntry, String> {
        if module == ROOT_NAMESPACE {
            return self.cartridges.get(&self.root_cartridge_id).ok_or_else(|| {
                format!("cartridges.lock.json missing root `{ROOT_NAMESPACE}` cartridge")
            });
        }
        if !prefix_contains(ROOT_NAMESPACE, module) {
            return Err(format!(
                "trusted model module `{module}` is outside the `{ROOT_NAMESPACE}` namespace"
            ));
        }
        let mut best: Option<&CartridgeEntry> = None;
        for entry in self.cartridges.values() {
            if entry.namespace_prefix == ROOT_NAMESPACE {
                continue;
            }
            if prefix_contains(&entry.namespace_prefix, module)
                && best.is_none_or(|b| entry.namespace_prefix.len() > b.namespace_prefix.len())
            {
                best = Some(entry);
            }
        }
        best.ok_or_else(|| {
            format!(
                "unmapped_trusted_namespace: no cartridge more specific than `{ROOT_NAMESPACE}` \
                 in cartridges.lock.json owns module `{module}`"
            )
        })
    }

    /// Cross-check a single loaded `Trusted.*` module's declared
    /// `-- anneal-trust-tier:` directive against `cartridges.lock.json`.
    ///
    /// `declared_candidate` is `None` for `vetted` and `Some(feature)` for
    /// `candidate:<feature>`. Fails closed if the module is unmapped or if its
    /// declared tier differs from its locked cartridge's `stability`.
    pub fn verify_module_tier(
        &self,
        module: &str,
        declared_candidate: Option<&str>,
    ) -> Result<&CartridgeEntry, String> {
        let entry = self.owning_cartridge(module)?;
        let matches = match (&entry.stability, declared_candidate) {
            (CartridgeStability::Vetted, None) => true,
            (CartridgeStability::Candidate(lock_feat), Some(decl_feat)) => lock_feat == decl_feat,
            _ => false,
        };
        if !matches {
            let declared_rendered = match declared_candidate {
                None => "vetted".to_owned(),
                Some(f) => format!("candidate:{f}"),
            };
            return Err(format!(
                "cartridge tier mismatch for `{module}`: module declares `{declared_rendered}` \
                 but locked cartridge `{}` requires `{}` in cartridges.lock.json",
                entry.id,
                entry.stability.render()
            ));
        }
        Ok(entry)
    }

    /// Verify a cross-module import edge `from_module -> to_module` between two
    /// `Trusted.*` modules against `cartridges.lock.json`.
    ///
    /// Fails closed if a `vetted` cartridge imports a `candidate:*` cartridge,
    /// or if a cross-cartridge import edge is absent from the importing
    /// cartridge's declared `parents[]`.
    pub fn verify_import_edge(&self, from_module: &str, to_module: &str) -> Result<(), String> {
        let from_cart = self.owning_cartridge(from_module)?;
        let to_cart = self.owning_cartridge(to_module)?;
        if from_cart.stability == CartridgeStability::Vetted
            && to_cart.stability != CartridgeStability::Vetted
        {
            return Err(format!(
                "vetted cartridge `{}` (module `{from_module}`) cannot import candidate cartridge \
                 `{}` (`{}`; module `{to_module}`)",
                from_cart.id,
                to_cart.id,
                to_cart.stability.render()
            ));
        }
        if from_cart.id != to_cart.id && !from_cart.parents.iter().any(|p| p == &to_cart.id) {
            return Err(format!(
                "undeclared cross-cartridge import from `{from_module}` (cartridge `{}`) to \
                 `{to_module}` (cartridge `{}`): missing `{}` in cartridges.lock.json parents",
                from_cart.id, to_cart.id, to_cart.id
            ));
        }
        Ok(())
    }

    /// Resolve every reached `Trusted.*` module to its owning cartridge,
    /// compute the transitive ancestor cartridge closure, reject any mutually
    /// incompatible pair in that closure, and return the sorted set of
    /// `candidate:<id>` feature IDs required by the closure.
    pub fn verify_reached_modules_and_features<'a>(
        &self,
        reached_modules: impl IntoIterator<Item = &'a str>,
    ) -> Result<BTreeSet<String>, String> {
        let mut closure: BTreeSet<&str> = BTreeSet::new();
        let mut queue: VecDeque<&str> = VecDeque::new();
        for module in reached_modules {
            let entry = self.owning_cartridge(module)?;
            if closure.insert(entry.id.as_str()) {
                queue.push_back(entry.id.as_str());
            }
        }
        while let Some(cid) = queue.pop_front() {
            let entry = &self.cartridges[cid];
            for parent in &entry.parents {
                if closure.insert(parent.as_str()) {
                    queue.push_back(parent.as_str());
                }
            }
        }

        // Fail closed if any two cartridges in the reached closure are
        // mutually incompatible.
        for &cid in &closure {
            let entry = &self.cartridges[cid];
            for other in &entry.incompatible_with {
                if closure.contains(other.as_str()) {
                    let (a, b) = if cid < other.as_str() {
                        (cid, other.as_str())
                    } else {
                        (other.as_str(), cid)
                    };
                    return Err(format!(
                        "reached model closure depends on mutually incompatible cartridges \
                         `{a}` and `{b}`"
                    ));
                }
            }
        }

        let mut features = BTreeSet::new();
        for &cid in &closure {
            if let CartridgeStability::Candidate(ref feat) = self.cartridges[cid].stability {
                features.insert(feat.clone());
            }
        }
        Ok(features)
    }
}

fn is_valid_feature_id(s: &str) -> bool {
    s.len() <= 64 && is_feature_name(s)
}

fn is_valid_cartridge_id(s: &str) -> bool {
    let mut bytes = s.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_alphabetic()
        && s.len() <= 64
        && bytes.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
}

fn is_valid_namespace_prefix(s: &str) -> bool {
    let mut segs = s.split('.');
    if segs.next() != Some(ROOT_NAMESPACE) {
        return false;
    }
    segs.all(|seg| {
        let mut bytes = seg.bytes();
        let Some(first) = bytes.next() else {
            return false;
        };
        first.is_ascii_alphabetic() && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
    })
}

fn is_lower_hex(s: &str, expected_len: usize) -> bool {
    s.len() == expected_len && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_python_whitespace(c: char) -> bool {
    c.is_whitespace() || matches!(c, '\u{001c}'..='\u{001f}')
}

fn prefix_contains(parent: &str, child: &str) -> bool {
    child == parent
        || (child.len() > parent.len()
            && child.starts_with(parent)
            && child.as_bytes()[parent.len()] == b'.')
}

#[inline]
fn bitset_contains(bits: &[u64], idx: usize) -> bool {
    (bits[idx / 64] & (1u64 << (idx % 64))) != 0
}

#[inline]
fn bitset_insert(bits: &mut [u64], idx: usize) {
    bits[idx / 64] |= 1u64 << (idx % 64);
}

fn parse_str_array(val: Option<&Value>, label: &str) -> Result<Vec<String>, String> {
    let arr = val
        .and_then(Value::as_array)
        .ok_or_else(|| format!("{label} must be an array of strings"))?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let s = item.as_str().ok_or_else(|| format!("{label} entries must be strings"))?;
        out.push(s.to_owned());
    }
    Ok(out)
}

fn parse_unique_cartridge_id_array(
    val: Option<&Value>,
    label: &str,
) -> Result<Vec<String>, String> {
    let items = parse_str_array(val, label)?;
    let mut seen = BTreeSet::new();
    for item in &items {
        if !is_valid_cartridge_id(item) {
            return Err(format!("{label} contains invalid cartridge ID `{item}`"));
        }
        if !seen.insert(item.as_str()) {
            return Err(format!("{label} contains duplicate entry `{item}`"));
        }
    }
    Ok(items)
}

fn compute_ancestors_iterative(
    ids: &[&str],
    idx_by_id: &BTreeMap<&str, usize>,
    cartridges: &BTreeMap<String, CartridgeEntry>,
) -> Result<(Vec<Vec<u64>>, Vec<usize>), String> {
    let n = ids.len();
    let words = n.div_ceil(64);
    let mut children: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut in_degree: Vec<usize> = vec![0; n];

    for (child_idx, &id) in ids.iter().enumerate() {
        let parents = &cartridges[id].parents;
        in_degree[child_idx] = parents.len();
        for p in parents {
            let parent_idx = idx_by_id[p.as_str()];
            children[parent_idx].push(child_idx);
        }
    }

    let mut queue = VecDeque::new();
    for (idx, &deg) in in_degree.iter().enumerate() {
        if deg == 0 {
            queue.push_back(idx);
        }
    }

    let mut anc_bits: Vec<Vec<u64>> = vec![vec![0u64; words]; n];
    let mut topo_order: Vec<usize> = Vec::with_capacity(n);
    while let Some(u) = queue.pop_front() {
        topo_order.push(u);
        for &child in &children[u] {
            bitset_insert(&mut anc_bits[child], u);
            let (src_bits, dst_bits) = if u < child {
                let (left, right) = anc_bits.split_at_mut(child);
                (&left[u], &mut right[0])
            } else {
                let (left, right) = anc_bits.split_at_mut(u);
                (&right[0], &mut left[child])
            };
            for (dst, &src) in dst_bits.iter_mut().zip(src_bits.iter()) {
                *dst |= src;
            }
            in_degree[child] -= 1;
            if in_degree[child] == 0 {
                queue.push_back(child);
            }
        }
    }

    if topo_order.len() != n {
        let cycle_idx = in_degree.iter().position(|&deg| deg > 0).unwrap_or(0);
        return Err(format!(
            "cycle detected in cartridge parent graph involving `{}`",
            ids[cycle_idx]
        ));
    }
    Ok((anc_bits, topo_order))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_lock_json() -> &'static str {
        r#"{
            "schema_version": 1,
            "reference_lean_id": "v4.35.0",
            "cartridges": [
                {
                    "id": "Trusted",
                    "namespace_prefix": "Trusted",
                    "stability": "vetted",
                    "parents": [],
                    "stage_l_required": true,
                    "required_semantic_epoch": 1,
                    "decl_map_sha256": null
                },
                {
                    "id": "Trusted.MirAst",
                    "namespace_prefix": "Trusted.MirAst",
                    "stability": "candidate:mir_ast",
                    "parents": ["Trusted"],
                    "stage_l_required": true,
                    "required_semantic_epoch": 1
                },
                {
                    "id": "Trusted.MirSemantics",
                    "namespace_prefix": "Trusted.MirSemantics",
                    "stability": "candidate:mir_semantics",
                    "parents": ["Trusted", "Trusted.MirAst"],
                    "stage_l_required": true,
                    "required_semantic_epoch": 1
                },
                {
                    "id": "Trusted.AltA",
                    "namespace_prefix": "Trusted.AltA",
                    "stability": "candidate:memory",
                    "parents": ["Trusted"],
                    "incompatible_with": ["Trusted.AltB"],
                    "stage_l_required": false
                },
                {
                    "id": "Trusted.AltB",
                    "namespace_prefix": "Trusted.AltB",
                    "stability": "candidate:refinement",
                    "parents": ["Trusted"],
                    "incompatible_with": ["Trusted.AltA"],
                    "stage_l_required": false
                }
            ]
        }"#
    }

    #[test]
    fn validates_owning_cartridge_tier_edges_and_ancestor_closure() {
        let lock = CartridgesLock::parse_str(sample_lock_json()).unwrap();
        assert_eq!(lock.reference_lean_id(), "v4.35.0");
        assert_eq!(lock.owning_cartridge("Trusted").unwrap().id, "Trusted");
        assert_eq!(lock.owning_cartridge("Trusted.MirAst").unwrap().id, "Trusted.MirAst");
        assert_eq!(
            lock.owning_cartridge("Trusted.MirSemantics.Step.AssignV2").unwrap().id,
            "Trusted.MirSemantics"
        );

        // Unregistered submodule under `Trusted.*` never inherits `vetted` from
        // the root `Trusted` cartridge.
        let unmapped = lock.owning_cartridge("Trusted.Forged").unwrap_err();
        assert!(unmapped.contains("unmapped_trusted_namespace"), "{unmapped}");

        // Matching module tiers pass; candidate pretending to be vetted or
        // mismatched feature ID fails closed.
        lock.verify_module_tier("Trusted", None).unwrap();
        lock.verify_module_tier("Trusted.MirAst.Types", Some("mir_ast")).unwrap();
        let forged_vetted = lock.verify_module_tier("Trusted.MirSemantics", None).unwrap_err();
        assert!(forged_vetted.contains("cartridge tier mismatch"), "{forged_vetted}");
        let wrong_feat =
            lock.verify_module_tier("Trusted.MirSemantics", Some("mir_ast")).unwrap_err();
        assert!(wrong_feat.contains("cartridge tier mismatch"), "{wrong_feat}");
        let vetted_as_cand = lock.verify_module_tier("Trusted", Some("mir_ast")).unwrap_err();
        assert!(vetted_as_cand.contains("cartridge tier mismatch"), "{vetted_as_cand}");

        // Cross-cartridge import edge validation.
        lock.verify_import_edge("Trusted.MirSemantics.Ops", "Trusted.MirSemantics.State").unwrap();
        lock.verify_import_edge("Trusted.MirSemantics.Ops", "Trusted.MirAst.Types").unwrap();
        let undeclared = lock
            .verify_import_edge("Trusted.MirAst.Types", "Trusted.MirSemantics.Ops")
            .unwrap_err();
        assert!(undeclared.contains("undeclared cross-cartridge import"), "{undeclared}");
        let vetted_to_cand = lock.verify_import_edge("Trusted", "Trusted.MirAst").unwrap_err();
        assert!(vetted_to_cand.contains("cannot import candidate cartridge"), "{vetted_to_cand}");

        // Reaching `Trusted.MirSemantics` transitively closes over
        // `Trusted.MirAst`.
        let feats = lock.verify_reached_modules_and_features(["Trusted.MirSemantics.Ops"]).unwrap();
        assert_eq!(feats, BTreeSet::from(["mir_ast".to_owned(), "mir_semantics".to_owned()]));

        // Reaching mutually incompatible cartridges fails closed.
        let incompat =
            lock.verify_reached_modules_and_features(["Trusted.AltA", "Trusted.AltB"]).unwrap_err();
        assert!(incompat.contains("mutually incompatible cartridges"), "{incompat}");
    }

    #[test]
    fn rejects_malformed_duplicate_key_and_invalid_lock_graphs() {
        let dup_key = r#"{"schema_version":1,"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Trusted","namespace_prefix":"Trusted","stability":"vetted","parents":[],"stage_l_required":false}]}"#;
        assert!(CartridgesLock::parse_str(dup_key).is_err());

        let missing_root = r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Trusted.A","namespace_prefix":"Trusted.A","stability":"vetted","parents":[],"stage_l_required":false}]}"#;
        let err = CartridgesLock::parse_str(missing_root).unwrap_err();
        assert!(err.contains("missing required root `Trusted`"), "{err}");

        let vetted_on_cand = r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Trusted","namespace_prefix":"Trusted","stability":"vetted","parents":[],"stage_l_required":false},{"id":"Trusted.C","namespace_prefix":"Trusted.C","stability":"candidate:mir_ast","parents":["Trusted"],"stage_l_required":false},{"id":"Trusted.V","namespace_prefix":"Trusted.V","stability":"vetted","parents":["Trusted.C"],"stage_l_required":false}]}"#;
        let err = CartridgesLock::parse_str(vetted_on_cand).unwrap_err();
        assert!(err.contains("may not depend on candidate parent"), "{err}");

        let cycle = r#"{"schema_version":1,"reference_lean_id":"v4","cartridges":[{"id":"Trusted","namespace_prefix":"Trusted","stability":"vetted","parents":[],"stage_l_required":false},{"id":"Trusted.A","namespace_prefix":"Trusted.A","stability":"candidate:mir_ast","parents":["Trusted.B"],"stage_l_required":false},{"id":"Trusted.B","namespace_prefix":"Trusted.B","stability":"candidate:mir_semantics","parents":["Trusted.A"],"stage_l_required":false}]}"#;
        let err = CartridgesLock::parse_str(cycle).unwrap_err();
        assert!(err.contains("cycle detected"), "{err}");
    }
}
