// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Opt-in Anneal unstable feature (`-Z <id>`) CLI flag table and re-exports of
//! pure receipt verdict-channel types from [`crate::core::unstable`].
//!
//! Governance metadata (owners, tracking issues, 90-day review dates) lives in
//! `docs/unstable/<id>.toml` outside the slow trust root; this module owns the
//! CLI flag table (`-Z help` and deprecation warnings).

use crate::core::identifiers::is_feature_name;

/// One active opt-in unstable feature recognized by `-Z <id>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnstableFeatureSpec {
    /// Lowercase `snake_case` feature identifier (matches
    /// `docs/unstable/<id>.toml`).
    pub id: &'static str,
    /// Short plain-English description printed by `cargo anneal -Z help`.
    pub summary: &'static str,
}

/// One recently graduated unstable feature accepted with a deprecation warning
/// for one release after graduation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GraduatedFeatureSpec {
    pub id: &'static str,
    pub graduated_in: &'static str,
    pub guide_path: &'static str,
}

/// Active CLI `-Z <id>` unstable features. Checked for bidirectional parity
/// against `docs/unstable/<id>.toml` by `ci/check_unstable_registry.py`.
pub const UNSTABLE_FEATURES: &[UnstableFeatureSpec] = &[];

/// Recently graduated unstable features accepted with a deprecation warning.
pub const GRADUATED_FEATURES: &[GraduatedFeatureSpec] = &[];

/// Parsed outcome of a single `-Z <ARG>` / `--anneal-unstable <ARG>` value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnstableFlagResolution {
    /// Print the live feature index (`-Z help`) and exit 0.
    Help,
    /// Enable an active unstable feature.
    Active(&'static UnstableFeatureSpec),
    /// Accept a recently graduated feature with a deprecation warning.
    Graduated(&'static GraduatedFeatureSpec),
}

/// Resolve one `-Z <ARG>` value against [`UNSTABLE_FEATURES`] and
/// [`GRADUATED_FEATURES`]. Unknown or malformed IDs return a usage error.
pub fn resolve_unstable_flag(raw: &str) -> Result<UnstableFlagResolution, String> {
    resolve_unstable_flag_in(raw, UNSTABLE_FEATURES, GRADUATED_FEATURES)
}

fn resolve_unstable_flag_in(
    raw: &str,
    active: &'static [UnstableFeatureSpec],
    graduated: &'static [GraduatedFeatureSpec],
) -> Result<UnstableFlagResolution, String> {
    if raw == "help" {
        return Ok(UnstableFlagResolution::Help);
    }
    if !is_feature_name(raw) {
        return Err(format!(
            "invalid unstable feature identifier {raw:?}: expected lowercase snake_case \
             (run `cargo anneal -Z help` to list available unstable features)"
        ));
    }
    if let Some(spec) = active.iter().find(|spec| spec.id == raw) {
        return Ok(UnstableFlagResolution::Active(spec));
    }
    if let Some(grad) = graduated.iter().find(|spec| spec.id == raw) {
        return Ok(UnstableFlagResolution::Graduated(grad));
    }
    Err(format!(
        "unknown unstable feature `{raw}` (run `cargo anneal -Z help` to list available \
         unstable features)"
    ))
}

/// Render human-readable output for `cargo anneal -Z help`.
pub fn render_unstable_help() -> String {
    render_unstable_help_for(UNSTABLE_FEATURES, GRADUATED_FEATURES)
}

fn render_unstable_help_for(
    active: &[UnstableFeatureSpec],
    graduated: &[GraduatedFeatureSpec],
) -> String {
    let mut out = String::from(
        "Opt-in unstable features (`cargo anneal <COMMAND> -Z <ID>` or \
         `--anneal-unstable <ID>`):\n",
    );
    if active.is_empty() {
        out.push_str("  (no opt-in unstable features are currently registered)\n");
    } else {
        for spec in active {
            out.push_str(&format!(
                "  {:<23} {} (docs/unstable/{}.md)\n",
                spec.id, spec.summary, spec.id
            ));
        }
    }
    if !graduated.is_empty() {
        out.push_str("\nRecently graduated (accepted with deprecation warning):\n");
        for grad in graduated {
            out.push_str(&format!(
                "  {:<23} graduated in {} ({})\n",
                grad.id, grad.graduated_in, grad.guide_path
            ));
        }
    }
    out
}

/// Format a user-facing deprecation notice for a graduated `-Z <id>` flag.
pub fn format_graduated_warning(grad: &GraduatedFeatureSpec) -> String {
    format!(
        "warning: unstable feature `{}` graduated in {}; drop `-Z {}` (see {})",
        grad.id, grad.graduated_in, grad.id, grad.guide_path
    )
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;
    use crate::core::unstable::{
        ObservedUnstableFeature, ObservedUnstableSource, StabilityChannel,
        evaluate_unstable_channel, fold_observed_features,
    };

    const TEST_ACTIVE: &[UnstableFeatureSpec] = &[UnstableFeatureSpec {
        id: "mir_alloc",
        summary: "Candidate heap allocation model",
    }];
    const TEST_GRADUATED: &[GraduatedFeatureSpec] = &[GraduatedFeatureSpec {
        id: "old_scalar",
        graduated_in: "0.2.0-alpha.16",
        guide_path: "docs/guide/scalar.md",
    }];

    #[test]
    fn resolve_flag_handles_help_active_graduated_and_unknown() {
        assert_eq!(
            resolve_unstable_flag_in("help", TEST_ACTIVE, TEST_GRADUATED).unwrap(),
            UnstableFlagResolution::Help
        );
        assert_eq!(
            resolve_unstable_flag_in("mir_alloc", TEST_ACTIVE, TEST_GRADUATED).unwrap(),
            UnstableFlagResolution::Active(&TEST_ACTIVE[0])
        );
        assert_eq!(
            resolve_unstable_flag_in("old_scalar", TEST_ACTIVE, TEST_GRADUATED).unwrap(),
            UnstableFlagResolution::Graduated(&TEST_GRADUATED[0])
        );
        let err = resolve_unstable_flag_in("nonexistent", TEST_ACTIVE, TEST_GRADUATED).unwrap_err();
        assert!(err.contains("unknown unstable feature `nonexistent`"), "{err}");
        let bad = resolve_unstable_flag_in("Bad-Name", TEST_ACTIVE, TEST_GRADUATED).unwrap_err();
        assert!(bad.contains("lowercase snake_case"), "{bad}");
    }

    #[test]
    fn help_renders_registered_and_empty_tables() {
        let empty = render_unstable_help_for(&[], &[]);
        assert!(empty.contains("no opt-in unstable features"), "{empty}");
        let populated = render_unstable_help_for(TEST_ACTIVE, TEST_GRADUATED);
        assert!(populated.contains("mir_alloc"), "{populated}");
        assert!(populated.contains("docs/unstable/mir_alloc.md"), "{populated}");
        assert!(populated.contains("old_scalar"), "{populated}");
    }

    #[test]
    fn evaluate_channel_rejects_unallowed_and_folds_dependencies() {
        let empty = evaluate_unstable_channel(&[], &BTreeSet::new());
        assert_eq!(empty.stability_channel, StabilityChannel::Stable);
        assert!(empty.blocking_taints.is_empty());

        let direct = vec![ObservedUnstableFeature {
            id: "mir_alloc".to_owned(),
            source: ObservedUnstableSource::Cartridge,
        }];
        let dep = vec![ObservedUnstableFeature {
            id: "spec_models".to_owned(),
            source: ObservedUnstableSource::SpecPrelude,
        }];
        let folded = fold_observed_features(&direct, &dep);
        assert!(folded.iter().any(|e| {
            e.id == "spec_models" && e.source == ObservedUnstableSource::Dependency
        }));

        let rejected = evaluate_unstable_channel(&folded, &BTreeSet::new());
        assert_eq!(rejected.stability_channel, StabilityChannel::Unstable);
        assert_eq!(
            rejected.blocking_taints,
            vec![
                "unallowed_unstable_feature:mir_alloc",
                "unallowed_unstable_feature:spec_models",
            ]
        );

        let allowed = BTreeSet::from(["mir_alloc".to_owned(), "spec_models".to_owned()]);
        let admitted = evaluate_unstable_channel(&folded, &allowed);
        assert_eq!(admitted.stability_channel, StabilityChannel::Unstable);
        assert!(admitted.blocking_taints.is_empty());

        let sources = [
            ObservedUnstableSource::Capture,
            ObservedUnstableSource::Cartridge,
            ObservedUnstableSource::Dependency,
            ObservedUnstableSource::SpecPrelude,
            ObservedUnstableSource::Unknown("capture".to_owned()),
            ObservedUnstableSource::Unknown("future_source".to_owned()),
        ];
        for a in &sources {
            for b in &sources {
                assert_eq!(a.cmp(b) == std::cmp::Ordering::Equal, a == b, "{a:?} vs {b:?}");
            }
        }
    }
}
