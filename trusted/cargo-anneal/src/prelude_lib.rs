// Copyright 2026 Anneal Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Anneal Verified Prelude (`AnnealPrelude.lean`): a bundled, sorry-free
//! Lean 4.35.0 theorem library of recurring systems, collection, tensor/GPU,
//! cryptography, and protocol proof patterns.
//!
//! Exposed via:
//! - `cargo anneal prelude list`
//! - `cargo anneal prelude show [category]`
//! - `cargo anneal prelude export <path>`
//! - `cargo anneal prelude verify`
//! - Rust doc directives `/// @anneal:pattern <name>` during `cargo anneal scan`.

use std::fs;
use std::path::Path;
use std::process::Command;

/// Complete bundled Lean 4 source of `AnnealPrelude.lean` (kernel-checked, 0 `sorry`).
pub const ANNEAL_PRELUDE_LEAN: &str = include_str!("../assets/prelude/AnnealPrelude.lean");

/// One pre-proved Lean 4 theorem entry in the Anneal Verified Prelude.
#[derive(Debug, Clone, Copy)]
pub struct PreludeTheorem {
    /// Category (`Arith`, `Stride`, `Collection`, `GpuTensor`, `Crypto`, `Protocol`).
    pub category: &'static str,
    /// Lean 4 theorem identifier under `Anneal.Prelude`.
    pub name: &'static str,
    /// `@anneal:pattern` alias that binds this theorem family.
    pub pattern: &'static str,
    /// One-line summary of the proved property.
    pub summary: &'static str,
}

/// All 32 pre-proved, sorry-free Lean 4 theorems bundled in `AnnealPrelude.lean`.
pub const PRELUDE_THEOREMS: &[PreludeTheorem] = &[
    // 1. Arith
    PreludeTheorem {
        category: "Arith",
        name: "anneal_ceil_div_mul_ge",
        pattern: "ceil_div_tile",
        summary: "((n + d - 1) / d) * d >= n for all d > 0 (tile/grid coverage)",
    },
    PreludeTheorem {
        category: "Arith",
        name: "anneal_ceil_div_pos",
        pattern: "ceil_div_tile",
        summary: "(n + d - 1) / d > 0 whenever n > 0 and d > 0",
    },
    PreludeTheorem {
        category: "Arith",
        name: "anneal_align_down_le",
        pattern: "align_down",
        summary: "(n / a) * a <= n for all n, a",
    },
    PreludeTheorem {
        category: "Arith",
        name: "anneal_align_down_mod",
        pattern: "align_down",
        summary: "((n / a) * a) % a = 0 (exact alignment multiple)",
    },
    PreludeTheorem {
        category: "Arith",
        name: "anneal_align_up_bounds",
        pattern: "align_up",
        summary: "n <= ((n + a - 1) / a) * a < n + a for all a > 0",
    },
    PreludeTheorem {
        category: "Arith",
        name: "anneal_clamp_bounds",
        pattern: "clamp_bounds",
        summary: "lo <= hi => clamp(x, lo, hi) in [lo, hi]",
    },
    PreludeTheorem {
        category: "Arith",
        name: "anneal_clamp_idempotent",
        pattern: "clamp_bounds",
        summary: "clamp(clamp(x, lo, hi), lo, hi) = clamp(x, lo, hi)",
    },
    PreludeTheorem {
        category: "Arith",
        name: "anneal_bps_le_self",
        pattern: "bps_fee",
        summary: "bps <= 10000 => (amount * bps) / 10000 <= amount",
    },
    PreludeTheorem {
        category: "Arith",
        name: "anneal_mul_div_mono",
        pattern: "fixed_point",
        summary: "a <= b => (a * num) / den <= (b * num) / den",
    },
    // 2. Stride
    PreludeTheorem {
        category: "Stride",
        name: "anneal_stride2d_lt",
        pattern: "tensor_2d_stride",
        summary: "y < H, x < W => y * W + x < H * W",
    },
    PreludeTheorem {
        category: "Stride",
        name: "anneal_stride2d_inj",
        pattern: "tensor_2d_stride",
        summary: "2D row-major index is injective (no write-write collision)",
    },
    PreludeTheorem {
        category: "Stride",
        name: "anneal_stride3d_lt",
        pattern: "tensor_3d_stride",
        summary: "(z * H + y) * W + x < D * H * W",
    },
    PreludeTheorem {
        category: "Stride",
        name: "anneal_stride3d_inj",
        pattern: "tensor_3d_stride",
        summary: "3D row-major index is injective across (z, y, x)",
    },
    PreludeTheorem {
        category: "Stride",
        name: "anneal_stride4d_lt",
        pattern: "tensor_4d_stride",
        summary: "((b * H + h) * S + s) * D + d < B * H * S * D (KV-cache/tensor)",
    },
    PreludeTheorem {
        category: "Stride",
        name: "anneal_stride4d_inj",
        pattern: "tensor_4d_stride",
        summary: "4D tensor/KV-cache index is injective across (b, h, s, d)",
    },
    // 3. Collection
    PreludeTheorem {
        category: "Collection",
        name: "anneal_ring_next_lt",
        pattern: "ring_buffer",
        summary: "(head + 1) % cap < cap for cap > 0",
    },
    PreludeTheorem {
        category: "Collection",
        name: "anneal_ring_slot_lt",
        pattern: "ring_buffer",
        summary: "(head + len) % cap < cap for cap > 0",
    },
    PreludeTheorem {
        category: "Collection",
        name: "anneal_ring_distinct_slots",
        pattern: "ring_buffer",
        summary: "i < j < cap => (head + i) % cap != (head + j) % cap (no overwrite)",
    },
    PreludeTheorem {
        category: "Collection",
        name: "anneal_bsearch_mid_bounds",
        pattern: "bsearch",
        summary: "lo < hi => lo <= lo + (hi - lo) / 2 < hi",
    },
    PreludeTheorem {
        category: "Collection",
        name: "anneal_bsearch_shrink_left",
        pattern: "bsearch",
        summary: "left half strictly shrinks hi - lo (termination)",
    },
    PreludeTheorem {
        category: "Collection",
        name: "anneal_bsearch_shrink_right",
        pattern: "bsearch",
        summary: "right half strictly shrinks hi - lo (termination)",
    },
    PreludeTheorem {
        category: "Collection",
        name: "anneal_split_at_len",
        pattern: "split_at",
        summary: "l.take(k).len + l.drop(k).len = l.len for arbitrary List",
    },
    PreludeTheorem {
        category: "Collection",
        name: "anneal_subslice_bounds",
        pattern: "subslice",
        summary: "off + len <= cap, i < len => off + i < cap",
    },
    PreludeTheorem {
        category: "Collection",
        name: "anneal_heap_parent_lt",
        pattern: "binary_heap",
        summary: "i > 0 => (i - 1) / 2 < i (sift-up termination)",
    },
    PreludeTheorem {
        category: "Collection",
        name: "anneal_heap_children_distinct",
        pattern: "binary_heap",
        summary: "2 * i + 1 != 2 * i + 2",
    },
    // 4. GpuTensor
    PreludeTheorem {
        category: "GpuTensor",
        name: "anneal_grid_stride_disjoint",
        pattern: "grid_stride",
        summary: "k * stride + tid is injective for tid < stride (SIMD/warp race-free)",
    },
    PreludeTheorem {
        category: "GpuTensor",
        name: "anneal_quant_group_lt",
        pattern: "quant_pack",
        summary: "d < D, g > 0, D % g = 0 => d / g < D / g (g32/g64 scales in-bounds)",
    },
    PreludeTheorem {
        category: "GpuTensor",
        name: "anneal_q4_pack_lt",
        pattern: "quant_pack",
        summary: "d < D, D % 2 = 0 => d / 2 < D / 2 (4-bit packed byte in-bounds)",
    },
    PreludeTheorem {
        category: "GpuTensor",
        name: "anneal_vec4_offset_lt",
        pattern: "vec4_load",
        summary: "i < D / 4, lane < 4 => 4 * i + lane < D (bfloat4/float4 in-bounds)",
    },
    PreludeTheorem {
        category: "GpuTensor",
        name: "anneal_offset_1d_inj",
        pattern: "grid_stride",
        summary: "off + i1 = off + i2 => i1 = i2 (offset 1D write race-free)",
    },
    // 5. Crypto
    PreludeTheorem {
        category: "Crypto",
        name: "anneal_ct_select_true",
        pattern: "ct_select",
        summary: "constant-time bitwise select with allOnes mask yields a",
    },
    PreludeTheorem {
        category: "Crypto",
        name: "anneal_ct_select_false",
        pattern: "ct_select",
        summary: "constant-time bitwise select with zero mask yields b",
    },
    PreludeTheorem {
        category: "Crypto",
        name: "anneal_xor_self_zero",
        pattern: "ct_select",
        summary: "BitVec64 x ^^^ x = 0",
    },
    PreludeTheorem {
        category: "Crypto",
        name: "anneal_xor_involution",
        pattern: "ct_select",
        summary: "BitVec64 (x ^^^ k) ^^^ k = x",
    },
    // 6. Protocol
    PreludeTheorem {
        category: "Protocol",
        name: "anneal_cursor_advance_lt",
        pattern: "cursor_parser",
        summary: "step > 0, pos + step <= len => len - (pos + step) < len - pos",
    },
    PreludeTheorem {
        category: "Protocol",
        name: "anneal_seq_mono_trans",
        pattern: "cursor_parser",
        summary: "t1 < t2, t2 < t3 => t1 < t3 (monotonic term/sequence)",
    },
];

/// Return all theorems belonging to a `@anneal:pattern <name>` (or matching a
/// theorem name directly).
pub fn theorems_for_pattern(pattern: &str) -> Vec<&'static PreludeTheorem> {
    let key = pattern.trim().to_ascii_lowercase();
    PRELUDE_THEOREMS
        .iter()
        .filter(|t| {
            t.pattern.eq_ignore_ascii_case(&key)
                || t.name.eq_ignore_ascii_case(&key)
                || t.category.eq_ignore_ascii_case(&key)
        })
        .collect()
}

/// Format a human-readable catalog of all pre-proved Lean 4 theorems and
/// `@anneal:pattern` names.
pub fn list_prelude() -> String {
    let mut out = format!(
        "Anneal Verified Prelude ({} sorry-free Lean 4.35.0 theorems)\n\
         Use `/// @anneal:pattern <PATTERN>` in Rust docs or `cargo anneal prelude export <DIR>` for Profile v2.\n\n",
        PRELUDE_THEOREMS.len()
    );
    let mut current_cat = "";
    for thm in PRELUDE_THEOREMS {
        if thm.category != current_cat {
            if !current_cat.is_empty() {
                out.push('\n');
            }
            out.push_str(&format!("[{}]\n", thm.category));
            current_cat = thm.category;
        }
        out.push_str(&format!(
            "  {:<32} @anneal:pattern {:<18} {}\n",
            thm.name, thm.pattern, thm.summary
        ));
    }
    out
}

/// Show either the full `AnnealPrelude.lean` source or a single category block.
pub fn show_prelude(category: Option<&str>) -> Result<String, String> {
    let Some(cat) = category else {
        return Ok(ANNEAL_PRELUDE_LEAN.to_owned());
    };
    let needle = format!("(`{}`)", cat.trim());
    let lines: Vec<&str> = ANNEAL_PRELUDE_LEAN.lines().collect();
    let start = lines
        .iter()
        .position(|l| l.to_ascii_lowercase().contains(&needle.to_ascii_lowercase()))
        .ok_or_else(|| {
            format!(
                "unknown prelude category `{cat}`; expected one of: Arith, Stride, Collection, GpuTensor, Crypto, Protocol"
            )
        })?;
    let mut end = lines.len();
    for (idx, line) in lines.iter().enumerate().skip(start + 2) {
        if line.starts_with("-- =====") || line.starts_with("end Anneal.Prelude") {
            end = idx;
            break;
        }
    }
    let slice_start = start.saturating_sub(1);
    Ok(format!("{}\n", lines[slice_start..end].join("\n")))
}

/// Write `AnnealPrelude.lean` to `<dest>` (if `<dest>` is a directory, writes
/// `<dest>/AnnealPrelude.lean`).
pub fn export_prelude(dest: &Path) -> Result<String, String> {
    let target = if dest.is_dir() || dest.extension().is_none() {
        fs::create_dir_all(dest)
            .map_err(|e| format!("failed to create {}: {e}", dest.display()))?;
        dest.join("AnnealPrelude.lean")
    } else {
        if let Some(parent) = dest.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
        }
        dest.to_path_buf()
    };
    fs::write(&target, ANNEAL_PRELUDE_LEAN)
        .map_err(|e| format!("failed to write {}: {e}", target.display()))?;
    Ok(format!(
        "Exported Anneal Verified Prelude ({} sorry-free Lean 4 theorems) to {}\n",
        PRELUDE_THEOREMS.len(),
        target.display()
    ))
}

fn prelude_has_forbidden_code_token(src: &str) -> bool {
    src.lines().any(|line| {
        let trimmed = line.trim();
        !trimmed.starts_with("--")
            && !trimmed.starts_with("/--")
            && (trimmed
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .any(|tok| matches!(tok, "sorry" | "axiom")))
    })
}

/// Run the installed Lean 4.35.0 kernel over `AnnealPrelude.lean` to certify
/// zero `sorry` and zero kernel errors on the current machine.
pub fn verify_prelude_live() -> Result<String, String> {
    if prelude_has_forbidden_code_token(ANNEAL_PRELUDE_LEAN) {
        return Err("AnnealPrelude.lean contains forbidden `sorry` or `axiom`".to_owned());
    }
    let lean_bin = anneal_lean_host::default_lean_path();
    if !lean_bin.exists() {
        return Err(format!(
            "Anneal Lean 4 toolchain not found at {}; run `cargo anneal setup` first",
            lean_bin.display()
        ));
    }
    let tmp = tempfile::tempdir().map_err(|e| format!("tempdir error: {e}"))?;
    let lean_file = tmp.path().join("AnnealPrelude.lean");
    fs::write(&lean_file, ANNEAL_PRELUDE_LEAN)
        .map_err(|e| format!("write error: {e}"))?;
    let lean_bin_dir = lean_bin
        .parent()
        .ok_or_else(|| "invalid lean binary path".to_owned())?;
    let mut cmd = Command::new(&lean_bin);
    cmd.arg(&lean_file);
    let lib_dir = lean_bin_dir.join("../lib/lean");
    if lib_dir.exists() {
        cmd.env("LEAN_PATH", &lib_dir);
    }
    let out = cmd
        .output()
        .map_err(|e| format!("failed to execute Lean 4 at {}: {e}", lean_bin.display()))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stdout = String::from_utf8_lossy(&out.stdout);
        return Err(format!(
            "Lean 4 kernel rejected AnnealPrelude.lean:\n{stdout}\n{stderr}"
        ));
    }
    Ok(format!(
        "[VERIFIED] Anneal Verified Prelude: {}/{} theorems kernel-checked by Lean 4 (0 sorry, 0 axioms, 0 errors)\n",
        PRELUDE_THEOREMS.len(),
        PRELUDE_THEOREMS.len()
    ))
}

/// Return the pure-Nat + stride + GPU lemma definitions (without `import Std.Tactic.BVDecide`
/// or `namespace`) ready to prepend to generated Lean 4 scan files so `gpu_ffi.rs`,
/// `smt_bv.rs`, and `collection_proofs.rs` can invoke pre-proved theorems directly.
pub fn inline_nat_prelude_header() -> &'static str {
    r#"
theorem anneal_stride2d_lt (y x H W : Nat) (hy : y < H) (hx : x < W) :
    y * W + x < H * W := by
  have h1 : y + 1 ≤ H := by omega
  have h2 : (y + 1) * W ≤ H * W := Nat.mul_le_mul_right W h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem anneal_stride2d_inj (y1 x1 y2 x2 W : Nat)
    (hx1 : x1 < W) (hx2 : x2 < W)
    (heq : y1 * W + x1 = y2 * W + x2) :
    y1 = y2 ∧ x1 = x2 := by
  have hpos : 0 < W := by omega
  have hd1 : (y1 * W + x1) / W = y1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hx1, Nat.add_zero]
  have hd2 : (y2 * W + x2) / W = y2 := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hx2, Nat.add_zero]
  have hm1 : (y1 * W + x1) % W = x1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx1]
  have hm2 : (y2 * W + x2) % W = x2 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx2]
  constructor <;> grind

theorem anneal_stride3d_lt (z y x D H W : Nat)
    (hz : z < D) (hy : y < H) (hx : x < W) :
    (z * H + y) * W + x < D * H * W := by
  have h2 : z * H + y < D * H := anneal_stride2d_lt z y D H hz hy
  exact anneal_stride2d_lt (z * H + y) x (D * H) W h2 hx

theorem anneal_stride3d_inj (z1 y1 x1 z2 y2 x2 H W : Nat)
    (hy1 : y1 < H) (hy2 : y2 < H)
    (hx1 : x1 < W) (hx2 : x2 < W)
    (heq : (z1 * H + y1) * W + x1 = (z2 * H + y2) * W + x2) :
    z1 = z2 ∧ y1 = y2 ∧ x1 = x2 := by
  have houter := anneal_stride2d_inj (z1 * H + y1) x1 (z2 * H + y2) x2 W hx1 hx2 heq
  have hinner := anneal_stride2d_inj z1 y1 z2 y2 H hy1 hy2 houter.1
  exact ⟨hinner.1, hinner.2, houter.2⟩

theorem anneal_grid_stride_disjoint (k1 tid1 k2 tid2 stride : Nat)
    (ht1 : tid1 < stride) (ht2 : tid2 < stride)
    (heq : k1 * stride + tid1 = k2 * stride + tid2) :
    k1 = k2 ∧ tid1 = tid2 :=
  anneal_stride2d_inj k1 tid1 k2 tid2 stride ht1 ht2 heq

theorem anneal_ceil_div_mul_ge (n d : Nat) (hd : 0 < d) :
    n ≤ ((n + d - 1) / d) * d := by
  have hmod : (n + d - 1) % d < d := Nat.mod_lt (n + d - 1) hd
  have hdiv : d * ((n + d - 1) / d) + (n + d - 1) % d = n + d - 1 :=
    Nat.div_add_mod (n + d - 1) d
  rw [Nat.mul_comm] at hdiv
  omega

theorem anneal_quant_group_lt (d D g : Nat) (hd : d < D) (_hg : 0 < g) (hdiv : D % g = 0) :
    d / g < D / g := by
  have h1 : g * (d / g) + d % g = d := Nat.div_add_mod d g
  have h2 : g * (D / g) + D % g = D := Nat.div_add_mod D g
  have hcases : d / g < D / g ∨ D / g ≤ d / g := by omega
  cases hcases with
  | inl hlt => exact hlt
  | inr hle =>
    have hmul : g * (D / g) ≤ g * (d / g) := Nat.mul_le_mul_left g hle
    omega

theorem anneal_offset_1d_inj (off i1 i2 : Nat) (heq : off + i1 = off + i2) :
    i1 = i2 := by
  omega
"#
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_should_verify_bundled_anneal_prelude_with_lean_kernel() {
        assert!(!prelude_has_forbidden_code_token(ANNEAL_PRELUDE_LEAN));
        assert!(PRELUDE_THEOREMS.len() >= 32);
        // Every listed theorem must actually exist in AnnealPrelude.lean!
        for thm in PRELUDE_THEOREMS {
            let decl = format!("theorem {}", thm.name);
            assert!(
                ANNEAL_PRELUDE_LEAN.contains(&decl),
                "missing theorem declaration `{decl}` in AnnealPrelude.lean"
            );
        }
        // If the pinned Lean 4 toolchain is installed on this host, run real kernel check!
        if anneal_lean_host::default_lean_path().exists() {
            let msg = verify_prelude_live().expect("AnnealPrelude.lean must pass Lean 4 kernel");
            assert!(msg.contains("[VERIFIED]"));
        }
    }
}
