-- Copyright 2026 Anneal Contributors
-- SPDX-License-Identifier: Apache-2.0 OR MIT
--
-- Anneal Verified Prelude (`AnnealPrelude.lean`)
--
-- Pre-proved, sorry-free Lean 4.35.0 theorem library covering recurring Rust,
-- systems, GPU/tensor, collection, cryptography, and protocol proof patterns.
-- Every theorem in this file is kernel-checked by Lean 4 without `sorry` or
-- extra axioms (`cargo anneal prelude verify`).

import Std.Tactic.BVDecide

namespace Anneal.Prelude

-- ============================================================================
-- 1. Arithmetic, Alignment, Tiling, Clamping & Fixed-Point (`Arith`)
-- ============================================================================

/-- Ceiling division `(n + d - 1) / d` multiplied back by `d` always covers `n`. -/
theorem anneal_ceil_div_mul_ge (n d : Nat) (hd : 0 < d) :
    n ≤ ((n + d - 1) / d) * d := by
  have hmod : (n + d - 1) % d < d := Nat.mod_lt (n + d - 1) hd
  have hdiv : d * ((n + d - 1) / d) + (n + d - 1) % d = n + d - 1 :=
    Nat.div_add_mod (n + d - 1) d
  rw [Nat.mul_comm] at hdiv
  omega

/-- Ceiling division of a positive numerator by a positive tile is positive. -/
theorem anneal_ceil_div_pos (n d : Nat) (hn : 0 < n) (hd : 0 < d) :
    0 < (n + d - 1) / d := by
  have hdiv : d * ((n + d - 1) / d) + (n + d - 1) % d = n + d - 1 :=
    Nat.div_add_mod (n + d - 1) d
  have hmod : (n + d - 1) % d < d := Nat.mod_lt (n + d - 1) hd
  cases h : (n + d - 1) / d with
  | zero =>
    rw [h, Nat.mul_zero, Nat.zero_add] at hdiv
    omega
  | succ k =>
    omega

/-- Downward alignment `(n / a) * a` never exceeds `n`. -/
theorem anneal_align_down_le (n a : Nat) :
    (n / a) * a ≤ n := by
  have h := Nat.div_add_mod n a
  rw [Nat.mul_comm] at h
  omega

/-- Downward alignment is always a multiple of `a` (remainder 0). -/
theorem anneal_align_down_mod (n a : Nat) :
    ((n / a) * a) % a = 0 := by
  rw [Nat.mul_mod_left]

/-- Upward alignment `((n + a - 1) / a) * a` is always `≥ n` and `< n + a`. -/
theorem anneal_align_up_bounds (n a : Nat) (ha : 0 < a) :
    n ≤ ((n + a - 1) / a) * a ∧ ((n + a - 1) / a) * a < n + a := by
  have hmod : (n + a - 1) % a < a := Nat.mod_lt (n + a - 1) ha
  have hdiv : a * ((n + a - 1) / a) + (n + a - 1) % a = n + a - 1 :=
    Nat.div_add_mod (n + a - 1) a
  rw [Nat.mul_comm] at hdiv
  omega

/-- Clamping `x` into `[lo, hi]` with `lo ≤ hi` always stays inside `[lo, hi]`. -/
theorem anneal_clamp_bounds (x lo hi : Nat) (h : lo ≤ hi) :
    lo ≤ min hi (max lo x) ∧ min hi (max lo x) ≤ hi := by
  omega

/-- Clamping is idempotent. -/
theorem anneal_clamp_idempotent (x lo hi : Nat) (h : lo ≤ hi) :
    min hi (max lo (min hi (max lo x))) = min hi (max lo x) := by
  omega

/-- Basis-points fee (`bps ≤ 10000`) never exceeds the principal `amount`. -/
theorem anneal_bps_le_self (amount bps : Nat) (hbps : bps ≤ 10000) :
    (amount * bps) / 10000 ≤ amount := by
  have hmul : amount * bps ≤ amount * 10000 := Nat.mul_le_mul_left amount hbps
  have hdiv := Nat.div_le_div_right (c := 10000) hmul
  have hpos : 0 < 10000 := by decide
  rw [Nat.mul_div_cancel amount hpos] at hdiv
  exact hdiv

/-- Fixed-point scaling `(a * num) / den` is monotone in `a`. -/
theorem anneal_mul_div_mono (a b num den : Nat) (hab : a ≤ b) :
    (a * num) / den ≤ (b * num) / den := by
  exact Nat.div_le_div_right (Nat.mul_le_mul_right num hab)

-- ============================================================================
-- 2. Multi-Dimensional Tensor / Matrix / KV-Cache Strides (`Stride`)
-- ============================================================================

/-- 2D row-major index `y * W + x` is strictly below `H * W`. -/
theorem anneal_stride2d_lt (y x H W : Nat) (hy : y < H) (hx : x < W) :
    y * W + x < H * W := by
  have h1 : y + 1 ≤ H := by omega
  have h2 : (y + 1) * W ≤ H * W := Nat.mul_le_mul_right W h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- 2D row-major index is injective (no write-write collision across `(y, x)`). -/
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

/-- 3D row-major index `(z * H + y) * W + x` is strictly below `D * H * W`. -/
theorem anneal_stride3d_lt (z y x D H W : Nat)
    (hz : z < D) (hy : y < H) (hx : x < W) :
    (z * H + y) * W + x < D * H * W := by
  have h2 : z * H + y < D * H := anneal_stride2d_lt z y D H hz hy
  exact anneal_stride2d_lt (z * H + y) x (D * H) W h2 hx

/-- 3D row-major index is injective across all `(z, y, x)` coordinates. -/
theorem anneal_stride3d_inj (z1 y1 x1 z2 y2 x2 H W : Nat)
    (hy1 : y1 < H) (hy2 : y2 < H)
    (hx1 : x1 < W) (hx2 : x2 < W)
    (heq : (z1 * H + y1) * W + x1 = (z2 * H + y2) * W + x2) :
    z1 = z2 ∧ y1 = y2 ∧ x1 = x2 := by
  have houter := anneal_stride2d_inj (z1 * H + y1) x1 (z2 * H + y2) x2 W hx1 hx2 heq
  have hinner := anneal_stride2d_inj z1 y1 z2 y2 H hy1 hy2 houter.1
  exact ⟨hinner.1, hinner.2, houter.2⟩

/-- 4D tensor / KV-cache index `((b * H + h) * S + s) * D + d < B * H * S * D`. -/
theorem anneal_stride4d_lt (b h s d B H S D : Nat)
    (hb : b < B) (hh : h < H) (hs : s < S) (hd : d < D) :
    ((b * H + h) * S + s) * D + d < B * H * S * D := by
  have h3 : (b * H + h) * S + s < B * H * S := anneal_stride3d_lt b h s B H S hb hh hs
  exact anneal_stride2d_lt ((b * H + h) * S + s) d (B * H * S) D h3 hd

/-- 4D tensor / KV-cache index is injective across all `(b, h, s, d)` coordinates. -/
theorem anneal_stride4d_inj (b1 h1 s1 d1 b2 h2 s2 d2 H S D : Nat)
    (hh1 : h1 < H) (hh2 : h2 < H)
    (hs1 : s1 < S) (hs2 : s2 < S)
    (hd1 : d1 < D) (hd2 : d2 < D)
    (heq : ((b1 * H + h1) * S + s1) * D + d1 = ((b2 * H + h2) * S + s2) * D + d2) :
    b1 = b2 ∧ h1 = h2 ∧ s1 = s2 ∧ d1 = d2 := by
  have houter := anneal_stride2d_inj ((b1 * H + h1) * S + s1) d1 ((b2 * H + h2) * S + s2) d2 D hd1 hd2 heq
  have hinner := anneal_stride3d_inj b1 h1 s1 b2 h2 s2 H S hh1 hh2 hs1 hs2 houter.1
  exact ⟨hinner.1, hinner.2.1, hinner.2.2, houter.2⟩

-- ============================================================================
-- 3. Collections, Slices, Ring Buffers, Binary Search & Heaps (`Collection`)
-- ============================================================================

/-- Ring buffer next slot `(head + 1) % cap` is strictly below `cap` whenever `cap > 0`. -/
theorem anneal_ring_next_lt (head cap : Nat) (hcap : 0 < cap) :
    (head + 1) % cap < cap :=
  Nat.mod_lt (head + 1) hcap

/-- Ring buffer write slot `(head + len) % cap` is strictly below `cap` whenever `cap > 0`. -/
theorem anneal_ring_slot_lt (head len cap : Nat) (hcap : 0 < cap) :
    (head + len) % cap < cap :=
  Nat.mod_lt (head + len) hcap

/-- Distinct offsets `i < j < cap` in a ring buffer map to distinct slots (no overwrite). -/
theorem anneal_ring_distinct_slots (head i j cap : Nat)
    (hi : i < j) (hj : j < cap) :
    (head + i) % cap ≠ (head + j) % cap := by
  intro heq
  have hpos : 0 < cap := by omega
  have h1 : cap * ((head + i) / cap) + (head + i) % cap = head + i :=
    Nat.div_add_mod (head + i) cap
  have h2 : cap * ((head + j) / cap) + (head + j) % cap = head + j :=
    Nat.div_add_mod (head + j) cap
  have hq : (head + i) / cap < (head + j) / cap ∨ (head + j) / cap ≤ (head + i) / cap := by omega
  rcases hq with hlt | hle
  · have hstep : (head + i) / cap + 1 ≤ (head + j) / cap := by omega
    have hmul : cap * ((head + i) / cap + 1) ≤ cap * ((head + j) / cap) :=
      Nat.mul_le_mul_left cap hstep
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · have hmul : cap * ((head + j) / cap) ≤ cap * ((head + i) / cap) :=
      Nat.mul_le_mul_left cap hle
    omega

/-- Binary search midpoint `lo + (hi - lo) / 2` stays strictly inside `[lo, hi)`. -/
theorem anneal_bsearch_mid_bounds (lo hi : Nat) (h : lo < hi) :
    lo ≤ lo + (hi - lo) / 2 ∧ lo + (hi - lo) / 2 < hi := by
  omega

/-- Binary search left-half narrowing strictly decreases `hi - lo`. -/
theorem anneal_bsearch_shrink_left (lo hi : Nat) (h : lo < hi) :
    (lo + (hi - lo) / 2) - lo < hi - lo := by
  omega

/-- Binary search right-half narrowing strictly decreases `hi - lo`. -/
theorem anneal_bsearch_shrink_right (lo hi : Nat) (h : lo < hi) :
    hi - (lo + (hi - lo) / 2 + 1) < hi - lo := by
  omega

/-- `List.take` + `List.drop` (`split_at`) preserves total length for arbitrary lists. -/
theorem anneal_split_at_len {α : Type} (l : List α) (k : Nat) :
    (l.take k).length + (l.drop k).length = l.length := by
  simp [List.length_take, List.length_drop]
  omega

/-- Subslice indexing `off + i` stays inside `cap` whenever `off + len ≤ cap` and `i < len`. -/
theorem anneal_subslice_bounds (off len cap i : Nat)
    (hsub : off + len ≤ cap) (hi : i < len) :
    off + i < cap := by
  omega

/-- Binary heap parent `(i - 1) / 2` is strictly smaller than `i` for all `i > 0` (termination). -/
theorem anneal_heap_parent_lt (i : Nat) (hi : 0 < i) :
    (i - 1) / 2 < i := by
  omega

/-- Binary heap left and right children `2*i+1` and `2*i+2` are always distinct. -/
theorem anneal_heap_children_distinct (i : Nat) :
    2 * i + 1 ≠ 2 * i + 2 := by
  omega

-- ============================================================================
-- 4. GPU Kernels, SIMD/Warp Strides & Quantized Tensors (`GpuTensor`)
-- ============================================================================

/-- Grid-stride / SIMD-lane loop `k * stride + tid` is injective across `(k, tid)` when `tid < stride`.
    Proves all `for (i = tid; i < N; i += 256)` and `for (d = lane; d < D; d += 32)` writes race-free! -/
theorem anneal_grid_stride_disjoint (k1 tid1 k2 tid2 stride : Nat)
    (ht1 : tid1 < stride) (ht2 : tid2 < stride)
    (heq : k1 * stride + tid1 = k2 * stride + tid2) :
    k1 = k2 ∧ tid1 = tid2 :=
  anneal_stride2d_inj k1 tid1 k2 tid2 stride ht1 ht2 heq

/-- Quantization group lookup `d / g` stays strictly below `D / g` when `d < D` and `g > 0`. -/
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

/-- 4-bit packed byte lookup `d / 2` stays below `D / 2` when `d < D` and `D` is even. -/
theorem anneal_q4_pack_lt (d D : Nat) (hd : d < D) (heven : D % 2 = 0) :
    d / 2 < D / 2 :=
  anneal_quant_group_lt d D 2 hd (by decide) heven

/-- Vectorized `bfloat4`/`float4` access `4 * i + lane` stays below `D` for `i < D / 4`, `lane < 4`. -/
theorem anneal_vec4_offset_lt (i lane D : Nat) (hi : i < D / 4) (hl : lane < 4) :
    4 * i + lane < D := by
  omega

/-- Offset 1D write `off + i` is injective across threads `i1, i2`. -/
theorem anneal_offset_1d_inj (off i1 i2 : Nat) (heq : off + i1 = off + i2) :
    i1 = i2 := by
  omega

-- ============================================================================
-- 5. Constant-Time Cryptography & BitVec Primitives (`Crypto`)
-- ============================================================================

/-- Constant-time bitwise select with all-ones mask selects `a`. -/
theorem anneal_ct_select_true (a b : BitVec 64) :
    (a &&& (BitVec.allOnes 64)) ||| (b &&& ~~~(BitVec.allOnes 64)) = a := by
  bv_decide

/-- Constant-time bitwise select with zero mask selects `b`. -/
theorem anneal_ct_select_false (a b : BitVec 64) :
    (a &&& 0#64) ||| (b &&& ~~~(0#64)) = b := by
  bv_decide

/-- XOR is self-cancelling (`x ^^^ x = 0`). -/
theorem anneal_xor_self_zero (x : BitVec 64) :
    x ^^^ x = 0#64 := by
  bv_decide

/-- XOR stream-cipher involution (`(x ^^^ k) ^^^ k = x`). -/
theorem anneal_xor_involution (x k : BitVec 64) :
    (x ^^^ k) ^^^ k = x := by
  bv_decide

-- ============================================================================
-- 6. Parsers, Monotonic Cursors & Protocol Sequences (`Protocol`)
-- ============================================================================

/-- Advancing a parser cursor by `step > 0` strictly reduces remaining bytes `len - pos` (termination). -/
theorem anneal_cursor_advance_lt (pos step len : Nat)
    (hstep : 0 < step) (hfit : pos + step ≤ len) :
    len - (pos + step) < len - pos := by
  omega

/-- Monotonic sequence / Raft term ordering is transitive. -/
theorem anneal_seq_mono_trans (t1 t2 t3 : Nat) (h12 : t1 < t2) (h23 : t2 < t3) :
    t1 < t3 := by
  omega

end Anneal.Prelude
