-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas

public section

namespace Anneal.Simd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-!
# Zero-TCB SIMD Vector Layouts & Admission (`Anneal.Simd.Layout`)

Canonical `MirTy.simd` abbreviations and Pass-1 kernel-pure layout/admission
theorems for fixed-width packed `#[repr(simd)]` types:
- All 10 `x86_64` `core::arch` vector types implemented by
  `google/zerocopy --cfg feature="simd"` (`__m128`, `__m128d`, `__m128i`,
  `__m256`, `__m256d`, `__m256i`, `__m512`, `__m512d`, `__m512i`, `__m512bh`)
- Portable `core::simd::Simd<T, N>` (both power-of-two naturally aligned and
  non-power-of-two `#[repr(simd, packed)]` vectors)
- General `simdAdmitted` invariant projections, `layoutOfTyV2` exact
  characterization, byte-size agreement with `[T; N]`, and fail-closed
  rejections for zero lanes and excessive lane counts.
-/

/-! ## 1. Canonical `x86_64` & Portable SIMD Type Abbreviations -/

/-- `core::arch::x86_64::__m128`: 4 × `f32`, 16 bytes, 16-byte aligned. -/
abbrev m128Ty : MirTy := .simd (.float .f32) 4 4

/-- `core::arch::x86_64::__m128d`: 2 × `f64`, 16 bytes, 16-byte aligned. -/
abbrev m128dTy : MirTy := .simd (.float .f64) 2 4

/-- `core::arch::x86_64::__m128i`: 2 × `i64`, 16 bytes, 16-byte aligned. -/
abbrev m128iTy : MirTy := .simd (.int .i64 true) 2 4

/-- `core::arch::x86_64::__m256`: 8 × `f32`, 32 bytes, 32-byte aligned. -/
abbrev m256Ty : MirTy := .simd (.float .f32) 8 5

/-- `core::arch::x86_64::__m256d`: 4 × `f64`, 32 bytes, 32-byte aligned. -/
abbrev m256dTy : MirTy := .simd (.float .f64) 4 5

/-- `core::arch::x86_64::__m256i`: 4 × `i64`, 32 bytes, 32-byte aligned. -/
abbrev m256iTy : MirTy := .simd (.int .i64 true) 4 5

/-- `core::arch::x86_64::__m512`: 16 × `f32`, 64 bytes, 64-byte aligned. -/
abbrev m512Ty : MirTy := .simd (.float .f32) 16 6

/-- `core::arch::x86_64::__m512d`: 8 × `f64`, 64 bytes, 64-byte aligned. -/
abbrev m512dTy : MirTy := .simd (.float .f64) 8 6

/-- `core::arch::x86_64::__m512i`: 8 × `i64`, 64 bytes, 64-byte aligned. -/
abbrev m512iTy : MirTy := .simd (.int .i64 true) 8 6

/-- `core::arch::x86_64::__m512bh`: 32 × `u16`, 64 bytes, 64-byte aligned. -/
abbrev m512bhTy : MirTy := .simd (.int .i16 false) 32 6

/-- Fixed-width portable `core::simd::Simd<T, N>` vector descriptor. -/
abbrev portableSimdTy (elem : SimdElemTy)
    (lanes alignLog2 : Nat) : MirTy :=
  .simd elem lanes alignLog2

/-! ## 2. Structural Equality Helpers -/

private theorem intWidth_beq_refl (w : IntWidth) : IntWidth.beq w w = true := by
  cases w <;> rfl

private theorem floatWidth_beq_refl (w : FloatWidth) :
    FloatWidth.beq w w = true := by
  cases w <;> rfl

private theorem bool_beq_refl (b : Bool) : (b == b) = true := by
  cases b <;> rfl

/-- Reflexivity of `SimdElemTy.beq`. -/
theorem simdElemTy_beq_refl (elem : SimdElemTy) :
    SimdElemTy.beq elem elem = true := by
  cases elem with
  | int w s =>
    dsimp only [SimdElemTy.beq]
    rw [intWidth_beq_refl, bool_beq_refl]
    rfl
  | float w => exact floatWidth_beq_refl w

/-- Reflexivity of `MirTy.beq` on `MirTy.simd`. -/
theorem mirTy_beq_simd_refl (elem : SimdElemTy) (lanes alignLog2 : Nat) :
    MirTy.beq (.simd elem lanes alignLog2) (.simd elem lanes alignLog2) =
      true := by
  dsimp only [MirTy.beq]
  rw [simdElemTy_beq_refl, nat_beq_refl, nat_beq_refl]
  rfl

/-- Reflexivity of `MirTy.beq` on `SimdElemTy.toMirTy`. -/
theorem mirTy_beq_simdElem_toMirTy_refl (elem : SimdElemTy) :
    MirTy.beq elem.toMirTy elem.toMirTy = true := by
  cases elem with
  | int w s =>
    dsimp only [SimdElemTy.toMirTy, MirTy.beq]
    rw [intWidth_beq_refl, bool_beq_refl]
    rfl
  | float w => exact floatWidth_beq_refl w

/-- Reflexivity of `MirTy.beq` on `[T; N]` for a SIMD lane element `T`. -/
theorem mirTy_beq_array_simdElem_refl (elem : SimdElemTy) (lanes : Nat) :
    MirTy.beq (.array elem.toMirTy lanes) (.array elem.toMirTy lanes) =
      true := by
  dsimp only [MirTy.beq]
  rw [nat_beq_refl, mirTy_beq_simdElem_toMirTy_refl]
  rfl

/-! ## 3. Admission Invariants & Layout Characterization -/

/-- Every admitted packed SIMD vector has at least one lane (`0 < lanes`). -/
theorem simdAdmitted_lanes_pos {elem : SimdElemTy} {lanes alignLog2 : Nat}
    (h : simdAdmitted elem lanes alignLog2 = true) :
    0 < lanes := by
  unfold simdAdmitted at h
  dsimp only at h
  exact (nat_blt_iff 0 lanes).mp
    (bool_and_left (bool_and_left (bool_and_left (bool_and_left
      (bool_and_left h)))))

/-- Every admitted packed SIMD vector obeys `rustc`'s `MAX_SIMD_LANES` cap. -/
theorem simdAdmitted_lanes_le_max {elem : SimdElemTy} {lanes alignLog2 : Nat}
    (h : simdAdmitted elem lanes alignLog2 = true) :
    lanes ≤ 32768 := by
  unfold simdAdmitted at h
  dsimp only at h
  exact (nat_ble_iff lanes 32768).mp
    (bool_and_right (bool_and_left (bool_and_left (bool_and_left
      (bool_and_left h)))))

/-- Every admitted packed SIMD vector fits within `obj_size_bound` (`2^61`). -/
theorem simdAdmitted_size_lt {elem : SimdElemTy} {lanes alignLog2 : Nat}
    (h : simdAdmitted elem lanes alignLog2 = true) :
    lanes * elem.byteSize < Nat.pow 2 61 := by
  unfold simdAdmitted at h
  dsimp only at h
  exact (nat_blt_iff (lanes * elem.byteSize) (Nat.pow 2 61)).mp
    (bool_and_right (bool_and_left (bool_and_left (bool_and_left h))))

/-- Every admitted packed SIMD vector is at least as aligned as its lane
element (`elem.alignLog2 ≤ alignLog2`). -/
theorem simdAdmitted_align_ge_elem {elem : SimdElemTy} {lanes alignLog2 : Nat}
    (h : simdAdmitted elem lanes alignLog2 = true) :
    elem.alignLog2 ≤ alignLog2 := by
  unfold simdAdmitted at h
  dsimp only at h
  exact (nat_ble_iff elem.alignLog2 alignLog2).mp
    (bool_and_right (bool_and_left (bool_and_left h)))

/-- Every admitted packed SIMD vector obeys `rustc_abi::Align::MAX`
(`alignLog2 ≤ 29`). -/
theorem simdAdmitted_align_le_max {elem : SimdElemTy} {lanes alignLog2 : Nat}
    (h : simdAdmitted elem lanes alignLog2 = true) :
    alignLog2 ≤ 29 := by
  unfold simdAdmitted at h
  dsimp only at h
  exact (nat_ble_iff alignLog2 29).mp (bool_and_right (bool_and_left h))

/-- Every admitted packed SIMD vector's byte size is an exact multiple of its
alignment (`2^alignLog2 ∣ lanes * elem.byteSize`, zero trailing padding). -/
theorem simdAdmitted_size_mod_align {elem : SimdElemTy} {lanes alignLog2 : Nat}
    (h : simdAdmitted elem lanes alignLog2 = true) :
    Nat.mod (lanes * elem.byteSize) (Nat.pow 2 alignLog2) = 0 := by
  unfold simdAdmitted at h
  dsimp only at h
  exact (nat_beq_iff _ 0).mp (bool_and_right h)

/-- Zero-lane SIMD vectors are unconditionally rejected. -/
theorem simdAdmitted_zero_lanes (elem : SimdElemTy) (alignLog2 : Nat) :
    simdAdmitted elem 0 alignLog2 = false := rfl

/-- SIMD vectors above `rustc`'s 32768-lane bound are rejected. -/
theorem simdAdmitted_over_max_lanes (elem : SimdElemTy) (alignLog2 : Nat) :
    simdAdmitted elem 32769 alignLog2 = false := rfl

/-- Exact Profile v2 layout of an admitted packed SIMD vector. -/
theorem layoutOfTyV2_simd {elem : SimdElemTy} {lanes alignLog2 : Nat}
    (h : simdAdmitted elem lanes alignLog2 = true) :
    layoutOfTyV2 (.simd elem lanes alignLog2) =
      some ⟨lanes * elem.byteSize, alignLog2⟩ := by
  unfold layoutOfTyV2 layoutOfTy layoutOfPtrOrRangeV2
  dsimp only
  rw [h]
  rfl

/-- Unadmitted SIMD descriptors fail closed with `layoutOfTyV2 = none`. -/
theorem layoutOfTyV2_simd_none {elem : SimdElemTy} {lanes alignLog2 : Nat}
    (h : simdAdmitted elem lanes alignLog2 = false) :
    layoutOfTyV2 (.simd elem lanes alignLog2) = none := by
  unfold layoutOfTyV2 layoutOfTy layoutOfPtrOrRangeV2
  dsimp only
  rw [h]
  rfl

/-- Every `SimdElemTy` has natural scalar layout matching `byteSize` and
`alignLog2`. -/
theorem layoutOfArrayV2_simdElem (elem : SimdElemTy) :
    layoutOfArrayV2 elem.toMirTy = some ⟨elem.byteSize, elem.alignLog2⟩ := by
  cases elem with
  | int w s => cases w <;> rfl
  | float w => cases w <;> rfl

/-- Exact Profile v2 layout of the lane-matched fixed array `[T; N]`. -/
theorem layoutOfTyV2_array_simdElem (elem : SimdElemTy) (lanes : Nat) :
    layoutOfTyV2 (.array elem.toMirTy lanes) =
      some ⟨lanes * elem.byteSize, elem.alignLog2⟩ := by
  change (match layoutOfArrayV2 elem.toMirTy with
    | none => (none : Option LayoutData)
    | some elemLay => some ⟨lanes * elemLay.size, elemLay.alignLog2⟩) =
    some ⟨lanes * elem.byteSize, elem.alignLog2⟩
  rw [layoutOfArrayV2_simdElem]

/-- Packed SIMD vectors have zero trailing padding: their byte size equals the
byte size of `[T; N]`, and their alignment is at least `[T; N]`'s alignment. -/
theorem simd_layout_matches_array_size {elem : SimdElemTy}
    {lanes alignLog2 : Nat} (h : simdAdmitted elem lanes alignLog2 = true) :
    ∃ (simdLay arrLay : LayoutData),
      layoutOfTyV2 (.simd elem lanes alignLog2) = some simdLay ∧
      layoutOfTyV2 (.array elem.toMirTy lanes) = some arrLay ∧
      simdLay.size = arrLay.size ∧
      arrLay.alignLog2 ≤ simdLay.alignLog2 :=
  ⟨⟨lanes * elem.byteSize, alignLog2⟩,
   ⟨lanes * elem.byteSize, elem.alignLog2⟩,
   layoutOfTyV2_simd h,
   layoutOfTyV2_array_simdElem elem lanes,
   rfl,
   simdAdmitted_align_ge_elem h⟩

/-! ## 4. Profile v2 Type Predicate Equivalences -/

theorem isSupportedV2DataTy_simd (elem : SimdElemTy) (lanes alignLog2 : Nat) :
    isSupportedV2DataTy (.simd elem lanes alignLog2) =
      simdAdmitted elem lanes alignLog2 := rfl

theorem isSupportedV2LocalTy_simd (elem : SimdElemTy) (lanes alignLog2 : Nat) :
    isSupportedV2LocalTy (.simd elem lanes alignLog2) =
      simdAdmitted elem lanes alignLog2 := rfl

theorem isSizedNoRefV2Ty_simd (elem : SimdElemTy) (lanes alignLog2 : Nat) :
    isSizedNoRefV2Ty (.simd elem lanes alignLog2) =
      simdAdmitted elem lanes alignLog2 := rfl

theorem isInhabitedV2Ty_simd (elem : SimdElemTy) (lanes alignLog2 : Nat) :
    isInhabitedV2Ty (.simd elem lanes alignLog2) =
      simdAdmitted elem lanes alignLog2 := rfl

theorem isTransmuteDataTyV2_simd (elem : SimdElemTy) (lanes alignLog2 : Nat) :
    isTransmuteDataTyV2 (.simd elem lanes alignLog2) =
      simdAdmitted elem lanes alignLog2 := rfl

theorem tyHasRefV2_simd (elem : SimdElemTy) (lanes alignLog2 : Nat) :
    tyHasRefV2 (.simd elem lanes alignLog2) = false := rfl

theorem tyHasRawPtrV2_simd (elem : SimdElemTy) (lanes alignLog2 : Nat) :
    tyHasRawPtrV2 (.simd elem lanes alignLog2) = false := rfl

theorem tyHasDynV2_simd (elem : SimdElemTy) (lanes alignLog2 : Nat) :
    tyHasDynV2 (.simd elem lanes alignLog2) = false := rfl

theorem tyNeedsDropV2_simd (elem : SimdElemTy) (lanes alignLog2 : Nat) :
    tyNeedsDropV2 (.simd elem lanes alignLog2) = false := rfl

theorem copyReprOfTyV2_simd (elem : SimdElemTy) (lanes alignLog2 : Nat) :
    copyReprOfTyV2 (.simd elem lanes alignLog2) = .memoryCopy := rfl

/-! ## 5. Concrete `zerocopy` `x86_64` Vector Layout Certificates -/

/-- Exact `size` and `alignLog2` of all 10
`google/zerocopy --cfg feature="simd"` `x86_64` vector types under
`layoutOfTyV2`. -/
theorem zerocopy_x86_64_simd_layouts :
    layoutOfTyV2 m128Ty = some ⟨16, 4⟩ ∧
    layoutOfTyV2 m128dTy = some ⟨16, 4⟩ ∧
    layoutOfTyV2 m128iTy = some ⟨16, 4⟩ ∧
    layoutOfTyV2 m256Ty = some ⟨32, 5⟩ ∧
    layoutOfTyV2 m256dTy = some ⟨32, 5⟩ ∧
    layoutOfTyV2 m256iTy = some ⟨32, 5⟩ ∧
    layoutOfTyV2 m512Ty = some ⟨64, 6⟩ ∧
    layoutOfTyV2 m512dTy = some ⟨64, 6⟩ ∧
    layoutOfTyV2 m512iTy = some ⟨64, 6⟩ ∧
    layoutOfTyV2 m512bhTy = some ⟨64, 6⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All 10 `x86_64` `zerocopy` SIMD types are admitted Profile v2 data, local,
and transmute types. -/
theorem zerocopy_x86_64_simd_admitted :
    isSupportedV2DataTy m128Ty = true ∧
    isSupportedV2DataTy m128dTy = true ∧
    isSupportedV2DataTy m128iTy = true ∧
    isSupportedV2DataTy m256Ty = true ∧
    isSupportedV2DataTy m256dTy = true ∧
    isSupportedV2DataTy m256iTy = true ∧
    isSupportedV2DataTy m512Ty = true ∧
    isSupportedV2DataTy m512dTy = true ∧
    isSupportedV2DataTy m512iTy = true ∧
    isSupportedV2DataTy m512bhTy = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Simd

end
