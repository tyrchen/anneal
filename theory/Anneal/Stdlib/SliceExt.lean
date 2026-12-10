-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Stdlib.Common
public import Anneal.Stdlib.Slice

public section

namespace Anneal.Stdlib.SliceExt

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.Slice

/-!
# Zero-TCB Verified `core::slice` Indexing & Subslice Contracts
  (`Anneal.Stdlib.SliceExt`)

Pure value-level subslice specifications, algebraic laws, trusted `CoreCallOp`
and `CoreContracts` bridges, and Profile v2 operational wrapper models for the
six slice indexing and subslicing `CoreCallOp` contracts:
- `CoreCallOp.sliceGetUncheckedRangeTo` (`<[T]>::get_unchecked(..end)`)
- `CoreCallOp.sliceGetUncheckedRangeFrom` (`<[T]>::get_unchecked(start..)`)
- `CoreCallOp.sliceGetUncheckedRange` (`<[T]>::get_unchecked(start..end)`)
- `CoreCallOp.sliceGetUncheckedIndex` (`<[T]>::get_unchecked(idx)`)
- `CoreCallOp.sliceIndexRange` (both `&[T]`/`&mut [T]` slice and
  `&[T; N]`/`&mut [T; N]` array receivers)
- `CoreCallOp.sliceIndexRangeFrom` (both slice and array receivers)

Bridges cover in-bounds success (matching pure subslice lengths and
`specSliceGet` bounds), out-of-bounds UB (`.error .undefined` for
`get_unchecked*`), safe out-of-bounds panics (`.panicked` for
`Index<Range<usize>>` and `Index<RangeFrom<usize>>`, mapping to
`PureStdlibAbortV2` under `--panic abort`), forbidden `&T` -> `&mut T`
mutability-upgrade UB, and array lengths `>= 2^64` failing closed with
`.fault .unsupported`. For `[u8]` slices, `u8_subslice_ptrAdd_and_refValid`
proves subslice pointer-offset and reference validity preservation directly from
input slice validity.

Gap: the Profile v2 MIR bodies use synthetic
`anneal::stdlib_model::slice_ext::*` identities and invoke the trusted
`CoreCallOp` dispatch (`CoreDispatchV2` and `CoreContracts`) rather than
lowering pure-Rust sysroot `core::slice::index` MIR or linking automatically to
captured sysroot `core` or `zerocopy` items.
`sliceGetUncheckedRange{To,From,}` are restricted by `CoreDispatchV2` to integer
elements `.int w s`, and `sliceGetUncheckedIndex` / `sliceIndexRange{,From}` are
restricted to `isSizedNoRefV2Ty` elements. General-element operational theorems
take `ptrAddInMem` and returned-reference `refValidInMem` as caller hypotheses
(discharged automatically for `[u8]` subslices via
`u8_subslice_ptrAdd_and_refValid`). Unwinding panic handlers and
`RangeInclusive` / `RangeToInclusive` / `RangeFull` indexing remain follow-up
work.
-/

/-! ## Pure Subslice Specifications & Algebraic Laws -/

/-- Pure specification of checked slice range indexing `xs[startOff..endOff]`,
returning `some ((xs.drop startOff).take (endOff - startOff))` iff
`startOff ≤ endOff ≤ xs.length`. -/
@[expose] def specSliceSubslice {α : Type} (xs : List α)
    (startOff endOff : Nat) : Option (List α) :=
  if Nat.ble startOff endOff && Nat.ble endOff xs.length then
    some ((xs.drop startOff).take (endOff - startOff))
  else
    none

/-- Pure specification of `xs[..endOff]` (`RangeTo`), defined as
`specSliceSubslice xs 0 endOff`. -/
@[expose] def specSliceRangeTo {α : Type} (xs : List α) (endOff : Nat) :
    Option (List α) :=
  specSliceSubslice xs 0 endOff

/-- Pure specification of `xs[startOff..]` (`RangeFrom`), defined as
`specSliceSubslice xs startOff xs.length`. -/
@[expose] def specSliceRangeFrom {α : Type} (xs : List α) (startOff : Nat) :
    Option (List α) :=
  specSliceSubslice xs startOff xs.length

private theorem list_drop_nil {α : Type} :
    ∀ n : Nat, ([].drop n : List α) = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem list_take_nil {α : Type} :
    ∀ n : Nat, ([].take n : List α) = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem list_take_length_eq_self {α : Type} :
    ∀ xs : List α, xs.take xs.length = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (list_take_length_eq_self xs)

private theorem list_length_take_of_le {α : Type} :
    ∀ {n : Nat} {xs : List α}, n ≤ xs.length → (xs.take n).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => by cases h
  | n + 1, _ :: xs, h =>
    congrArg Nat.succ (list_length_take_of_le (Nat.le_of_succ_le_succ h))

private theorem list_length_drop {α : Type} :
    ∀ (n : Nat) (xs : List α), (xs.drop n).length = xs.length - n
  | 0, xs => (Nat.sub_zero xs.length).symm
  | n + 1, [] => (Nat.zero_sub (n + 1)).symm
  | n + 1, _ :: xs => by
    change (xs.drop n).length = (xs.length + 1) - (n + 1)
    rw [list_length_drop n xs, Nat.succ_sub_succ]

private theorem list_take_take_le {α : Type} :
    ∀ (a b : Nat) (xs : List α), a ≤ b → (xs.take b).take a = xs.take a
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => by cases h
  | _ + 1, _ + 1, [], _ => rfl
  | a + 1, b + 1, x :: xs, h =>
    congrArg (x :: ·) (list_take_take_le a b xs (Nat.le_of_succ_le_succ h))

private theorem list_take_drop {α : Type} :
    ∀ (o l : Nat) (xs : List α), (xs.take l).drop o = (xs.drop o).take (l - o)
  | 0, l, xs => by
    change xs.take l = xs.take (l - 0)
    rw [Nat.sub_zero]
  | o + 1, 0, xs => by
    rw [Nat.zero_sub]
    change ([].drop (o + 1) : List α) = (xs.drop (o + 1)).take 0
    exact list_drop_nil (o + 1)
  | o + 1, l + 1, [] => by
    change ([].drop (o + 1) : List α) =
      ([].drop (o + 1)).take ((l + 1) - (o + 1))
    rw [list_drop_nil, list_take_nil]
  | o + 1, l + 1, _ :: xs => by
    change (xs.take l).drop o = (xs.drop o).take ((l + 1) - (o + 1))
    rw [Nat.succ_sub_succ]
    exact list_take_drop o l xs

private theorem list_drop_drop {α : Type} :
    ∀ (a b : Nat) (xs : List α), (xs.drop a).drop b = xs.drop (a + b)
  | 0, b, xs => by
    change xs.drop b = xs.drop (0 + b)
    rw [Nat.zero_add]
  | a + 1, b, [] => by
    rw [list_drop_nil, list_drop_nil, list_drop_nil]
  | a + 1, b, x :: xs => by
    change (xs.drop a).drop b = (x :: xs).drop ((a + 1) + b)
    rw [Nat.succ_add]
    exact list_drop_drop a b xs

private theorem nat_sub_le_sub_right :
    ∀ {a b : Nat} (c : Nat), a ≤ b → a - c ≤ b - c
  | _, _, 0, h => by rw [Nat.sub_zero, Nat.sub_zero]; exact h
  | 0, _, _ + 1, _ => by rw [Nat.zero_sub]; exact Nat.zero_le _
  | _ + 1, 0, _ + 1, h => by cases h
  | a + 1, b + 1, c + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact nat_sub_le_sub_right c (Nat.le_of_succ_le_succ h)

private theorem nat_add_sub_add_left :
    ∀ (k a b : Nat), (k + a) - (k + b) = a - b
  | 0, a, b => by rw [Nat.zero_add, Nat.zero_add]
  | k + 1, a, b => by
    rw [Nat.succ_add, Nat.succ_add, Nat.succ_sub_succ]
    exact nat_add_sub_add_left k a b

private theorem specSliceGet_take_lt {α : Type} :
    ∀ (xs : List α) (n i : Nat),
      i < n → specSliceGet (xs.take n) i = specSliceGet xs i
  | [], 0, _, h => by cases h
  | [], _ + 1, _, _ => rfl
  | _ :: _, 0, _, h => by cases h
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: xs, n + 1, i + 1, h =>
    specSliceGet_take_lt xs n i (Nat.lt_of_succ_lt_succ h)

private theorem specSliceGet_drop {α : Type} :
    ∀ (xs : List α) (k i : Nat),
      specSliceGet (xs.drop k) i = specSliceGet xs (k + i)
  | xs, 0, i => congrArg (specSliceGet xs) (Nat.zero_add i).symm
  | [], _ + 1, _ => rfl
  | _ :: xs, k + 1, i => by
    rw [Nat.succ_add]
    exact specSliceGet_drop xs k i

/-- `specSliceSubslice xs startOff endOff` succeeds iff
`startOff ≤ endOff ∧ endOff ≤ xs.length`. -/
theorem specSliceSubslice_some_iff {α : Type} (xs : List α)
    (startOff endOff : Nat) :
    specSliceSubslice xs startOff endOff =
        some ((xs.drop startOff).take (endOff - startOff)) ↔
      (startOff ≤ endOff ∧ endOff ≤ xs.length) := by
  unfold specSliceSubslice
  cases h : (Nat.ble startOff endOff && Nat.ble endOff xs.length) with
  | true =>
    have ⟨h1, h2⟩ := (bool_and_iff _ _).mp h
    exact ⟨fun _ => ⟨(nat_ble_iff _ _).mp h1, (nat_ble_iff _ _).mp h2⟩,
      fun _ => rfl⟩
  | false =>
    constructor
    · intro hEq; cases hEq
    · intro ⟨h1, h2⟩
      have ht : (Nat.ble startOff endOff && Nat.ble endOff xs.length) = true := by
        rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2]; rfl
      rw [h] at ht; cases ht

/-- `specSliceSubslice xs startOff endOff` returns `none` iff
`endOff < startOff ∨ xs.length < endOff`. -/
theorem specSliceSubslice_none_iff {α : Type} (xs : List α)
    (startOff endOff : Nat) :
    specSliceSubslice xs startOff endOff = none ↔
      (endOff < startOff ∨ xs.length < endOff) := by
  unfold specSliceSubslice
  cases h : (Nat.ble startOff endOff && Nat.ble endOff xs.length) with
  | false =>
    constructor
    · intro _
      cases (bool_and_eq_false_iff _ _).mp h with
      | inl h1 => exact Or.inl ((nat_ble_false_iff _ _).mp h1)
      | inr h2 => exact Or.inr ((nat_ble_false_iff _ _).mp h2)
    · intro _; rfl
  | true =>
    have ⟨h1, h2⟩ := (bool_and_iff _ _).mp h
    constructor
    · intro hEq; cases hEq
    · intro hOr
      cases hOr with
      | inl hLt =>
        exact False.elim (Nat.not_lt_of_ge ((nat_ble_iff _ _).mp h1) hLt)
      | inr hLt =>
        exact False.elim (Nat.not_lt_of_ge ((nat_ble_iff _ _).mp h2) hLt)

/-- Unpack bounds and exact slice value from
`specSliceSubslice xs startOff endOff = some sub`. -/
theorem specSliceSubslice_bounds_and_eq {α : Type} {xs sub : List α}
    {startOff endOff : Nat}
    (h : specSliceSubslice xs startOff endOff = some sub) :
    startOff ≤ endOff ∧ endOff ≤ xs.length ∧
      sub = (xs.drop startOff).take (endOff - startOff) := by
  unfold specSliceSubslice at h
  cases hB : (Nat.ble startOff endOff && Nat.ble endOff xs.length) with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h
    injection h with hSub
    have ⟨h1, h2⟩ := (bool_and_iff _ _).mp hB
    exact ⟨(nat_ble_iff _ _).mp h1, (nat_ble_iff _ _).mp h2, hSub.symm⟩

/-- Any successful `specSliceSubslice xs startOff endOff = some sub` has length
`endOff - startOff`. -/
theorem specSliceSubslice_length {α : Type} {xs sub : List α}
    {startOff endOff : Nat}
    (h : specSliceSubslice xs startOff endOff = some sub) :
    sub.length = endOff - startOff := by
  let ⟨_, hEndLe, hSub⟩ := specSliceSubslice_bounds_and_eq h
  rw [hSub]
  apply list_length_take_of_le
  rw [list_length_drop]
  exact nat_sub_le_sub_right startOff hEndLe

/-- Full-range subslice `0..xs.length` returns `xs` unchanged. -/
theorem specSliceSubslice_full {α : Type} (xs : List α) :
    specSliceSubslice xs 0 xs.length = some xs := by
  have h := (specSliceSubslice_some_iff xs 0 xs.length).mpr
    ⟨Nat.zero_le xs.length, Nat.le_refl xs.length⟩
  rw [Nat.sub_zero] at h
  change specSliceSubslice xs 0 xs.length = some (xs.take xs.length) at h
  rw [list_take_length_eq_self] at h
  exact h

/-- Empty in-bounds subslice `startOff..startOff` (`startOff ≤ xs.length`)
returns `some []`. -/
theorem specSliceSubslice_empty {α : Type} {xs : List α} {startOff : Nat}
    (hLe : startOff ≤ xs.length) :
    specSliceSubslice xs startOff startOff = some [] := by
  have h := (specSliceSubslice_some_iff xs startOff startOff).mpr
    ⟨Nat.le_refl startOff, hLe⟩
  rw [Nat.sub_self] at h
  exact h

/-- Indexing into a subslice `sub = xs[startOff..endOff]` at
`i < endOff - startOff` agrees with `specSliceGet xs (startOff + i)`. -/
theorem specSliceSubslice_get {α : Type} {xs sub : List α}
    {startOff endOff i : Nat}
    (h : specSliceSubslice xs startOff endOff = some sub)
    (hLt : i < endOff - startOff) :
    specSliceGet sub i = specSliceGet xs (startOff + i) := by
  let ⟨_, _, hSub⟩ := specSliceSubslice_bounds_and_eq h
  rw [hSub, specSliceGet_take_lt (xs.drop startOff) (endOff - startOff) i hLt,
    specSliceGet_drop xs startOff i]

/-- `specSliceRangeTo xs endOff` agrees with `xs.take endOff` when
`endOff ≤ xs.length`. -/
theorem specSliceRangeTo_eq_take {α : Type} {xs : List α} {endOff : Nat}
    (hLe : endOff ≤ xs.length) :
    specSliceRangeTo xs endOff = some (xs.take endOff) := by
  unfold specSliceRangeTo
  have h := (specSliceSubslice_some_iff xs 0 endOff).mpr
    ⟨Nat.zero_le endOff, hLe⟩
  rw [Nat.sub_zero] at h
  exact h

/-- `specSliceRangeTo xs endOff` returns `none` iff `xs.length < endOff`. -/
theorem specSliceRangeTo_none_iff {α : Type} (xs : List α) (endOff : Nat) :
    specSliceRangeTo xs endOff = none ↔ xs.length < endOff := by
  unfold specSliceRangeTo
  constructor
  · intro h
    cases (specSliceSubslice_none_iff xs 0 endOff).mp h with
    | inl hLt => cases hLt
    | inr hGt => exact hGt
  · intro hGt
    exact (specSliceSubslice_none_iff xs 0 endOff).mpr (Or.inr hGt)

/-- `specSliceRangeFrom xs startOff` agrees with `xs.drop startOff` when
`startOff ≤ xs.length`. -/
theorem specSliceRangeFrom_eq_drop {α : Type} {xs : List α} {startOff : Nat}
    (hLe : startOff ≤ xs.length) :
    specSliceRangeFrom xs startOff = some (xs.drop startOff) := by
  unfold specSliceRangeFrom
  have h := (specSliceSubslice_some_iff xs startOff xs.length).mpr
    ⟨hLe, Nat.le_refl xs.length⟩
  have hLen : (xs.drop startOff).length = xs.length - startOff :=
    list_length_drop startOff xs
  rw [← hLen, list_take_length_eq_self] at h
  exact h

/-- `specSliceRangeFrom xs startOff` returns `none` iff
`xs.length < startOff`. -/
theorem specSliceRangeFrom_none_iff {α : Type} (xs : List α) (startOff : Nat) :
    specSliceRangeFrom xs startOff = none ↔ xs.length < startOff := by
  unfold specSliceRangeFrom
  constructor
  · intro h
    cases (specSliceSubslice_none_iff xs startOff xs.length).mp h with
    | inl hGt => exact hGt
    | inr hLt => exact False.elim (Nat.lt_irrefl xs.length hLt)
  · intro hGt
    exact (specSliceSubslice_none_iff xs startOff xs.length).mpr (Or.inl hGt)

/-- `specSliceSplitAt xs mid = some (pre, suf)` agrees with `specSliceRangeTo`
for `pre`, `specSliceRangeFrom` for `suf`, and `pre ++ suf = xs`. -/
theorem specSliceRangeTo_rangeFrom_of_splitAt {α : Type}
    {xs pre suf : List α} {mid : Nat}
    (h : specSliceSplitAt xs mid = some (pre, suf)) :
    specSliceRangeTo xs mid = some pre ∧
      specSliceRangeFrom xs mid = some suf ∧
      pre ++ suf = xs := by
  have hRec := specSliceSplitAt_reconstruct h
  unfold specSliceSplitAt at h
  cases hB : Nat.ble mid xs.length with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h
    injection h with hPair
    injection hPair with h1 h2
    subst h1; subst h2
    have hLe := (nat_ble_iff mid xs.length).mp hB
    exact ⟨specSliceRangeTo_eq_take hLe, specSliceRangeFrom_eq_drop hLe, hRec⟩

/-- Subslice composition law:
`(xs[s1..e1])[s2..e2] = xs[s1 + s2 .. s1 + e2]`. -/
theorem specSliceSubslice_compose {α : Type} {xs mid out : List α}
    {s1 e1 s2 e2 : Nat}
    (h1 : specSliceSubslice xs s1 e1 = some mid)
    (h2 : specSliceSubslice mid s2 e2 = some out) :
    specSliceSubslice xs (s1 + s2) (s1 + e2) = some out := by
  let ⟨hS1E1, hE1Len, hMid⟩ := specSliceSubslice_bounds_and_eq h1
  let ⟨hS2E2, hE2Mid, hOut⟩ := specSliceSubslice_bounds_and_eq h2
  have hMidLen : mid.length = e1 - s1 := specSliceSubslice_length h1
  rw [hMidLen] at hE2Mid
  have hStartLeEnd : s1 + s2 ≤ s1 + e2 := Nat.add_le_add_left hS2E2 s1
  have hEndLeLen : s1 + e2 ≤ xs.length :=
    Nat.le_trans (Nat.add_le_add_left hE2Mid s1)
      (by rw [Nat.add_sub_of_le hS1E1]; exact hE1Len)
  have hSub := (specSliceSubslice_some_iff xs (s1 + s2) (s1 + e2)).mpr
    ⟨hStartLeEnd, hEndLeLen⟩
  rw [nat_add_sub_add_left] at hSub
  rw [hSub]
  apply congrArg some
  rw [hOut, hMid, list_take_drop, list_drop_drop,
    list_take_take_le (e2 - s2) ((e1 - s1) - s2) (xs.drop (s1 + s2))
      (nat_sub_le_sub_right s2 hE2Mid)]

/-! ## `CoreDispatchV2` & `CoreContracts` Bridges -/

/-- `sliceGetUncheckedCheck` returns `.ok (.slicePtr p' (endOff - startOff))`
when `startOff ≤ endOff ≤ len` and `ptrAddInMem` succeeds. -/
theorem sliceGetUncheckedCheck_ok {m : MemoryState} {p p' : PtrVal}
    {len startOff endOff elemSize : Nat}
    (hStartLe : startOff ≤ endOff) (hEndLe : endOff ≤ len)
    (hAdd : ptrAddInMem m elemSize p startOff = .ok p') :
    sliceGetUncheckedCheck m p len startOff endOff elemSize =
      .ok (.slicePtr p' (UInt64.ofNat (endOff - startOff))) := by
  unfold sliceGetUncheckedCheck
  have hGuard : (!Nat.ble startOff endOff || !Nat.ble endOff len) = false := by
    rw [Nat.ble_eq_true_of_le hStartLe, Nat.ble_eq_true_of_le hEndLe]; rfl
  rw [ite_bool_false hGuard, hAdd] <;> rfl

/-- `sliceGetUncheckedCheck` faults with `.undefined` when
`endOff < startOff ∨ len < endOff`. -/
theorem sliceGetUncheckedCheck_ub_of_oob {m : MemoryState} {p : PtrVal}
    {len startOff endOff elemSize : Nat}
    (hOob : endOff < startOff ∨ len < endOff) :
    sliceGetUncheckedCheck m p len startOff endOff elemSize =
      .error .undefined := by
  unfold sliceGetUncheckedCheck
  have hGuard : (!Nat.ble startOff endOff || !Nat.ble endOff len) = true := by
    cases hOob with
    | inl hGt => rw [(nat_ble_false_iff _ _).mpr hGt]; rfl
    | inr hGt =>
      rw [(nat_ble_false_iff _ _).mpr hGt]
      cases Nat.ble startOff endOff <;> rfl
  rw [ite_bool_true hGuard] <;> rfl

private theorem int_slice_match_guard_false (w : IntWidth) (s : Bool) :
    (!IntWidth.beq w w || !(s == s)) = false := by
  rw [stdlib_intWidth_beq_refl w, beq_self_eq_true s]; rfl

/-- Characterization of trusted `CoreCallOp.sliceGetUncheckedRangeTo` on any
integer slice `[int(w, s)]` when `endOff ≤ len`. -/
theorem coreCall_sliceGetUncheckedRangeTo_ok {m : MemoryState}
    {inMut outMut : Mutability} {w : IntWidth} {s : Bool}
    {p p' : PtrVal} {len endOff : UInt64}
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) = .ok ())
    (hEndLe : endOff.toNat ≤ len.toNat)
    (hAdd : ptrAddInMem m w.byteSize p 0 = .ok p') :
    execCoreCallOp m .sliceGetUncheckedRangeTo
        [(.ref inMut (.slice (.int w s)), .slicePtr p len),
         (.rangeTo (.int .isize false), .rangeTo endOff)]
        (.ref outMut (.slice (.int w s))) =
      .ok (.slicePtr p' (UInt64.ofNat endOff.toNat)) := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (int_slice_match_guard_false w s),
    ite_bool_false hNoUpgrade, hRef]
  dsimp only
  have hCheck := sliceGetUncheckedCheck_ok (Nat.zero_le endOff.toNat) hEndLe hAdd
  rw [Nat.sub_zero] at hCheck
  exact hCheck

/-- Spec bridge for `CoreCallOp.sliceGetUncheckedRangeTo`: whenever
`specSliceRangeTo xs endOff.toNat = some sub` with `xs.length = len.toNat`, the
returned subslice carries exact length `UInt64.ofNat sub.length`. -/
theorem coreCall_sliceGetUncheckedRangeTo_ok_of_spec {α : Type} {m : MemoryState}
    {inMut outMut : Mutability} {w : IntWidth} {s : Bool}
    {p p' : PtrVal} {len endOff : UInt64} {xs sub : List α}
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) = .ok ())
    (hLen : xs.length = len.toNat)
    (hSome : specSliceRangeTo xs endOff.toNat = some sub)
    (hAdd : ptrAddInMem m w.byteSize p 0 = .ok p') :
    execCoreCallOp m .sliceGetUncheckedRangeTo
        [(.ref inMut (.slice (.int w s)), .slicePtr p len),
         (.rangeTo (.int .isize false), .rangeTo endOff)]
        (.ref outMut (.slice (.int w s))) =
      .ok (.slicePtr p' (UInt64.ofNat sub.length)) := by
  have ⟨_, hEndLe, _⟩ := specSliceSubslice_bounds_and_eq hSome
  have hSubLen : sub.length = endOff.toNat := by
    have hL := specSliceSubslice_length hSome
    rw [Nat.sub_zero] at hL
    exact hL
  rw [hLen] at hEndLe
  rw [hSubLen]
  exact coreCall_sliceGetUncheckedRangeTo_ok hNoUpgrade hRef hEndLe hAdd

/-- Out-of-bounds `CoreCallOp.sliceGetUncheckedRangeTo` (`len < endOff`) faults
with `.undefined`. -/
theorem coreCall_sliceGetUncheckedRangeTo_ub_of_gt {m : MemoryState}
    {inMut outMut : Mutability} {w : IntWidth} {s : Bool}
    {p : PtrVal} {len endOff : UInt64}
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) = .ok ())
    (hGt : len.toNat < endOff.toNat) :
    execCoreCallOp m .sliceGetUncheckedRangeTo
        [(.ref inMut (.slice (.int w s)), .slicePtr p len),
         (.rangeTo (.int .isize false), .rangeTo endOff)]
        (.ref outMut (.slice (.int w s))) =
      .error .undefined := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (int_slice_match_guard_false w s),
    ite_bool_false hNoUpgrade, hRef]
  dsimp only
  exact sliceGetUncheckedCheck_ub_of_oob (Or.inr hGt)

/-- Spec bridge: whenever `specSliceRangeTo xs endOff.toNat = none`,
`CoreCallOp.sliceGetUncheckedRangeTo` faults with `.undefined`. -/
theorem coreCall_sliceGetUncheckedRangeTo_ub_of_spec_none {α : Type}
    {m : MemoryState} {inMut outMut : Mutability} {w : IntWidth} {s : Bool}
    {p : PtrVal} {len endOff : UInt64} {xs : List α}
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) = .ok ())
    (hLen : xs.length = len.toNat)
    (hNone : specSliceRangeTo xs endOff.toNat = none) :
    execCoreCallOp m .sliceGetUncheckedRangeTo
        [(.ref inMut (.slice (.int w s)), .slicePtr p len),
         (.rangeTo (.int .isize false), .rangeTo endOff)]
        (.ref outMut (.slice (.int w s))) =
      .error .undefined := by
  have hGt : len.toNat < endOff.toNat := by
    rw [← hLen]
    exact (specSliceRangeTo_none_iff xs endOff.toNat).mp hNone
  exact coreCall_sliceGetUncheckedRangeTo_ub_of_gt hNoUpgrade hRef hGt

/-- Mutability upgrade `&[T]` -> `&mut [T]` in `sliceGetUncheckedRangeTo` faults
with `.undefined`. -/
theorem coreCall_sliceGetUncheckedRangeTo_ub_mut_upgrade {m : MemoryState}
    {w : IntWidth} {s : Bool} {p : PtrVal} {len endOff : UInt64} :
    execCoreCallOp m .sliceGetUncheckedRangeTo
        [(.ref .shared (.slice (.int w s)), .slicePtr p len),
         (.rangeTo (.int .isize false), .rangeTo endOff)]
        (.ref .mut (.slice (.int w s))) =
      .error .undefined := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (int_slice_match_guard_false w s),
    ite_bool_true (rfl : (Mutability.beq .shared .shared &&
      Mutability.beq .mut .mut) = true)] <;> rfl

/-- Characterization of trusted `CoreCallOp.sliceGetUncheckedRangeFrom` on any
integer slice `[int(w, s)]` when `startOff ≤ len`. -/
theorem coreCall_sliceGetUncheckedRangeFrom_ok {m : MemoryState}
    {inMut outMut : Mutability} {w : IntWidth} {s : Bool}
    {p p' : PtrVal} {len startOff : UInt64}
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ len.toNat)
    (hAdd : ptrAddInMem m w.byteSize p startOff.toNat = .ok p') :
    execCoreCallOp m .sliceGetUncheckedRangeFrom
        [(.ref inMut (.slice (.int w s)), .slicePtr p len),
         (.rangeFrom (.int .isize false), .rangeFrom startOff)]
        (.ref outMut (.slice (.int w s))) =
      .ok (.slicePtr p' (UInt64.ofNat (len.toNat - startOff.toNat))) := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (int_slice_match_guard_false w s),
    ite_bool_false hNoUpgrade, hRef]
  dsimp only
  exact sliceGetUncheckedCheck_ok hStartLe (Nat.le_refl len.toNat) hAdd

/-- Spec bridge for `CoreCallOp.sliceGetUncheckedRangeFrom`: whenever
`specSliceRangeFrom xs startOff.toNat = some sub` with `xs.length = len.toNat`,
the returned subslice carries exact length `UInt64.ofNat sub.length`. -/
theorem coreCall_sliceGetUncheckedRangeFrom_ok_of_spec {α : Type}
    {m : MemoryState} {inMut outMut : Mutability} {w : IntWidth} {s : Bool}
    {p p' : PtrVal} {len startOff : UInt64} {xs sub : List α}
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) = .ok ())
    (hLen : xs.length = len.toNat)
    (hSome : specSliceRangeFrom xs startOff.toNat = some sub)
    (hAdd : ptrAddInMem m w.byteSize p startOff.toNat = .ok p') :
    execCoreCallOp m .sliceGetUncheckedRangeFrom
        [(.ref inMut (.slice (.int w s)), .slicePtr p len),
         (.rangeFrom (.int .isize false), .rangeFrom startOff)]
        (.ref outMut (.slice (.int w s))) =
      .ok (.slicePtr p' (UInt64.ofNat sub.length)) := by
  have ⟨hStartLe, _, _⟩ := specSliceSubslice_bounds_and_eq hSome
  have hSubLen : sub.length = len.toNat - startOff.toNat := by
    rw [specSliceSubslice_length hSome, hLen]
  rw [hLen] at hStartLe
  rw [hSubLen]
  exact coreCall_sliceGetUncheckedRangeFrom_ok hNoUpgrade hRef hStartLe hAdd

/-- Out-of-bounds `CoreCallOp.sliceGetUncheckedRangeFrom` (`len < startOff`)
faults with `.undefined`. -/
theorem coreCall_sliceGetUncheckedRangeFrom_ub_of_gt {m : MemoryState}
    {inMut outMut : Mutability} {w : IntWidth} {s : Bool}
    {p : PtrVal} {len startOff : UInt64}
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) = .ok ())
    (hGt : len.toNat < startOff.toNat) :
    execCoreCallOp m .sliceGetUncheckedRangeFrom
        [(.ref inMut (.slice (.int w s)), .slicePtr p len),
         (.rangeFrom (.int .isize false), .rangeFrom startOff)]
        (.ref outMut (.slice (.int w s))) =
      .error .undefined := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (int_slice_match_guard_false w s),
    ite_bool_false hNoUpgrade, hRef]
  dsimp only
  exact sliceGetUncheckedCheck_ub_of_oob (Or.inl hGt)

/-- Spec bridge: whenever `specSliceRangeFrom xs startOff.toNat = none`,
`CoreCallOp.sliceGetUncheckedRangeFrom` faults with `.undefined`. -/
theorem coreCall_sliceGetUncheckedRangeFrom_ub_of_spec_none {α : Type}
    {m : MemoryState} {inMut outMut : Mutability} {w : IntWidth} {s : Bool}
    {p : PtrVal} {len startOff : UInt64} {xs : List α}
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) = .ok ())
    (hLen : xs.length = len.toNat)
    (hNone : specSliceRangeFrom xs startOff.toNat = none) :
    execCoreCallOp m .sliceGetUncheckedRangeFrom
        [(.ref inMut (.slice (.int w s)), .slicePtr p len),
         (.rangeFrom (.int .isize false), .rangeFrom startOff)]
        (.ref outMut (.slice (.int w s))) =
      .error .undefined := by
  have hGt : len.toNat < startOff.toNat := by
    rw [← hLen]
    exact (specSliceRangeFrom_none_iff xs startOff.toNat).mp hNone
  exact coreCall_sliceGetUncheckedRangeFrom_ub_of_gt hNoUpgrade hRef hGt

/-- Mutability upgrade `&[T]` -> `&mut [T]` in `sliceGetUncheckedRangeFrom`
faults with `.undefined`. -/
theorem coreCall_sliceGetUncheckedRangeFrom_ub_mut_upgrade {m : MemoryState}
    {w : IntWidth} {s : Bool} {p : PtrVal} {len startOff : UInt64} :
    execCoreCallOp m .sliceGetUncheckedRangeFrom
        [(.ref .shared (.slice (.int w s)), .slicePtr p len),
         (.rangeFrom (.int .isize false), .rangeFrom startOff)]
        (.ref .mut (.slice (.int w s))) =
      .error .undefined := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (int_slice_match_guard_false w s),
    ite_bool_true (rfl : (Mutability.beq .shared .shared &&
      Mutability.beq .mut .mut) = true)] <;> rfl

/-- Characterization of trusted `CoreCallOp.sliceGetUncheckedRange` on any
integer slice `[int(w, s)]` when `startOff ≤ endOff ≤ len`. -/
theorem coreCall_sliceGetUncheckedRange_ok {m : MemoryState}
    {inMut outMut : Mutability} {w : IntWidth} {s : Bool}
    {p p' : PtrVal} {len startOff endOff : UInt64}
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ endOff.toNat)
    (hEndLe : endOff.toNat ≤ len.toNat)
    (hAdd : ptrAddInMem m w.byteSize p startOff.toNat = .ok p') :
    execCoreCallOp m .sliceGetUncheckedRange
        [(.ref inMut (.slice (.int w s)), .slicePtr p len),
         (.range (.int .isize false), .range startOff endOff)]
        (.ref outMut (.slice (.int w s))) =
      .ok (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (int_slice_match_guard_false w s),
    ite_bool_false hNoUpgrade, hRef]
  dsimp only
  exact sliceGetUncheckedCheck_ok hStartLe hEndLe hAdd

/-- Spec bridge for `CoreCallOp.sliceGetUncheckedRange`: whenever
`specSliceSubslice xs startOff.toNat endOff.toNat = some sub` with
`xs.length = len.toNat`, the returned subslice carries exact length
`UInt64.ofNat sub.length`. -/
theorem coreCall_sliceGetUncheckedRange_ok_of_spec {α : Type} {m : MemoryState}
    {inMut outMut : Mutability} {w : IntWidth} {s : Bool}
    {p p' : PtrVal} {len startOff endOff : UInt64} {xs sub : List α}
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) = .ok ())
    (hLen : xs.length = len.toNat)
    (hSome : specSliceSubslice xs startOff.toNat endOff.toNat = some sub)
    (hAdd : ptrAddInMem m w.byteSize p startOff.toNat = .ok p') :
    execCoreCallOp m .sliceGetUncheckedRange
        [(.ref inMut (.slice (.int w s)), .slicePtr p len),
         (.range (.int .isize false), .range startOff endOff)]
        (.ref outMut (.slice (.int w s))) =
      .ok (.slicePtr p' (UInt64.ofNat sub.length)) := by
  have ⟨hStartLe, hEndLe, _⟩ := specSliceSubslice_bounds_and_eq hSome
  have hSubLen : sub.length = endOff.toNat - startOff.toNat :=
    specSliceSubslice_length hSome
  rw [hLen] at hEndLe
  rw [hSubLen]
  exact coreCall_sliceGetUncheckedRange_ok hNoUpgrade hRef hStartLe hEndLe hAdd

/-- Out-of-bounds or inverted `CoreCallOp.sliceGetUncheckedRange` faults with
`.undefined`. -/
theorem coreCall_sliceGetUncheckedRange_ub_of_oob {m : MemoryState}
    {inMut outMut : Mutability} {w : IntWidth} {s : Bool}
    {p : PtrVal} {len startOff endOff : UInt64}
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) = .ok ())
    (hOob : endOff.toNat < startOff.toNat ∨ len.toNat < endOff.toNat) :
    execCoreCallOp m .sliceGetUncheckedRange
        [(.ref inMut (.slice (.int w s)), .slicePtr p len),
         (.range (.int .isize false), .range startOff endOff)]
        (.ref outMut (.slice (.int w s))) =
      .error .undefined := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (int_slice_match_guard_false w s),
    ite_bool_false hNoUpgrade, hRef]
  dsimp only
  exact sliceGetUncheckedCheck_ub_of_oob hOob

/-- Spec bridge: whenever
`specSliceSubslice xs startOff.toNat endOff.toNat = none`,
`CoreCallOp.sliceGetUncheckedRange` faults with `.undefined`. -/
theorem coreCall_sliceGetUncheckedRange_ub_of_spec_none {α : Type}
    {m : MemoryState} {inMut outMut : Mutability} {w : IntWidth} {s : Bool}
    {p : PtrVal} {len startOff endOff : UInt64} {xs : List α}
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) = .ok ())
    (hLen : xs.length = len.toNat)
    (hNone : specSliceSubslice xs startOff.toNat endOff.toNat = none) :
    execCoreCallOp m .sliceGetUncheckedRange
        [(.ref inMut (.slice (.int w s)), .slicePtr p len),
         (.range (.int .isize false), .range startOff endOff)]
        (.ref outMut (.slice (.int w s))) =
      .error .undefined := by
  have hOob : endOff.toNat < startOff.toNat ∨ len.toNat < endOff.toNat := by
    rw [← hLen]
    exact (specSliceSubslice_none_iff xs startOff.toNat endOff.toNat).mp hNone
  exact coreCall_sliceGetUncheckedRange_ub_of_oob hNoUpgrade hRef hOob

/-- Mutability upgrade `&[T]` -> `&mut [T]` in `sliceGetUncheckedRange` faults
with `.undefined`. -/
theorem coreCall_sliceGetUncheckedRange_ub_mut_upgrade {m : MemoryState}
    {w : IntWidth} {s : Bool} {p : PtrVal} {len startOff endOff : UInt64} :
    execCoreCallOp m .sliceGetUncheckedRange
        [(.ref .shared (.slice (.int w s)), .slicePtr p len),
         (.range (.int .isize false), .range startOff endOff)]
        (.ref .mut (.slice (.int w s))) =
      .error .undefined := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (int_slice_match_guard_false w s),
    ite_bool_true (rfl : (Mutability.beq .shared .shared &&
      Mutability.beq .mut .mut) = true)] <;> rfl

/-- Characterization of trusted `CoreCallOp.sliceGetUncheckedIndex` on any
sized ref-free element type `elem` when
`(truncateBits .isize idxSv.bits).toNat < len.toNat`. -/
theorem coreCall_sliceGetUncheckedIndex_ok {m : MemoryState}
    {inMut outMut : Mutability} {elem : MirTy} {lay : LayoutData}
    {p p' : PtrVal} {len : UInt64} {idxSv : ScalarVal}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hLt : (truncateBits .isize idxSv.bits).toNat < len.toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem m lay.size p (truncateBits .isize idxSv.bits).toNat =
      .ok p') :
    execCoreCallOp m .sliceGetUncheckedIndex
        [(.ref inMut (.slice elem), .slicePtr p len),
         (.int .isize false, .scalar idxSv)]
        (.ref outMut elem) =
      .ok (.ptr p') := by
  unfold execCoreCallOp
  dsimp only
  have hG1 : (!isSizedNoRefV2Ty elem || !MirTy.beq elem elem) = false := by
    rw [hElem, mirTy_beq_refl elem]; rfl
  rw [ite_bool_false hG1, ite_bool_false hNoUpgrade, hRef]
  dsimp only
  have hNotBlt : (!Nat.blt (truncateBits .isize idxSv.bits).toNat len.toNat) =
      false := by
    rw [blt_true_of_lt hLt]; rfl
  rw [ite_bool_false hNotBlt, hLay]
  dsimp only
  rw [hAdd] <;> rfl

/-- Spec bridge for `CoreCallOp.sliceGetUncheckedIndex`: whenever
`specSliceGet xs (uintVal idxSv) = some x` with `xs.length = len.toNat` and
`idxSv.width = .isize`, `sliceGetUncheckedIndex` succeeds and returns
`.ok (.ptr p')`. -/
theorem coreCall_sliceGetUncheckedIndex_ok_of_spec {α : Type} {m : MemoryState}
    {inMut outMut : Mutability} {elem : MirTy} {lay : LayoutData}
    {p p' : PtrVal} {len : UInt64} {idxSv : ScalarVal} {xs : List α} {x : α}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hIdxW : idxSv.width = .isize)
    (hLen : xs.length = len.toNat)
    (hSome : specSliceGet xs (uintVal idxSv) = some x)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem m lay.size p (uintVal idxSv) = .ok p') :
    execCoreCallOp m .sliceGetUncheckedIndex
        [(.ref inMut (.slice elem), .slicePtr p len),
         (.int .isize false, .scalar idxSv)]
        (.ref outMut elem) =
      .ok (.ptr p') := by
  have hLt0 : uintVal idxSv < len.toNat := by
    rw [← hLen]
    exact specSliceGet_some_lt hSome
  unfold uintVal at hLt0 hAdd
  rw [hIdxW] at hLt0 hAdd
  exact coreCall_sliceGetUncheckedIndex_ok hElem hNoUpgrade hRef hLt0 hLay hAdd

/-- Out-of-bounds `CoreCallOp.sliceGetUncheckedIndex` (`len ≤ idx`) faults with
`.undefined`. -/
theorem coreCall_sliceGetUncheckedIndex_ub_of_ge {m : MemoryState}
    {inMut outMut : Mutability} {elem : MirTy}
    {p : PtrVal} {len : UInt64} {idxSv : ScalarVal}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hGe : len.toNat ≤ (truncateBits .isize idxSv.bits).toNat) :
    execCoreCallOp m .sliceGetUncheckedIndex
        [(.ref inMut (.slice elem), .slicePtr p len),
         (.int .isize false, .scalar idxSv)]
        (.ref outMut elem) =
      .error .undefined := by
  unfold execCoreCallOp
  dsimp only
  have hG1 : (!isSizedNoRefV2Ty elem || !MirTy.beq elem elem) = false := by
    rw [hElem, mirTy_beq_refl elem]; rfl
  rw [ite_bool_false hG1, ite_bool_false hNoUpgrade, hRef]
  dsimp only
  have hNotBlt : (!Nat.blt (truncateBits .isize idxSv.bits).toNat len.toNat) =
      true := by
    rw [(nat_blt_false_iff _ _).mpr hGe]; rfl
  rw [ite_bool_true hNotBlt] <;> rfl

/-- Spec bridge: whenever `specSliceGet xs (uintVal idxSv) = none` with
`xs.length = len.toNat` and `idxSv.width = .isize`,
`CoreCallOp.sliceGetUncheckedIndex` faults with `.undefined`. -/
theorem coreCall_sliceGetUncheckedIndex_ub_of_spec_none {α : Type}
    {m : MemoryState} {inMut outMut : Mutability} {elem : MirTy}
    {p : PtrVal} {len : UInt64} {idxSv : ScalarVal} {xs : List α}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq outMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hIdxW : idxSv.width = .isize)
    (hLen : xs.length = len.toNat)
    (hNone : specSliceGet xs (uintVal idxSv) = none) :
    execCoreCallOp m .sliceGetUncheckedIndex
        [(.ref inMut (.slice elem), .slicePtr p len),
         (.int .isize false, .scalar idxSv)]
        (.ref outMut elem) =
      .error .undefined := by
  have hGe0 : len.toNat ≤ uintVal idxSv := by
    rw [← hLen]
    cases Nat.lt_or_ge (uintVal idxSv) xs.length with
    | inr hGe => exact hGe
    | inl hLt =>
      have hSome := (specSliceGet_isSome_iff xs (uintVal idxSv)).mpr hLt
      rw [hNone] at hSome
      cases hSome
  unfold uintVal at hGe0
  rw [hIdxW] at hGe0
  exact coreCall_sliceGetUncheckedIndex_ub_of_ge hElem hNoUpgrade hRef hGe0

/-- Mutability upgrade `&[T]` -> `&mut T` in `sliceGetUncheckedIndex` faults
with `.undefined`. -/
theorem coreCall_sliceGetUncheckedIndex_ub_mut_upgrade {m : MemoryState}
    {elem : MirTy} {p : PtrVal} {len : UInt64} {idxSv : ScalarVal}
    (hElem : isSizedNoRefV2Ty elem = true) :
    execCoreCallOp m .sliceGetUncheckedIndex
        [(.ref .shared (.slice elem), .slicePtr p len),
         (.int .isize false, .scalar idxSv)]
        (.ref .mut elem) =
      .error .undefined := by
  unfold execCoreCallOp
  dsimp only
  have hG1 : (!isSizedNoRefV2Ty elem || !MirTy.beq elem elem) = false := by
    rw [hElem, mirTy_beq_refl elem]; rfl
  rw [ite_bool_false hG1,
    ite_bool_true (rfl : (Mutability.beq .shared .shared &&
      Mutability.beq .mut .mut) = true)] <;> rfl

/-! ### `execSliceSubsliceOutcome`, `execArraySubsliceOutcome`, and Range Ops -/

/-- `execSliceSubsliceOutcome` succeeds with subslice length `endOff - startOff`
when `startOff ≤ endOff ≤ len` and `ptrAddInMem` succeeds. -/
theorem execSliceSubsliceOutcome_ok {m : MemoryState}
    {reqMut inMut : Mutability} {elem : MirTy} {lay : LayoutData}
    {p p' : PtrVal} {len : UInt64} {startOff endOff : Nat}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hStartLe : startOff ≤ endOff) (hEndLe : endOff ≤ len.toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem m lay.size p startOff = .ok p') :
    execSliceSubsliceOutcome m reqMut inMut elem p len startOff endOff =
      .ok (.slicePtr p' (UInt64.ofNat (endOff - startOff))) m := by
  unfold execSliceSubsliceOutcome
  have hNotElem : (!isSizedNoRefV2Ty elem) = false := by rw [hElem]; rfl
  rw [ite_bool_false hNotElem, ite_bool_false hNoUpgrade, hRef]
  dsimp only
  have hBnd : (!Nat.ble startOff endOff || !Nat.ble endOff len.toNat) = false := by
    rw [Nat.ble_eq_true_of_le hStartLe, Nat.ble_eq_true_of_le hEndLe]; rfl
  rw [ite_bool_false hBnd, hLay]
  dsimp only
  rw [hAdd] <;> rfl

/-- `execSliceSubsliceOutcome` returns `.panicked` whenever
`endOff < startOff ∨ len < endOff`. -/
theorem execSliceSubsliceOutcome_panics_of_oob {m : MemoryState}
    {reqMut inMut : Mutability} {elem : MirTy}
    {p : PtrVal} {len : UInt64} {startOff endOff : Nat}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hOob : endOff < startOff ∨ len.toNat < endOff) :
    execSliceSubsliceOutcome m reqMut inMut elem p len startOff endOff =
      .panicked := by
  unfold execSliceSubsliceOutcome
  have hNotElem : (!isSizedNoRefV2Ty elem) = false := by rw [hElem]; rfl
  rw [ite_bool_false hNotElem, ite_bool_false hNoUpgrade, hRef]
  dsimp only
  have hBnd : (!Nat.ble startOff endOff || !Nat.ble endOff len.toNat) = true := by
    cases hOob with
    | inl hGt => rw [(nat_ble_false_iff _ _).mpr hGt]; rfl
    | inr hGt =>
      rw [(nat_ble_false_iff _ _).mpr hGt]
      cases Nat.ble startOff endOff <;> rfl
  rw [ite_bool_true hBnd] <;> rfl

/-- Mutability upgrade `&[T]` -> `&mut [T]` in `execSliceSubsliceOutcome` faults
with `.fault .undefined`. -/
theorem execSliceSubsliceOutcome_ub_mut_upgrade {m : MemoryState}
    {elem : MirTy} {p : PtrVal} {len : UInt64} {startOff endOff : Nat}
    (hElem : isSizedNoRefV2Ty elem = true) :
    execSliceSubsliceOutcome m .mut .shared elem p len startOff endOff =
      .fault .undefined := by
  unfold execSliceSubsliceOutcome
  have hNotElem : (!isSizedNoRefV2Ty elem) = false := by rw [hElem]; rfl
  rw [ite_bool_false hNotElem,
    ite_bool_true (rfl : (Mutability.beq .shared .shared &&
      Mutability.beq .mut .mut) = true)] <;> rfl

/-- `execArraySubsliceOutcome` succeeds when `len < 2^64` and
`startOff ≤ endOff ≤ len`. -/
theorem execArraySubsliceOutcome_ok {m : MemoryState}
    {reqMut inMut : Mutability} {elem : MirTy} {lay : LayoutData}
    {len : Nat} {p p' : PtrVal} {startOff endOff : Nat}
    (hLenLt : len < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem)
      (.slicePtr p (UInt64.ofNat len)) = .ok ())
    (hStartLe : startOff ≤ endOff) (hEndLe : endOff ≤ len)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem m lay.size p startOff = .ok p') :
    execArraySubsliceOutcome m reqMut inMut elem len p startOff endOff =
      .ok (.slicePtr p' (UInt64.ofNat (endOff - startOff))) m := by
  unfold execArraySubsliceOutcome
  have hNotLen : (!Nat.blt len (Nat.pow 2 64)) = false := by
    rw [blt_true_of_lt hLenLt]; rfl
  rw [ite_bool_false hNotLen]
  have hEndU64 : endOff ≤ (UInt64.ofNat len).toNat := by
    rw [u64_toNat_ofNat_of_lt hLenLt]; exact hEndLe
  exact execSliceSubsliceOutcome_ok hElem hNoUpgrade hRef hStartLe hEndU64
    hLay hAdd

/-- `execArraySubsliceOutcome` returns `.panicked` when `len < 2^64` and
`endOff < startOff ∨ len < endOff`. -/
theorem execArraySubsliceOutcome_panics_of_oob {m : MemoryState}
    {reqMut inMut : Mutability} {elem : MirTy}
    {len : Nat} {p : PtrVal} {startOff endOff : Nat}
    (hLenLt : len < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem)
      (.slicePtr p (UInt64.ofNat len)) = .ok ())
    (hOob : endOff < startOff ∨ len < endOff) :
    execArraySubsliceOutcome m reqMut inMut elem len p startOff endOff =
      .panicked := by
  unfold execArraySubsliceOutcome
  have hNotLen : (!Nat.blt len (Nat.pow 2 64)) = false := by
    rw [blt_true_of_lt hLenLt]; rfl
  rw [ite_bool_false hNotLen]
  have hOobU64 : endOff < startOff ∨ (UInt64.ofNat len).toNat < endOff := by
    rw [u64_toNat_ofNat_of_lt hLenLt]; exact hOob
  exact execSliceSubsliceOutcome_panics_of_oob hElem hNoUpgrade hRef hOobU64

/-- Mutability upgrade `&[T; N]` -> `&mut [T]` in `execArraySubsliceOutcome`
faults with `.fault .undefined` when `len < 2^64`. -/
theorem execArraySubsliceOutcome_ub_mut_upgrade {m : MemoryState}
    {elem : MirTy} {len : Nat} {p : PtrVal} {startOff endOff : Nat}
    (hLenLt : len < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true) :
    execArraySubsliceOutcome m .mut .shared elem len p startOff endOff =
      .fault .undefined := by
  unfold execArraySubsliceOutcome
  have hNotLen : (!Nat.blt len (Nat.pow 2 64)) = false := by
    rw [blt_true_of_lt hLenLt]; rfl
  rw [ite_bool_false hNotLen]
  exact execSliceSubsliceOutcome_ub_mut_upgrade hElem

/-- Array lengths `≥ 2^64` fail closed with `.fault .unsupported` in
`execArraySubsliceOutcome`. -/
theorem execArraySubsliceOutcome_unsupported_of_ge_pow64 {m : MemoryState}
    {reqMut inMut : Mutability} {elem : MirTy}
    {len : Nat} {p : PtrVal} {startOff endOff : Nat}
    (hGe : Nat.pow 2 64 ≤ len) :
    execArraySubsliceOutcome m reqMut inMut elem len p startOff endOff =
      .fault .unsupported := by
  unfold execArraySubsliceOutcome
  have hNotLen : (!Nat.blt len (Nat.pow 2 64)) = true := by
    rw [(nat_blt_false_iff _ _).mpr hGe]; rfl
  rw [ite_bool_true hNotLen] <;> rfl

private theorem sliceIndex_header_guard_false (reqMut : Mutability)
    (elem : MirTy) :
    (!MirTy.beq elem elem || !MirTy.beq elem elem ||
      !Mutability.beq reqMut reqMut) = false := by
  rw [mirTy_beq_refl elem, Mutability.beq_iff.mpr rfl]; rfl

/-- Reduction of `execCoreContractOpOutcome` on `CoreCallOp.sliceIndexRange`
with a slice receiver. -/
theorem execCoreContractOpOutcome_sliceIndexRange_slice (m : MemoryState)
    (reqMut inMut : Mutability) (elem : MirTy) (p : PtrVal)
    (len startOff endOff : UInt64) :
    execCoreContractOpOutcome m (.sliceIndexRange reqMut elem)
        [(.ref inMut (.slice elem), .slicePtr p len),
         (.range (.int .isize false), .range startOff endOff)]
        (.ref reqMut (.slice elem)) =
      execSliceSubsliceOutcome m reqMut inMut elem p len startOff.toNat
        endOff.toNat := by
  unfold execCoreContractOpOutcome
  dsimp only
  rw [ite_bool_false (sliceIndex_header_guard_false reqMut elem)] <;> rfl

/-- Reduction of `execCoreContractOpOutcome` on `CoreCallOp.sliceIndexRange`
with an array receiver. -/
theorem execCoreContractOpOutcome_sliceIndexRange_array (m : MemoryState)
    (reqMut inMut : Mutability) (elem : MirTy) (len : Nat) (p : PtrVal)
    (startOff endOff : UInt64) :
    execCoreContractOpOutcome m (.sliceIndexRange reqMut elem)
        [(.ref inMut (.array elem len), .ptr p),
         (.range (.int .isize false), .range startOff endOff)]
        (.ref reqMut (.slice elem)) =
      execArraySubsliceOutcome m reqMut inMut elem len p startOff.toNat
        endOff.toNat := by
  unfold execCoreContractOpOutcome
  dsimp only
  rw [ite_bool_false (sliceIndex_header_guard_false reqMut elem)] <;> rfl

/-- Reduction of `execCoreContractOpOutcome` on `CoreCallOp.sliceIndexRangeFrom`
with a slice receiver. -/
theorem execCoreContractOpOutcome_sliceIndexRangeFrom_slice (m : MemoryState)
    (reqMut inMut : Mutability) (elem : MirTy) (p : PtrVal)
    (len startOff : UInt64) :
    execCoreContractOpOutcome m (.sliceIndexRangeFrom reqMut elem)
        [(.ref inMut (.slice elem), .slicePtr p len),
         (.rangeFrom (.int .isize false), .rangeFrom startOff)]
        (.ref reqMut (.slice elem)) =
      execSliceSubsliceOutcome m reqMut inMut elem p len startOff.toNat
        len.toNat := by
  unfold execCoreContractOpOutcome
  dsimp only
  rw [ite_bool_false (sliceIndex_header_guard_false reqMut elem)] <;> rfl

/-- Reduction of `execCoreContractOpOutcome` on `CoreCallOp.sliceIndexRangeFrom`
with an array receiver. -/
theorem execCoreContractOpOutcome_sliceIndexRangeFrom_array (m : MemoryState)
    (reqMut inMut : Mutability) (elem : MirTy) (len : Nat) (p : PtrVal)
    (startOff : UInt64) :
    execCoreContractOpOutcome m (.sliceIndexRangeFrom reqMut elem)
        [(.ref inMut (.array elem len), .ptr p),
         (.rangeFrom (.int .isize false), .rangeFrom startOff)]
        (.ref reqMut (.slice elem)) =
      execArraySubsliceOutcome m reqMut inMut elem len p startOff.toNat len := by
  unfold execCoreContractOpOutcome
  dsimp only
  rw [ite_bool_false (sliceIndex_header_guard_false reqMut elem)] <;> rfl

/-- Spec bridge for `CoreCallOp.sliceIndexRange` on a slice receiver when
`specSliceSubslice xs startOff.toNat endOff.toNat = some sub`. -/
theorem coreCall_sliceIndexRange_slice_ok_of_spec {α : Type} {m : MemoryState}
    {reqMut inMut : Mutability} {elem : MirTy} {lay : LayoutData}
    {p p' : PtrVal} {len startOff endOff : UInt64} {xs sub : List α}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hLen : xs.length = len.toNat)
    (hSome : specSliceSubslice xs startOff.toNat endOff.toNat = some sub)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem m lay.size p startOff.toNat = .ok p') :
    execCoreContractOpOutcome m (.sliceIndexRange reqMut elem)
        [(.ref inMut (.slice elem), .slicePtr p len),
         (.range (.int .isize false), .range startOff endOff)]
        (.ref reqMut (.slice elem)) =
      .ok (.slicePtr p' (UInt64.ofNat sub.length)) m := by
  rw [execCoreContractOpOutcome_sliceIndexRange_slice]
  have ⟨hStartLe, hEndLe, _⟩ := specSliceSubslice_bounds_and_eq hSome
  rw [hLen] at hEndLe
  rw [specSliceSubslice_length hSome]
  exact execSliceSubsliceOutcome_ok hElem hNoUpgrade hRef hStartLe hEndLe
    hLay hAdd

/-- Spec bridge for `CoreCallOp.sliceIndexRange` on a slice receiver when
`specSliceSubslice xs startOff.toNat endOff.toNat = none`: returns `.panicked`.
-/
theorem coreCall_sliceIndexRange_slice_panics_of_spec_none {α : Type}
    {m : MemoryState} {reqMut inMut : Mutability} {elem : MirTy}
    {p : PtrVal} {len startOff endOff : UInt64} {xs : List α}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hLen : xs.length = len.toNat)
    (hNone : specSliceSubslice xs startOff.toNat endOff.toNat = none) :
    execCoreContractOpOutcome m (.sliceIndexRange reqMut elem)
        [(.ref inMut (.slice elem), .slicePtr p len),
         (.range (.int .isize false), .range startOff endOff)]
        (.ref reqMut (.slice elem)) =
      .panicked := by
  rw [execCoreContractOpOutcome_sliceIndexRange_slice]
  have hOob : endOff.toNat < startOff.toNat ∨ len.toNat < endOff.toNat := by
    rw [← hLen]
    exact (specSliceSubslice_none_iff xs startOff.toNat endOff.toNat).mp hNone
  exact execSliceSubsliceOutcome_panics_of_oob hElem hNoUpgrade hRef hOob

/-- Spec bridge for `CoreCallOp.sliceIndexRange` on an array receiver when
`specSliceSubslice xs startOff.toNat endOff.toNat = some sub` and
`xs.length = len < 2^64`. -/
theorem coreCall_sliceIndexRange_array_ok_of_spec {α : Type} {m : MemoryState}
    {reqMut inMut : Mutability} {elem : MirTy} {lay : LayoutData}
    {len : Nat} {p p' : PtrVal} {startOff endOff : UInt64} {xs sub : List α}
    (hLenLt : len < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem)
      (.slicePtr p (UInt64.ofNat len)) = .ok ())
    (hLen : xs.length = len)
    (hSome : specSliceSubslice xs startOff.toNat endOff.toNat = some sub)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem m lay.size p startOff.toNat = .ok p') :
    execCoreContractOpOutcome m (.sliceIndexRange reqMut elem)
        [(.ref inMut (.array elem len), .ptr p),
         (.range (.int .isize false), .range startOff endOff)]
        (.ref reqMut (.slice elem)) =
      .ok (.slicePtr p' (UInt64.ofNat sub.length)) m := by
  rw [execCoreContractOpOutcome_sliceIndexRange_array]
  have ⟨hStartLe, hEndLe, _⟩ := specSliceSubslice_bounds_and_eq hSome
  rw [hLen] at hEndLe
  rw [specSliceSubslice_length hSome]
  exact execArraySubsliceOutcome_ok hLenLt hElem hNoUpgrade hRef hStartLe hEndLe
    hLay hAdd

/-- Spec bridge for `CoreCallOp.sliceIndexRange` on an array receiver when
`specSliceSubslice xs startOff.toNat endOff.toNat = none`: returns `.panicked`.
-/
theorem coreCall_sliceIndexRange_array_panics_of_spec_none {α : Type}
    {m : MemoryState} {reqMut inMut : Mutability} {elem : MirTy}
    {len : Nat} {p : PtrVal} {startOff endOff : UInt64} {xs : List α}
    (hLenLt : len < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem)
      (.slicePtr p (UInt64.ofNat len)) = .ok ())
    (hLen : xs.length = len)
    (hNone : specSliceSubslice xs startOff.toNat endOff.toNat = none) :
    execCoreContractOpOutcome m (.sliceIndexRange reqMut elem)
        [(.ref inMut (.array elem len), .ptr p),
         (.range (.int .isize false), .range startOff endOff)]
        (.ref reqMut (.slice elem)) =
      .panicked := by
  rw [execCoreContractOpOutcome_sliceIndexRange_array]
  have hOob : endOff.toNat < startOff.toNat ∨ len < endOff.toNat := by
    rw [← hLen]
    exact (specSliceSubslice_none_iff xs startOff.toNat endOff.toNat).mp hNone
  exact execArraySubsliceOutcome_panics_of_oob hLenLt hElem hNoUpgrade hRef hOob

/-- Spec bridge for `CoreCallOp.sliceIndexRangeFrom` on a slice receiver when
`specSliceRangeFrom xs startOff.toNat = some sub`. -/
theorem coreCall_sliceIndexRangeFrom_slice_ok_of_spec {α : Type}
    {m : MemoryState} {reqMut inMut : Mutability} {elem : MirTy}
    {lay : LayoutData} {p p' : PtrVal} {len startOff : UInt64}
    {xs sub : List α}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hLen : xs.length = len.toNat)
    (hSome : specSliceRangeFrom xs startOff.toNat = some sub)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem m lay.size p startOff.toNat = .ok p') :
    execCoreContractOpOutcome m (.sliceIndexRangeFrom reqMut elem)
        [(.ref inMut (.slice elem), .slicePtr p len),
         (.rangeFrom (.int .isize false), .rangeFrom startOff)]
        (.ref reqMut (.slice elem)) =
      .ok (.slicePtr p' (UInt64.ofNat sub.length)) m := by
  rw [execCoreContractOpOutcome_sliceIndexRangeFrom_slice]
  have ⟨hStartLe, _, _⟩ := specSliceSubslice_bounds_and_eq hSome
  rw [hLen] at hStartLe
  rw [specSliceSubslice_length hSome, hLen]
  exact execSliceSubsliceOutcome_ok hElem hNoUpgrade hRef hStartLe
    (Nat.le_refl len.toNat) hLay hAdd

/-- Spec bridge for `CoreCallOp.sliceIndexRangeFrom` on a slice receiver when
`specSliceRangeFrom xs startOff.toNat = none`: returns `.panicked`. -/
theorem coreCall_sliceIndexRangeFrom_slice_panics_of_spec_none {α : Type}
    {m : MemoryState} {reqMut inMut : Mutability} {elem : MirTy}
    {p : PtrVal} {len startOff : UInt64} {xs : List α}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem) (.slicePtr p len) = .ok ())
    (hLen : xs.length = len.toNat)
    (hNone : specSliceRangeFrom xs startOff.toNat = none) :
    execCoreContractOpOutcome m (.sliceIndexRangeFrom reqMut elem)
        [(.ref inMut (.slice elem), .slicePtr p len),
         (.rangeFrom (.int .isize false), .rangeFrom startOff)]
        (.ref reqMut (.slice elem)) =
      .panicked := by
  rw [execCoreContractOpOutcome_sliceIndexRangeFrom_slice]
  have hGt : len.toNat < startOff.toNat := by
    rw [← hLen]
    exact (specSliceRangeFrom_none_iff xs startOff.toNat).mp hNone
  exact execSliceSubsliceOutcome_panics_of_oob hElem hNoUpgrade hRef (Or.inl hGt)

/-- Spec bridge for `CoreCallOp.sliceIndexRangeFrom` on an array receiver when
`specSliceRangeFrom xs startOff.toNat = some sub` and `xs.length = len < 2^64`.
-/
theorem coreCall_sliceIndexRangeFrom_array_ok_of_spec {α : Type}
    {m : MemoryState} {reqMut inMut : Mutability} {elem : MirTy}
    {lay : LayoutData} {len : Nat} {p p' : PtrVal} {startOff : UInt64}
    {xs sub : List α}
    (hLenLt : len < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem)
      (.slicePtr p (UInt64.ofNat len)) = .ok ())
    (hLen : xs.length = len)
    (hSome : specSliceRangeFrom xs startOff.toNat = some sub)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem m lay.size p startOff.toNat = .ok p') :
    execCoreContractOpOutcome m (.sliceIndexRangeFrom reqMut elem)
        [(.ref inMut (.array elem len), .ptr p),
         (.rangeFrom (.int .isize false), .rangeFrom startOff)]
        (.ref reqMut (.slice elem)) =
      .ok (.slicePtr p' (UInt64.ofNat sub.length)) m := by
  rw [execCoreContractOpOutcome_sliceIndexRangeFrom_array]
  have ⟨hStartLe, _, _⟩ := specSliceSubslice_bounds_and_eq hSome
  rw [hLen] at hStartLe
  rw [specSliceSubslice_length hSome, hLen]
  exact execArraySubsliceOutcome_ok hLenLt hElem hNoUpgrade hRef hStartLe
    (Nat.le_refl len) hLay hAdd

/-- Spec bridge for `CoreCallOp.sliceIndexRangeFrom` on an array receiver when
`specSliceRangeFrom xs startOff.toNat = none`: returns `.panicked`. -/
theorem coreCall_sliceIndexRangeFrom_array_panics_of_spec_none {α : Type}
    {m : MemoryState} {reqMut inMut : Mutability} {elem : MirTy}
    {len : Nat} {p : PtrVal} {startOff : UInt64} {xs : List α}
    (hLenLt : len < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hNoUpgrade : (Mutability.beq inMut .shared && Mutability.beq reqMut .mut) =
      false)
    (hRef : refValidInMem m inMut (.slice elem)
      (.slicePtr p (UInt64.ofNat len)) = .ok ())
    (hLen : xs.length = len)
    (hNone : specSliceRangeFrom xs startOff.toNat = none) :
    execCoreContractOpOutcome m (.sliceIndexRangeFrom reqMut elem)
        [(.ref inMut (.array elem len), .ptr p),
         (.rangeFrom (.int .isize false), .rangeFrom startOff)]
        (.ref reqMut (.slice elem)) =
      .panicked := by
  rw [execCoreContractOpOutcome_sliceIndexRangeFrom_array]
  have hGt : len < startOff.toNat := by
    rw [← hLen]
    exact (specSliceRangeFrom_none_iff xs startOff.toNat).mp hNone
  exact execArraySubsliceOutcome_panics_of_oob hLenLt hElem hNoUpgrade hRef
    (Or.inl hGt)

/-! ## `[u8]` Subslice Pointer & Reference-Validity Preservation -/

/-- Self-contained `[u8]` subslice preservation: from a valid caller memory and
a valid `[u8]` slice reference `(p, len)` with `startOff ≤ endOff ≤ len`, both
`ptrAddInMem` at `startOff` and `refValidInMem` on the resulting subslice
`[startOff..endOff]` hold automatically (allowing `.mut -> .shared` weakening).
-/
theorem u8_subslice_ptrAdd_and_refValid {cm : CallerMemory}
    {inMut outMut : Mutability} {p : PtrVal} {len : UInt64}
    {startOff endOff : Nat}
    (hCM : validCallerMemory cm = true)
    (hMut : outMut = .mut → inMut = .mut)
    (hRef : refValidInMem (entryMemoryWithCaller cm) inMut
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hStartLe : startOff ≤ endOff) (hEndLe : endOff ≤ len.toNat) :
    ptrAddInMem (entryMemoryWithCaller cm) 1 p startOff =
        .ok ⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + startOff),
          p.width⟩ ∧
      refValidInMem (entryMemoryWithCaller cm) outMut (.slice (.int .i8 false))
        (.slicePtr
          ⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + startOff), p.width⟩
          (UInt64.ofNat (endOff - startOff))) = .ok () := by
  have hSlice := sliceCheck_of_refValidInMem hRef
  have hStartLeLen : startOff ≤ len.toNat := Nat.le_trans hStartLe hEndLe
  have hAdd := ptrAddInMem_u8_of_sliceCheck startOff hSlice hStartLeLen
  have hOffLt : p.offsetBytes.toNat + startOff < Nat.pow 2 64 := by
    let ⟨_, _, hNoneInv, hSomeInv⟩ := sliceFromRawPartsCheck_u8_inv hSlice
    cases hAid : p.allocId with
    | none =>
      let ⟨_, hLen0⟩ := hNoneInv hAid
      rw [hLen0] at hStartLeLen
      have hS0 : startOff = 0 := Nat.eq_zero_of_le_zero hStartLeLen
      rw [hS0, Nat.add_zero]
      exact u64_toNat_lt p.offsetBytes
    | some aid =>
      let ⟨a, hFind, _, hBnd, _, _⟩ := hSomeInv aid hAid
      have hBytesLt : a.bytes.length < Nat.pow 2 64 :=
        entryMemoryWithCaller_bytes_lt cm hCM hFind
      exact Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.add_le_add_left hStartLeLen p.offsetBytes.toNat) hBnd)
        hBytesLt
  have hSub : startOff + (endOff - startOff) ≤ len.toNat := by
    rw [Nat.add_sub_of_le hStartLe]
    exact hEndLe
  have hMutBool : Mutability.beq outMut .mut = true →
      Mutability.beq inMut .mut = true := fun hOut =>
    Mutability.beq_iff.mpr (hMut (Mutability.beq_iff.mp hOut))
  have hSubSlice := sliceFromRawPartsCheck_u8_to_subslice
    startOff (endOff - startOff) hMutBool hSlice hSub hOffLt
  exact ⟨hAdd, refValidInMem_of_sliceCheck hSubSlice⟩

/-! ## Synthetic Profile v2 MIR Models & Operational Execution Proofs -/

/-- Synthetic Profile v2 MIR wrapper for `<[int(w, s)]>::get_unchecked(..end)`.
Locals: `_0 : &{muta} [int(w, s)]`, `_1 : &{muta} [int(w, s)]`,
`_2 : RangeTo<usize>`. -/
@[expose] noncomputable def sliceGetUncheckedRangeToBody
    (muta : Mutability) (w : IntWidth) (s : Bool) : Body :=
  { identity := "anneal::stdlib_model::slice_ext::get_unchecked_range_to"
    argumentCount := 2
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [.ref muta (.slice (.int w s)), .ref muta (.slice (.int w s)),
      .rangeTo (.int .isize false)]
    basicBlocks := [
      { statements := []
        terminator := .coreCall .sliceGetUncheckedRangeTo
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Synthetic Profile v2 MIR wrapper for
`<[int(w, s)]>::get_unchecked(start..)`.
Locals: `_0 : &{muta} [int(w, s)]`, `_1 : &{muta} [int(w, s)]`,
`_2 : RangeFrom<usize>`. -/
@[expose] noncomputable def sliceGetUncheckedRangeFromBody
    (muta : Mutability) (w : IntWidth) (s : Bool) : Body :=
  { identity := "anneal::stdlib_model::slice_ext::get_unchecked_range_from"
    argumentCount := 2
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [.ref muta (.slice (.int w s)), .ref muta (.slice (.int w s)),
      .rangeFrom (.int .isize false)]
    basicBlocks := [
      { statements := []
        terminator := .coreCall .sliceGetUncheckedRangeFrom
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Synthetic Profile v2 MIR wrapper for
`<[int(w, s)]>::get_unchecked(start..end)`.
Locals: `_0 : &{muta} [int(w, s)]`, `_1 : &{muta} [int(w, s)]`,
`_2 : Range<usize>`. -/
@[expose] noncomputable def sliceGetUncheckedRangeBody
    (muta : Mutability) (w : IntWidth) (s : Bool) : Body :=
  { identity := "anneal::stdlib_model::slice_ext::get_unchecked_range"
    argumentCount := 2
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [.ref muta (.slice (.int w s)), .ref muta (.slice (.int w s)),
      .range (.int .isize false)]
    basicBlocks := [
      { statements := []
        terminator := .coreCall .sliceGetUncheckedRange
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Synthetic Profile v2 MIR wrapper for `<[elem]>::get_unchecked(idx)`.
Locals: `_0 : &{muta} elem`, `_1 : &{muta} [elem]`, `_2 : usize`. -/
@[expose] noncomputable def sliceGetUncheckedIndexBody
    (muta : Mutability) (elem : MirTy) : Body :=
  { identity := "anneal::stdlib_model::slice_ext::get_unchecked_index"
    argumentCount := 2
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [.ref muta elem, .ref muta (.slice elem), .int .isize false]
    basicBlocks := [
      { statements := []
        terminator := .coreCall .sliceGetUncheckedIndex
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Synthetic Profile v2 MIR wrapper for `<[elem] as Index<Range<usize>>>`
(or `IndexMut`).
Locals: `_0 : &{muta} [elem]`, `_1 : &{muta} [elem]`, `_2 : Range<usize>`. -/
@[expose] noncomputable def sliceIndexRangeBody
    (muta : Mutability) (elem : MirTy) : Body :=
  { identity := "anneal::stdlib_model::slice_ext::index_range"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.ref muta (.slice elem), .ref muta (.slice elem),
      .range (.int .isize false)]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.sliceIndexRange muta elem)
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Synthetic Profile v2 MIR wrapper for `<[elem; n] as Index<Range<usize>>>`
(or `IndexMut`).
Locals: `_0 : &{muta} [elem]`, `_1 : &{muta} [elem; n]`, `_2 : Range<usize>`.
-/
@[expose] noncomputable def arrayIndexRangeBody
    (muta : Mutability) (elem : MirTy) (n : Nat) : Body :=
  { identity := "anneal::stdlib_model::slice_ext::array_index_range"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.ref muta (.slice elem), .ref muta (.array elem n),
      .range (.int .isize false)]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.sliceIndexRange muta elem)
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Synthetic Profile v2 MIR wrapper for
`<[elem] as Index<RangeFrom<usize>>>` (or `IndexMut`).
Locals: `_0 : &{muta} [elem]`, `_1 : &{muta} [elem]`, `_2 : RangeFrom<usize>`.
-/
@[expose] noncomputable def sliceIndexRangeFromBody
    (muta : Mutability) (elem : MirTy) : Body :=
  { identity := "anneal::stdlib_model::slice_ext::index_range_from"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.ref muta (.slice elem), .ref muta (.slice elem),
      .rangeFrom (.int .isize false)]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.sliceIndexRangeFrom muta elem)
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Synthetic Profile v2 MIR wrapper for
`<[elem; n] as Index<RangeFrom<usize>>>` (or `IndexMut`).
Locals: `_0 : &{muta} [elem]`, `_1 : &{muta} [elem; n]`,
`_2 : RangeFrom<usize>`. -/
@[expose] noncomputable def arrayIndexRangeFromBody
    (muta : Mutability) (elem : MirTy) (n : Nat) : Body :=
  { identity := "anneal::stdlib_model::slice_ext::array_index_range_from"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.ref muta (.slice elem), .ref muta (.array elem n),
      .rangeFrom (.int .isize false)]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.sliceIndexRangeFrom muta elem)
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-! ### Shared Operational Stepping Helpers -/

/-- `ptrAddInMem` preserves pointer provenance `allocId` and width, and
witnesses that any provenance allocation exists in `m.allocations`. -/
theorem ptrAddInMem_preserves_meta {m : MemoryState} {elemSize count : Nat}
    {p p' : PtrVal} (hAdd : ptrAddInMem m elemSize p count = .ok p') :
    p'.allocId = p.allocId ∧ p'.width = p.width ∧
      (∀ aid, p'.allocId = some aid →
        ∃ a, findAllocation aid m.allocations = some a) := by
  unfold ptrAddInMem at hAdd
  dsimp only at hAdd
  cases hB1 : (!Nat.blt (count * elemSize) isizeMaxBytes) with
  | true => rw [ite_bool_true hB1] at hAdd; cases hAdd
  | false =>
    rw [ite_bool_false hB1] at hAdd
    cases hAid : p.allocId with
    | none =>
      rw [hAid] at hAdd
      dsimp only at hAdd
      cases hB0 : Nat.beq (count * elemSize) 0 with
      | false => rw [ite_bool_false hB0] at hAdd; cases hAdd
      | true =>
        rw [ite_bool_true hB0] at hAdd
        injection hAdd with hEq
        subst hEq
        refine ⟨hAid, rfl, ?_⟩
        intro aid hSome
        rw [hAid] at hSome; cases hSome
    | some aid =>
      rw [hAid] at hAdd
      dsimp only at hAdd
      cases hFind : findAllocation aid m.allocations with
      | none => rw [hFind] at hAdd; cases hAdd
      | some a =>
        rw [hFind] at hAdd
        dsimp only at hAdd
        cases hBad : (!a.live ||
            !Nat.ble (p.offsetBytes.toNat + count * elemSize) a.bytes.length) with
        | true => rw [ite_bool_true hBad] at hAdd; cases hAdd
        | false =>
          rw [ite_bool_false hBad] at hAdd
          injection hAdd with hEq
          subst hEq
          refine ⟨rfl, rfl, ?_⟩
          intro aid' hSome
          dsimp only at hSome
          injection hSome with hId
          subst hId
          exact ⟨a, hFind⟩

private theorem tyHasHeapHandleV2_of_sizedNoRef :
    ∀ {elem : MirTy}, isSizedNoRefV2Ty elem = true →
      tyHasHeapHandleV2 elem = false := by
  intro elem h
  cases elem with
  | bool | int _ _ | nonZero _ _ | float _ | simd _ _ _ | char | ordering
  | unit | never | enum _ => rfl
  | option _ =>
    unfold isSizedNoRefV2Ty at h
    unfold tyHasHeapHandleV2
    exact tyHasHeapHandleV2_of_sizedNoRef (bool_and_left h)
  | _ => cases h

private theorem isUnsizedTy_of_sizedNoRef {elem : MirTy}
    (hElem : isSizedNoRefV2Ty elem = true) : isUnsizedTy elem = false := by
  cases elem with
  | slice _ | str | dynTrait _ => cases hElem
  | _ => rfl

private theorem isSupportedV2LocalTy_ref_of_sizedNoRef {muta : Mutability}
    {elem : MirTy} (hElem : isSizedNoRefV2Ty elem = true) :
    isSupportedV2LocalTy (.ref muta elem) = true := by
  cases elem with
  | bool | int _ _ | nonZero _ _ | float _ | char | ordering | unit | never =>
    cases muta <;> rfl
  | enum ety =>
    cases muta <;> (
      change ((isSizedNoRefV2Ty (.enum ety) || isSupportedV2DataTy (.enum ety)) ||
        isOwnedDataTyV2 (.enum ety)) = true
      rw [hElem]; rfl)
  | option inner =>
    cases muta <;> (
      change ((isSizedNoRefV2Ty (.option inner) ||
        isSupportedV2DataTy (.option inner)) ||
        isOwnedDataTyV2 (.option inner)) = true
      rw [hElem]; rfl)
  | simd e l a =>
    cases muta <;> (
      change ((isSizedNoRefV2Ty (.simd e l a) ||
        isSupportedV2DataTy (.simd e l a)) ||
        isOwnedDataTyV2 (.simd e l a)) = true
      rw [hElem]; rfl)
  | _ => cases hElem

private theorem tyHasNestedHeapHandleV2_ref_of_sizedNoRef {muta : Mutability}
    {elem : MirTy} (hElem : isSizedNoRefV2Ty elem = true) :
    tyHasNestedHeapHandleV2 (.ref muta elem) = false := by
  cases elem with
  | bool | int _ _ | nonZero _ _ | float _ | simd _ _ _ | char | ordering | unit | never
  | enum _ => rfl
  | option inner =>
    change tyHasHeapHandleV2 (.option inner) = false
    exact tyHasHeapHandleV2_of_sizedNoRef hElem
  | _ => cases hElem

private theorem refAllocIds_ref_ptr_of_sizedNoRef {muta : Mutability}
    {elem : MirTy} {p : PtrVal} (hElem : isSizedNoRefV2Ty elem = true) :
    refAllocIds (.ref muta elem) (.ptr p) =
      match p.allocId with | some aid => [aid] | none => [] := by
  cases elem with
  | bool | int _ _ | nonZero _ _ | float _ | simd _ _ _ | char | ordering | unit | never
  | enum _ | option _ => rfl
  | _ => cases hElem

private theorem refsStayInCallerMem_slice_of_ptrAdd {cm : CallerMemory}
    {muta : Mutability} {elem : MirTy} {elemSize count : Nat}
    {p p' : PtrVal} {newLen : UInt64}
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) elemSize p count = .ok p') :
    refsStayInCallerMem cm (.ref muta (.slice elem)) (.slicePtr p' newLen) =
      true := by
  let ⟨_, _, hFind⟩ := ptrAddInMem_preserves_meta hAdd
  unfold refsStayInCallerMem refAllocIds
  cases hAid : p'.allocId with
  | none => rfl
  | some aid =>
    let ⟨a, hF⟩ := hFind aid hAid
    have hFcm : findAllocation aid cm.allocations = some a := hF
    change (findAllocation aid cm.allocations).isSome && true = true
    rw [hFcm]; rfl

private theorem refsStayInCallerMem_ptr_of_ptrAdd {cm : CallerMemory}
    {muta : Mutability} {elem : MirTy} {elemSize count : Nat}
    {p p' : PtrVal}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) elemSize p count = .ok p') :
    refsStayInCallerMem cm (.ref muta elem) (.ptr p') = true := by
  let ⟨_, _, hFind⟩ := ptrAddInMem_preserves_meta hAdd
  unfold refsStayInCallerMem
  rw [refAllocIds_ref_ptr_of_sizedNoRef hElem]
  cases hAid : p'.allocId with
  | none => rfl
  | some aid =>
    let ⟨a, hF⟩ := hFind aid hAid
    have hFcm : findAllocation aid cm.allocations = some a := hF
    change (findAllocation aid cm.allocations).isSome && true = true
    rw [hFcm]; rfl

private theorem spansPairwiseDisjoint_slice_val {m : MemoryState}
    {muta : Mutability} {elem : MirTy} {p : PtrVal} {len : UInt64}
    (hElem : isSizedNoRefV2Ty elem = true) :
    spansPairwiseDisjoint
      (valueAccessSpans m (.ref muta (.slice elem)) (.slicePtr p len)) = true := by
  unfold valueAccessSpans
  have hN : tyHasNestedHeapHandleV2 (.ref muta (.slice elem)) = false := by
    unfold tyHasNestedHeapHandleV2
    exact tyHasHeapHandleV2_of_sizedNoRef hElem
  rw [ite_bool_true (by rw [hN]; rfl)]
  unfold refAccessSpans
  cases layoutOfTyV2 elem with
  | none => rfl
  | some _ => cases p.allocId <;> rfl

private theorem refAccessSpans_ref_ptr_of_sizedNoRef {muta : Mutability}
    {elem : MirTy} {p : PtrVal} (hElem : isSizedNoRefV2Ty elem = true) :
    refAccessSpans (.ref muta elem) (.ptr p) =
      match layoutOfTyV2 elem, p.allocId with
      | some lay, some aid =>
        [(Mutability.beq muta .mut, aid, p.offsetBytes.toNat, lay.size)]
      | _, _ => [] := by
  cases elem with
  | bool | int _ _ | nonZero _ _ | float _ | simd _ _ _ | char | ordering | unit | never
  | enum _ | option _ => rfl
  | _ => cases hElem

private theorem spansPairwiseDisjoint_ptr_val {m : MemoryState}
    {muta : Mutability} {elem : MirTy} {p : PtrVal}
    (hElem : isSizedNoRefV2Ty elem = true) :
    spansPairwiseDisjoint
      (valueAccessSpans m (.ref muta elem) (.ptr p)) = true := by
  unfold valueAccessSpans
  have hN := tyHasNestedHeapHandleV2_ref_of_sizedNoRef (muta := muta) hElem
  rw [ite_bool_true (by rw [hN]; rfl), refAccessSpans_ref_ptr_of_sizedNoRef hElem]
  cases layoutOfTyV2 elem with
  | none => rfl
  | some _ => cases p.allocId <;> rfl

private theorem spansPairwiseDisjoint_slice_arg2 {m : MemoryState}
    {muta : Mutability} {elem t2 : MirTy} {p : PtrVal} {len : UInt64} {v2 : Val}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hN2 : tyHasNestedHeapHandleV2 t2 = false)
    (hSp2 : refAccessSpans t2 v2 = []) :
    spansPairwiseDisjoint
      (valueAccessSpansList m [.ref muta (.slice elem), t2]
        [.slicePtr p len, v2]) = true := by
  unfold valueAccessSpansList
  have hN1 : tyHasNestedHeapHandleV2 (.ref muta (.slice elem)) = false := by
    unfold tyHasNestedHeapHandleV2
    exact tyHasHeapHandleV2_of_sizedNoRef hElem
  have hNL : tyListHasNestedHeapHandleV2 [.ref muta (.slice elem), t2] = false := by
    change (tyHasNestedHeapHandleV2 (.ref muta (.slice elem)) ||
      (tyHasNestedHeapHandleV2 t2 || false)) = false
    rw [hN1, hN2]; rfl
  rw [ite_bool_true (by rw [hNL]; rfl)]
  change spansPairwiseDisjoint
    (refAccessSpans (.ref muta (.slice elem)) (.slicePtr p len) ++
      (refAccessSpans t2 v2 ++ [])) = true
  rw [hSp2]
  unfold refAccessSpans
  cases layoutOfTyV2 elem with
  | none => rfl
  | some _ => cases p.allocId <;> rfl

private theorem spansPairwiseDisjoint_array_arg2 {m : MemoryState}
    {muta : Mutability} {elem t2 : MirTy} {n : Nat} {p : PtrVal} {v2 : Val}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hN2 : tyHasNestedHeapHandleV2 t2 = false)
    (hSp2 : refAccessSpans t2 v2 = []) :
    spansPairwiseDisjoint
      (valueAccessSpansList m [.ref muta (.array elem n), t2]
        [.ptr p, v2]) = true := by
  unfold valueAccessSpansList
  have hN1 : tyHasNestedHeapHandleV2 (.ref muta (.array elem n)) = false := by
    change tyHasHeapHandleV2 elem = false
    exact tyHasHeapHandleV2_of_sizedNoRef hElem
  have hNL : tyListHasNestedHeapHandleV2 [.ref muta (.array elem n), t2] =
      false := by
    change (tyHasNestedHeapHandleV2 (.ref muta (.array elem n)) ||
      (tyHasNestedHeapHandleV2 t2 || false)) = false
    rw [hN1, hN2]; rfl
  rw [ite_bool_true (by rw [hNL]; rfl)]
  change spansPairwiseDisjoint
    (refAccessSpans (.ref muta (.array elem n)) (.ptr p) ++
      (refAccessSpans t2 v2 ++ [])) = true
  rw [hSp2]
  unfold refAccessSpans
  cases layoutOfTyV2 (.array elem n) with
  | none => rfl
  | some _ => cases p.allocId <;> rfl

private theorem evalOperandToSlotV2_copy_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {lid : Nat} {ty : MirTy} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSupp : isSupportedV2LocalTy ty = true) :
    evalOperandToSlotV2 bodyLocals locals mem (.copy ⟨lid, []⟩) =
      .ok (ty, some v, locals, mem) := by
  unfold evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  rw [ite_bool_false (by rw [hSupp]; rfl)] <;> rfl

private theorem evalArgOperandsV2_copy12 {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {t1 t2 : MirTy} {v1 v2 : Val}
    (hT1 : Trusted.MirSemantics.getElem? bodyLocals 1 = some t1)
    (hS1 : Trusted.MirSemantics.getElem? locals 1 = some (.immediate (some v1)))
    (hSupp1 : isSupportedV2LocalTy t1 = true)
    (hT2 : Trusted.MirSemantics.getElem? bodyLocals 2 = some t2)
    (hS2 : Trusted.MirSemantics.getElem? locals 2 = some (.immediate (some v2)))
    (hSupp2 : isSupportedV2LocalTy t2 = true) :
    evalArgOperandsV2 bodyLocals locals mem [.copy ⟨1, []⟩, .copy ⟨2, []⟩] =
      .ok ([(t1, v1), (t2, v2)], locals, mem) := by
  unfold evalArgOperandsV2
  rw [evalOperandToSlotV2_copy_local hT1 hS1 hSupp1]
  dsimp only
  unfold evalArgOperandsV2
  rw [evalOperandToSlotV2_copy_local hT2 hS2 hSupp2] <;> rfl

private theorem sliceExt_twoArg_coreCall_ok
    (id : String) (isUnsafe : Bool) (retTy arg1Ty arg2Ty : MirTy)
    (op : CoreCallOp) (ps : PanicStrategy) (hlph : Bool)
    (cm : CallerMemory) (v1 v2 retVal : Val)
    (hCM : validCallerMemory cm = true)
    (hRetLive : liveUninitSlot retTy = .immediate none)
    (hSupp0 : isSupportedV2LocalTy retTy = true)
    (hSupp1 : isSupportedV2LocalTy arg1Ty = true)
    (hSupp2 : isSupportedV2LocalTy arg2Ty = true)
    (hChk1 : checkValV2 v1 arg1Ty = true)
    (hChk2 : checkValV2 v2 arg2Ty = true)
    (hRef1 : refsValidInMem (entryMemoryWithCaller cm) arg1Ty v1 = true)
    (hRef2 : refsValidInMem (entryMemoryWithCaller cm) arg2Ty v2 = true)
    (hDisjIn : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [arg1Ty, arg2Ty] [v1, v2]) = true)
    (hNoRaw1 : tyHasRawPtrV2 arg1Ty = false)
    (hNoRaw2 : tyHasRawPtrV2 arg2Ty = false)
    (hNoRaw0 : tyHasRawPtrV2 retTy = false)
    (hAdm : coreCallOperandsAdmittedV2
      [.immediate none, .immediate (some v1), .immediate (some v2)]
      op [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ = true)
    (hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm) op
      [(arg1Ty, v1), (arg2Ty, v2)] retTy =
      .ok retVal (entryMemoryWithCaller cm))
    (hChkRet : checkValV2 retVal retTy = true)
    (hStayRet : refsStayInCallerMem cm retTy retVal = true)
    (hValidRet : refsValidInMem (entryMemoryWithCaller cm) retTy retVal = true)
    (hDisjRet : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) retTy retVal) = true)
    (hNoDyn1 : tyHasDynV2 arg1Ty = false := by rfl)
    (hNoDyn2 : tyHasDynV2 arg2Ty = false := by rfl)
    (hNoDyn0 : tyHasDynV2 retTy = false := by rfl)
    (hVTab : execCoreCallOpWithVTablesOutcome [] (entryMemoryWithCaller cm) op
      [(arg1Ty, v1), (arg2Ty, v2)] retTy =
      execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm) op
        [(arg1Ty, v1), (arg2Ty, v2)] retTy := by rfl) :
    StdlibResultWithV2
      { identity := id
        argumentCount := 2
        isUnsafe := isUnsafe
        isExternal := false
        abi := .rust
        locals := [retTy, arg1Ty, arg2Ty]
        basicBlocks := [
          { statements := []
            terminator := .coreCall op [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
              ⟨0, []⟩ (some 1) .continue_ },
          { statements := []
            terminator := .return_ }
        ] }
      ps hlph { args := [v1, v2], callerMem := cm } retVal := by
  let body : Body := {
    identity := id
    argumentCount := 2
    isUnsafe := isUnsafe
    isExternal := false
    abi := .rust
    locals := [retTy, arg1Ty, arg2Ty]
    basicBlocks := [
      { statements := []
        terminator := .coreCall op [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
          ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }
  have hLocs : body.locals.all isSupportedV2LocalTy = true := by
    dsimp only [body, List.all]
    rw [hSupp0, hSupp1, hSupp2] <;> rfl
  have hArgs : checkArgsMatchV2 [v1, v2]
      ((body.locals.drop 1).take body.argumentCount) = true := by
    change (checkValV2 v1 arg1Ty && (checkValV2 v2 arg2Ty && true)) = true
    rw [hChk1, hChk2]; rfl
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      ((body.locals.drop 1).take body.argumentCount) [v1, v2] = true := by
    change (refsValidInMem (entryMemoryWithCaller cm) arg1Ty v1 &&
      (refsValidInMem (entryMemoryWithCaller cm) arg2Ty v2 && true)) = true
    rw [hRef1, hRef2]; rfl
  have hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false := by
    change (tyHasRawPtrV2 arg1Ty || (tyHasRawPtrV2 arg2Ty || false)) = false
    rw [hNoRaw1, hNoRaw2]; rfl
  have hInitLocs : initLocalsLoop body [v1, v2] 0 body.locals =
      [.immediate none, .immediate (some v1), .immediate (some v2)] := by
    change [liveUninitSlot retTy, .immediate (some v1), .immediate (some v2)] =
      [.immediate none, .immediate (some v1), .immediate (some v2)]
    rw [hRetLive]
  have hNoDyn : tyListHasDynV2
      ((body.locals.drop 1).take body.argumentCount) = false := by
    change (tyHasDynV2 arg1Ty || (tyHasDynV2 arg2Ty || false)) = false
    rw [hNoDyn1, hNoDyn2]; rfl
  have hInit : initStateV2 (stdlibProgWith body ps hlph)
      { args := [v1, v2], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some v1), .immediate (some v2)]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs hArgs hRefs hDisjIn
      hNoRaw rfl hInitLocs hNoDyn
  apply stdlibResultWithV2_of_runs hInit
  have hEvalArgs := evalArgOperandsV2_copy12 (bodyLocals := body.locals)
    (locals := [.immediate none, .immediate (some v1), .immediate (some v2)])
    (mem := entryMemoryWithCaller cm) rfl rfl hSupp1 rfl rfl hSupp2
  have hWr : writePlaceV2 body.locals
      [.immediate none, .immediate (some v1), .immediate (some v2)]
      (entryMemoryWithCaller cm) ⟨0, []⟩ retTy retVal =
      .ok ([.immediate (some retVal), .immediate (some v1),
            .immediate (some v2)], entryMemoryWithCaller cm) :=
    writePlaceV2_immediate_ok hChkRet rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some retVal), .immediate (some v1), .immediate (some v2)])
  · exact evalStepV2_coreCall_ok
      (p := stdlibProgWith body ps hlph) (body := body) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl hEvalArgs hCall hWr hAdm hVTab
  apply runsV2_done (out := .returned ⟨retVal, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
      hStayRet hValidRet hDisjRet hNoRaw0 hNoDyn0
  · rfl

private theorem sliceExt_twoArg_coreCall_panics
    (id : String) (isUnsafe : Bool) (retTy arg1Ty arg2Ty : MirTy)
    (op : CoreCallOp) (cm : CallerMemory) (v1 v2 : Val)
    (hCM : validCallerMemory cm = true)
    (hRetLive : liveUninitSlot retTy = .immediate none)
    (hSupp0 : isSupportedV2LocalTy retTy = true)
    (hSupp1 : isSupportedV2LocalTy arg1Ty = true)
    (hSupp2 : isSupportedV2LocalTy arg2Ty = true)
    (hChk1 : checkValV2 v1 arg1Ty = true)
    (hChk2 : checkValV2 v2 arg2Ty = true)
    (hRef1 : refsValidInMem (entryMemoryWithCaller cm) arg1Ty v1 = true)
    (hRef2 : refsValidInMem (entryMemoryWithCaller cm) arg2Ty v2 = true)
    (hDisjIn : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [arg1Ty, arg2Ty] [v1, v2]) = true)
    (hNoRaw1 : tyHasRawPtrV2 arg1Ty = false)
    (hNoRaw2 : tyHasRawPtrV2 arg2Ty = false)
    (hAdm : coreCallOperandsAdmittedV2
      [.immediate none, .immediate (some v1), .immediate (some v2)]
      op [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ = true)
    (hPan : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm) op
      [(arg1Ty, v1), (arg2Ty, v2)] retTy = .panicked)
    (hNoDyn1 : tyHasDynV2 arg1Ty = false := by rfl)
    (hNoDyn2 : tyHasDynV2 arg2Ty = false := by rfl)
    (hVTab : execCoreCallOpWithVTablesOutcome [] (entryMemoryWithCaller cm) op
      [(arg1Ty, v1), (arg2Ty, v2)] retTy =
      execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm) op
        [(arg1Ty, v1), (arg2Ty, v2)] retTy := by rfl) :
    PureStdlibAbortV2
      { identity := id
        argumentCount := 2
        isUnsafe := isUnsafe
        isExternal := false
        abi := .rust
        locals := [retTy, arg1Ty, arg2Ty]
        basicBlocks := [
          { statements := []
            terminator := .coreCall op [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
              ⟨0, []⟩ (some 1) .continue_ },
          { statements := []
            terminator := .return_ }
        ] }
      { args := [v1, v2], callerMem := cm } := by
  let body : Body := {
    identity := id
    argumentCount := 2
    isUnsafe := isUnsafe
    isExternal := false
    abi := .rust
    locals := [retTy, arg1Ty, arg2Ty]
    basicBlocks := [
      { statements := []
        terminator := .coreCall op [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
          ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }
  have hLocs : body.locals.all isSupportedV2LocalTy = true := by
    dsimp only [body, List.all]
    rw [hSupp0, hSupp1, hSupp2] <;> rfl
  have hArgs : checkArgsMatchV2 [v1, v2]
      ((body.locals.drop 1).take body.argumentCount) = true := by
    change (checkValV2 v1 arg1Ty && (checkValV2 v2 arg2Ty && true)) = true
    rw [hChk1, hChk2]; rfl
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      ((body.locals.drop 1).take body.argumentCount) [v1, v2] = true := by
    change (refsValidInMem (entryMemoryWithCaller cm) arg1Ty v1 &&
      (refsValidInMem (entryMemoryWithCaller cm) arg2Ty v2 && true)) = true
    rw [hRef1, hRef2]; rfl
  have hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false := by
    change (tyHasRawPtrV2 arg1Ty || (tyHasRawPtrV2 arg2Ty || false)) = false
    rw [hNoRaw1, hNoRaw2]; rfl
  have hInitLocs : initLocalsLoop body [v1, v2] 0 body.locals =
      [.immediate none, .immediate (some v1), .immediate (some v2)] := by
    change [liveUninitSlot retTy, .immediate (some v1), .immediate (some v2)] =
      [.immediate none, .immediate (some v1), .immediate (some v2)]
    rw [hRetLive]
  have hNoDyn : tyListHasDynV2
      ((body.locals.drop 1).take body.argumentCount) = false := by
    change (tyHasDynV2 arg1Ty || (tyHasDynV2 arg2Ty || false)) = false
    rw [hNoDyn1, hNoDyn2]; rfl
  have hInit : initStateV2 (stdlibAbortProg body)
      { args := [v1, v2], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some v1), .immediate (some v2)]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs hArgs hRefs hDisjIn
      hNoRaw rfl hInitLocs hNoDyn
  apply pureStdlibAbortV2_of_runs hInit
  have hEvalArgs := evalArgOperandsV2_copy12 (bodyLocals := body.locals)
    (locals := [.immediate none, .immediate (some v1), .immediate (some v2)])
    (mem := entryMemoryWithCaller cm) rfl rfl hSupp1 rfl rfl hSupp2
  have hStep : evalStepV2 (stdlibAbortProg body)
      (stdlibState cm 0 0
        [.immediate none, .immediate (some v1), .immediate (some v2)]) =
      .done (.aborted (extractCallerMemory cm (entryMemoryWithCaller cm))) :=
    evalStepV2_coreCall_panicked
      (p := stdlibAbortProg body) (body := body) (callers := [])
      (slot := .immediate none)
      rfl rfl rfl rfl rfl rfl rfl hEvalArgs rfl (fun h => by cases h)
      hPan rfl rfl rfl hAdm hVTab
  rw [extractCallerMemory_entry cm hCM] at hStep
  exact runsV2_done hStep rfl

/-! ### Operational Execution Theorems for All Eight Wrapper Bodies -/

/-- `sliceGetUncheckedRangeToBody` executes cleanly in Profile v2 when
`endOff ≤ len`, returning `.slicePtr p' (UInt64.ofNat endOff.toNat)`. -/
theorem sliceGetUncheckedRangeTo_exec_ok (muta : Mutability) (w : IntWidth)
    (s : Bool) (cm : CallerMemory) (p p' : PtrVal) (len endOff : UInt64)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice (.int w s))
      (.slicePtr p len) = .ok ())
    (hEndLe : endOff.toNat ≤ len.toNat)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) w.byteSize p 0 = .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice (.int w s))
      (.slicePtr p' (UInt64.ofNat endOff.toNat)) = .ok ()) :
    PureStdlibResultV2 (sliceGetUncheckedRangeToBody muta w s)
      { args := [.slicePtr p len, .rangeTo endOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat endOff.toNat)) := by
  let ⟨_, hPtrW', _⟩ := ptrAddInMem_preserves_meta hAdd
  have hNoUp : (Mutability.beq muta .shared && Mutability.beq muta .mut) =
      false := by cases muta <;> rfl
  have hCore := coreCall_sliceGetUncheckedRangeTo_ok hNoUp hRef hEndLe hAdd
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      .sliceGetUncheckedRangeTo
      [(.ref muta (.slice (.int w s)), .slicePtr p len),
       (.rangeTo (.int .isize false), .rangeTo endOff)]
      (.ref muta (.slice (.int w s))) =
      .ok (.slicePtr p' (UInt64.ofNat endOff.toNat))
        (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [hCore] <;> rfl
  exact sliceExt_twoArg_coreCall_ok
    "anneal::stdlib_model::slice_ext::get_unchecked_range_to" true
    (.ref muta (.slice (.int w s))) (.ref muta (.slice (.int w s)))
    (.rangeTo (.int .isize false)) .sliceGetUncheckedRangeTo
    .unwind true cm (.slicePtr p len) (.rangeTo endOff)
    (.slicePtr p' (UInt64.ofNat endOff.toNat)) hCM rfl rfl rfl rfl
    (by unfold checkValV2; rw [hPtrW]; rfl) rfl
    (by unfold refsValidInMem; rw [hRef]) rfl
    (spansPairwiseDisjoint_slice_arg2 (elem := .int w s) rfl rfl rfl)
    rfl rfl rfl rfl hCall
    (by unfold checkValV2; rw [hPtrW', hPtrW]; rfl)
    (refsStayInCallerMem_slice_of_ptrAdd hAdd)
    (by unfold refsValidInMem; rw [hRetRef])
    (spansPairwiseDisjoint_slice_val (elem := .int w s) rfl)

/-- Self-contained `[u8]` specialization of `sliceGetUncheckedRangeTo_exec_ok`
discharging `ptrAddInMem` and returned-slice `refValidInMem` automatically. -/
theorem sliceGetUncheckedRangeTo_u8_exec_ok (muta : Mutability)
    (cm : CallerMemory) (p : PtrVal) (len endOff : UInt64)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hEndLe : endOff.toNat ≤ len.toNat) :
    PureStdlibResultV2 (sliceGetUncheckedRangeToBody muta .i8 false)
      { args := [.slicePtr p len, .rangeTo endOff], callerMem := cm }
      (.slicePtr p endOff) := by
  have ⟨hAdd, hRetRef⟩ := u8_subslice_ptrAdd_and_refValid hCM
    (fun h => h) hRef (Nat.zero_le endOff.toNat) hEndLe
  have hP0 :
      (⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + 0), p.width⟩ : PtrVal) =
        p := by
    cases p with
    | mk aid off w =>
      dsimp only
      rw [Nat.add_zero, uint64_ofNat_toNat]
  rw [hP0] at hAdd hRetRef
  rw [Nat.sub_zero] at hRetRef
  have hExec := sliceGetUncheckedRangeTo_exec_ok muta .i8 false cm p p len endOff
    hCM hPtrW hRef hEndLe hAdd hRetRef
  rw [uint64_ofNat_toNat] at hExec
  exact hExec

/-- `sliceGetUncheckedRangeFromBody` executes cleanly in Profile v2 when
`startOff ≤ len`, returning `.slicePtr p' (UInt64.ofNat (len - startOff))`. -/
theorem sliceGetUncheckedRangeFrom_exec_ok (muta : Mutability) (w : IntWidth)
    (s : Bool) (cm : CallerMemory) (p p' : PtrVal) (len startOff : UInt64)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice (.int w s))
      (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ len.toNat)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) w.byteSize p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice (.int w s))
      (.slicePtr p' (UInt64.ofNat (len.toNat - startOff.toNat))) = .ok ()) :
    PureStdlibResultV2 (sliceGetUncheckedRangeFromBody muta w s)
      { args := [.slicePtr p len, .rangeFrom startOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (len.toNat - startOff.toNat))) := by
  let ⟨_, hPtrW', _⟩ := ptrAddInMem_preserves_meta hAdd
  have hNoUp : (Mutability.beq muta .shared && Mutability.beq muta .mut) =
      false := by cases muta <;> rfl
  have hCore := coreCall_sliceGetUncheckedRangeFrom_ok hNoUp hRef hStartLe hAdd
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      .sliceGetUncheckedRangeFrom
      [(.ref muta (.slice (.int w s)), .slicePtr p len),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)]
      (.ref muta (.slice (.int w s))) =
      .ok (.slicePtr p' (UInt64.ofNat (len.toNat - startOff.toNat)))
        (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [hCore] <;> rfl
  exact sliceExt_twoArg_coreCall_ok
    "anneal::stdlib_model::slice_ext::get_unchecked_range_from" true
    (.ref muta (.slice (.int w s))) (.ref muta (.slice (.int w s)))
    (.rangeFrom (.int .isize false)) .sliceGetUncheckedRangeFrom
    .unwind true cm (.slicePtr p len) (.rangeFrom startOff)
    (.slicePtr p' (UInt64.ofNat (len.toNat - startOff.toNat))) hCM rfl rfl rfl rfl
    (by unfold checkValV2; rw [hPtrW]; rfl) rfl
    (by unfold refsValidInMem; rw [hRef]) rfl
    (spansPairwiseDisjoint_slice_arg2 (elem := .int w s) rfl rfl rfl)
    rfl rfl rfl rfl hCall
    (by unfold checkValV2; rw [hPtrW', hPtrW]; rfl)
    (refsStayInCallerMem_slice_of_ptrAdd hAdd)
    (by unfold refsValidInMem; rw [hRetRef])
    (spansPairwiseDisjoint_slice_val (elem := .int w s) rfl)

/-- Self-contained `[u8]` specialization of
`sliceGetUncheckedRangeFrom_exec_ok`. -/
theorem sliceGetUncheckedRangeFrom_u8_exec_ok (muta : Mutability)
    (cm : CallerMemory) (p : PtrVal) (len startOff : UInt64)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ len.toNat) :
    PureStdlibResultV2 (sliceGetUncheckedRangeFromBody muta .i8 false)
      { args := [.slicePtr p len, .rangeFrom startOff], callerMem := cm }
      (.slicePtr
        ⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + startOff.toNat), p.width⟩
        (UInt64.ofNat (len.toNat - startOff.toNat))) := by
  have ⟨hAdd, hRetRef⟩ := u8_subslice_ptrAdd_and_refValid hCM
    (fun h => h) hRef hStartLe (Nat.le_refl len.toNat)
  exact sliceGetUncheckedRangeFrom_exec_ok muta .i8 false cm p _ len startOff
    hCM hPtrW hRef hStartLe hAdd hRetRef

/-- `sliceGetUncheckedRangeBody` executes cleanly in Profile v2 when
`startOff ≤ endOff ≤ len`, returning
`.slicePtr p' (UInt64.ofNat (endOff - startOff))`. -/
theorem sliceGetUncheckedRange_exec_ok (muta : Mutability) (w : IntWidth)
    (s : Bool) (cm : CallerMemory) (p p' : PtrVal)
    (len startOff endOff : UInt64)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice (.int w s))
      (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ endOff.toNat)
    (hEndLe : endOff.toNat ≤ len.toNat)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) w.byteSize p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice (.int w s))
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) = .ok ()) :
    PureStdlibResultV2 (sliceGetUncheckedRangeBody muta w s)
      { args := [.slicePtr p len, .range startOff endOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) := by
  let ⟨_, hPtrW', _⟩ := ptrAddInMem_preserves_meta hAdd
  have hNoUp : (Mutability.beq muta .shared && Mutability.beq muta .mut) =
      false := by cases muta <;> rfl
  have hCore := coreCall_sliceGetUncheckedRange_ok hNoUp hRef hStartLe hEndLe hAdd
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      .sliceGetUncheckedRange
      [(.ref muta (.slice (.int w s)), .slicePtr p len),
       (.range (.int .isize false), .range startOff endOff)]
      (.ref muta (.slice (.int w s))) =
      .ok (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat)))
        (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [hCore] <;> rfl
  exact sliceExt_twoArg_coreCall_ok
    "anneal::stdlib_model::slice_ext::get_unchecked_range" true
    (.ref muta (.slice (.int w s))) (.ref muta (.slice (.int w s)))
    (.range (.int .isize false)) .sliceGetUncheckedRange
    .unwind true cm (.slicePtr p len) (.range startOff endOff)
    (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat)))
    hCM rfl rfl rfl rfl
    (by unfold checkValV2; rw [hPtrW]; rfl) rfl
    (by unfold refsValidInMem; rw [hRef]) rfl
    (spansPairwiseDisjoint_slice_arg2 (elem := .int w s) rfl rfl rfl)
    rfl rfl rfl rfl hCall
    (by unfold checkValV2; rw [hPtrW', hPtrW]; rfl)
    (refsStayInCallerMem_slice_of_ptrAdd hAdd)
    (by unfold refsValidInMem; rw [hRetRef])
    (spansPairwiseDisjoint_slice_val (elem := .int w s) rfl)

/-- Self-contained `[u8]` specialization of `sliceGetUncheckedRange_exec_ok`. -/
theorem sliceGetUncheckedRange_u8_exec_ok (muta : Mutability)
    (cm : CallerMemory) (p : PtrVal) (len startOff endOff : UInt64)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ endOff.toNat)
    (hEndLe : endOff.toNat ≤ len.toNat) :
    PureStdlibResultV2 (sliceGetUncheckedRangeBody muta .i8 false)
      { args := [.slicePtr p len, .range startOff endOff], callerMem := cm }
      (.slicePtr
        ⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + startOff.toNat), p.width⟩
        (UInt64.ofNat (endOff.toNat - startOff.toNat))) := by
  have ⟨hAdd, hRetRef⟩ := u8_subslice_ptrAdd_and_refValid hCM
    (fun h => h) hRef hStartLe hEndLe
  exact sliceGetUncheckedRange_exec_ok muta .i8 false cm p _ len startOff endOff
    hCM hPtrW hRef hStartLe hEndLe hAdd hRetRef

/-- `sliceGetUncheckedIndexBody` executes cleanly in Profile v2 when
`(truncateBits .isize idxSv.bits).toNat < len.toNat`, returning `.ptr p'`. -/
theorem sliceGetUncheckedIndex_exec_ok (muta : Mutability) (elem : MirTy)
    (lay : LayoutData) (cm : CallerMemory) (p p' : PtrVal) (len : UInt64)
    (idxSv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hPtrW : p.width = .isize)
    (hIdx : checkVal (.scalar idxSv) (.int .isize false) = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p len) = .ok ())
    (hLt : (truncateBits .isize idxSv.bits).toNat < len.toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p
      (truncateBits .isize idxSv.bits).toNat = .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta elem (.ptr p') =
      .ok ()) :
    PureStdlibResultV2 (sliceGetUncheckedIndexBody muta elem)
      { args := [.slicePtr p len, .scalar idxSv], callerMem := cm }
      (.ptr p') := by
  let ⟨_, hPtrW', _⟩ := ptrAddInMem_preserves_meta hAdd
  have hNoUp : (Mutability.beq muta .shared && Mutability.beq muta .mut) =
      false := by cases muta <;> rfl
  have hCore := coreCall_sliceGetUncheckedIndex_ok hElem hNoUp hRef hLt hLay hAdd
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      .sliceGetUncheckedIndex
      [(.ref muta (.slice elem), .slicePtr p len),
       (.int .isize false, .scalar idxSv)]
      (.ref muta elem) =
      .ok (.ptr p') (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [hCore] <;> rfl
  have hSuppSlice : isSupportedV2LocalTy (.ref muta (.slice elem)) = true := by
    unfold isSupportedV2LocalTy; rw [hElem]; rfl
  exact sliceExt_twoArg_coreCall_ok
    "anneal::stdlib_model::slice_ext::get_unchecked_index" true
    (.ref muta elem) (.ref muta (.slice elem)) (.int .isize false)
    .sliceGetUncheckedIndex
    .unwind true cm (.slicePtr p len) (.scalar idxSv) (.ptr p') hCM rfl
    (isSupportedV2LocalTy_ref_of_sizedNoRef hElem) hSuppSlice rfl
    (by unfold checkValV2; rw [hPtrW]; rfl) hIdx
    (by unfold refsValidInMem; rw [hRef]) rfl
    (spansPairwiseDisjoint_slice_arg2 hElem rfl rfl)
    rfl rfl rfl rfl hCall
    (by
      have hNotFmt : MirTy.beq elem .fmtFormatter = false := by
        cases elem <;> first | rfl | cases hElem
      unfold checkValV2
      rw [hNotFmt, isUnsizedTy_of_sizedNoRef hElem, hPtrW', hPtrW]; rfl)
    (refsStayInCallerMem_ptr_of_ptrAdd hElem hAdd)
    (by unfold refsValidInMem; rw [hRetRef])
    (spansPairwiseDisjoint_ptr_val hElem)
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem) rfl
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem)

/-- `sliceIndexRangeBody` executes cleanly under any panic configuration
`(ps, hlph)` when `startOff ≤ endOff ≤ len`. -/
theorem sliceIndexRange_exec_with_ok (muta : Mutability) (elem : MirTy)
    (lay : LayoutData) (ps : PanicStrategy) (hlph : Bool)
    (cm : CallerMemory) (p p' : PtrVal) (len startOff endOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ endOff.toNat)
    (hEndLe : endOff.toNat ≤ len.toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) = .ok ()) :
    StdlibResultWithV2 (sliceIndexRangeBody muta elem) ps hlph
      { args := [.slicePtr p len, .range startOff endOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) := by
  let ⟨_, hPtrW', _⟩ := ptrAddInMem_preserves_meta hAdd
  have hNoUp : (Mutability.beq muta .shared && Mutability.beq muta .mut) =
      false := by cases muta <;> rfl
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.sliceIndexRange muta elem)
      [(.ref muta (.slice elem), .slicePtr p len),
       (.range (.int .isize false), .range startOff endOff)]
      (.ref muta (.slice elem)) =
      .ok (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat)))
        (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [execCoreContractOpOutcome_sliceIndexRange_slice]
    exact execSliceSubsliceOutcome_ok hElem hNoUp hRef hStartLe hEndLe hLay hAdd
  have hSuppSlice : isSupportedV2LocalTy (.ref muta (.slice elem)) = true := by
    unfold isSupportedV2LocalTy; rw [hElem]; rfl
  exact sliceExt_twoArg_coreCall_ok
    "anneal::stdlib_model::slice_ext::index_range" false
    (.ref muta (.slice elem)) (.ref muta (.slice elem))
    (.range (.int .isize false)) (.sliceIndexRange muta elem)
    ps hlph cm (.slicePtr p len) (.range startOff endOff)
    (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat)))
    hCM rfl hSuppSlice hSuppSlice rfl
    (by unfold checkValV2; rw [hPtrW]; rfl) rfl
    (by unfold refsValidInMem; rw [hRef]) rfl
    (spansPairwiseDisjoint_slice_arg2 hElem rfl rfl)
    rfl rfl rfl rfl hCall
    (by unfold checkValV2; rw [hPtrW', hPtrW]; rfl)
    (refsStayInCallerMem_slice_of_ptrAdd hAdd)
    (by unfold refsValidInMem; rw [hRetRef])
    (spansPairwiseDisjoint_slice_val hElem)
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem) rfl
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem)

/-- Self-contained `[u8]` specialization of `sliceIndexRange_exec_with_ok`
discharging `ptrAddInMem` and returned-slice `refValidInMem` automatically. -/
theorem sliceIndexRange_u8_exec_with_ok (muta : Mutability) (ps : PanicStrategy)
    (hlph : Bool) (cm : CallerMemory) (p : PtrVal)
    (len startOff endOff : UInt64)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ endOff.toNat)
    (hEndLe : endOff.toNat ≤ len.toNat) :
    StdlibResultWithV2 (sliceIndexRangeBody muta (.int .i8 false)) ps hlph
      { args := [.slicePtr p len, .range startOff endOff], callerMem := cm }
      (.slicePtr
        ⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + startOff.toNat), p.width⟩
        (UInt64.ofNat (endOff.toNat - startOff.toNat))) := by
  have ⟨hAdd, hRetRef⟩ := u8_subslice_ptrAdd_and_refValid hCM
    (fun h => h) hRef hStartLe hEndLe
  exact sliceIndexRange_exec_with_ok muta (.int .i8 false) ⟨1, 0⟩ ps hlph cm
    p _ len startOff endOff hCM rfl hPtrW hRef hStartLe hEndLe rfl hAdd hRetRef

/-- `sliceIndexRangeBody` executes cleanly under `stdlibProg`
(`PureStdlibResultV2`). -/
theorem sliceIndexRange_exec_ok (muta : Mutability) (elem : MirTy)
    (lay : LayoutData) (cm : CallerMemory) (p p' : PtrVal)
    (len startOff endOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ endOff.toNat)
    (hEndLe : endOff.toNat ≤ len.toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) = .ok ()) :
    PureStdlibResultV2 (sliceIndexRangeBody muta elem)
      { args := [.slicePtr p len, .range startOff endOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) :=
  sliceIndexRange_exec_with_ok muta elem lay .unwind true cm p p' len
    startOff endOff hCM hElem hPtrW hRef hStartLe hEndLe hLay hAdd hRetRef

/-- `sliceIndexRangeBody` executes cleanly under `--panic abort`
(`PureStdlibAbortResultV2`) when in bounds. -/
theorem sliceIndexRange_exec_abort_ok (muta : Mutability) (elem : MirTy)
    (lay : LayoutData) (cm : CallerMemory) (p p' : PtrVal)
    (len startOff endOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ endOff.toNat)
    (hEndLe : endOff.toNat ≤ len.toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) = .ok ()) :
    PureStdlibAbortResultV2 (sliceIndexRangeBody muta elem)
      { args := [.slicePtr p len, .range startOff endOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) :=
  sliceIndexRange_exec_with_ok muta elem lay .abort false cm p p' len
    startOff endOff hCM hElem hPtrW hRef hStartLe hEndLe hLay hAdd hRetRef

/-- Out-of-bounds or inverted `sliceIndexRangeBody` aborts cleanly under
`--panic abort` (`PureStdlibAbortV2`). -/
theorem sliceIndexRange_aborts_of_oob (muta : Mutability) (elem : MirTy)
    (cm : CallerMemory) (p : PtrVal) (len startOff endOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p len) = .ok ())
    (hOob : endOff.toNat < startOff.toNat ∨ len.toNat < endOff.toNat) :
    PureStdlibAbortV2 (sliceIndexRangeBody muta elem)
      { args := [.slicePtr p len, .range startOff endOff], callerMem := cm } := by
  have hNoUp : (Mutability.beq muta .shared && Mutability.beq muta .mut) =
      false := by cases muta <;> rfl
  have hPan : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.sliceIndexRange muta elem)
      [(.ref muta (.slice elem), .slicePtr p len),
       (.range (.int .isize false), .range startOff endOff)]
      (.ref muta (.slice elem)) = .panicked := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [execCoreContractOpOutcome_sliceIndexRange_slice]
    exact execSliceSubsliceOutcome_panics_of_oob hElem hNoUp hRef hOob
  have hSuppSlice : isSupportedV2LocalTy (.ref muta (.slice elem)) = true := by
    unfold isSupportedV2LocalTy; rw [hElem]; rfl
  exact sliceExt_twoArg_coreCall_panics
    "anneal::stdlib_model::slice_ext::index_range" false
    (.ref muta (.slice elem)) (.ref muta (.slice elem))
    (.range (.int .isize false))
    (.sliceIndexRange muta elem) cm (.slicePtr p len) (.range startOff endOff)
    hCM rfl hSuppSlice hSuppSlice rfl
    (by unfold checkValV2; rw [hPtrW]; rfl) rfl
    (by unfold refsValidInMem; rw [hRef]) rfl
    (spansPairwiseDisjoint_slice_arg2 hElem rfl rfl)
    rfl rfl rfl hPan
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem) rfl

/-- `arrayIndexRangeBody` executes cleanly under any panic configuration
`(ps, hlph)` when `n < 2^64` and `startOff ≤ endOff ≤ n`. -/
theorem arrayIndexRange_exec_with_ok (muta : Mutability) (elem : MirTy)
    (n : Nat) (lay : LayoutData) (ps : PanicStrategy) (hlph : Bool)
    (cm : CallerMemory) (p p' : PtrVal) (startOff endOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hLenLt : n < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hArrSupp : isSupportedV2LocalTy (.ref muta (.array elem n)) = true)
    (hPtrW : p.width = .isize)
    (hArrRef : refValidInMem (entryMemoryWithCaller cm) muta (.array elem n)
      (.ptr p) = .ok ())
    (hSliceRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p (UInt64.ofNat n)) = .ok ())
    (hStartLe : startOff.toNat ≤ endOff.toNat)
    (hEndLe : endOff.toNat ≤ n)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) = .ok ()) :
    StdlibResultWithV2 (arrayIndexRangeBody muta elem n) ps hlph
      { args := [.ptr p, .range startOff endOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) := by
  let ⟨_, hPtrW', _⟩ := ptrAddInMem_preserves_meta hAdd
  have hNoUp : (Mutability.beq muta .shared && Mutability.beq muta .mut) =
      false := by cases muta <;> rfl
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.sliceIndexRange muta elem)
      [(.ref muta (.array elem n), .ptr p),
       (.range (.int .isize false), .range startOff endOff)]
      (.ref muta (.slice elem)) =
      .ok (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat)))
        (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [execCoreContractOpOutcome_sliceIndexRange_array]
    exact execArraySubsliceOutcome_ok hLenLt hElem hNoUp hSliceRef
      hStartLe hEndLe hLay hAdd
  have hSuppSlice : isSupportedV2LocalTy (.ref muta (.slice elem)) = true := by
    unfold isSupportedV2LocalTy; rw [hElem]; rfl
  exact sliceExt_twoArg_coreCall_ok
    "anneal::stdlib_model::slice_ext::array_index_range" false
    (.ref muta (.slice elem)) (.ref muta (.array elem n))
    (.range (.int .isize false)) (.sliceIndexRange muta elem)
    ps hlph cm (.ptr p) (.range startOff endOff)
    (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat)))
    hCM rfl hSuppSlice hArrSupp rfl
    (by unfold checkValV2; rw [hPtrW]; rfl) rfl
    (by unfold refsValidInMem; rw [hArrRef]) rfl
    (spansPairwiseDisjoint_array_arg2 hElem rfl rfl)
    rfl rfl rfl rfl hCall
    (by unfold checkValV2; rw [hPtrW', hPtrW]; rfl)
    (refsStayInCallerMem_slice_of_ptrAdd hAdd)
    (by unfold refsValidInMem; rw [hRetRef])
    (spansPairwiseDisjoint_slice_val hElem)
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem) rfl
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem)

/-- `arrayIndexRangeBody` executes cleanly under `stdlibProg`
(`PureStdlibResultV2`). -/
theorem arrayIndexRange_exec_ok (muta : Mutability) (elem : MirTy) (n : Nat)
    (lay : LayoutData) (cm : CallerMemory) (p p' : PtrVal)
    (startOff endOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hLenLt : n < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hArrSupp : isSupportedV2LocalTy (.ref muta (.array elem n)) = true)
    (hPtrW : p.width = .isize)
    (hArrRef : refValidInMem (entryMemoryWithCaller cm) muta (.array elem n)
      (.ptr p) = .ok ())
    (hSliceRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p (UInt64.ofNat n)) = .ok ())
    (hStartLe : startOff.toNat ≤ endOff.toNat)
    (hEndLe : endOff.toNat ≤ n)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) = .ok ()) :
    PureStdlibResultV2 (arrayIndexRangeBody muta elem n)
      { args := [.ptr p, .range startOff endOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) :=
  arrayIndexRange_exec_with_ok muta elem n lay .unwind true cm p p'
    startOff endOff hCM hLenLt hElem hArrSupp hPtrW hArrRef hSliceRef
    hStartLe hEndLe hLay hAdd hRetRef

/-- `arrayIndexRangeBody` executes cleanly under `--panic abort`
(`PureStdlibAbortResultV2`) when in bounds. -/
theorem arrayIndexRange_exec_abort_ok (muta : Mutability) (elem : MirTy)
    (n : Nat) (lay : LayoutData) (cm : CallerMemory) (p p' : PtrVal)
    (startOff endOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hLenLt : n < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hArrSupp : isSupportedV2LocalTy (.ref muta (.array elem n)) = true)
    (hPtrW : p.width = .isize)
    (hArrRef : refValidInMem (entryMemoryWithCaller cm) muta (.array elem n)
      (.ptr p) = .ok ())
    (hSliceRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p (UInt64.ofNat n)) = .ok ())
    (hStartLe : startOff.toNat ≤ endOff.toNat)
    (hEndLe : endOff.toNat ≤ n)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) = .ok ()) :
    PureStdlibAbortResultV2 (arrayIndexRangeBody muta elem n)
      { args := [.ptr p, .range startOff endOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (endOff.toNat - startOff.toNat))) :=
  arrayIndexRange_exec_with_ok muta elem n lay .abort false cm p p'
    startOff endOff hCM hLenLt hElem hArrSupp hPtrW hArrRef hSliceRef
    hStartLe hEndLe hLay hAdd hRetRef

/-- Out-of-bounds or inverted `arrayIndexRangeBody` aborts cleanly under
`--panic abort` (`PureStdlibAbortV2`). -/
theorem arrayIndexRange_aborts_of_oob (muta : Mutability) (elem : MirTy)
    (n : Nat) (cm : CallerMemory) (p : PtrVal) (startOff endOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hLenLt : n < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hArrSupp : isSupportedV2LocalTy (.ref muta (.array elem n)) = true)
    (hPtrW : p.width = .isize)
    (hArrRef : refValidInMem (entryMemoryWithCaller cm) muta (.array elem n)
      (.ptr p) = .ok ())
    (hSliceRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p (UInt64.ofNat n)) = .ok ())
    (hOob : endOff.toNat < startOff.toNat ∨ n < endOff.toNat) :
    PureStdlibAbortV2 (arrayIndexRangeBody muta elem n)
      { args := [.ptr p, .range startOff endOff], callerMem := cm } := by
  have hNoUp : (Mutability.beq muta .shared && Mutability.beq muta .mut) =
      false := by cases muta <;> rfl
  have hPan : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.sliceIndexRange muta elem)
      [(.ref muta (.array elem n), .ptr p),
       (.range (.int .isize false), .range startOff endOff)]
      (.ref muta (.slice elem)) = .panicked := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [execCoreContractOpOutcome_sliceIndexRange_array]
    exact execArraySubsliceOutcome_panics_of_oob hLenLt hElem hNoUp
      hSliceRef hOob
  have hSuppSlice : isSupportedV2LocalTy (.ref muta (.slice elem)) = true := by
    unfold isSupportedV2LocalTy; rw [hElem]; rfl
  exact sliceExt_twoArg_coreCall_panics
    "anneal::stdlib_model::slice_ext::array_index_range" false
    (.ref muta (.slice elem)) (.ref muta (.array elem n))
    (.range (.int .isize false))
    (.sliceIndexRange muta elem) cm (.ptr p) (.range startOff endOff)
    hCM rfl hSuppSlice hArrSupp rfl
    (by unfold checkValV2; rw [hPtrW]; rfl) rfl
    (by unfold refsValidInMem; rw [hArrRef]) rfl
    (spansPairwiseDisjoint_array_arg2 hElem rfl rfl)
    rfl rfl rfl hPan
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem) rfl

/-- `sliceIndexRangeFromBody` executes cleanly under any panic configuration
`(ps, hlph)` when `startOff ≤ len`. -/
theorem sliceIndexRangeFrom_exec_with_ok (muta : Mutability) (elem : MirTy)
    (lay : LayoutData) (ps : PanicStrategy) (hlph : Bool)
    (cm : CallerMemory) (p p' : PtrVal) (len startOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ len.toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p' (UInt64.ofNat (len.toNat - startOff.toNat))) = .ok ()) :
    StdlibResultWithV2 (sliceIndexRangeFromBody muta elem) ps hlph
      { args := [.slicePtr p len, .rangeFrom startOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (len.toNat - startOff.toNat))) := by
  let ⟨_, hPtrW', _⟩ := ptrAddInMem_preserves_meta hAdd
  have hNoUp : (Mutability.beq muta .shared && Mutability.beq muta .mut) =
      false := by cases muta <;> rfl
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.sliceIndexRangeFrom muta elem)
      [(.ref muta (.slice elem), .slicePtr p len),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)]
      (.ref muta (.slice elem)) =
      .ok (.slicePtr p' (UInt64.ofNat (len.toNat - startOff.toNat)))
        (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [execCoreContractOpOutcome_sliceIndexRangeFrom_slice]
    exact execSliceSubsliceOutcome_ok hElem hNoUp hRef hStartLe
      (Nat.le_refl len.toNat) hLay hAdd
  have hSuppSlice : isSupportedV2LocalTy (.ref muta (.slice elem)) = true := by
    unfold isSupportedV2LocalTy; rw [hElem]; rfl
  exact sliceExt_twoArg_coreCall_ok
    "anneal::stdlib_model::slice_ext::index_range_from" false
    (.ref muta (.slice elem)) (.ref muta (.slice elem))
    (.rangeFrom (.int .isize false))
    (.sliceIndexRangeFrom muta elem) ps hlph cm (.slicePtr p len)
    (.rangeFrom startOff)
    (.slicePtr p' (UInt64.ofNat (len.toNat - startOff.toNat)))
    hCM rfl hSuppSlice hSuppSlice rfl
    (by unfold checkValV2; rw [hPtrW]; rfl) rfl
    (by unfold refsValidInMem; rw [hRef]) rfl
    (spansPairwiseDisjoint_slice_arg2 hElem rfl rfl)
    rfl rfl rfl rfl hCall
    (by unfold checkValV2; rw [hPtrW', hPtrW]; rfl)
    (refsStayInCallerMem_slice_of_ptrAdd hAdd)
    (by unfold refsValidInMem; rw [hRetRef])
    (spansPairwiseDisjoint_slice_val hElem)
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem) rfl
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem)

/-- Self-contained `[u8]` specialization of `sliceIndexRangeFrom_exec_with_ok`
discharging `ptrAddInMem` and returned-slice `refValidInMem` automatically. -/
theorem sliceIndexRangeFrom_u8_exec_with_ok (muta : Mutability)
    (ps : PanicStrategy) (hlph : Bool) (cm : CallerMemory) (p : PtrVal)
    (len startOff : UInt64)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ len.toNat) :
    StdlibResultWithV2 (sliceIndexRangeFromBody muta (.int .i8 false)) ps hlph
      { args := [.slicePtr p len, .rangeFrom startOff], callerMem := cm }
      (.slicePtr
        ⟨p.allocId, UInt64.ofNat (p.offsetBytes.toNat + startOff.toNat), p.width⟩
        (UInt64.ofNat (len.toNat - startOff.toNat))) := by
  have ⟨hAdd, hRetRef⟩ := u8_subslice_ptrAdd_and_refValid hCM
    (fun h => h) hRef hStartLe (Nat.le_refl len.toNat)
  exact sliceIndexRangeFrom_exec_with_ok muta (.int .i8 false) ⟨1, 0⟩ ps hlph cm
    p _ len startOff hCM rfl hPtrW hRef hStartLe rfl hAdd hRetRef

/-- `sliceIndexRangeFromBody` executes cleanly under `stdlibProg`
(`PureStdlibResultV2`). -/
theorem sliceIndexRangeFrom_exec_ok (muta : Mutability) (elem : MirTy)
    (lay : LayoutData) (cm : CallerMemory) (p p' : PtrVal)
    (len startOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ len.toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p' (UInt64.ofNat (len.toNat - startOff.toNat))) = .ok ()) :
    PureStdlibResultV2 (sliceIndexRangeFromBody muta elem)
      { args := [.slicePtr p len, .rangeFrom startOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (len.toNat - startOff.toNat))) :=
  sliceIndexRangeFrom_exec_with_ok muta elem lay .unwind true cm p p' len
    startOff hCM hElem hPtrW hRef hStartLe hLay hAdd hRetRef

/-- `sliceIndexRangeFromBody` executes cleanly under `--panic abort`
(`PureStdlibAbortResultV2`) when in bounds. -/
theorem sliceIndexRangeFrom_exec_abort_ok (muta : Mutability) (elem : MirTy)
    (lay : LayoutData) (cm : CallerMemory) (p p' : PtrVal)
    (len startOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p len) = .ok ())
    (hStartLe : startOff.toNat ≤ len.toNat)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p' (UInt64.ofNat (len.toNat - startOff.toNat))) = .ok ()) :
    PureStdlibAbortResultV2 (sliceIndexRangeFromBody muta elem)
      { args := [.slicePtr p len, .rangeFrom startOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (len.toNat - startOff.toNat))) :=
  sliceIndexRangeFrom_exec_with_ok muta elem lay .abort false cm p p' len
    startOff hCM hElem hPtrW hRef hStartLe hLay hAdd hRetRef

/-- Out-of-bounds `sliceIndexRangeFromBody` (`len < startOff`) aborts cleanly
under `--panic abort` (`PureStdlibAbortV2`). -/
theorem sliceIndexRangeFrom_aborts_of_gt (muta : Mutability) (elem : MirTy)
    (cm : CallerMemory) (p : PtrVal) (len startOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p len) = .ok ())
    (hGt : len.toNat < startOff.toNat) :
    PureStdlibAbortV2 (sliceIndexRangeFromBody muta elem)
      { args := [.slicePtr p len, .rangeFrom startOff], callerMem := cm } := by
  have hNoUp : (Mutability.beq muta .shared && Mutability.beq muta .mut) =
      false := by cases muta <;> rfl
  have hPan : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.sliceIndexRangeFrom muta elem)
      [(.ref muta (.slice elem), .slicePtr p len),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)]
      (.ref muta (.slice elem)) = .panicked := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [execCoreContractOpOutcome_sliceIndexRangeFrom_slice]
    exact execSliceSubsliceOutcome_panics_of_oob hElem hNoUp hRef (Or.inl hGt)
  have hSuppSlice : isSupportedV2LocalTy (.ref muta (.slice elem)) = true := by
    unfold isSupportedV2LocalTy; rw [hElem]; rfl
  exact sliceExt_twoArg_coreCall_panics
    "anneal::stdlib_model::slice_ext::index_range_from" false
    (.ref muta (.slice elem)) (.ref muta (.slice elem))
    (.rangeFrom (.int .isize false))
    (.sliceIndexRangeFrom muta elem) cm (.slicePtr p len) (.rangeFrom startOff)
    hCM rfl hSuppSlice hSuppSlice rfl
    (by unfold checkValV2; rw [hPtrW]; rfl) rfl
    (by unfold refsValidInMem; rw [hRef]) rfl
    (spansPairwiseDisjoint_slice_arg2 hElem rfl rfl)
    rfl rfl rfl hPan
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem) rfl

/-- `arrayIndexRangeFromBody` executes cleanly under any panic configuration
`(ps, hlph)` when `n < 2^64` and `startOff ≤ n`. -/
theorem arrayIndexRangeFrom_exec_with_ok (muta : Mutability) (elem : MirTy)
    (n : Nat) (lay : LayoutData) (ps : PanicStrategy) (hlph : Bool)
    (cm : CallerMemory) (p p' : PtrVal) (startOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hLenLt : n < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hArrSupp : isSupportedV2LocalTy (.ref muta (.array elem n)) = true)
    (hPtrW : p.width = .isize)
    (hArrRef : refValidInMem (entryMemoryWithCaller cm) muta (.array elem n)
      (.ptr p) = .ok ())
    (hSliceRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p (UInt64.ofNat n)) = .ok ())
    (hStartLe : startOff.toNat ≤ n)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p' (UInt64.ofNat (n - startOff.toNat))) = .ok ()) :
    StdlibResultWithV2 (arrayIndexRangeFromBody muta elem n) ps hlph
      { args := [.ptr p, .rangeFrom startOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (n - startOff.toNat))) := by
  let ⟨_, hPtrW', _⟩ := ptrAddInMem_preserves_meta hAdd
  have hNoUp : (Mutability.beq muta .shared && Mutability.beq muta .mut) =
      false := by cases muta <;> rfl
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.sliceIndexRangeFrom muta elem)
      [(.ref muta (.array elem n), .ptr p),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)]
      (.ref muta (.slice elem)) =
      .ok (.slicePtr p' (UInt64.ofNat (n - startOff.toNat)))
        (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [execCoreContractOpOutcome_sliceIndexRangeFrom_array]
    exact execArraySubsliceOutcome_ok hLenLt hElem hNoUp hSliceRef
      hStartLe (Nat.le_refl n) hLay hAdd
  have hSuppSlice : isSupportedV2LocalTy (.ref muta (.slice elem)) = true := by
    unfold isSupportedV2LocalTy; rw [hElem]; rfl
  exact sliceExt_twoArg_coreCall_ok
    "anneal::stdlib_model::slice_ext::array_index_range_from" false
    (.ref muta (.slice elem)) (.ref muta (.array elem n))
    (.rangeFrom (.int .isize false))
    (.sliceIndexRangeFrom muta elem) ps hlph cm (.ptr p) (.rangeFrom startOff)
    (.slicePtr p' (UInt64.ofNat (n - startOff.toNat)))
    hCM rfl hSuppSlice hArrSupp rfl
    (by unfold checkValV2; rw [hPtrW]; rfl) rfl
    (by unfold refsValidInMem; rw [hArrRef]) rfl
    (spansPairwiseDisjoint_array_arg2 hElem rfl rfl)
    rfl rfl rfl rfl hCall
    (by unfold checkValV2; rw [hPtrW', hPtrW]; rfl)
    (refsStayInCallerMem_slice_of_ptrAdd hAdd)
    (by unfold refsValidInMem; rw [hRetRef])
    (spansPairwiseDisjoint_slice_val hElem)
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem) rfl
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem)

/-- `arrayIndexRangeFromBody` executes cleanly under `stdlibProg`
(`PureStdlibResultV2`). -/
theorem arrayIndexRangeFrom_exec_ok (muta : Mutability) (elem : MirTy) (n : Nat)
    (lay : LayoutData) (cm : CallerMemory) (p p' : PtrVal) (startOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hLenLt : n < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hArrSupp : isSupportedV2LocalTy (.ref muta (.array elem n)) = true)
    (hPtrW : p.width = .isize)
    (hArrRef : refValidInMem (entryMemoryWithCaller cm) muta (.array elem n)
      (.ptr p) = .ok ())
    (hSliceRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p (UInt64.ofNat n)) = .ok ())
    (hStartLe : startOff.toNat ≤ n)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p' (UInt64.ofNat (n - startOff.toNat))) = .ok ()) :
    PureStdlibResultV2 (arrayIndexRangeFromBody muta elem n)
      { args := [.ptr p, .rangeFrom startOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (n - startOff.toNat))) :=
  arrayIndexRangeFrom_exec_with_ok muta elem n lay .unwind true cm p p'
    startOff hCM hLenLt hElem hArrSupp hPtrW hArrRef hSliceRef hStartLe
    hLay hAdd hRetRef

/-- `arrayIndexRangeFromBody` executes cleanly under `--panic abort`
(`PureStdlibAbortResultV2`) when in bounds. -/
theorem arrayIndexRangeFrom_exec_abort_ok (muta : Mutability) (elem : MirTy)
    (n : Nat) (lay : LayoutData) (cm : CallerMemory) (p p' : PtrVal)
    (startOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hLenLt : n < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hArrSupp : isSupportedV2LocalTy (.ref muta (.array elem n)) = true)
    (hPtrW : p.width = .isize)
    (hArrRef : refValidInMem (entryMemoryWithCaller cm) muta (.array elem n)
      (.ptr p) = .ok ())
    (hSliceRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p (UInt64.ofNat n)) = .ok ())
    (hStartLe : startOff.toNat ≤ n)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p startOff.toNat =
      .ok p')
    (hRetRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p' (UInt64.ofNat (n - startOff.toNat))) = .ok ()) :
    PureStdlibAbortResultV2 (arrayIndexRangeFromBody muta elem n)
      { args := [.ptr p, .rangeFrom startOff], callerMem := cm }
      (.slicePtr p' (UInt64.ofNat (n - startOff.toNat))) :=
  arrayIndexRangeFrom_exec_with_ok muta elem n lay .abort false cm p p'
    startOff hCM hLenLt hElem hArrSupp hPtrW hArrRef hSliceRef hStartLe
    hLay hAdd hRetRef

/-- Out-of-bounds `arrayIndexRangeFromBody` (`n < startOff`) aborts cleanly
under `--panic abort` (`PureStdlibAbortV2`). -/
theorem arrayIndexRangeFrom_aborts_of_gt (muta : Mutability) (elem : MirTy)
    (n : Nat) (cm : CallerMemory) (p : PtrVal) (startOff : UInt64)
    (hCM : validCallerMemory cm = true)
    (hLenLt : n < Nat.pow 2 64)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hArrSupp : isSupportedV2LocalTy (.ref muta (.array elem n)) = true)
    (hPtrW : p.width = .isize)
    (hArrRef : refValidInMem (entryMemoryWithCaller cm) muta (.array elem n)
      (.ptr p) = .ok ())
    (hSliceRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p (UInt64.ofNat n)) = .ok ())
    (hGt : n < startOff.toNat) :
    PureStdlibAbortV2 (arrayIndexRangeFromBody muta elem n)
      { args := [.ptr p, .rangeFrom startOff], callerMem := cm } := by
  have hNoUp : (Mutability.beq muta .shared && Mutability.beq muta .mut) =
      false := by cases muta <;> rfl
  have hPan : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.sliceIndexRangeFrom muta elem)
      [(.ref muta (.array elem n), .ptr p),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)]
      (.ref muta (.slice elem)) = .panicked := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [execCoreContractOpOutcome_sliceIndexRangeFrom_array]
    exact execArraySubsliceOutcome_panics_of_oob hLenLt hElem hNoUp
      hSliceRef (Or.inl hGt)
  have hSuppSlice : isSupportedV2LocalTy (.ref muta (.slice elem)) = true := by
    unfold isSupportedV2LocalTy; rw [hElem]; rfl
  exact sliceExt_twoArg_coreCall_panics
    "anneal::stdlib_model::slice_ext::array_index_range_from" false
    (.ref muta (.slice elem)) (.ref muta (.array elem n))
    (.rangeFrom (.int .isize false))
    (.sliceIndexRangeFrom muta elem) cm (.ptr p) (.rangeFrom startOff)
    hCM rfl hSuppSlice hArrSupp rfl
    (by unfold checkValV2; rw [hPtrW]; rfl) rfl
    (by unfold refsValidInMem; rw [hArrRef]) rfl
    (spansPairwiseDisjoint_array_arg2 hElem rfl rfl)
    rfl rfl rfl hPan
    (tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem) rfl

end Anneal.Stdlib.SliceExt

end
