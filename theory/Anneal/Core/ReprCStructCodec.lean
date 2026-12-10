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
public import Init.Data.BitVec.BasicAux
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.List.Basic
public import Init.SimpLemmas
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.Step
public import Anneal.InitLemmas
public import Anneal.LeBytes
public import Anneal.ListChunks
public import Anneal.Core.BitValidity
public import Anneal.Core.FixedByteCodec

public section

namespace Anneal.Core

open Trusted.MirAst Trusted.MirSemantics
open Anneal.InitLemmas Anneal.LeBytes Anneal.ListChunks

/-!
# Padding-Free `#[repr(C)]` and `#[repr(transparent)]` Struct Codecs

(`Core.ReprCStructCodec`)

Zero-TCB Profile v2 struct layout and byte-representation bridge connecting
`Trusted.MirSemantics.Layout`, `Trusted.MirSemantics.Bytes` (`encodeValV2` /
`decodeValV2`), and `Trusted.MirSemantics.Step` (`CoreCallOp.memSizeOf`) to
compositional `Anneal.Core.FixedByteCodec` codecs:

1. **`V2BytesCodec`:** Composable Profile v2 counterpart to `MirBytesCodec`,
   packaging a `FixedByteCodec α sz` with `layoutOfArrayV2`, `layoutOfTyV2`,
   `v2SizeOf`, `CoreCallOp.memSizeOf`, `encodeValV2`, and `decodeValV2`
   characterization on initialized, provenance-free byte buffers, with
   primitive instances (`unit`, `bool`, `int`) and bijection transport (`imap`).
2. **Generic `#[repr(transparent)]` Wrappers (`V2BytesCodec.reprTransparent`):**
   Lifts any `V2BytesCodec` across a single-field transparent struct
   (`fieldOffsets = [0]`), preserving exact `v2SizeOf`, `CoreCallOp.memSizeOf`,
   `encodeValV2`, `decodeValV2`, and round-trip laws.
3. **Generic Padding-Free `#[repr(C)]` Records (`ReprCSchema`):** Proves for
   any heterogeneous padding-free contiguous sequence of `V2BytesCodec` fields
   that `v2SizeOf = some (sumNats fieldSizes)`, `CoreCallOp.memSizeOf` returns
   that exact size, `encodeValV2` emits the exact concatenation of field
   encodings, and `decodeValV2` on initialized, provenance-free byte arrays
   agrees fieldwise with `FixedByteCodec` slicing (`encodeValV2`/`decodeValV2`
   round-trip and total decoding for surjective field codecs).
4. **Descriptor Canaries:** Concrete instantiations for
   `#[repr(transparent)]` little-endian wrappers (`Le16`, `Le32`, `Le64`) and
   16-byte `#[repr(C)]` descriptors (`SplitDesc`, `PackedDesc`) over nested
   transparent fields, proving exact `sizeOf` (`2`, `4`, `8`, `16`, `16`),
   universal raw-byte decoding, encode/decode round-trips (foundation axioms
   `propext`/`Quot.sound` only, zero custom axioms, zero `Classical.choice`),
   and kernel-checked `rfl` concrete byte witnesses (`propext`-only).
-/

/-! ## 0. Pure List, Byte-Slice, and Layout Helpers -/

/-- Profile v2 byte size of a MIR type
(`(layoutOfTyV2 ty).map LayoutData.size`). -/
@[expose] noncomputable def v2SizeOf (ty : MirTy) : Option Nat :=
  (layoutOfTyV2 ty).map LayoutData.size

/-- Sum of a list of natural numbers via `List.foldr` (`0` `._unsafe_rec`). -/
@[expose] def sumNats (xs : List Nat) : Nat :=
  xs.foldr Nat.add 0

@[simp] theorem sumNats_nil : sumNats [] = 0 := rfl

@[simp] theorem sumNats_cons (x : Nat) (xs : List Nat) :
    sumNats (x :: xs) = x + sumNats xs := rfl

/-- Embed raw `UInt8` bytes as initialized, provenance-free `AllocByte`s. -/
@[expose] def rawAllocBytes (bs : List UInt8) : List AllocByte :=
  bs.map (fun b => AllocByte.init b none)

theorem rawAllocBytes_length (bs : List UInt8) :
    (rawAllocBytes bs).length = bs.length :=
  length_map_eq _ bs

theorem rawAllocBytes_allBytesInit (bs : List UInt8) :
    AllBytesInit (rawAllocBytes bs) :=
  allBytesInit_map_init_none id bs

theorem rawAllocBytes_noProvBytes (bs : List UInt8) :
    NoProvBytes (rawAllocBytes bs) :=
  noProvBytes_map_init_none id bs

private theorem rc_false_ne_true (h : false = true) : False := by nomatch h

private theorem rc_if_true {α : Type} (a b : α) :
    (if true = true then a else b) = a := rfl

private theorem rc_if_false {α : Type} (a b : α) :
    (if false = true then a else b) = b := rfl

private theorem rc_if_not_true {α : Type} (a b : α) :
    (if (!true) = true then a else b) = b := rfl

private theorem rc_length_drop {α : Type} (n : Nat) (xs : List α) :
    (xs.drop n).length = xs.length - n := by
  induction n generalizing xs with
  | zero => rw [List.drop_zero, Nat.sub_zero]
  | succ n ih =>
    cases xs with
    | nil => rw [List.drop_nil, List.length_nil, Nat.zero_sub]
    | cons _ rest =>
      rw [List.drop_succ_cons, List.length_cons, ih, Nat.succ_sub_succ]

private theorem rc_length_take_of_le {α : Type} :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length → (xs.take n).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => by nomatch h
  | n + 1, _ :: rest, h =>
    congrArg Nat.succ (rc_length_take_of_le n rest (Nat.le_of_succ_le_succ h))

private theorem rc_take_all_of_le {α : Type} :
    ∀ (n : Nat) (xs : List α), xs.length ≤ n → xs.take n = xs
  | 0, [], _ => rfl
  | 0, _ :: _, h => by nomatch h
  | _ + 1, [], _ => rfl
  | n + 1, x :: rest, h =>
    congrArg (List.cons x) (rc_take_all_of_le n rest (Nat.le_of_succ_le_succ h))

private theorem rc_take_append_drop {α : Type} :
    ∀ (n : Nat) (xs : List α), xs.take n ++ xs.drop n = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: rest => congrArg (List.cons x) (rc_take_append_drop n rest)

private theorem rc_drop_drop {α : Type} (m n : Nat) (xs : List α) :
    (xs.drop m).drop n = xs.drop (m + n) := by
  induction m generalizing xs with
  | zero => rw [List.drop_zero, Nat.zero_add]
  | succ m ih =>
    cases xs with
    | nil => rw [List.drop_nil, List.drop_nil, List.drop_nil]
    | cons _ rest =>
      rw [List.drop_succ_cons, Nat.succ_add, List.drop_succ_cons, ih]

private theorem rc_take_map {α β : Type} (f : α → β) :
    ∀ (n : Nat) (xs : List α), (xs.map f).take n = (xs.take n).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: rest => congrArg (List.cons (f x)) (rc_take_map f n rest)

private theorem rc_drop_map {α β : Type} (f : α → β) :
    ∀ (n : Nat) (xs : List α), (xs.map f).drop n = (xs.drop n).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: rest => rc_drop_map f n rest

private theorem rc_replicate_add {α : Type} (x : α) :
    ∀ (m n : Nat),
      List.replicate (m + n) x = List.replicate m x ++ List.replicate n x
  | 0, n => by rw [Nat.zero_add, List.replicate_zero, List.nil_append]
  | m + 1, n => by
    rw [Nat.succ_add]
    exact congrArg (List.cons x) (rc_replicate_add x m n)

private theorem rc_allBytesInit_take :
    ∀ (n : Nat) (bs : List AllocByte),
      AllBytesInit bs → AllBytesInit (bs.take n)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, .uninit :: _, h => by nomatch h
  | n + 1, .init _ _ :: rest, h => rc_allBytesInit_take n rest h

private theorem rc_allBytesInit_drop :
    ∀ (n : Nat) (bs : List AllocByte),
      AllBytesInit bs → AllBytesInit (bs.drop n)
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | _ + 1, .uninit :: _, h => by nomatch h
  | n + 1, .init _ _ :: rest, h => rc_allBytesInit_drop n rest h

private theorem rc_noProvBytes_take :
    ∀ (n : Nat) (bs : List AllocByte),
      NoProvBytes bs → NoProvBytes (bs.take n)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, .uninit :: rest, h => rc_noProvBytes_take n rest h
  | n + 1, .init _ none :: rest, h => rc_noProvBytes_take n rest h
  | _ + 1, .init _ (some _) :: _, h => by nomatch h

private theorem rc_noProvBytes_drop :
    ∀ (n : Nat) (bs : List AllocByte),
      NoProvBytes bs → NoProvBytes (bs.drop n)
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | n + 1, .uninit :: rest, h => rc_noProvBytes_drop n rest h
  | n + 1, .init _ none :: rest, h => rc_noProvBytes_drop n rest h
  | _ + 1, .init _ (some _) :: _, h => by nomatch h

private theorem rc_overwriteBytesAt_append_replicate
    (pre bs : List AllocByte) (n rem : Nat) (hLen : bs.length = n) :
    overwriteBytesAt (pre ++ List.replicate (n + rem) AllocByte.uninit)
        pre.length bs =
      some ((pre ++ bs) ++ List.replicate rem AllocByte.uninit) := by
  have hBufLen :
      (pre ++ List.replicate (n + rem) AllocByte.uninit).length =
        pre.length + (n + rem) := by
    rw [List.length_append, length_replicate_eq]
  have hLe :
      pre.length + bs.length ≤
        (pre ++ List.replicate (n + rem) AllocByte.uninit).length := by
    rw [hBufLen, hLen, ← Nat.add_assoc]
    exact Nat.le_add_right _ _
  have hBle :
      Nat.ble (pre.length + bs.length)
          (pre ++ List.replicate (n + rem) AllocByte.uninit).length = true :=
    Nat.ble_eq.mpr hLe
  unfold overwriteBytesAt
  rw [ite_true_of hBle,
      list_take_append_left pre (List.replicate (n + rem) AllocByte.uninit),
      ← rc_drop_drop,
      list_drop_append_left pre (List.replicate (n + rem) AllocByte.uninit),
      hLen, rc_replicate_add AllocByte.uninit n rem]
  have hDrop :=
    list_drop_append_left (List.replicate n AllocByte.uninit)
      (List.replicate rem AllocByte.uninit)
  rw [length_replicate_eq] at hDrop
  rw [hDrop]

private theorem rc_structSizeBound_lt_isizeMax :
    structSizeBound < isizeMaxBytes := by
  unfold structSizeBound isizeMaxBytes
  exact nat_two_pow_lt_of_lt (by decide : 61 < 63)

private theorem rc_isizeMax_lt_two_pow_64 :
    isizeMaxBytes < Nat.pow 2 IntWidth.isize.bitWidth := by
  unfold isizeMaxBytes
  exact nat_two_pow_lt_of_lt (by decide : 63 < 64)

/-- Computable maximum of two `Nat` values via `Nat.ble`. -/
@[expose] def rcMax (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

private theorem rc_min_eq_left {a b : Nat} (h : a ≤ b) :
    Nat.min a b = a := by
  unfold Nat.min
  exact ite_eq_left h

private theorem rc_max_le_left {a b c : Nat} (h : rcMax a b ≤ c) :
    a ≤ c := by
  unfold rcMax at h
  cases hBle : Nat.ble a b with
  | false =>
    rw [hBle, rc_if_false] at h
    exact h
  | true =>
    rw [hBle, rc_if_true] at h
    exact Nat.le_trans (Nat.ble_eq.mp hBle) h

private theorem rc_max_le_right {a b c : Nat} (h : rcMax a b ≤ c) :
    b ≤ c := by
  unfold rcMax at h
  cases hBle : Nat.ble a b with
  | false =>
    rw [hBle, rc_if_false] at h
    have hLt : b < a := (nat_ble_false_iff a b).mp hBle
    exact Nat.le_trans (Nat.le_of_lt hLt) h
  | true =>
    rw [hBle, rc_if_true] at h
    exact h

/-- Computable natural alignment exponent of `IntWidth`. -/
@[expose] def fbcAlignLog2 : IntWidth → Nat
  | .i8 => 0
  | .i16 => 1
  | .i32 => 2
  | .i64 | .isize => 3
  | .i128 => 4

theorem intLayout_eq_fbc (w : IntWidth) :
    intLayout w = ⟨fbcByteSize w, fbcAlignLog2 w⟩ := by
  cases w <;> rfl

theorem fbcByteSize_lt_structSizeBound (w : IntWidth) :
    fbcByteSize w < structSizeBound := by
  unfold structSizeBound
  have hLe16 : fbcByteSize w ≤ 16 := by cases w <;> decide
  have h16 : 16 < Nat.pow 2 61 :=
    Nat.lt_of_le_of_lt (by decide : 16 ≤ Nat.pow 2 4)
      (nat_two_pow_lt_of_lt (by decide : 4 < 61))
  exact Nat.lt_of_le_of_lt hLe16 h16

theorem fbcAlignLog2_le_max (w : IntWidth) : fbcAlignLog2 w ≤ 29 := by
  cases w <;> decide

theorem fbcByteSize_mod_align (w : IntWidth) :
    Nat.mod (fbcByteSize w) (Nat.pow 2 (fbcAlignLog2 w)) = 0 := by
  cases w <;> decide

theorem scalar_checkVal_of_bv (w : IntWidth) (s : Bool)
    (x : BitVec (fbcBitWidth w)) :
    checkVal (.scalar ⟨w, s, BitVec.ofNat 128 x.toNat⟩) (.int w s) = true := by
  have hLt : x.toNat < Nat.pow 2 w.bitWidth := by
    rw [← fbcBitWidth_eq w]
    exact x.isLt
  have hWf : ScalarVal.wf ⟨w, s, BitVec.ofNat 128 x.toNat⟩ = true := by
    unfold ScalarVal.wf
    rw [truncateBits_of_lt w x.toNat hLt]
    exact bitVec128_beq_self _
  unfold checkVal Val.ty?
  dsimp only
  rw [ite_true_of hWf]
  cases w <;> cases s <;> rfl

/-! ## 1. Composable Profile v2 Byte Codec (`V2BytesCodec`) -/

/-- Typed bridge connecting a `FixedByteCodec α sz` to Profile v2
`Trusted.MirSemantics` (`layoutOfArrayV2`, `layoutOfTyV2`, `encodeValV2`,
`decodeValV2`, `checkValV2`, `isOwnedDataTyV2`, `isSupportedV2LocalTy`) under
`endian : TargetEndian`. -/
structure V2BytesCodec (endian : TargetEndian) (ty : MirTy) (α : Type)
    (sz : Nat) : Type where
  /-- Underlying prefix-free `sz`-byte codec. -/
  codec : FixedByteCodec α sz
  /-- Embed typed value `α` into runtime `Val`. -/
  toVal : α → Val
  /-- Recover typed value `α` from runtime `Val`. -/
  ofVal : Val → Option α
  /-- Left-inverse witness. -/
  ofVal_toVal : ∀ x : α, ofVal (toVal x) = some x
  /-- ABI alignment exponent (`align = 2^alignLog2`). -/
  alignLog2 : Nat
  /-- `layoutOfArrayV2 ty` resolves to `some ⟨sz, alignLog2⟩` (required to
  embed `ty` as a struct field). -/
  layoutArray_eq : layoutOfArrayV2 ty = some ⟨sz, alignLog2⟩
  /-- `layoutOfTyV2 ty` resolves to `some ⟨sz, alignLog2⟩`. -/
  layoutV2_eq : layoutOfTyV2 ty = some ⟨sz, alignLog2⟩
  /-- Size lies strictly below `structSizeBound = 2^61`. -/
  size_lt_bound : sz < structSizeBound
  /-- Alignment exponent satisfies `alignLog2 ≤ 29` (`rustc_abi::Align::MAX`).
  -/
  align_le_max : alignLog2 ≤ 29
  /-- Size is a multiple of `2^alignLog2`. -/
  size_aligned : Nat.mod sz (Nat.pow 2 alignLog2) = 0
  /-- `ty` is sized (`isUnsizedTy ty = false`). -/
  sized : isUnsizedTy ty = false
  /-- `ty` is owned Profile v2 data (`isOwnedDataTyV2 ty = true`). -/
  ownedData : isOwnedDataTyV2 ty = true
  /-- `ty` is a supported Profile v2 local (`isSupportedV2LocalTy ty = true`).
  -/
  supportedLocal : isSupportedV2LocalTy ty = true
  /-- Every `toVal x` satisfies `checkValV2`. -/
  checkValV2_toVal : ∀ x : α, checkValV2 (toVal x) ty = true
  /-- Encoding `toVal x` at `ty` via `encodeValV2` emits `codec.encode x`. -/
  encodeV2_toVal :
    ∀ x : α, encodeValV2 endian ty (toVal x) = .ok (codec.encode x)
  /-- On any initialized, provenance-free buffer accepted by `codec.decode`,
  `decodeValV2` decodes to `.ok (some (toVal x))`. -/
  decodeV2_of_decode_some :
    ∀ ⦃bs : List AllocByte⦄ ⦃x : α⦄,
      AllBytesInit bs →
      NoProvBytes bs →
      codec.decode bs = some x →
      decodeValV2 endian ty bs = .ok (some (toVal x))
  /-- Soundness converse: on any initialized, provenance-free buffer, every
  `.ok (some v)` result of `decodeValV2` agrees with `codec.decode`. -/
  decodeV2_sound :
    ∀ ⦃bs : List AllocByte⦄ ⦃v : Val⦄,
      AllBytesInit bs →
      NoProvBytes bs →
      decodeValV2 endian ty bs = .ok (some v) →
      ∃ x : α, codec.decode bs = some x ∧ v = toVal x

namespace V2BytesCodec

/-- Exact `v2SizeOf` equation for any `V2BytesCodec`. -/
theorem v2SizeOf_eq {endian : TargetEndian} {ty : MirTy} {α : Type} {sz : Nat}
    (c : V2BytesCodec endian ty α sz) :
    v2SizeOf ty = some sz := by
  unfold v2SizeOf
  rw [c.layoutV2_eq]
  rfl

/-- Exact `CoreCallOp.memSizeOf` execution in `Trusted.MirSemantics.Step` for
any `V2BytesCodec` and any memory state `m`. -/
theorem exec_memSizeOf {endian : TargetEndian} {ty : MirTy} {α : Type} {sz : Nat}
    (c : V2BytesCodec endian ty α sz) (m : MemoryState) :
    execCoreCallOp m (.memSizeOf ty) [] (.int .isize false) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 sz⟩) := by
  have hLtIsize : sz < isizeMaxBytes :=
    Nat.lt_trans c.size_lt_bound rc_structSizeBound_lt_isizeMax
  have hLtBit : sz < Nat.pow 2 IntWidth.isize.bitWidth :=
    Nat.lt_trans hLtIsize rc_isizeMax_lt_two_pow_64
  have hBlt : Nat.blt sz isizeMaxBytes = true :=
    (nat_blt_iff sz isizeMaxBytes).mpr hLtIsize
  have hBeq : MirTy.beq (.int .isize false) (.int .isize false) = true := rfl
  unfold execCoreCallOp
  dsimp only
  rw [hBeq, c.sized, c.supportedLocal, c.layoutV2_eq]
  dsimp only
  rw [hBlt, rc_if_not_true, truncateBits_of_lt .isize sz hLtBit]
  rfl

/-- Exact `execCoreCallWithMemOutcome` for `CoreCallOp.memSizeOf` (leaves `m`
unchanged). -/
theorem exec_memSizeOf_outcome {endian : TargetEndian} {ty : MirTy} {α : Type}
    {sz : Nat} (c : V2BytesCodec endian ty α sz) (m : MemoryState) :
    execCoreCallWithMemOutcome m (.memSizeOf ty) [] (.int .isize false) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 sz⟩) m := by
  unfold execCoreCallWithMemOutcome
  rw [c.exec_memSizeOf m]

/-- Exact `encodeValV2` -> `decodeValV2` round-trip when the underlying codec
emits initialized, provenance-free bytes. -/
theorem encode_decode_roundtrip {endian : TargetEndian} {ty : MirTy} {α : Type}
    {sz : Nat} (c : V2BytesCodec endian ty α sz)
    (hInit : c.codec.IsInitCodec) (hNoProv : c.codec.NoProvCodec) (x : α) :
    encodeValV2 endian ty (c.toVal x) = .ok (c.codec.encode x) ∧
      decodeValV2 endian ty (c.codec.encode x) = .ok (some (c.toVal x)) :=
  ⟨c.encodeV2_toVal x,
   c.decodeV2_of_decode_some (hInit x) (hNoProv x) (c.codec.decode_encode x)⟩

/-- Total decoding on every initialized, provenance-free `sz`-byte buffer when
the underlying codec is a surjective initialized decoder (`FromBytes`). -/
theorem decodeV2_eq_map_of_surjective {endian : TargetEndian} {ty : MirTy}
    {α : Type} {sz : Nat} (c : V2BytesCodec endian ty α sz)
    (hSurj : c.codec.IsSurjectiveInitDecoder)
    {bs : List AllocByte} (hLen : bs.length = sz)
    (hInit : AllBytesInit bs) (hNoProv : NoProvBytes bs) :
    decodeValV2 endian ty bs = .ok ((c.codec.decode bs).map c.toVal) := by
  have ⟨x, hx⟩ := hSurj bs hLen hInit
  rw [hx]
  exact c.decodeV2_of_decode_some hInit hNoProv hx

/-- Transport a `V2BytesCodec` across a type bijection `(toβ, ofβ)`. -/
@[expose] def imap {endian : TargetEndian} {ty : MirTy} {α β : Type} {sz : Nat}
    (c : V2BytesCodec endian ty α sz)
    (toβ : α → β) (ofβ : β → α)
    (left_inv : ∀ a : α, ofβ (toβ a) = a)
    (right_inv : ∀ b : β, toβ (ofβ b) = b) :
    V2BytesCodec endian ty β sz where
  codec := c.codec.imap toβ ofβ left_inv right_inv
  toVal b := c.toVal (ofβ b)
  ofVal v := (c.ofVal v).map toβ
  ofVal_toVal b := by
    rw [c.ofVal_toVal (ofβ b)]
    dsimp only [Option.map]
    exact congrArg some (right_inv b)
  alignLog2 := c.alignLog2
  layoutArray_eq := c.layoutArray_eq
  layoutV2_eq := c.layoutV2_eq
  size_lt_bound := c.size_lt_bound
  align_le_max := c.align_le_max
  size_aligned := c.size_aligned
  sized := c.sized
  ownedData := c.ownedData
  supportedLocal := c.supportedLocal
  checkValV2_toVal b := c.checkValV2_toVal (ofβ b)
  encodeV2_toVal b := c.encodeV2_toVal (ofβ b)
  decodeV2_of_decode_some bs b hInit hNoProv hDec := by
    unfold FixedByteCodec.imap FixedByteCodec.ofRoundTrip at hDec
    dsimp only at hDec
    revert hDec
    cases hInner : c.codec.decode bs with
    | none =>
      intro hDec
      nomatch hDec
    | some a =>
      intro hDec
      injection hDec with hEq
      subst hEq
      rw [left_inv a]
      exact c.decodeV2_of_decode_some hInit hNoProv hInner
  decodeV2_sound bs v hInit hNoProv hDec := by
    have ⟨a, hC, hV⟩ := c.decodeV2_sound hInit hNoProv hDec
    refine ⟨toβ a, ?_, ?_⟩
    · unfold FixedByteCodec.imap FixedByteCodec.ofRoundTrip
      dsimp only
      rw [hC]
      rfl
    · rw [left_inv a]
      exact hV

theorem imap_isInitCodec {endian : TargetEndian} {ty : MirTy}
    {α β : Type} {sz : Nat} (c : V2BytesCodec endian ty α sz)
    (toβ : α → β) (ofβ : β → α)
    (hL : ∀ a, ofβ (toβ a) = a) (hR : ∀ b, toβ (ofβ b) = b)
    (hInit : c.codec.IsInitCodec) :
    (c.imap toβ ofβ hL hR).codec.IsInitCodec :=
  FixedByteCodec.imap_isInitCodec c.codec toβ ofβ hL hR hInit

theorem imap_noProvCodec {endian : TargetEndian} {ty : MirTy}
    {α β : Type} {sz : Nat} (c : V2BytesCodec endian ty α sz)
    (toβ : α → β) (ofβ : β → α)
    (hL : ∀ a, ofβ (toβ a) = a) (hR : ∀ b, toβ (ofβ b) = b)
    (hNoProv : c.codec.NoProvCodec) :
    (c.imap toβ ofβ hL hR).codec.NoProvCodec :=
  FixedByteCodec.imap_noProvCodec c.codec toβ ofβ hL hR hNoProv

theorem imap_isSurjectiveInitDecoder {endian : TargetEndian} {ty : MirTy}
    {α β : Type} {sz : Nat} (c : V2BytesCodec endian ty α sz)
    (toβ : α → β) (ofβ : β → α)
    (hL : ∀ a, ofβ (toβ a) = a) (hR : ∀ b, toβ (ofβ b) = b)
    (hSurj : c.codec.IsSurjectiveInitDecoder) :
    (c.imap toβ ofβ hL hR).codec.IsSurjectiveInitDecoder :=
  FixedByteCodec.imap_isSurjectiveInitDecoder c.codec toβ ofβ hL hR hSurj

/-! ### 1a. Primitive `V2BytesCodec` Instances (`unit`, `bool`, `int`) -/

/-- Profile v2 codec for `MirTy.unit` (`0` bytes, alignment `1`). -/
@[expose] def unit (endian : TargetEndian) :
    V2BytesCodec endian .unit Unit 0 where
  codec := unitCodec
  toVal _ := .unit
  ofVal v := match v with | .unit => some () | _ => none
  ofVal_toVal u := by cases u; rfl
  alignLog2 := 0
  layoutArray_eq := rfl
  layoutV2_eq := rfl
  size_lt_bound := by unfold structSizeBound; exact nat_two_pow_pos 61
  align_le_max := by decide
  size_aligned := rfl
  sized := rfl
  ownedData := rfl
  supportedLocal := rfl
  checkValV2_toVal _ := rfl
  encodeV2_toVal _ := rfl
  decodeV2_of_decode_some bs u _ _ hDec := by
    cases u
    cases bs with
    | nil => rfl
    | cons _ _ => nomatch hDec
  decodeV2_sound bs v _ _ hDec := by
    cases bs with
    | nil =>
      change Except.ok (some Val.unit) = Except.ok (some v) at hDec
      injection hDec with hOpt
      injection hOpt with hV
      exact ⟨(), rfl, hV.symm⟩
    | cons b0 rest =>
      have hV1 :
          decodeValV2 endian .unit (b0 :: rest) =
            decodeVal endian .unit (b0 :: rest) := rfl
      rw [hV1, decodeVal_unit_eq_unitCodec] at hDec
      nomatch hDec

/-- Profile v2 codec for `MirTy.bool` (`1` byte, alignment `1`). -/
@[expose] def bool (endian : TargetEndian) :
    V2BytesCodec endian .bool Bool 1 where
  codec := boolCodec
  toVal := Val.bool
  ofVal v := match v with | .bool b => some b | _ => none
  ofVal_toVal _ := rfl
  alignLog2 := 0
  layoutArray_eq := rfl
  layoutV2_eq := rfl
  size_lt_bound := by
    unfold structSizeBound
    exact nat_two_pow_lt_of_lt (by decide : 0 < 61)
  align_le_max := by decide
  size_aligned := rfl
  sized := rfl
  ownedData := rfl
  supportedLocal := rfl
  checkValV2_toVal _ := rfl
  encodeV2_toVal b := by
    change encodeVal endian .bool (.bool b) = .ok (boolCodec.encode b)
    exact encodeVal_bool_eq_boolCodec endian b
  decodeV2_of_decode_some bs b _ _ hDec := by
    have hV1 : decodeValV2 endian .bool bs = decodeVal endian .bool bs := rfl
    rw [hV1, decodeVal_bool_eq_boolCodec]
    cases bs with
    | nil => nomatch hDec
    | cons b0 rest =>
      cases rest with
      | cons _ _ => cases b0 <;> nomatch hDec
      | nil =>
        cases b0 with
        | uninit => nomatch hDec
        | init byte prov =>
          dsimp only
          have hDec' : boolCodec.decode [.init byte prov] = some b := hDec
          unfold boolCodec FixedByteCodec.ofRoundTrip at hDec
          dsimp only at hDec
          revert hDec
          cases h0 : Nat.beq byte.toNat 0 with
          | true =>
            intro hDec
            rw [rc_if_true] at hDec
            injection hDec with hb
            subst hb
            rw [hDec']
            rfl
          | false =>
            intro hDec
            rw [rc_if_false] at hDec
            revert hDec
            cases h1 : Nat.beq byte.toNat 1 with
            | true =>
              intro hDec
              rw [rc_if_true] at hDec
              injection hDec with hb
              subst hb
              rw [hDec']
              rfl
            | false =>
              intro hDec
              rw [rc_if_false] at hDec
              nomatch hDec
  decodeV2_sound bs v _ _ hDec := by
    have hV1 : decodeValV2 endian .bool bs = decodeVal endian .bool bs := rfl
    rw [hV1, decodeVal_bool_eq_boolCodec] at hDec
    cases bs with
    | nil => nomatch hDec
    | cons b0 rest =>
      cases rest with
      | cons _ _ => cases b0 <;> nomatch hDec
      | nil =>
        cases b0 with
        | uninit => nomatch hDec
        | init byte prov =>
          dsimp only at hDec
          revert hDec
          cases hOr : (Nat.beq byte.toNat 0 || Nat.beq byte.toNat 1) with
          | false =>
            intro hDec
            rw [rc_if_false] at hDec
            nomatch hDec
          | true =>
            intro hDec
            rw [rc_if_true] at hDec
            revert hDec
            cases hC : boolCodec.decode [.init byte prov] with
            | none =>
              intro hDec
              nomatch hDec
            | some b =>
              intro hDec
              injection hDec with hOpt
              injection hOpt with hV
              exact ⟨b, rfl, hV.symm⟩

/-- Profile v2 codec for every MIR integer type `.int w s`
(`u8`/`i8`..`u128`/`i128`, `usize`/`isize`). -/
@[expose] noncomputable def int (endian : TargetEndian) (w : IntWidth)
    (s : Bool) :
    V2BytesCodec endian (.int w s) (BitVec (fbcBitWidth w))
      (fbcByteSize w) where
  codec := intBvCodec endian w
  toVal x := .scalar ⟨w, s, BitVec.ofNat 128 x.toNat⟩
  ofVal v :=
    match v with
    | .scalar sv =>
      if sv.wf && IntWidth.beq sv.width w && (sv.signed == s) then
        some (BitVec.ofNat (fbcBitWidth w) sv.bits.toNat)
      else
        none
    | _ => none
  ofVal_toVal x := (MirBytesCodec.int endian w s).ofVal_toVal x
  alignLog2 := fbcAlignLog2 w
  layoutArray_eq := by
    unfold layoutOfArrayV2 layoutOfTy
    dsimp only
    rw [intLayout_eq_fbc w]
  layoutV2_eq := by
    unfold layoutOfTyV2 layoutOfTy
    dsimp only
    rw [intLayout_eq_fbc w]
  size_lt_bound := fbcByteSize_lt_structSizeBound w
  align_le_max := fbcAlignLog2_le_max w
  size_aligned := fbcByteSize_mod_align w
  sized := rfl
  ownedData := rfl
  supportedLocal := rfl
  checkValV2_toVal x := scalar_checkVal_of_bv w s x
  encodeV2_toVal x := by
    have hChk :
        checkValV2 (.scalar ⟨w, s, BitVec.ofNat 128 x.toNat⟩) (.int w s) =
          true := scalar_checkVal_of_bv w s x
    unfold encodeValV2
    rw [hChk, rc_if_not_true]
    exact encodeVal_int_eq_intBvCodec endian w s x
  decodeV2_of_decode_some bs x _ _ hDec := by
    have hLen : bs.length = fbcByteSize w :=
      (intBvCodec endian w).decode_length hDec
    have hV1 :
        decodeValV2 endian (.int w s) bs = decodeVal endian (.int w s) bs := rfl
    rw [hV1, decodeVal_int_eq_intBvCodec endian w s bs,
        ite_true_of ((nat_beq_iff _ _).mpr hLen), hDec]
    rfl
  decodeV2_sound bs v _ _ hDec := by
    have hV1 :
        decodeValV2 endian (.int w s) bs = decodeVal endian (.int w s) bs := rfl
    rw [hV1, decodeVal_int_eq_intBvCodec endian w s bs] at hDec
    revert hDec
    cases hLen : Nat.beq bs.length (fbcByteSize w) with
    | false =>
      intro hDec
      rw [rc_if_false] at hDec
      nomatch hDec
    | true =>
      intro hDec
      rw [rc_if_true] at hDec
      revert hDec
      cases hC : (intBvCodec endian w).decode bs with
      | none =>
        intro hDec
        nomatch hDec
      | some x =>
        intro hDec
        injection hDec with hOpt
        injection hOpt with hV
        exact ⟨x, rfl, hV.symm⟩

/-- Profile v2 codec for `u8` (`1` byte). -/
noncomputable abbrev u8 (endian : TargetEndian) :
    V2BytesCodec endian (.int .i8 false) (BitVec 8) 1 :=
  V2BytesCodec.int endian .i8 false

/-- Profile v2 codec for `u16` (`2` bytes). -/
noncomputable abbrev u16 (endian : TargetEndian) :
    V2BytesCodec endian (.int .i16 false) (BitVec 16) 2 :=
  V2BytesCodec.int endian .i16 false

/-- Profile v2 codec for `u32` (`4` bytes). -/
noncomputable abbrev u32 (endian : TargetEndian) :
    V2BytesCodec endian (.int .i32 false) (BitVec 32) 4 :=
  V2BytesCodec.int endian .i32 false

/-- Profile v2 codec for `u64` (`8` bytes). -/
noncomputable abbrev u64 (endian : TargetEndian) :
    V2BytesCodec endian (.int .i64 false) (BitVec 64) 8 :=
  V2BytesCodec.int endian .i64 false

/-- Profile v2 codec for `u128` (`16` bytes). -/
noncomputable abbrev u128 (endian : TargetEndian) :
    V2BytesCodec endian (.int .i128 false) (BitVec 128) 16 :=
  V2BytesCodec.int endian .i128 false

/-- Profile v2 codec for `usize` (`8` bytes on 64-bit targets). -/
noncomputable abbrev usize (endian : TargetEndian) :
    V2BytesCodec endian (.int .isize false) (BitVec 64) 8 :=
  V2BytesCodec.int endian .isize false

end V2BytesCodec

/-! ## 2. Generic `#[repr(transparent)]` Single-Field Wrapper Theorem -/

/-- Canonical `StructLayout` for a `#[repr(transparent)]` wrapper around a
single sized field (`fieldOffsets = [0]`, inheriting `size` and `alignLog2`).
-/
@[expose] def reprTransparentLayout (id size alignLog2 : Nat) : StructLayout :=
  { id := id, size := size, alignLog2 := alignLog2, fieldOffsets := [0] }

/-- MIR type of a `#[repr(transparent)]` single-field wrapper struct. -/
@[expose] def reprTransparentTy (id size alignLog2 : Nat) (innerTy : MirTy) :
    MirTy :=
  .struct_ (reprTransparentLayout id size alignLog2) [innerTy]

/-- Lift any `V2BytesCodec endian innerTy α sz` through a
`#[repr(transparent)]` single-field struct wrapper, preserving exact size,
alignment, `CoreCallOp.memSizeOf`, `encodeValV2`, and `decodeValV2`. -/
@[expose] noncomputable def V2BytesCodec.reprTransparent
    {endian : TargetEndian} {innerTy : MirTy} {α : Type} {sz : Nat}
    (id : Nat) (inner : V2BytesCodec endian innerTy α sz) :
    V2BytesCodec endian (reprTransparentTy id sz inner.alignLog2 innerTy) α sz :=
  let layoutOk :
      layoutOfArrayV2
          (.struct_ (reprTransparentLayout id sz inner.alignLog2) [innerTy]) =
        some ⟨sz, inner.alignLog2⟩ := by
    unfold reprTransparentLayout layoutOfArrayV2 structFieldSpansV2
    rw [inner.layoutArray_eq]
    dsimp only [structFieldSpansV2]
    have hFit : Nat.ble (0 + sz) sz = true := by
      rw [Nat.zero_add]
      exact Nat.ble_eq.mpr (Nat.le_refl sz)
    have hMinRefl : Nat.min inner.alignLog2 inner.alignLog2 = inner.alignLog2 :=
      rc_min_eq_left (Nat.le_refl inner.alignLog2)
    have hMod0 : Nat.beq (Nat.mod 0 (Nat.pow 2 inner.alignLog2)) 0 = true := by
      rw [nat_zero_mod]
      rfl
    have hSpanCond :
        (Nat.ble (0 + sz) sz &&
          Nat.beq (Nat.mod 0 (Nat.pow 2 (Nat.min inner.alignLog2 inner.alignLog2))) 0) =
          true := by
      rw [hFit, hMinRefl, hMod0]
      rfl
    rw [ite_true_of hSpanCond]
    have hLt : Nat.blt sz structSizeBound = true :=
      (nat_blt_iff sz structSizeBound).mpr inner.size_lt_bound
    have hMax : Nat.ble inner.alignLog2 29 = true :=
      Nat.ble_eq.mpr inner.align_le_max
    have hMul : Nat.beq (Nat.mod sz (Nat.pow 2 inner.alignLog2)) 0 = true :=
      (nat_beq_iff _ _).mpr inner.size_aligned
    have hDisj : natSpansPairwiseDisjoint [(0, sz)] = true := rfl
    have hTop :
        (Nat.blt sz structSizeBound && Nat.ble inner.alignLog2 29 &&
          Nat.beq (Nat.mod sz (Nat.pow 2 inner.alignLog2)) 0 &&
          natSpansPairwiseDisjoint [(0, sz)]) = true := by
      rw [hLt, hMax, hMul, hDisj]
      rfl
    exact ite_true_of hTop
  let layoutV2Ok :
      layoutOfTyV2
          (.struct_ (reprTransparentLayout id sz inner.alignLog2) [innerTy]) =
        some ⟨sz, inner.alignLog2⟩ := layoutOk
  { codec := inner.codec
    toVal := fun x => .tuple [inner.toVal x]
    ofVal := fun v => match v with | .tuple [iv] => inner.ofVal iv | _ => none
    ofVal_toVal := fun x => inner.ofVal_toVal x
    alignLog2 := inner.alignLog2
    layoutArray_eq := layoutOk
    layoutV2_eq := layoutV2Ok
    size_lt_bound := inner.size_lt_bound
    align_le_max := inner.align_le_max
    size_aligned := inner.size_aligned
    sized := rfl
    ownedData := by
      change isOwnedDataTyV2 innerTy && true = true
      rw [inner.ownedData]
      rfl
    supportedLocal := by
      change (isOwnedDataTyV2 (.struct_ (reprTransparentLayout id sz inner.alignLog2) [innerTy]) ||
        isPtrOrRefStructTyV2 (.struct_ (reprTransparentLayout id sz inner.alignLog2) [innerTy])) = true
      rw [show isOwnedDataTyV2 (.struct_ (reprTransparentLayout id sz inner.alignLog2) [innerTy]) = true from by
        change isOwnedDataTyV2 innerTy && true = true
        rw [inner.ownedData]; rfl]
      rfl
    checkValV2_toVal := fun x => by
      change checkValV2 (inner.toVal x) innerTy && true = true
      rw [inner.checkValV2_toVal x]
      rfl
    encodeV2_toVal := fun x => by
      have hChk :
          checkValV2 (.tuple [inner.toVal x])
              (reprTransparentTy id sz inner.alignLog2 innerTy) = true := by
        change checkValV2 (inner.toVal x) innerTy && true = true
        rw [inner.checkValV2_toVal x]
        rfl
      unfold encodeValV2
      rw [hChk, rc_if_not_true]
      dsimp only [reprTransparentTy]
      rw [layoutV2Ok]
      dsimp only [reprTransparentLayout]
      unfold encodeStructFieldsV2
      rw [inner.encodeV2_toVal x]
      dsimp only
      have hOw :=
        rc_overwriteBytesAt_append_replicate [] (inner.codec.encode x) sz 0
          (inner.codec.encode_length x)
      rw [List.nil_append, List.nil_append, List.length_nil, Nat.add_zero,
          List.replicate_zero, List.append_nil] at hOw
      rw [hOw]
      rfl
    decodeV2_of_decode_some := fun bs x hInit hNoProv hDec => by
      have hLen : bs.length = sz := inner.codec.decode_length hDec
      unfold decodeValV2
      dsimp only [reprTransparentTy]
      rw [layoutV2Ok]
      dsimp only
      rw [ite_false_of (by
        rw [(nat_beq_iff _ _).mpr hLen]
        exact rc_false_ne_true)]
      dsimp only [reprTransparentLayout]
      unfold decodeStructFieldsV2
      rw [inner.layoutV2_eq, List.drop_zero]
      dsimp only
      rw [rc_take_all_of_le sz bs (Nat.le_of_eq hLen),
          inner.decodeV2_of_decode_some hInit hNoProv hDec]
      rfl
    decodeV2_sound := fun bs v hInit hNoProv hDec => by
      unfold decodeValV2 at hDec
      dsimp only [reprTransparentTy] at hDec
      rw [layoutV2Ok] at hDec
      dsimp only at hDec
      revert hDec
      cases hLen : Nat.beq bs.length sz with
      | false =>
        intro hDec
        nomatch hDec
      | true =>
        intro hDec
        have hLenEq : bs.length = sz := nat_eq_of_beq hLen
        rw [rc_if_not_true] at hDec
        dsimp only [reprTransparentLayout] at hDec
        unfold decodeStructFieldsV2 at hDec
        rw [inner.layoutV2_eq, List.drop_zero] at hDec
        dsimp only at hDec
        rw [rc_take_all_of_le sz bs (Nat.le_of_eq hLenEq)] at hDec
        revert hDec
        cases hInner : decodeValV2 endian innerTy bs with
        | error _ =>
          intro hDec
          nomatch hDec
        | ok optV =>
          cases optV with
          | none =>
            intro hDec
            nomatch hDec
          | some iv =>
            intro hDec
            injection hDec with hOpt
            injection hOpt with hV
            have ⟨x, hC, hIv⟩ := inner.decodeV2_sound hInit hNoProv hInner
            refine ⟨x, hC, ?_⟩
            rw [← hV, hIv] }

/-! ## 3. Generic Padding-Free `#[repr(C)]` Struct Schema and Theorems -/

/-- Heterogeneous schema describing a contiguous padding-free `#[repr(C)]`
struct field list backed by `V2BytesCodec` fields. -/
inductive ReprCSchema (endian : TargetEndian) : Type 1 where
  | nil : ReprCSchema endian
  | cons {ty : MirTy} {α : Type} {sz : Nat}
      (head : V2BytesCodec endian ty α sz)
      (tail : ReprCSchema endian) : ReprCSchema endian

namespace ReprCSchema

/-- Nested right-associated Lean tuple type representing a `ReprCSchema`
struct's field values (`@ReprCSchema.rec`, zero `._unsafe_rec`). -/
@[expose] noncomputable def ValueType {endian : TargetEndian}
    (s : ReprCSchema endian) : Type :=
  @ReprCSchema.rec endian (fun _ => Type) Unit
    (fun {_ α _} _ _ ih => α × ih) s

/-- Source-order list of MIR field types in `s`. -/
@[expose] noncomputable def fieldTys {endian : TargetEndian}
    (s : ReprCSchema endian) : List MirTy :=
  @ReprCSchema.rec endian (fun _ => List MirTy) []
    (fun {ty _ _} _ _ ih => ty :: ih) s

/-- Source-order list of field byte widths in `s`. -/
@[expose] noncomputable def fieldSizes {endian : TargetEndian}
    (s : ReprCSchema endian) : List Nat :=
  @ReprCSchema.rec endian (fun _ => List Nat) []
    (fun {_ _ sz} _ _ ih => sz :: ih) s

/-- Total byte width of `s` (the sum of its field sizes). -/
@[expose] noncomputable def totalSize {endian : TargetEndian}
    (s : ReprCSchema endian) : Nat :=
  @ReprCSchema.rec endian (fun _ => Nat) 0
    (fun {_ _ sz} _ _ ih => sz + ih) s

theorem fieldTys_cons {endian : TargetEndian} {ty : MirTy} {α : Type} {sz : Nat}
    (head : V2BytesCodec endian ty α sz) (tail : ReprCSchema endian) :
    (ReprCSchema.cons head tail).fieldTys = ty :: tail.fieldTys := rfl

theorem totalSize_cons {endian : TargetEndian} {ty : MirTy} {α : Type}
    {sz : Nat} (head : V2BytesCodec endian ty α sz)
    (tail : ReprCSchema endian) :
    (ReprCSchema.cons head tail).totalSize = sz + tail.totalSize := rfl

theorem totalSize_eq_sumFieldSizes {endian : TargetEndian} :
    ∀ s : ReprCSchema endian, s.totalSize = sumNats s.fieldSizes
  | .nil => rfl
  | .cons (sz := sz) _ tail =>
    congrArg (Nat.add sz) (totalSize_eq_sumFieldSizes tail)

/-- Maximum ABI alignment exponent across all fields in `s`. -/
@[expose] noncomputable def maxAlignLog2 {endian : TargetEndian}
    (s : ReprCSchema endian) : Nat :=
  @ReprCSchema.rec endian (fun _ => Nat) 0
    (fun head _ ih => rcMax head.alignLog2 ih) s

/-- Contiguous byte offsets starting from `start`. -/
@[expose] noncomputable def offsetsFrom {endian : TargetEndian} (start : Nat)
    (s : ReprCSchema endian) : List Nat :=
  @ReprCSchema.rec endian (fun _ => Nat → List Nat) (fun _ => [])
    (fun {_ _ sz} _ _ ih st => st :: ih (st + sz)) s start

theorem offsetsFrom_cons {endian : TargetEndian} {ty : MirTy} {α : Type}
    {sz : Nat} (start : Nat) (head : V2BytesCodec endian ty α sz)
    (tail : ReprCSchema endian) :
    (ReprCSchema.cons head tail).offsetsFrom start =
      start :: tail.offsetsFrom (start + sz) := rfl

/-- Contiguous byte offsets starting from `0`. -/
@[expose] noncomputable def fieldOffsets {endian : TargetEndian}
    (s : ReprCSchema endian) : List Nat :=
  s.offsetsFrom 0

/-- Contiguous `(offset, size)` byte spans starting from `start`. -/
@[expose] noncomputable def spansFrom {endian : TargetEndian} (start : Nat)
    (s : ReprCSchema endian) : List (Nat × Nat) :=
  @ReprCSchema.rec endian (fun _ => Nat → List (Nat × Nat)) (fun _ => [])
    (fun {_ _ sz} _ _ ih st => (st, sz) :: ih (st + sz)) s start

theorem spansFrom_cons {endian : TargetEndian} {ty : MirTy} {α : Type}
    {sz : Nat} (start : Nat) (head : V2BytesCodec endian ty α sz)
    (tail : ReprCSchema endian) :
    (ReprCSchema.cons head tail).spansFrom start =
      (start, sz) :: tail.spansFrom (start + sz) := rfl

/-- Canonical `StructLayout` for `s` with nominal id `id` and alignment
exponent `alignLog2`. -/
@[expose] noncomputable def structLayout {endian : TargetEndian}
    (s : ReprCSchema endian) (id alignLog2 : Nat) : StructLayout :=
  { id := id
  , size := s.totalSize
  , alignLog2 := alignLog2
  , fieldOffsets := s.fieldOffsets }

/-- MIR `.struct_` type for `s`. -/
@[expose] noncomputable def structTy {endian : TargetEndian}
    (s : ReprCSchema endian) (id alignLog2 : Nat) : MirTy :=
  .struct_ (s.structLayout id alignLog2) s.fieldTys

/-- Convert a structured tuple `s.ValueType` into runtime field `List Val`. -/
@[expose] noncomputable def toVals {endian : TargetEndian}
    (s : ReprCSchema endian) : s.ValueType → List Val :=
  @ReprCSchema.rec endian (fun s' => s'.ValueType → List Val) (fun _ => [])
    (fun head _ ih p => head.toVal p.1 :: ih p.2) s

theorem toVals_cons {endian : TargetEndian} {ty : MirTy} {α : Type} {sz : Nat}
    (head : V2BytesCodec endian ty α sz) (tail : ReprCSchema endian)
    (a : α) (r : tail.ValueType) :
    (ReprCSchema.cons head tail).toVals (a, r) = head.toVal a :: tail.toVals r :=
  rfl

/-- Recover `s.ValueType` from a runtime field list `List Val`. -/
@[expose] noncomputable def ofVals {endian : TargetEndian}
    (s : ReprCSchema endian) : List Val → Option s.ValueType :=
  @ReprCSchema.rec endian (fun s' => List Val → Option s'.ValueType)
    (fun vs => match vs with | [] => some () | _ :: _ => none)
    (fun head _ ih vs =>
      match vs with
      | v :: rest =>
        match head.ofVal v, ih rest with
        | some a, some r => some (a, r)
        | _, _ => none
      | [] => none)
    s

theorem ofVals_toVals {endian : TargetEndian} :
    ∀ (s : ReprCSchema endian) (x : s.ValueType),
      s.ofVals (s.toVals x) = some x
  | .nil, () => rfl
  | .cons head tail, (a, rest) => by
    change
      (match head.ofVal (head.toVal a), tail.ofVals (tail.toVals rest) with
       | some a', some r' => some (a', r')
       | _, _ => none) = some (a, rest)
    rw [head.ofVal_toVal a, ofVals_toVals tail rest]

/-- Compositional `FixedByteCodec` over `s.ValueType` built directly from
`FixedByteCodec.zst` and `FixedByteCodec.prod`. -/
@[expose] noncomputable def codec {endian : TargetEndian}
    (s : ReprCSchema endian) : FixedByteCodec s.ValueType s.totalSize :=
  @ReprCSchema.rec endian (fun s' => FixedByteCodec s'.ValueType s'.totalSize)
    FixedByteCodec.zst
    (fun head _ ih => FixedByteCodec.prod head.codec ih) s

/-- Every field codec in `s` emits only initialized bytes (`IsInitCodec`). -/
@[expose] def AllFieldsInit {endian : TargetEndian} (s : ReprCSchema endian) :
    Prop :=
  @ReprCSchema.rec endian (fun _ => Prop) True
    (fun head _ ih => head.codec.IsInitCodec ∧ ih) s

/-- Every field codec in `s` emits provenance-free bytes (`NoProvCodec`). -/
@[expose] def AllFieldsNoProv {endian : TargetEndian}
    (s : ReprCSchema endian) : Prop :=
  @ReprCSchema.rec endian (fun _ => Prop) True
    (fun head _ ih => head.codec.NoProvCodec ∧ ih) s

/-- Every field codec in `s` is a total decoder on initialized bytes
(`IsSurjectiveInitDecoder`). -/
@[expose] def AllFieldsSurjectiveInit {endian : TargetEndian}
    (s : ReprCSchema endian) : Prop :=
  @ReprCSchema.rec endian (fun _ => Prop) True
    (fun head _ ih => head.codec.IsSurjectiveInitDecoder ∧ ih) s

theorem codec_isInitCodec {endian : TargetEndian} :
    ∀ {s : ReprCSchema endian}, s.AllFieldsInit → s.codec.IsInitCodec
  | .nil, _ => FixedByteCodec.zst_isInitCodec
  | .cons _ _, ⟨hH, hT⟩ =>
    FixedByteCodec.prod_isInitCodec hH (codec_isInitCodec hT)

theorem codec_noProvCodec {endian : TargetEndian} :
    ∀ {s : ReprCSchema endian}, s.AllFieldsNoProv → s.codec.NoProvCodec
  | .nil, _ => FixedByteCodec.zst_noProvCodec
  | .cons _ _, ⟨hH, hT⟩ =>
    FixedByteCodec.prod_noProvCodec hH (codec_noProvCodec hT)

theorem codec_isSurjectiveInitDecoder {endian : TargetEndian} :
    ∀ {s : ReprCSchema endian},
      s.AllFieldsSurjectiveInit → s.codec.IsSurjectiveInitDecoder
  | .nil, _ => FixedByteCodec.zst_isSurjectiveInitDecoder
  | .cons _ _, ⟨hH, hT⟩ =>
    FixedByteCodec.prod_isSurjectiveInitDecoder hH
      (codec_isSurjectiveInitDecoder hT)

/-- Every field placed contiguously from `start` is naturally aligned,
witnessing zero interior padding. -/
@[expose] def NoInteriorPaddingFrom {endian : TargetEndian} (start : Nat)
    (s : ReprCSchema endian) : Prop :=
  @ReprCSchema.rec endian (fun _ => Nat → Prop) (fun _ => True)
    (fun {_ _ sz} head _ ih st =>
      Nat.mod st (Nat.pow 2 head.alignLog2) = 0 ∧ ih (st + sz))
    s start

/-- Padding-free witness for a `#[repr(C)]` struct with alignment exponent
`alignLog2`: every field is naturally aligned at its contiguous offset (zero
interior padding), `alignLog2` covers every field alignment and fits `≤ 29`,
total size is a multiple of `2^alignLog2` (zero tail padding), and total size
lies below `structSizeBound`. -/
structure PaddingFree {endian : TargetEndian} (s : ReprCSchema endian)
    (alignLog2 : Nat) : Prop where
  noInteriorPadding : s.NoInteriorPaddingFrom 0
  align_ge_fields : s.maxAlignLog2 ≤ alignLog2
  align_le_max : alignLog2 ≤ 29
  noTailPadding : Nat.mod s.totalSize (Nat.pow 2 alignLog2) = 0
  size_lt_bound : s.totalSize < structSizeBound

private theorem spanDisjointWith_spansFrom {endian : TargetEndian} :
    ∀ (s : ReprCSchema endian) (off sz start : Nat),
      off + sz ≤ start →
      natSpanDisjointWith (off, sz) (s.spansFrom start) = true
  | .nil, _, _, _, _ => rfl
  | .cons (sz := fsz) head tail, off, sz, start, hLe => by
    rw [spansFrom_cons start head tail]
    unfold natSpanDisjointWith
    have hBle : Nat.ble (off + sz) start = true := Nat.ble_eq.mpr hLe
    have hClause :
        (Nat.beq sz 0 || Nat.beq fsz 0 || Nat.ble (off + sz) start ||
          Nat.ble (start + fsz) off) = true := by
      rw [hBle]
      cases Nat.beq sz 0 <;> cases Nat.beq fsz 0 <;> rfl
    rw [hClause]
    exact spanDisjointWith_spansFrom tail off sz (start + fsz)
      (Nat.le_trans hLe (Nat.le_add_right start fsz))

private theorem spansPairwiseDisjoint_spansFrom {endian : TargetEndian} :
    ∀ (s : ReprCSchema endian) (start : Nat),
      natSpansPairwiseDisjoint (s.spansFrom start) = true
  | .nil, _ => rfl
  | .cons (sz := fsz) head tail, start => by
    rw [spansFrom_cons start head tail]
    unfold natSpansPairwiseDisjoint
    rw [spanDisjointWith_spansFrom tail start fsz (start + fsz) (Nat.le_refl _),
        spansPairwiseDisjoint_spansFrom tail (start + fsz)]
    rfl

private theorem structFieldSpansV2_eq {endian : TargetEndian}
    (total alignLog2 : Nat) :
    ∀ (s : ReprCSchema endian) (start : Nat),
      start + s.totalSize ≤ total →
      s.maxAlignLog2 ≤ alignLog2 →
      s.NoInteriorPaddingFrom start →
      structFieldSpansV2 total alignLog2 (s.offsetsFrom start) s.fieldTys =
        some (s.spansFrom start)
  | .nil, _, _, _, _ => rfl
  | .cons (sz := fsz) head tail, start, hFit, hAlign, ⟨hMod, hTailPad⟩ => by
    have hTailFit : (start + fsz) + tail.totalSize ≤ total := by
      rw [Nat.add_assoc]
      exact hFit
    have hHeadFit : start + fsz ≤ total :=
      Nat.le_trans (Nat.le_add_right (start + fsz) tail.totalSize) hTailFit
    have hHeadAlign : head.alignLog2 ≤ alignLog2 :=
      rc_max_le_left hAlign
    have hTailAlign : tail.maxAlignLog2 ≤ alignLog2 :=
      rc_max_le_right hAlign
    have hTail :=
      structFieldSpansV2_eq total alignLog2 tail (start + fsz) hTailFit
        hTailAlign hTailPad
    rw [offsetsFrom_cons start head tail, fieldTys_cons head tail,
        spansFrom_cons start head tail]
    unfold structFieldSpansV2
    rw [head.layoutArray_eq, hTail]
    dsimp only
    have hMin : Nat.min head.alignLog2 alignLog2 = head.alignLog2 :=
      rc_min_eq_left hHeadAlign
    have hCond :
        (Nat.ble (start + fsz) total &&
          Nat.beq (Nat.mod start (Nat.pow 2 (Nat.min head.alignLog2 alignLog2))) 0) =
          true := by
      rw [hMin, Nat.ble_eq.mpr hHeadFit, (nat_beq_iff _ _).mpr hMod]
      rfl
    exact ite_true_of hCond

theorem layoutOfArrayV2_eq {endian : TargetEndian} {s : ReprCSchema endian}
    {alignLog2 : Nat} (id : Nat) (hPf : s.PaddingFree alignLog2) :
    layoutOfArrayV2 (.struct_ (s.structLayout id alignLog2) s.fieldTys) =
      some ⟨s.totalSize, alignLog2⟩ := by
  have hSpans :=
    structFieldSpansV2_eq s.totalSize alignLog2 s 0
      (by rw [Nat.zero_add]; exact Nat.le_refl _)
      hPf.align_ge_fields hPf.noInteriorPadding
  unfold structLayout fieldOffsets layoutOfArrayV2
  dsimp only
  rw [hSpans]
  have hCond :
      (Nat.blt s.totalSize structSizeBound && Nat.ble alignLog2 29 &&
        Nat.beq (Nat.mod s.totalSize (Nat.pow 2 alignLog2)) 0 &&
        natSpansPairwiseDisjoint (s.spansFrom 0)) = true := by
    rw [(nat_blt_iff _ _).mpr hPf.size_lt_bound,
        Nat.ble_eq.mpr hPf.align_le_max,
        (nat_beq_iff _ _).mpr hPf.noTailPadding,
        spansPairwiseDisjoint_spansFrom s 0]
    rfl
  exact ite_true_of hCond

theorem isOwnedDataTyListV2_fieldTys {endian : TargetEndian} :
    ∀ s : ReprCSchema endian, isOwnedDataTyListV2 s.fieldTys = true
  | .nil => rfl
  | .cons head tail => by
    rw [fieldTys_cons head tail]
    unfold isOwnedDataTyListV2
    rw [head.ownedData, isOwnedDataTyListV2_fieldTys tail]
    rfl

theorem checkValV2List_toVals {endian : TargetEndian} :
    ∀ (s : ReprCSchema endian) (x : s.ValueType),
      checkValV2List (s.toVals x) s.fieldTys = true
  | .nil, () => rfl
  | .cons head tail, (a, rest) => by
    rw [toVals_cons head tail a rest, fieldTys_cons head tail]
    unfold checkValV2List
    rw [head.checkValV2_toVal a, checkValV2List_toVals tail rest]
    rfl

private theorem encodeStructFieldsV2_eq {endian : TargetEndian} :
    ∀ (s : ReprCSchema endian) (pre : List AllocByte) (x : s.ValueType),
      encodeStructFieldsV2 endian
          (pre ++ List.replicate s.totalSize AllocByte.uninit)
          (s.offsetsFrom pre.length) s.fieldTys (s.toVals x) =
        .ok (pre ++ s.codec.encode x)
  | .nil, pre, () => by
    change Except.ok (pre ++ []) = Except.ok (pre ++ [])
    rfl
  | .cons (ty := fty) (sz := fsz) head tail, pre, (a, rest) => by
    have hGoal :
        encodeStructFieldsV2 endian
            (pre ++ List.replicate (fsz + tail.totalSize) AllocByte.uninit)
            (pre.length :: tail.offsetsFrom (pre.length + fsz))
            (fty :: tail.fieldTys) (head.toVal a :: tail.toVals rest) =
          .ok (pre ++ (head.codec.encode a ++ tail.codec.encode rest)) := by
      unfold encodeStructFieldsV2
      rw [head.encodeV2_toVal a]
      dsimp only
      rw [rc_overwriteBytesAt_append_replicate pre (head.codec.encode a) fsz
            tail.totalSize (head.codec.encode_length a)]
      dsimp only
      have hPreLen : (pre ++ head.codec.encode a).length = pre.length + fsz := by
        rw [List.length_append, head.codec.encode_length a]
      rw [← hPreLen, encodeStructFieldsV2_eq tail (pre ++ head.codec.encode a) rest,
          List.append_assoc]
    exact hGoal

private theorem decodeStructFieldsV2_of_decode_some {endian : TargetEndian} :
    ∀ (s : ReprCSchema endian) (pre rest : List AllocByte) (x : s.ValueType),
      AllBytesInit rest →
      NoProvBytes rest →
      s.codec.decode rest = some x →
      decodeStructFieldsV2 endian (pre ++ rest)
          (s.offsetsFrom pre.length) s.fieldTys =
        .ok (some (s.toVals x))
  | .nil, _, _, (), _, _, _ => rfl
  | .cons (sz := fsz) head tail, pre, rest, (a, r), hInit, hNoProv, hDec => by
    have ⟨hLen, hHeadDec, hTailDec⟩ :=
      FixedByteCodec.prod_decode_projections head.codec tail.codec hDec
    have hFszLe : fsz ≤ rest.length := by
      rw [hLen]
      exact Nat.le_add_right fsz tail.totalSize
    have hTakeLen : (rest.take fsz).length = fsz :=
      rc_length_take_of_le fsz rest hFszLe
    have hHeadV2 :=
      head.decodeV2_of_decode_some (rc_allBytesInit_take fsz rest hInit)
        (rc_noProvBytes_take fsz rest hNoProv) hHeadDec
    have hSplit : pre ++ rest = (pre ++ rest.take fsz) ++ rest.drop fsz := by
      rw [List.append_assoc, rc_take_append_drop fsz rest]
    have hPreTakeLen :
        (pre ++ rest.take fsz).length = pre.length + fsz := by
      rw [List.length_append, hTakeLen]
    have hTailV2 :=
      decodeStructFieldsV2_of_decode_some tail (pre ++ rest.take fsz)
        (rest.drop fsz) r (rc_allBytesInit_drop fsz rest hInit)
        (rc_noProvBytes_drop fsz rest hNoProv) hTailDec
    rw [← hSplit, hPreTakeLen] at hTailV2
    rw [offsetsFrom_cons pre.length head tail, fieldTys_cons head tail,
        toVals_cons head tail a r]
    unfold decodeStructFieldsV2
    rw [head.layoutV2_eq, list_drop_append_left pre rest]
    dsimp only
    rw [hHeadV2, hTailV2]

private theorem decodeStructFieldsV2_sound {endian : TargetEndian} :
    ∀ (s : ReprCSchema endian) (pre rest : List AllocByte) (vs : List Val),
      rest.length = s.totalSize →
      AllBytesInit rest →
      NoProvBytes rest →
      decodeStructFieldsV2 endian (pre ++ rest)
          (s.offsetsFrom pre.length) s.fieldTys = .ok (some vs) →
      ∃ x : s.ValueType, s.codec.decode rest = some x ∧ vs = s.toVals x
  | .nil, pre, rest, vs, hLen, _, _, hDec => by
    cases rest with
    | cons _ _ => nomatch hLen
    | nil =>
      change decodeStructFieldsV2 endian (pre ++ []) [] [] = .ok (some vs) at hDec
      unfold decodeStructFieldsV2 at hDec
      injection hDec with hOpt
      injection hOpt with hVs
      exact ⟨(), rfl, hVs.symm⟩
  | .cons (ty := fty) (sz := fsz) head tail, pre, rest, vs, hLen, hInit,
      hNoProv, hDec => by
    have hLenSum : rest.length = fsz + tail.totalSize := hLen
    have hFszLe : fsz ≤ rest.length := by
      rw [hLenSum]
      exact Nat.le_add_right fsz tail.totalSize
    have hTakeLen : (rest.take fsz).length = fsz :=
      rc_length_take_of_le fsz rest hFszLe
    have hDropLen : (rest.drop fsz).length = tail.totalSize := by
      rw [rc_length_drop, hLenSum, Nat.add_sub_cancel_left]
    rw [offsetsFrom_cons pre.length head tail, fieldTys_cons head tail] at hDec
    unfold decodeStructFieldsV2 at hDec
    rw [head.layoutV2_eq, list_drop_append_left pre rest] at hDec
    dsimp only at hDec
    revert hDec
    cases hHead : decodeValV2 endian fty (rest.take fsz) with
    | error _ =>
      intro hDec
      nomatch hDec
    | ok optV =>
      cases optV with
      | none =>
        cases decodeStructFieldsV2 endian (pre ++ rest)
            (tail.offsetsFrom (pre.length + fsz)) tail.fieldTys with
        | error _ =>
          intro hDec
          nomatch hDec
        | ok _ =>
          intro hDec
          nomatch hDec
      | some hv =>
        cases hTail :
            decodeStructFieldsV2 endian (pre ++ rest)
              (tail.offsetsFrom (pre.length + fsz)) tail.fieldTys with
        | error _ =>
          intro hDec
          nomatch hDec
        | ok optVs =>
          cases optVs with
          | none =>
            intro hDec
            nomatch hDec
          | some tvs =>
            intro hDec
            injection hDec with hOpt
            injection hOpt with hVsEq
            have ⟨a, hAC, hHv⟩ :=
              head.decodeV2_sound (rc_allBytesInit_take fsz rest hInit)
                (rc_noProvBytes_take fsz rest hNoProv) hHead
            have hSplit :
                pre ++ rest = (pre ++ rest.take fsz) ++ rest.drop fsz := by
              rw [List.append_assoc, rc_take_append_drop fsz rest]
            have hPreTakeLen :
                (pre ++ rest.take fsz).length = pre.length + fsz := by
              rw [List.length_append, hTakeLen]
            rw [hSplit, ← hPreTakeLen] at hTail
            have ⟨r, hRC, hTvs⟩ :=
              decodeStructFieldsV2_sound tail (pre ++ rest.take fsz)
                (rest.drop fsz) tvs hDropLen
                (rc_allBytesInit_drop fsz rest hInit)
                (rc_noProvBytes_drop fsz rest hNoProv) hTail
            refine ⟨(a, r), ?_, ?_⟩
            · exact FixedByteCodec.prod_decode_of_chunks head.codec tail.codec
                hLenSum hAC hRC
            · rw [← hVsEq, hHv, hTvs]
              rfl

/-- Assemble a `V2BytesCodec` for any padding-free `#[repr(C)]` struct schema
`s`, establishing exact `layoutOfTyV2`, `v2SizeOf = some (sumNats fieldSizes)`,
`CoreCallOp.memSizeOf`, `encodeValV2`, and `decodeValV2`. -/
@[expose] noncomputable def toV2BytesCodec {endian : TargetEndian}
    (s : ReprCSchema endian) (id alignLog2 : Nat)
    (hPf : s.PaddingFree alignLog2) :
    V2BytesCodec endian (s.structTy id alignLog2) s.ValueType s.totalSize :=
  let layoutOk := layoutOfArrayV2_eq id hPf
  let layoutV2Ok :
      layoutOfTyV2 (.struct_ (s.structLayout id alignLog2) s.fieldTys) =
        some ⟨s.totalSize, alignLog2⟩ := layoutOk
  { codec := s.codec
    toVal := fun x => .tuple (s.toVals x)
    ofVal := fun v => match v with | .tuple vs => s.ofVals vs | _ => none
    ofVal_toVal := fun x => s.ofVals_toVals x
    alignLog2 := alignLog2
    layoutArray_eq := layoutOk
    layoutV2_eq := layoutV2Ok
    size_lt_bound := hPf.size_lt_bound
    align_le_max := hPf.align_le_max
    size_aligned := hPf.noTailPadding
    sized := rfl
    ownedData := s.isOwnedDataTyListV2_fieldTys
    supportedLocal := by
      change (isOwnedDataTyListV2 s.fieldTys || _) = true
      rw [s.isOwnedDataTyListV2_fieldTys, Bool.true_or]
    checkValV2_toVal := fun x => s.checkValV2List_toVals x
    encodeV2_toVal := fun x => by
      have hChk :
          checkValV2 (.tuple (s.toVals x)) (s.structTy id alignLog2) = true :=
        s.checkValV2List_toVals x
      unfold encodeValV2
      rw [hChk, rc_if_not_true]
      dsimp only [structTy]
      rw [layoutV2Ok]
      dsimp only [structLayout, fieldOffsets]
      have hEnc := encodeStructFieldsV2_eq s [] x
      rw [List.nil_append, List.nil_append] at hEnc
      exact hEnc
    decodeV2_of_decode_some := fun bs x hInit hNoProv hDec => by
      have hLen : bs.length = s.totalSize := s.codec.decode_length hDec
      unfold decodeValV2
      dsimp only [structTy]
      rw [layoutV2Ok]
      dsimp only
      rw [ite_false_of (by
        rw [(nat_beq_iff _ _).mpr hLen]
        exact rc_false_ne_true)]
      dsimp only [structLayout, fieldOffsets]
      have hFields :=
        decodeStructFieldsV2_of_decode_some s [] bs x hInit hNoProv hDec
      rw [List.nil_append, List.length_nil] at hFields
      rw [hFields]
    decodeV2_sound := fun bs v hInit hNoProv hDec => by
      unfold decodeValV2 at hDec
      dsimp only [structTy] at hDec
      rw [layoutV2Ok] at hDec
      dsimp only at hDec
      revert hDec
      cases hLen : Nat.beq bs.length s.totalSize with
      | false =>
        intro hDec
        nomatch hDec
      | true =>
        intro hDec
        have hLenEq : bs.length = s.totalSize := nat_eq_of_beq hLen
        rw [rc_if_not_true] at hDec
        dsimp only [structLayout, fieldOffsets] at hDec
        revert hDec
        cases hFields :
            decodeStructFieldsV2 endian bs (s.offsetsFrom 0) s.fieldTys with
        | error _ =>
          intro hDec
          nomatch hDec
        | ok optVs =>
          cases optVs with
          | none =>
            intro hDec
            nomatch hDec
          | some vs =>
            intro hDec
            injection hDec with hOpt
            injection hOpt with hV
            have hFields' :
                decodeStructFieldsV2 endian ([] ++ bs)
                  (s.offsetsFrom ([] : List AllocByte).length) s.fieldTys =
                  .ok (some vs) := hFields
            have ⟨x, hC, hVs⟩ :=
              decodeStructFieldsV2_sound s [] bs vs hLenEq hInit hNoProv hFields'
            refine ⟨x, hC, ?_⟩
            rw [← hV, hVs] }

/-- Explicit `v2SizeOf = some (sumNats s.fieldSizes)` theorem for any
padding-free `#[repr(C)]` struct. -/
theorem v2SizeOf_eq_sumFieldSizes {endian : TargetEndian}
    (s : ReprCSchema endian) (id alignLog2 : Nat)
    (hPf : s.PaddingFree alignLog2) :
    v2SizeOf (s.structTy id alignLog2) = some (sumNats s.fieldSizes) := by
  rw [(s.toV2BytesCodec id alignLog2 hPf).v2SizeOf_eq,
      s.totalSize_eq_sumFieldSizes]

/-- Explicit `CoreCallOp.memSizeOf` theorem returning `sumNats s.fieldSizes`
for any padding-free `#[repr(C)]` struct. -/
theorem exec_memSizeOf_sumFieldSizes {endian : TargetEndian}
    (s : ReprCSchema endian) (id alignLog2 : Nat)
    (hPf : s.PaddingFree alignLog2) (m : MemoryState) :
    execCoreCallOp m (.memSizeOf (s.structTy id alignLog2)) []
        (.int .isize false) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 (sumNats s.fieldSizes)⟩) := by
  rw [← s.totalSize_eq_sumFieldSizes]
  exact (s.toV2BytesCodec id alignLog2 hPf).exec_memSizeOf m

/-- Exact `encodeValV2` / `decodeValV2` round-trip for any padding-free
`#[repr(C)]` struct whose fields emit initialized, provenance-free bytes. -/
theorem encode_decode_roundtrip {endian : TargetEndian}
    (s : ReprCSchema endian) (id alignLog2 : Nat)
    (hPf : s.PaddingFree alignLog2)
    (hInit : s.AllFieldsInit) (hNoProv : s.AllFieldsNoProv)
    (x : s.ValueType) :
    encodeValV2 endian (s.structTy id alignLog2) (.tuple (s.toVals x)) =
        .ok (s.codec.encode x) ∧
      decodeValV2 endian (s.structTy id alignLog2) (s.codec.encode x) =
        .ok (some (.tuple (s.toVals x))) :=
  (s.toV2BytesCodec id alignLog2 hPf).encode_decode_roundtrip
    (codec_isInitCodec hInit) (codec_noProvCodec hNoProv) x

/-- Total `decodeValV2` theorem on every initialized, provenance-free
`s.totalSize`-byte buffer when every field codec is surjective on initialized
bytes (`FromBytes`). -/
theorem decodeValV2_total_init {endian : TargetEndian}
    (s : ReprCSchema endian) (id alignLog2 : Nat)
    (hPf : s.PaddingFree alignLog2) (hSurj : s.AllFieldsSurjectiveInit)
    {bs : List AllocByte} (hLen : bs.length = s.totalSize)
    (hInit : AllBytesInit bs) (hNoProv : NoProvBytes bs) :
    decodeValV2 endian (s.structTy id alignLog2) bs =
      .ok ((s.codec.decode bs).map (fun x => .tuple (s.toVals x))) :=
  (s.toV2BytesCodec id alignLog2 hPf).decodeV2_eq_map_of_surjective
    (codec_isSurjectiveInitDecoder hSurj) hLen hInit hNoProv

end ReprCSchema

/-! ## 4. Raw Little-Endian Byte Decoders and Descriptor Canaries -/

/-- Pure little-endian `BitVec (sz * 8)` decoder over raw `List UInt8`. -/
@[expose] def decodeRawLeBits (sz : Nat) (bs : List UInt8) : BitVec (sz * 8) :=
  BitVec.ofNat (sz * 8) (fromLeBytes (bs.map UInt8.toBitVec))

/-- Pure little-endian `u16` decoder from a 2-byte `List UInt8`. -/
@[expose] def decodeLe16 (bs : List UInt8) : BitVec 16 :=
  decodeRawLeBits 2 bs

/-- Pure little-endian `u32` decoder from a 4-byte `List UInt8`. -/
@[expose] def decodeLe32 (bs : List UInt8) : BitVec 32 :=
  decodeRawLeBits 4 bs

/-- Pure little-endian `u64` decoder from an 8-byte `List UInt8`. -/
@[expose] def decodeLe64 (bs : List UInt8) : BitVec 64 :=
  decodeRawLeBits 8 bs

theorem uintBvCodec_little_decode_rawAllocBytes (sz : Nat) (hPos : 0 < sz)
    {bs : List UInt8} (hLen : bs.length = sz) :
    (uintBvCodec .little sz hPos).decode (rawAllocBytes bs) =
      some (decodeRawLeBits sz bs) := by
  unfold uintBvCodec FixedByteCodec.ofRoundTrip decodeRawLeBits rawAllocBytes
  dsimp only
  have hLenMap : (bs.map (fun b => AllocByte.init b none)).length = sz := by
    rw [length_map_eq, hLen]
  rw [ite_true_of ((nat_beq_iff _ _).mpr hLenMap), rawBytes?_map_init_none]

/-! ### 4a. `#[repr(transparent)]` Wrappers (`Le16`, `Le32`, `Le64`) -/

/-- MIR type for `#[repr(transparent)] struct Le16(u16)`. -/
@[expose] def le16Ty : MirTy :=
  reprTransparentTy 101 2 1 (.int .i16 false)

/-- MIR type for `#[repr(transparent)] struct Le32(u32)`. -/
@[expose] def le32Ty : MirTy :=
  reprTransparentTy 102 4 2 (.int .i32 false)

/-- MIR type for `#[repr(transparent)] struct Le64(u64)`. -/
@[expose] def le64Ty : MirTy :=
  reprTransparentTy 103 8 3 (.int .i64 false)

/-- Profile v2 codec for `Le16`. -/
@[expose] noncomputable def le16V2Codec :
    V2BytesCodec .little le16Ty (BitVec 16) 2 :=
  (V2BytesCodec.u16 .little).reprTransparent 101

/-- Profile v2 codec for `Le32`. -/
@[expose] noncomputable def le32V2Codec :
    V2BytesCodec .little le32Ty (BitVec 32) 4 :=
  (V2BytesCodec.u32 .little).reprTransparent 102

/-- Profile v2 codec for `Le64`. -/
@[expose] noncomputable def le64V2Codec :
    V2BytesCodec .little le64Ty (BitVec 64) 8 :=
  (V2BytesCodec.u64 .little).reprTransparent 103

theorem le16_v2SizeOf : v2SizeOf le16Ty = some 2 :=
  le16V2Codec.v2SizeOf_eq

theorem le32_v2SizeOf : v2SizeOf le32Ty = some 4 :=
  le32V2Codec.v2SizeOf_eq

theorem le64_v2SizeOf : v2SizeOf le64Ty = some 8 :=
  le64V2Codec.v2SizeOf_eq

theorem le64_exec_memSizeOf (m : MemoryState) :
    execCoreCallOp m (.memSizeOf le64Ty) [] (.int .isize false) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 8⟩) :=
  le64V2Codec.exec_memSizeOf m

theorem le16_decodeValV2_raw {bs : List UInt8} (hLen : bs.length = 2) :
    decodeValV2 .little le16Ty (rawAllocBytes bs) =
      .ok (some (le16V2Codec.toVal (decodeLe16 bs))) :=
  le16V2Codec.decodeV2_of_decode_some (rawAllocBytes_allBytesInit bs)
    (rawAllocBytes_noProvBytes bs)
    (uintBvCodec_little_decode_rawAllocBytes 2 (by decide) hLen)

theorem le32_decodeValV2_raw {bs : List UInt8} (hLen : bs.length = 4) :
    decodeValV2 .little le32Ty (rawAllocBytes bs) =
      .ok (some (le32V2Codec.toVal (decodeLe32 bs))) :=
  le32V2Codec.decodeV2_of_decode_some (rawAllocBytes_allBytesInit bs)
    (rawAllocBytes_noProvBytes bs)
    (uintBvCodec_little_decode_rawAllocBytes 4 (by decide) hLen)

theorem le64_decodeValV2_raw {bs : List UInt8} (hLen : bs.length = 8) :
    decodeValV2 .little le64Ty (rawAllocBytes bs) =
      .ok (some (le64V2Codec.toVal (decodeLe64 bs))) :=
  le64V2Codec.decodeV2_of_decode_some (rawAllocBytes_allBytesInit bs)
    (rawAllocBytes_noProvBytes bs)
    (uintBvCodec_little_decode_rawAllocBytes 8 (by decide) hLen)

theorem le64_encode_decode_roundtrip (x : BitVec 64) :
    encodeValV2 .little le64Ty (le64V2Codec.toVal x) =
        .ok (le64V2Codec.codec.encode x) ∧
      decodeValV2 .little le64Ty (le64V2Codec.codec.encode x) =
        .ok (some (le64V2Codec.toVal x)) :=
  le64V2Codec.encode_decode_roundtrip
    (uintBvCodec_isInitCodec .little 8 (by decide))
    (uintBvCodec_noProvCodec .little 8 (by decide)) x

/-! ### 4b. 16-Byte `#[repr(C)]` Descriptors (`SplitDesc`, `PackedDesc`) -/

/-- Decoded value of a 16-byte `#[repr(C)]` split ring descriptor
(`addr: Le64`, `len: Le32`, `flags: Le16`, `next: Le16`). -/
structure SplitDescVal where
  addr : BitVec 64
  len : BitVec 32
  flags : BitVec 16
  next : BitVec 16

/-- Decoded value of a 16-byte `#[repr(C)]` packed ring descriptor
(`addr: Le64`, `len: Le32`, `id: Le16`, `flags: Le16`). -/
structure PackedDescVal where
  addr : BitVec 64
  len : BitVec 32
  id : BitVec 16
  flags : BitVec 16

/-- Pure fieldwise little-endian decoder for `SplitDescVal` over 16 raw bytes.
-/
@[expose] def decodeSplitDesc (bs : List UInt8) : SplitDescVal :=
  { addr := decodeLe64 (bs.take 8)
  , len := decodeLe32 ((bs.drop 8).take 4)
  , flags := decodeLe16 ((bs.drop 12).take 2)
  , next := decodeLe16 ((bs.drop 14).take 2) }

/-- Pure fieldwise little-endian decoder for `PackedDescVal` over 16 raw bytes.
-/
@[expose] def decodePackedDesc (bs : List UInt8) : PackedDescVal :=
  { addr := decodeLe64 (bs.take 8)
  , len := decodeLe32 ((bs.drop 8).take 4)
  , id := decodeLe16 ((bs.drop 12).take 2)
  , flags := decodeLe16 ((bs.drop 14).take 2) }

/-- Shared 4-field `(Le64, Le32, Le16, Le16)` `ReprCSchema` (16 bytes, align 8,
zero padding). -/
@[expose] noncomputable def desc4Schema : ReprCSchema .little :=
  ReprCSchema.cons le64V2Codec
    (ReprCSchema.cons le32V2Codec
      (ReprCSchema.cons le16V2Codec
        (ReprCSchema.cons le16V2Codec .nil)))

theorem desc4Schema_paddingFree : desc4Schema.PaddingFree 3 where
  noInteriorPadding := ⟨rfl, rfl, rfl, rfl, trivial⟩
  align_ge_fields := by decide
  align_le_max := by decide
  noTailPadding := rfl
  size_lt_bound := by
    unfold structSizeBound
    exact Nat.lt_of_le_of_lt (by decide : 16 ≤ Nat.pow 2 4)
      (nat_two_pow_lt_of_lt (by decide : 4 < 61))

theorem desc4Schema_allInit : desc4Schema.AllFieldsInit :=
  ⟨uintBvCodec_isInitCodec .little 8 (by decide),
   uintBvCodec_isInitCodec .little 4 (by decide),
   uintBvCodec_isInitCodec .little 2 (by decide),
   uintBvCodec_isInitCodec .little 2 (by decide),
   trivial⟩

theorem desc4Schema_allNoProv : desc4Schema.AllFieldsNoProv :=
  ⟨uintBvCodec_noProvCodec .little 8 (by decide),
   uintBvCodec_noProvCodec .little 4 (by decide),
   uintBvCodec_noProvCodec .little 2 (by decide),
   uintBvCodec_noProvCodec .little 2 (by decide),
   trivial⟩

/-- MIR type of `#[repr(C)] struct SplitDesc` with fields `addr: Le64`,
`len: Le32`, `flags: Le16`, and `next: Le16`. -/
@[expose] def splitDescTy : MirTy :=
  .struct_ { id := 201, size := 16, alignLog2 := 3, fieldOffsets := [0, 8, 12, 14] }
    [le64Ty, le32Ty, le16Ty, le16Ty]

/-- MIR type of `#[repr(C)] struct PackedDesc` with fields `addr: Le64`,
`len: Le32`, `id: Le16`, and `flags: Le16`. -/
@[expose] def packedDescTy : MirTy :=
  .struct_ { id := 202, size := 16, alignLog2 := 3, fieldOffsets := [0, 8, 12, 14] }
    [le64Ty, le32Ty, le16Ty, le16Ty]

/-- Profile v2 codec for `SplitDesc`. -/
@[expose] noncomputable def splitDescV2Codec :
    V2BytesCodec .little splitDescTy SplitDescVal 16 :=
  (desc4Schema.toV2BytesCodec 201 3 desc4Schema_paddingFree).imap
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1⟩)
    (fun d => (d.addr, d.len, d.flags, d.next, ()))
    (fun ⟨_, _, _, _, u⟩ => by cases u; rfl)
    (fun ⟨_, _, _, _⟩ => rfl)

/-- Profile v2 codec for `PackedDesc`. -/
@[expose] noncomputable def packedDescV2Codec :
    V2BytesCodec .little packedDescTy PackedDescVal 16 :=
  (desc4Schema.toV2BytesCodec 202 3 desc4Schema_paddingFree).imap
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1⟩)
    (fun d => (d.addr, d.len, d.id, d.flags, ()))
    (fun ⟨_, _, _, _, u⟩ => by cases u; rfl)
    (fun ⟨_, _, _, _⟩ => rfl)

private theorem desc4Schema_codec_decode_raw {bs : List UInt8}
    (hLen : bs.length = 16) :
    desc4Schema.codec.decode (rawAllocBytes bs) =
      some (decodeLe64 (bs.take 8),
            decodeLe32 ((bs.drop 8).take 4),
            decodeLe16 ((bs.drop 12).take 2),
            decodeLe16 ((bs.drop 14).take 2),
            ()) := by
  have hLen0 : (rawAllocBytes bs).length = 16 := by
    rw [rawAllocBytes_length, hLen]
  have hLen8 : (bs.take 8).length = 8 :=
    rc_length_take_of_le 8 bs (by rw [hLen]; decide)
  have hDrop8Len : (bs.drop 8).length = 8 := by
    rw [rc_length_drop, hLen]
  have hLen4 : ((bs.drop 8).take 4).length = 4 :=
    rc_length_take_of_le 4 (bs.drop 8) (by rw [hDrop8Len]; decide)
  have hDrop12Len : (bs.drop 12).length = 4 := by
    rw [rc_length_drop, hLen]
  have hLen2a : ((bs.drop 12).take 2).length = 2 :=
    rc_length_take_of_le 2 (bs.drop 12) (by rw [hDrop12Len]; decide)
  have hDrop14Len : (bs.drop 14).length = 2 := by
    rw [rc_length_drop, hLen]
  have hLen2b : ((bs.drop 14).take 2).length = 2 :=
    rc_length_take_of_le 2 (bs.drop 14) (by rw [hDrop14Len]; decide)
  have hDrop16 : bs.drop 16 = [] := by
    cases hD : bs.drop 16 with
    | nil => rfl
    | cons _ _ =>
      have hZero : (bs.drop 16).length = 0 := by
        rw [rc_length_drop, hLen]
      rw [hD] at hZero
      nomatch hZero
  apply FixedByteCodec.prod_decode_of_chunks
  · exact hLen0
  · change (uintBvCodec .little 8 (by decide)).decode
        ((rawAllocBytes bs).take 8) = some (decodeLe64 (bs.take 8))
    rw [rawAllocBytes, rc_take_map]
    exact uintBvCodec_little_decode_rawAllocBytes 8 (by decide) hLen8
  · rw [rawAllocBytes, rc_drop_map]
    apply FixedByteCodec.prod_decode_of_chunks
    · rw [length_map_eq, hDrop8Len]; rfl
    · change (uintBvCodec .little 4 (by decide)).decode
          (((bs.drop 8).map (fun b => AllocByte.init b none)).take 4) =
        some (decodeLe32 ((bs.drop 8).take 4))
      rw [rc_take_map]
      exact uintBvCodec_little_decode_rawAllocBytes 4 (by decide) hLen4
    · rw [rc_drop_map, rc_drop_drop]
      apply FixedByteCodec.prod_decode_of_chunks
      · rw [length_map_eq, hDrop12Len]; rfl
      · change (uintBvCodec .little 2 (by decide)).decode
            (((bs.drop 12).map (fun b => AllocByte.init b none)).take 2) =
          some (decodeLe16 ((bs.drop 12).take 2))
        rw [rc_take_map]
        exact uintBvCodec_little_decode_rawAllocBytes 2 (by decide) hLen2a
      · rw [rc_drop_map, rc_drop_drop]
        apply FixedByteCodec.prod_decode_of_chunks
        · rw [length_map_eq, hDrop14Len]; rfl
        · change (uintBvCodec .little 2 (by decide)).decode
              (((bs.drop 14).map (fun b => AllocByte.init b none)).take 2) =
            some (decodeLe16 ((bs.drop 14).take 2))
          rw [rc_take_map]
          exact uintBvCodec_little_decode_rawAllocBytes 2 (by decide) hLen2b
        · rw [rc_drop_map, rc_drop_drop, hDrop16]
          rfl

theorem splitDesc_v2SizeOf : v2SizeOf splitDescTy = some 16 :=
  splitDescV2Codec.v2SizeOf_eq

theorem splitDesc_exec_memSizeOf (m : MemoryState) :
    execCoreCallOp m (.memSizeOf splitDescTy) [] (.int .isize false) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 16⟩) :=
  splitDescV2Codec.exec_memSizeOf m

theorem splitDesc_decodeValV2_raw {bs : List UInt8} (hLen : bs.length = 16) :
    decodeValV2 .little splitDescTy (rawAllocBytes bs) =
      .ok (some (splitDescV2Codec.toVal (decodeSplitDesc bs))) := by
  apply splitDescV2Codec.decodeV2_of_decode_some (rawAllocBytes_allBytesInit bs)
    (rawAllocBytes_noProvBytes bs)
  change (desc4Schema.codec.decode (rawAllocBytes bs)).map
      (fun t => SplitDescVal.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1) =
    some (decodeSplitDesc bs)
  rw [desc4Schema_codec_decode_raw hLen]
  rfl

theorem splitDesc_encode_decode_roundtrip (d : SplitDescVal) :
    encodeValV2 .little splitDescTy (splitDescV2Codec.toVal d) =
        .ok (splitDescV2Codec.codec.encode d) ∧
      decodeValV2 .little splitDescTy (splitDescV2Codec.codec.encode d) =
        .ok (some (splitDescV2Codec.toVal d)) :=
  splitDescV2Codec.encode_decode_roundtrip
    (V2BytesCodec.imap_isInitCodec _ _ _
      (fun ⟨_, _, _, _, u⟩ => by cases u; rfl) (fun ⟨_, _, _, _⟩ => rfl)
      (ReprCSchema.codec_isInitCodec desc4Schema_allInit))
    (V2BytesCodec.imap_noProvCodec _ _ _
      (fun ⟨_, _, _, _, u⟩ => by cases u; rfl) (fun ⟨_, _, _, _⟩ => rfl)
      (ReprCSchema.codec_noProvCodec desc4Schema_allNoProv)) d

theorem packedDesc_v2SizeOf : v2SizeOf packedDescTy = some 16 :=
  packedDescV2Codec.v2SizeOf_eq

theorem packedDesc_exec_memSizeOf (m : MemoryState) :
    execCoreCallOp m (.memSizeOf packedDescTy) [] (.int .isize false) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 16⟩) :=
  packedDescV2Codec.exec_memSizeOf m

theorem packedDesc_decodeValV2_raw {bs : List UInt8} (hLen : bs.length = 16) :
    decodeValV2 .little packedDescTy (rawAllocBytes bs) =
      .ok (some (packedDescV2Codec.toVal (decodePackedDesc bs))) := by
  apply packedDescV2Codec.decodeV2_of_decode_some (rawAllocBytes_allBytesInit bs)
    (rawAllocBytes_noProvBytes bs)
  change (desc4Schema.codec.decode (rawAllocBytes bs)).map
      (fun t => PackedDescVal.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1) =
    some (decodePackedDesc bs)
  rw [desc4Schema_codec_decode_raw hLen]
  rfl

theorem packedDesc_encode_decode_roundtrip (d : PackedDescVal) :
    encodeValV2 .little packedDescTy (packedDescV2Codec.toVal d) =
        .ok (packedDescV2Codec.codec.encode d) ∧
      decodeValV2 .little packedDescTy (packedDescV2Codec.codec.encode d) =
        .ok (some (packedDescV2Codec.toVal d)) :=
  packedDescV2Codec.encode_decode_roundtrip
    (V2BytesCodec.imap_isInitCodec _ _ _
      (fun ⟨_, _, _, _, u⟩ => by cases u; rfl) (fun ⟨_, _, _, _⟩ => rfl)
      (ReprCSchema.codec_isInitCodec desc4Schema_allInit))
    (V2BytesCodec.imap_noProvCodec _ _ _
      (fun ⟨_, _, _, _, u⟩ => by cases u; rfl) (fun ⟨_, _, _, _⟩ => rfl)
      (ReprCSchema.codec_noProvCodec desc4Schema_allNoProv)) d

/-! ### 4c. Kernel-Checked `rfl` Concrete Byte Witnesses -/

/-- Sample 8-byte little-endian buffer for `Le64` (`0x0807060504030201`). -/
@[expose] def sampleLe64Bytes : List UInt8 :=
  [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08]

/-- Sample 16-byte descriptor buffer:
`addr = 0x0807060504030201`, `len = 0x00001000`, `field2 = 0x0003`,
`field3 = 0x002a`. -/
@[expose] def sampleDescBytes : List UInt8 :=
  [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
   0x00, 0x10, 0x00, 0x00,
   0x03, 0x00,
   0x2a, 0x00]

theorem canary_le64_rfl :
    v2SizeOf le64Ty = some 8 ∧
      decodeLe64 sampleLe64Bytes = BitVec.ofNat 64 0x0807060504030201 ∧
      decodeValV2 .little le64Ty (rawAllocBytes sampleLe64Bytes) =
        .ok (some (.tuple
          [.scalar ⟨.i64, false, BitVec.ofNat 128 0x0807060504030201⟩])) :=
  ⟨rfl, rfl, rfl⟩

theorem canary_splitDesc_rfl :
    v2SizeOf splitDescTy = some 16 ∧
      decodeSplitDesc sampleDescBytes =
        ⟨BitVec.ofNat 64 0x0807060504030201, BitVec.ofNat 32 0x00001000,
         BitVec.ofNat 16 0x0003, BitVec.ofNat 16 0x002a⟩ ∧
      decodeValV2 .little splitDescTy (rawAllocBytes sampleDescBytes) =
        .ok (some (.tuple
          [.tuple [.scalar ⟨.i64, false, BitVec.ofNat 128 0x0807060504030201⟩],
           .tuple [.scalar ⟨.i32, false, BitVec.ofNat 128 0x00001000⟩],
           .tuple [.scalar ⟨.i16, false, BitVec.ofNat 128 0x0003⟩],
           .tuple [.scalar ⟨.i16, false, BitVec.ofNat 128 0x002a⟩]])) :=
  ⟨rfl, rfl, rfl⟩

theorem canary_packedDesc_rfl :
    v2SizeOf packedDescTy = some 16 ∧
      decodePackedDesc sampleDescBytes =
        ⟨BitVec.ofNat 64 0x0807060504030201, BitVec.ofNat 32 0x00001000,
         BitVec.ofNat 16 0x0003, BitVec.ofNat 16 0x002a⟩ ∧
      decodeValV2 .little packedDescTy (rawAllocBytes sampleDescBytes) =
        .ok (some (.tuple
          [.tuple [.scalar ⟨.i64, false, BitVec.ofNat 128 0x0807060504030201⟩],
           .tuple [.scalar ⟨.i32, false, BitVec.ofNat 128 0x00001000⟩],
           .tuple [.scalar ⟨.i16, false, BitVec.ofNat 128 0x0003⟩],
           .tuple [.scalar ⟨.i16, false, BitVec.ofNat 128 0x002a⟩]])) :=
  ⟨rfl, rfl, rfl⟩

end Anneal.Core

end
