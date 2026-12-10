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

public section

namespace Anneal.Stdlib.Str

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::str` Contracts & MIR Models (`Anneal.Stdlib.Str`)

Pure byte-level UTF-8 and string slice specifications (`specStrLen`,
`specStrIsEmpty`, `specIsAsciiByte`, `specIsUtf8ContByte`, `specStrIsAscii`,
`specIsUtf8CharBoundary`) and algebraic proofs over Anneal's trusted
`validUtf8Bytes` / `validUtf8Go` state machine (ASCII closure, ASCII prefix
composition, valid 2-byte boundary ranges, and `specIsUtf8CharBoundary`
prefix/boundary laws; RFC 3629 invalid-sequence refutations are proved as
concrete witnesses in `Anneal.Stdlib.Canaries`).

Trusted `CoreDispatchV2` bridges characterize `execCoreCallOp` and
`execCoreCallWithMemOutcome` for `CoreCallOp.strAsBytes` and
`CoreCallOp.memSizeOfVal .str` across valid references, invalid references
(including `isize::MAX + 1` bounds faults `.undefined`), and type mismatches.

Zero-`CoreCallOp` Profile v2 MIR models (`strLenBody`, `strIsEmptyBody`,
`isAsciiByteBody`, `isUtf8ContByteBody`) execute through Anneal's Profile v2
MIR interpreter via `UnOp.ptrMetadata`, integer comparisons, and `SwitchInt`
without calling back into `CoreContracts`.

Gap: all four operational models (`strLenBody`, `strIsEmptyBody`,
`isAsciiByteBody`, `isUtf8ContByteBody`) use synthetic
`anneal::stdlib_model::str::*` identities rather than captured sysroot
`core::str` MIR; `isAsciiByteBody` and `isUtf8ContByteBody` take by-value
bytes; `strLenBody` and `strIsEmptyBody` verify byte length from fat-pointer
metadata (`UnOp.ptrMetadata` / `refValidInMem`) without decoding pointee bytes;
and `specStrIsAscii` / `specIsUtf8CharBoundary` are pure-spec-only with no
Profile v2 MIR bodies.
-/

/-! ## Pure Specifications & UTF-8 Algebraic Laws -/

/-- Pure specification of `str::len`. -/
@[expose] def specStrLen (bs : List UInt8) : Nat :=
  bs.length

/-- Pure specification of `str::is_empty`. -/
@[expose] def specStrIsEmpty (bs : List UInt8) : Bool :=
  Nat.beq bs.length 0

/-- Pure predicate testing whether byte `b` is 7-bit US-ASCII (`< 0x80`). -/
@[expose] def specIsAsciiByte (b : UInt8) : Bool :=
  Nat.blt b.toNat 0x80

/-- Pure predicate testing whether byte `b` is a UTF-8 continuation byte
(`0x80..=0xBF`). -/
@[expose] def specIsUtf8ContByte (b : UInt8) : Bool :=
  Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0xBF

/-- Pure specification of `str::is_ascii`. -/
@[expose] def specStrIsAscii (bs : List UInt8) : Bool :=
  bs.all specIsAsciiByte

/-- Byte indexing helper using `List UInt8` recursion without kernel-unsafe
primitives. -/
@[expose] def specStrByteAt : List UInt8 → Nat → Option UInt8
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: bs, i + 1 => specStrByteAt bs i

/-- Pure specification of `str::is_char_boundary(idx)`: `0` and `bs.length`
are boundaries, out-of-bounds indices are `false`, and interior indices are
boundaries iff the byte at `idx` is not a UTF-8 continuation byte
(`0x80..=0xBF`). -/
@[expose] def specIsUtf8CharBoundary (bs : List UInt8) (idx : Nat) : Bool :=
  if Nat.beq idx 0 then
    true
  else if Nat.beq idx bs.length then
    true
  else if Nat.blt bs.length idx then
    false
  else
    match specStrByteAt bs idx with
    | none => false
    | some b => !specIsUtf8ContByte b

private theorem nat_beq_refl (n : Nat) : Nat.beq n n = true :=
  (nat_beq_iff n n).mpr rfl

/-- `specStrIsEmpty bs = true ↔ bs.length = 0`. -/
theorem specStrIsEmpty_iff_length_zero (bs : List UInt8) :
    specStrIsEmpty bs = true ↔ bs.length = 0 :=
  nat_beq_iff bs.length 0

/-- `specStrIsEmpty bs = true ↔ bs = []`. -/
theorem specStrIsEmpty_iff_nil (bs : List UInt8) :
    specStrIsEmpty bs = true ↔ bs = [] := by
  cases bs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons _ _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Empty byte sequence is valid UTF-8. -/
theorem validUtf8Bytes_nil : validUtf8Bytes [] = true :=
  rfl

/-- An ASCII byte leaves `validUtf8Go 0` invariant across any tail `rest`. -/
theorem validUtf8Bytes_cons_ascii {b : UInt8} {rest : List UInt8}
    (hAscii : specIsAsciiByte b = true) :
    validUtf8Bytes (b :: rest) = validUtf8Bytes rest := by
  rw [show validUtf8Bytes (b :: rest) = validUtf8Go 0 128 191 (b :: rest)
    from rfl]
  dsimp only [validUtf8Go]
  have hLt : Nat.blt b.toNat 0x80 = true := hAscii
  rw [hLt]
  simp only [ite_true]
  rfl

/-- Any pure ASCII byte sequence (`bs.all specIsAsciiByte = true`) is valid
UTF-8 (`validUtf8Bytes bs = true`). -/
theorem validUtf8Bytes_of_all_ascii :
    ∀ (bs : List UInt8), specStrIsAscii bs = true → validUtf8Bytes bs = true
  | [], _ => rfl
  | b :: rest, h => by
    change (specIsAsciiByte b && specStrIsAscii rest) = true at h
    have hB : specIsAsciiByte b = true := bool_and_left h
    have hRest : specStrIsAscii rest = true := bool_and_right h
    rw [validUtf8Bytes_cons_ascii hB]
    exact validUtf8Bytes_of_all_ascii rest hRest

/-- Prepending any valid ASCII slice preserves UTF-8 validity of `ys`. -/
theorem validUtf8Bytes_append_of_left_ascii :
    ∀ (xs ys : List UInt8),
      specStrIsAscii xs = true →
      validUtf8Bytes ys = true →
      validUtf8Bytes (xs ++ ys) = true
  | [], ys, _, hY => hY
  | b :: xs, ys, hX, hY => by
    change (specIsAsciiByte b && specStrIsAscii xs) = true at hX
    have hB : specIsAsciiByte b = true := bool_and_left hX
    have hXs : specStrIsAscii xs = true := bool_and_right hX
    change validUtf8Bytes (b :: (xs ++ ys)) = true
    rw [validUtf8Bytes_cons_ascii hB]
    exact validUtf8Bytes_append_of_left_ascii xs ys hXs hY

/-- Any ASCII byte is not a UTF-8 continuation byte. -/
theorem specIsUtf8ContByte_of_ascii {b : UInt8}
    (hAscii : specIsAsciiByte b = true) :
    specIsUtf8ContByte b = false := by
  have hLt : b.toNat < 0x80 := (nat_blt_iff b.toNat 0x80).mp hAscii
  unfold specIsUtf8ContByte
  cases hGe : Nat.ble 0x80 b.toNat with
  | false => rfl
  | true =>
    have hLe : 0x80 ≤ b.toNat := Nat.le_of_ble_eq_true hGe
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hLt hLe))

/-- Valid 2-byte UTF-8 lead `0xC2..=0xDF` followed by continuation byte
`0x80..=0xBF` advances `validUtf8Bytes` to the tail `rest`. -/
theorem validUtf8Bytes_cons_two_byte {b0 b1 : UInt8} {rest : List UInt8}
    (hB0Lo : 0xC2 ≤ b0.toNat) (hB0Hi : b0.toNat ≤ 0xDF)
    (hCont : specIsUtf8ContByte b1 = true) :
    validUtf8Bytes (b0 :: b1 :: rest) = validUtf8Bytes rest := by
  have hNlt : Nat.blt b0.toNat 0x80 = false := by
    cases h : Nat.blt b0.toNat 0x80 with
    | false => rfl
    | true =>
      have hLt := (nat_blt_iff b0.toNat 0x80).mp h
      have hBad : 0xC2 < 0x80 := Nat.lt_of_le_of_lt hB0Lo hLt
      exact absurd hBad (by decide)
  have hBle1 : Nat.ble 0xC2 b0.toNat = true := Nat.ble_eq_true_of_le hB0Lo
  have hBle2 : Nat.ble b0.toNat 0xDF = true := Nat.ble_eq_true_of_le hB0Hi
  have hC1 : Nat.ble 0x80 b1.toNat = true := bool_and_left hCont
  have hC2 : Nat.ble b1.toNat 0xBF = true := bool_and_right hCont
  rw [show validUtf8Bytes (b0 :: b1 :: rest) =
    validUtf8Go 0 128 191 (b0 :: b1 :: rest) from rfl]
  dsimp only [validUtf8Go]
  rw [hNlt, ite_false_of (fun hc => by cases hc), hBle1, hBle2]
  simp only [Bool.and_self, ite_true]
  rw [hC1, hC2]
  simp only [Bool.and_self]
  rfl

/-- Helper: `specStrByteAt bs idx = some b` when `idx < bs.length`. -/
theorem specStrByteAt_some_of_lt :
    ∀ (bs : List UInt8) (idx : Nat),
      idx < bs.length → ∃ b : UInt8, specStrByteAt bs idx = some b
  | [], idx, h => False.elim (Nat.not_lt_zero idx h)
  | b :: _, 0, _ => ⟨b, rfl⟩
  | _ :: bs, idx + 1, h =>
    specStrByteAt_some_of_lt bs idx (Nat.lt_of_succ_lt_succ h)

/-- Helper: `specStrByteAt` selects an ASCII byte whenever `specStrIsAscii`
holds. -/
theorem specStrByteAt_ascii :
    ∀ (bs : List UInt8) (idx : Nat) (b : UInt8),
      specStrIsAscii bs = true →
      specStrByteAt bs idx = some b →
      specIsAsciiByte b = true
  | [], _, _, _, hAt => by cases hAt
  | hd :: _, 0, b, hAll, hAt => by
    injection hAt with hEq
    subst hEq
    exact bool_and_left hAll
  | _ :: tl, idx + 1, b, hAll, hAt =>
    specStrByteAt_ascii tl idx b (bool_and_right hAll) hAt

/-- Index `0` is always a UTF-8 character boundary. -/
theorem specIsUtf8CharBoundary_zero (bs : List UInt8) :
    specIsUtf8CharBoundary bs 0 = true :=
  rfl

/-- `bs.length` is always a UTF-8 character boundary. -/
theorem specIsUtf8CharBoundary_len (bs : List UInt8) :
    specIsUtf8CharBoundary bs bs.length = true := by
  unfold specIsUtf8CharBoundary
  rw [nat_beq_refl bs.length]
  cases Nat.beq bs.length 0 <;> rfl

/-- Any index strictly beyond `bs.length` is not a char boundary. -/
theorem specIsUtf8CharBoundary_gt {bs : List UInt8} {idx : Nat}
    (hGt : bs.length < idx) :
    specIsUtf8CharBoundary bs idx = false := by
  have hNe0 : Nat.beq idx 0 = false := by
    cases h : Nat.beq idx 0 with
    | false => rfl
    | true =>
      have hZ : idx = 0 := (nat_beq_iff idx 0).mp h
      subst hZ
      exact False.elim (Nat.not_lt_zero bs.length hGt)
  have hNeLen : Nat.beq idx bs.length = false := by
    cases h : Nat.beq idx bs.length with
    | false => rfl
    | true =>
      have hEq : idx = bs.length := (nat_beq_iff idx bs.length).mp h
      subst hEq
      exact False.elim (Nat.lt_irrefl bs.length hGt)
  have hBlt : Nat.blt bs.length idx = true :=
    (nat_blt_iff bs.length idx).mpr hGt
  unfold specIsUtf8CharBoundary
  rw [hNe0, ite_false_of (fun hc => by cases hc),
    hNeLen, ite_false_of (fun hc => by cases hc), hBlt]
  rfl

/-- Every index `idx ≤ bs.length` in an ASCII byte slice is a UTF-8 character
boundary. -/
theorem specIsUtf8CharBoundary_of_ascii {bs : List UInt8} {idx : Nat}
    (hAscii : specStrIsAscii bs = true) (hLe : idx ≤ bs.length) :
    specIsUtf8CharBoundary bs idx = true := by
  cases hZ : Nat.beq idx 0 with
  | true =>
    have h0 : idx = 0 := (nat_beq_iff idx 0).mp hZ
    subst h0
    exact specIsUtf8CharBoundary_zero bs
  | false =>
    cases hL : Nat.beq idx bs.length with
    | true =>
      have hEq : idx = bs.length := (nat_beq_iff idx bs.length).mp hL
      subst hEq
      exact specIsUtf8CharBoundary_len bs
    | false =>
      have hNe : idx ≠ bs.length := fun h => by
        have ht := (nat_beq_iff idx bs.length).mpr h
        rw [hL] at ht
        cases ht
      have hLt : idx < bs.length := Nat.lt_of_le_of_ne hLe hNe
      have hNotGt : Nat.blt bs.length idx = false := by
        cases hb : Nat.blt bs.length idx with
        | false => rfl
        | true =>
          have hG := (nat_blt_iff bs.length idx).mp hb
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans hLt hG))
      let ⟨b, hAt⟩ := specStrByteAt_some_of_lt bs idx hLt
      have hB : specIsUtf8ContByte b = false :=
        specIsUtf8ContByte_of_ascii (specStrByteAt_ascii bs idx b hAscii hAt)
      unfold specIsUtf8CharBoundary
      rw [hZ, ite_false_of (fun hc => by cases hc),
        hL, ite_false_of (fun hc => by cases hc),
        hNotGt, ite_false_of (fun hc => by cases hc), hAt]
      dsimp only
      rw [hB]
      rfl

/-! ## Trusted `CoreDispatchV2` Bridges -/

/-- General success bridge for `CoreCallOp.strAsBytes`: preserves the fat
pointer `(p, len)` with unchanged memory and retyped target `&[u8]`. -/
theorem coreCall_strAsBytes_ok {m : MemoryState} {p : PtrVal} {len : UInt64}
    {dstTy : MirTy}
    (hDst : dstTy = .ref .shared (.slice (.int .i8 false)))
    (hRef : refValidInMem m .shared .str (.slicePtr p len) = .ok ()) :
    execCoreCallOp m .strAsBytes
        [(.ref .shared .str, .slicePtr p len)] dstTy =
      .ok (.slicePtr p len) := by
  subst hDst
  unfold execCoreCallOp
  dsimp only
  change (if false = true then Except.error FaultKind.unsupported
    else match refValidInMem m .shared .str (.slicePtr p len) with
      | Except.error k => Except.error k
      | Except.ok () => Except.ok (Val.slicePtr p len)) = _
  rw [ite_false_of (fun hc => by cases hc), hRef]

/-- Failure bridge for `CoreCallOp.strAsBytes` when `refValidInMem` fails
(e.g., dangling or misaligned fat pointer). -/
theorem coreCall_strAsBytes_bad_ref {m : MemoryState} {p : PtrVal}
    {len : UInt64} {k : FaultKind}
    (hRef : refValidInMem m .shared .str (.slicePtr p len) = .error k) :
    execCoreCallOp m .strAsBytes
        [(.ref .shared .str, .slicePtr p len)]
        (.ref .shared (.slice (.int .i8 false))) =
      .error k := by
  unfold execCoreCallOp
  dsimp only
  change (if false = true then Except.error FaultKind.unsupported
    else match refValidInMem m .shared .str (.slicePtr p len) with
      | Except.error k => Except.error k
      | Except.ok () => Except.ok (Val.slicePtr p len)) = _
  rw [ite_false_of (fun hc => by cases hc), hRef]

/-- Fail-closed bridge for `CoreCallOp.strAsBytes` on an ill-typed
destination. -/
theorem coreCall_strAsBytes_bad_dst {m : MemoryState} {p : PtrVal}
    {len : UInt64} {dstTy : MirTy}
    (hDst : MirTy.beq dstTy (.ref .shared (.slice (.int .i8 false))) = false) :
    execCoreCallOp m .strAsBytes
        [(.ref .shared .str, .slicePtr p len)] dstTy =
      .error .unsupported := by
  unfold execCoreCallOp
  dsimp only
  have hNot : (!MirTy.beq dstTy (.ref .shared (.slice (.int .i8 false)))) =
      true := by
    rw [hDst]
    rfl
  rw [hNot]
  rfl

/-- Outcome-level lifting for `CoreCallOp.strAsBytes`. -/
theorem coreCall_strAsBytes_outcome_ok {m : MemoryState} {p : PtrVal}
    {len : UInt64}
    (hRef : refValidInMem m .shared .str (.slicePtr p len) = .ok ()) :
    execCoreCallWithMemOutcome m .strAsBytes
        [(.ref .shared .str, .slicePtr p len)]
        (.ref .shared (.slice (.int .i8 false))) =
      .ok (.slicePtr p len) m := by
  unfold execCoreCallWithMemOutcome
  rw [coreCall_strAsBytes_ok rfl hRef]

/-- General success bridge for `CoreCallOp.memSizeOfVal .str`: returns
`len.toNat : usize` whenever `refValidInMem` holds (which itself entails
`len.toNat < isizeMaxBytes`). -/
theorem coreCall_memSizeOfVal_str_ok {m : MemoryState} {p : PtrVal}
    {len : UInt64}
    (hRef : refValidInMem m .shared .str (.slicePtr p len) = .ok ()) :
    execCoreCallOp m (.memSizeOfVal .str)
        [(.ref .shared .str, .slicePtr p len)] (.int .isize false) =
      .ok (.scalar (mkUint .isize len.toNat)) := by
  have hFit : Nat.blt len.toNat isizeMaxBytes = true := by
    have hRaw : ∃ optA, sliceRefRawCheck m false 1 0 p len = .ok optA := by
      unfold refValidInMem sliceFromRawPartsCheck Mutability.beq at hRef
      dsimp only at hRef
      cases hSr : sliceRefRawCheck m false 1 0 p len with
      | error k => rw [hSr] at hRef; cases hRef
      | ok optA => exact ⟨optA, rfl⟩
    cases hLt : Nat.blt len.toNat isizeMaxBytes with
    | true => rfl
    | false =>
      have hErr : sliceRefRawCheck m false 1 0 p len = .error .undefined := by
        unfold sliceRefRawCheck
        dsimp only
        rw [Nat.mul_one, hLt]
        rfl
      let ⟨_, hOk⟩ := hRaw
      rw [hErr] at hOk
      cases hOk
  unfold execCoreCallOp
  dsimp only
  change (if false = true then Except.error FaultKind.unsupported
    else match refValidInMem m .shared .str (.slicePtr p len) with
      | Except.error k => Except.error k
      | Except.ok () =>
        if (!Nat.blt len.toNat isizeMaxBytes) = true then
          Except.error FaultKind.unsupported
        else Except.ok (Val.scalar (mkUint .isize len.toNat))) = _
  rw [ite_false_of (fun hc => by cases hc), hRef]
  dsimp only
  rw [hFit]
  rfl

/-- Failure bridge for `CoreCallOp.memSizeOfVal .str` when `refValidInMem`
fails with fault `k`. -/
theorem coreCall_memSizeOfVal_str_bad_ref {m : MemoryState} {p : PtrVal}
    {len : UInt64} {k : FaultKind}
    (hRef : refValidInMem m .shared .str (.slicePtr p len) = .error k) :
    execCoreCallOp m (.memSizeOfVal .str)
        [(.ref .shared .str, .slicePtr p len)] (.int .isize false) =
      .error k := by
  unfold execCoreCallOp
  dsimp only
  change (if false = true then Except.error FaultKind.unsupported
    else match refValidInMem m .shared .str (.slicePtr p len) with
      | Except.error k => Except.error k
      | Except.ok () => _) = _
  rw [ite_false_of (fun hc => by cases hc), hRef]

/-- Fail-closed bridge for `CoreCallOp.memSizeOfVal .str` on an ill-typed
destination. -/
theorem coreCall_memSizeOfVal_str_bad_dst {m : MemoryState} {p : PtrVal}
    {len : UInt64} {dstTy : MirTy}
    (hDst : MirTy.beq dstTy (.int .isize false) = false) :
    execCoreCallOp m (.memSizeOfVal .str)
        [(.ref .shared .str, .slicePtr p len)] dstTy =
      .error .unsupported := by
  unfold execCoreCallOp
  dsimp only
  have hNot : (!MirTy.beq dstTy (.int .isize false)) = true := by
    rw [hDst]
    rfl
  rw [hNot]
  rfl

/-- Outcome-level lifting for `CoreCallOp.memSizeOfVal .str`. -/
theorem coreCall_memSizeOfVal_str_outcome_ok {m : MemoryState} {p : PtrVal}
    {len : UInt64}
    (hRef : refValidInMem m .shared .str (.slicePtr p len) = .ok ()) :
    execCoreCallWithMemOutcome m (.memSizeOfVal .str)
        [(.ref .shared .str, .slicePtr p len)] (.int .isize false) =
      .ok (.scalar (mkUint .isize len.toNat)) m := by
  unfold execCoreCallWithMemOutcome
  rw [coreCall_memSizeOfVal_str_ok hRef]

/-- Fail-closed bridge for `CoreCallOp.memSizeOfVal .str` when
`len.toNat ≥ isizeMaxBytes`: `refValidInMem` (via `sliceRefRawCheck`) detects
the `isize::MAX + 1` bound violation first and returns `.error .undefined`. -/
theorem coreCall_memSizeOfVal_str_overflow {m : MemoryState} {p : PtrVal}
    {len : UInt64}
    (hOvf : isizeMaxBytes ≤ len.toNat) :
    execCoreCallOp m (.memSizeOfVal .str)
        [(.ref .shared .str, .slicePtr p len)] (.int .isize false) =
      .error .undefined := by
  have hNlt : Nat.blt len.toNat isizeMaxBytes = false := by
    cases hb : Nat.blt len.toNat isizeMaxBytes with
    | false => rfl
    | true =>
      have hLt := (nat_blt_iff len.toNat isizeMaxBytes).mp hb
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hOvf hLt))
  have hRefErr : refValidInMem m .shared .str (.slicePtr p len) =
      .error .undefined := by
    unfold refValidInMem sliceFromRawPartsCheck sliceRefRawCheck
    dsimp only
    rw [Nat.mul_one, hNlt]
    rfl
  exact coreCall_memSizeOfVal_str_bad_ref hRefErr

/-! ## Zero-`CoreCallOp` Profile v2 Operational MIR Models -/

/-- Pure-MIR `Body` for `str::len(&self) -> usize` via `UnOp.ptrMetadata`.
Locals: `_0 : usize`, `_1 : &str`. -/
@[expose] noncomputable def strLenBody : Body :=
  { identity := "anneal::stdlib_model::str::len"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .isize false, .ref .shared .str]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.unaryOp .ptrMetadata (.copy ⟨1, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `str::is_empty(&self) -> bool` via `UnOp.ptrMetadata`
and `BinOp.eq`.
Locals: `_0 : bool`, `_1 : &str`, `_2 : usize`. -/
@[expose] noncomputable def strIsEmptyBody : Body :=
  { identity := "anneal::stdlib_model::str::is_empty"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .ref .shared .str, .int .isize false]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)),
          .assign ⟨0, []⟩
            (.binaryOp .eq (.copy ⟨2, []⟩)
              (.constant ⟨.int .isize false, .scalar 0⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `u8::is_ascii(&self) -> bool` (`b < 0x80`).
Locals: `_0 : bool`, `_1 : u8`. -/
@[expose] noncomputable def isAsciiByteBody : Body :=
  { identity := "anneal::stdlib_model::str::is_ascii_byte"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .int .i8 false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩
            (.binaryOp .lt (.copy ⟨1, []⟩)
              (.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 0x80)⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `is_utf8_continuation_byte(b : u8) -> bool`
(`0x80 <= b && b <= 0xBF`, encoded with `BinOp.le` and `SwitchInt`).
Locals: `_0 : bool`, `_1 : u8`, `_2 : bool`. -/
@[expose] noncomputable def isUtf8ContByteBody : Body :=
  { identity := "anneal::stdlib_model::str::is_utf8_cont_byte"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .int .i8 false, .bool]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩
            (.binaryOp .le
              (.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 0x80)⟩)
              (.copy ⟨1, []⟩))
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      { statements := [
          .assign ⟨0, []⟩
            (.binaryOp .le (.copy ⟨1, []⟩)
              (.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 0xBF)⟩))
        ]
        terminator := .return_ },
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 0⟩))
        ]
        terminator := .return_ }
    ] }

/-! ## Operational Execution Proofs (Profile v2) -/

private theorem evalPrimitiveOperandV2_const_usize_zero
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState} :
    evalPrimitiveOperandV2 bodyLocals locals mem
        (.constant ⟨.int .isize false, .scalar 0⟩) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩, locals, mem) := by
  have hTr : truncateBits .isize (0 : BitVec 128) = (0 : BitVec 128) :=
    stdlib_truncateBits_ofNat_of_lt (uintMod_pos .isize)
  have hBne : (truncateBits .isize (0 : BitVec 128) !=
      (0 : BitVec 128)) = false := by
    rw [hTr]; unfold bne; rw [beq_self_eq_true]; rfl
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2 evalConstLit
  dsimp only
  rw [hBne, hTr]
  rfl

private theorem evalBinOp_eq_usize_zero (len : UInt64) :
    evalBinOp .eq
      (.scalar ⟨.isize, false,
        truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩)
      (.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩) =
      .ok (.bool (Nat.beq len.toNat 0)) := by
  have hLenLt : len.toNat < uintMod .isize := u64_toNat_lt len
  unfold evalBinOp decodeScalar
  dsimp only
  rw [truncateBits_idem, truncateBits_ofNat_toNat, nat_mod_eq_of_lt hLenLt]
  have hZ : (truncateBits .isize (BitVec.ofNat 128 0)).toNat = 0 := by
    rw [truncateBits_ofNat_toNat]; exact nat_mod_eq_of_lt (uintMod_pos .isize)
  rw [hZ]
  change Except.ok (Val.bool (decide (Int.ofNat len.toNat = Int.ofNat 0))) =
    Except.ok (Val.bool (Nat.beq len.toNat 0))
  cases h : Nat.beq len.toNat 0 with
  | true =>
    have hEq := (nat_beq_iff len.toNat 0).mp h
    rw [hEq]; rfl
  | false =>
    have hNe : ¬ (Int.ofNat len.toNat = Int.ofNat 0) := fun hi => by
      have hN : len.toNat = 0 := Int.ofNat.inj hi
      have ht := (nat_beq_iff len.toNat 0).mpr hN
      rw [h] at ht; cases ht
    rw [decide_eq_false hNe]

private theorem evalRvalueV2_ptrMetadata_str {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {p : PtrVal} {len : UInt64}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 =
      some (.ref .shared .str))
    (hSlot : Trusted.MirSemantics.getElem? locals 1 =
      some (.immediate (some (.slicePtr p len))))
    (hRef : refValidInMem mem .shared .str (.slicePtr p len) = .ok ()) :
    evalRvalueV2 bodyLocals locals mem (.int .isize false)
        (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)) =
      .ok (.scalar (mkUint .isize len.toNat), locals, mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  rw [ite_false_of (fun hc => by cases hc),
    ite_false_of (fun hc => by cases hc)]
  dsimp only
  rw [hRef]
  rfl

/-- `str::len` executes cleanly in Profile v2 on any valid `&str`, preserving
caller memory and returning `len.toNat : usize`. -/
theorem strLen_exec (cm : CallerMemory) (p : PtrVal) (len : UInt64)
    (hCM : validCallerMemory cm = true)
    (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared .str
      (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared .str] [.slicePtr p len]) = true) :
    PureStdlibResultV2 strLenBody
      { args := [.slicePtr p len], callerMem := cm }
      (.scalar (mkUint .isize len.toNat)) := by
  have hChkArgs : checkArgsMatchV2 [.slicePtr p len] [.ref .shared .str] =
      true := by
    unfold checkArgsMatchV2 checkValV2
    rw [hPtrW]
    rfl
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref .shared .str] [.slicePtr p len] = true := by
    unfold refsValidInMemList refsValidInMem
    rw [hRef]
    rfl
  have hInit : initStateV2 (stdlibProg strLenBody)
      { args := [.slicePtr p len], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.slicePtr p len))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs hRefs hDisj
      rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.slicePtr p len))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_ptrMetadata_str rfl rfl hRef)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat)
        rfl rfl)
      rfl
  apply runsV2_done
      (out := .returned ⟨.scalar (mkUint .isize len.toNat), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `str::is_empty` executes cleanly in Profile v2 on any valid `&str`,
preserving caller memory and returning `Nat.beq len.toNat 0`. -/
theorem strIsEmpty_exec (cm : CallerMemory) (p : PtrVal) (len : UInt64)
    (hCM : validCallerMemory cm = true)
    (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared .str
      (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared .str] [.slicePtr p len]) = true) :
    PureStdlibResultV2 strIsEmptyBody
      { args := [.slicePtr p len], callerMem := cm }
      (.bool (Nat.beq len.toNat 0)) := by
  have hChkArgs : checkArgsMatchV2 [.slicePtr p len] [.ref .shared .str] =
      true := by
    unfold checkArgsMatchV2 checkValV2
    rw [hPtrW]
    rfl
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref .shared .str] [.slicePtr p len] = true := by
    unfold refsValidInMemList refsValidInMem
    rw [hRef]
    rfl
  have hInit : initStateV2 (stdlibProg strIsEmptyBody)
      { args := [.slicePtr p len], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.slicePtr p len)),
         .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs hRefs hDisj
      rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_ptrMetadata_str rfl rfl hRef)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat)
        rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate (some (.bool (Nat.beq len.toNat 0))),
     .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .isize len.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        evalPrimitiveOperandV2_const_usize_zero
        (evalBinOp_eq_usize_zero len))
      rfl rfl
  apply runsV2_done
      (out := .returned ⟨.bool (Nat.beq len.toNat 0), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

private theorem evalPrimitiveOperandV2_const_u8_val (k : Nat)
    (hK : k < uintMod .i8) {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} :
    evalPrimitiveOperandV2 bodyLocals locals mem
        (.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 k)⟩) =
      .ok (.scalar (mkUint .i8 k), locals, mem) := by
  have hTr : truncateBits .i8 (BitVec.ofNat 128 k) = BitVec.ofNat 128 k :=
    stdlib_truncateBits_ofNat_of_lt hK
  have hBne : (truncateBits .i8 (BitVec.ofNat 128 k) !=
      BitVec.ofNat 128 k) = false := by
    rw [hTr]; unfold bne; rw [beq_self_eq_true]; rfl
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2 evalConstLit
  dsimp only
  rw [hBne]
  rfl

private theorem evalBinOp_lt_u8_const (b : UInt8) (k : Nat)
    (hK : k < uintMod .i8) :
    evalBinOp .lt (.scalar (mkUint .i8 b.toNat)) (.scalar (mkUint .i8 k)) =
      .ok (.bool (Nat.blt b.toNat k)) := by
  have hModB : b.toNat < uintMod .i8 := b.toBitVec.isLt
  unfold evalBinOp decodeScalar mkUint
  dsimp only
  rw [truncateBits_idem, truncateBits_idem,
    truncateBits_ofNat_toNat, truncateBits_ofNat_toNat,
    nat_mod_eq_of_lt hModB, nat_mod_eq_of_lt hK]
  change Except.ok (Val.bool (decide (Int.ofNat b.toNat < Int.ofNat k))) =
    Except.ok (Val.bool (Nat.blt b.toNat k))
  cases h : Nat.blt b.toNat k with
  | true =>
    rw [decide_eq_true ((int_ofNat_lt_iff _ _).mpr ((nat_blt_iff _ _).mp h))]
  | false =>
    have hNlt : ¬ (Int.ofNat b.toNat < Int.ofNat k) := fun hi => by
      have ht := (nat_blt_iff _ _).mpr ((int_ofNat_lt_iff _ _).mp hi)
      rw [h] at ht; cases ht
    rw [decide_eq_false hNlt]

private theorem evalBinOp_le_u8_const_left (k : Nat) (b : UInt8)
    (hK : k < uintMod .i8) :
    evalBinOp .le (.scalar (mkUint .i8 k)) (.scalar (mkUint .i8 b.toNat)) =
      .ok (.bool (Nat.ble k b.toNat)) := by
  have hModB : b.toNat < uintMod .i8 := b.toBitVec.isLt
  unfold evalBinOp decodeScalar mkUint
  dsimp only
  rw [truncateBits_idem, truncateBits_idem,
    truncateBits_ofNat_toNat, truncateBits_ofNat_toNat,
    nat_mod_eq_of_lt hK, nat_mod_eq_of_lt hModB]
  change Except.ok (Val.bool (decide (Int.ofNat k ≤ Int.ofNat b.toNat))) =
    Except.ok (Val.bool (Nat.ble k b.toNat))
  cases h : Nat.ble k b.toNat with
  | true =>
    rw [decide_eq_true ((int_ofNat_le_iff _ _).mpr (Nat.le_of_ble_eq_true h))]
  | false =>
    have hNle : ¬ (Int.ofNat k ≤ Int.ofNat b.toNat) := fun hi => by
      have ht := Nat.ble_eq_true_of_le ((int_ofNat_le_iff _ _).mp hi)
      rw [h] at ht; cases ht
    rw [decide_eq_false hNle]

private theorem evalBinOp_le_u8_const_right (b : UInt8) (k : Nat)
    (hK : k < uintMod .i8) :
    evalBinOp .le (.scalar (mkUint .i8 b.toNat)) (.scalar (mkUint .i8 k)) =
      .ok (.bool (Nat.ble b.toNat k)) := by
  have hModB : b.toNat < uintMod .i8 := b.toBitVec.isLt
  unfold evalBinOp decodeScalar mkUint
  dsimp only
  rw [truncateBits_idem, truncateBits_idem,
    truncateBits_ofNat_toNat, truncateBits_ofNat_toNat,
    nat_mod_eq_of_lt hModB, nat_mod_eq_of_lt hK]
  change Except.ok (Val.bool (decide (Int.ofNat b.toNat ≤ Int.ofNat k))) =
    Except.ok (Val.bool (Nat.ble b.toNat k))
  cases h : Nat.ble b.toNat k with
  | true =>
    rw [decide_eq_true ((int_ofNat_le_iff _ _).mpr (Nat.le_of_ble_eq_true h))]
  | false =>
    have hNle : ¬ (Int.ofNat b.toNat ≤ Int.ofNat k) := fun hi => by
      have ht := Nat.ble_eq_true_of_le ((int_ofNat_le_iff _ _).mp hi)
      rw [h] at ht; cases ht
    rw [decide_eq_false hNle]

/-- `isAsciiByteBody` executes cleanly in Profile v2 for any `b : UInt8`,
returning `specIsAsciiByte b`. -/
theorem isAsciiByte_exec (cm : CallerMemory) (b : UInt8)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 isAsciiByteBody
      { args := [.scalar (mkUint .i8 b.toNat)], callerMem := cm }
      (.bool (specIsAsciiByte b)) := by
  have hChkArgs : checkArgsMatchV2 [.scalar (mkUint .i8 b.toNat)]
      [.int .i8 false] = true := by
    unfold checkArgsMatchV2
    rw [checkValV2_mkUint .i8 b.toNat]
    rfl
  have hInit : initStateV2 (stdlibProg isAsciiByteBody)
      { args := [.scalar (mkUint .i8 b.toNat)], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar (mkUint .i8 b.toNat)))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs rfl rfl rfl rfl rfl
  have h80 : 0x80 < uintMod .i8 := by decide
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.bool (specIsAsciiByte b))),
     .immediate (some (.scalar (mkUint .i8 b.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (evalPrimitiveOperandV2_const_u8_val 0x80 h80)
        (evalBinOp_lt_u8_const b 0x80 h80))
      rfl rfl
  apply runsV2_done (out := .returned ⟨.bool (specIsAsciiByte b), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `isUtf8ContByteBody` executes cleanly in Profile v2 for any `b : UInt8`,
returning `specIsUtf8ContByte b`. -/
theorem isUtf8ContByte_exec (cm : CallerMemory) (b : UInt8)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 isUtf8ContByteBody
      { args := [.scalar (mkUint .i8 b.toNat)], callerMem := cm }
      (.bool (specIsUtf8ContByte b)) := by
  have hChkArgs : checkArgsMatchV2 [.scalar (mkUint .i8 b.toNat)]
      [.int .i8 false] = true := by
    unfold checkArgsMatchV2
    rw [checkValV2_mkUint .i8 b.toNat]
    rfl
  have hInit : initStateV2 (stdlibProg isUtf8ContByteBody)
      { args := [.scalar (mkUint .i8 b.toNat)], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar (mkUint .i8 b.toNat))),
         .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs rfl rfl rfl rfl rfl
  have h80 : 0x80 < uintMod .i8 := by decide
  have hBF : 0xBF < uintMod .i8 := by decide
  let ge80 := Nat.ble 0x80 b.toNat
  let leBF := Nat.ble b.toNat 0xBF
  change PureStdlibResultV2 isUtf8ContByteBody
      { args := [.scalar (mkUint .i8 b.toNat)], callerMem := cm }
      (.bool (ge80 && leBF))
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar (mkUint .i8 b.toNat))),
     .immediate (some (.bool ge80))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (evalPrimitiveOperandV2_const_u8_val 0x80 h80)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (evalBinOp_le_u8_const_left 0x80 b h80))
      rfl rfl
  cases hGe : ge80 with
  | true =>
    change RunsV2 (stdlibProg isUtf8ContByteBody)
      (fun o => o = .returned ⟨.bool leBF, cm⟩)
      (stdlibState cm 0 1
        [.immediate none, .immediate (some (.scalar (mkUint .i8 b.toNat))),
         .immediate (some (.bool true))])
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar (mkUint .i8 b.toNat))),
       .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.bool leBF)),
       .immediate (some (.scalar (mkUint .i8 b.toNat))),
       .immediate (some (.bool true))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (evalPrimitiveOperandV2_const_u8_val 0xBF hBF)
          (evalBinOp_le_u8_const_right b 0xBF hBF))
        rfl rfl
    apply runsV2_done (out := .returned ⟨.bool leBF, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | false =>
    change RunsV2 (stdlibProg isUtf8ContByteBody)
      (fun o => o = .returned ⟨.bool false, cm⟩)
      (stdlibState cm 0 1
        [.immediate none, .immediate (some (.scalar (mkUint .i8 b.toNat))),
         .immediate (some (.bool false))])
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar (mkUint .i8 b.toNat))),
       .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i8 b.toNat))),
       .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.bool false, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

end Anneal.Stdlib.Str

end
