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

namespace Anneal.Stdlib.Ptr

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::ptr` Contracts & MIR Models (`Anneal.Stdlib.Ptr`)

Pure specifications, algebraic pointer/memory laws, trusted `CoreCallOp`
bridges (`CoreCallOp.ptrCast`, `CoreCallOp.ptrAdd`, `CoreCallOp.ptrIsNull`),
and zero-`CoreCallOp` Profile v2 MIR models for `core::ptr` operations executed
under Anneal's Profile v2 MIR semantics:

- `specPtrOffset`, `specPtrIsNull`, `specPtrWithoutProvenance`, `specPtrAdd`,
  `specPtrCast` + `ptrAddInMem` success/fault classification laws
- Trusted `CoreCallOp` bridges (`coreCall_ptrCast_thin`,
  `coreCall_ptrCast_slice_as_ptr`, `coreCall_ptrCast_mutMismatch_err`,
  `coreCall_ptrAdd_ok`, `coreCall_ptrAdd_err`,
  `coreCall_ptrIsNull_noProv`, `coreCall_ptrIsNull_inBounds`,
  `coreCall_ptrIsNull_oob_err`)
- Zero-`CoreCallOp` Profile v2 MIR `Body` models + `PureStdlibResultV2`
  contracts (`ptrCastThinBody`, `ptrSliceAsPtrBody`, `ptrSliceLenBody`,
  `ptrWithoutProvenanceBody`, `ptrNullBody`, `ptrOffsetBody`) and negative
  soundness (`*const T -> *mut U` cast and provenance-free nonzero offset
  fail closed).

Gap: the pure-MIR models use non-core `anneal::stdlib_model::ptr::*`
identities and by-value arguments rather than captured sysroot `core::ptr`
MIR bodies, and model non-negative `BinOp::Offset` paths via `ptrAddInMem`
without negative-count `evalPtrOffsetV2` wrappers.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure allocation-relative byte-offset projection (`PtrVal.offsetBytes`). -/
@[expose] noncomputable def specPtrOffset (p : PtrVal) : Nat :=
  p.offsetBytes.toNat

/-- Pure `ptr::is_null` helper over the modeled domain (provenance-free
pointers, or pointers with provenance that are in bounds of a live allocation):
returns `true` iff `p.allocId = none` and `p.offsetBytes = 0`, and returns
`false` for any `p.allocId = some _`.

Outside that domain—specifically for out-of-bounds pointers that retain
provenance (for example via `wrapping_offset`), which can alias address `0` at
runtime in Rust—this pure helper does not check memory bounds; the trusted
operational semantics (`Trusted.MirSemantics.execCoreCallOp` for
`CoreCallOp.ptrIsNull`, bridged by `coreCall_ptrIsNull_inBounds` and
`coreCall_ptrIsNull_oob_err`) fails closed with `.error .unsupported` whenever
an allocation is missing or `a.bytes.length < off.toNat`. -/
@[expose] noncomputable def specPtrIsNull (p : PtrVal) : Bool :=
  match p.allocId with
  | none => Nat.beq p.offsetBytes.toNat 0
  | some _ => false

/-- Construct a provenance-free 64-bit pointer at address `addr`
(`core::ptr::without_provenance`). -/
@[expose] noncomputable def specPtrWithoutProvenance (addr : Nat) : PtrVal :=
  ⟨none, UInt64.ofNat addr, .isize⟩

/-- Advance `p` by `count * elemSize` bytes while preserving provenance and
pointer width. -/
@[expose] noncomputable def specPtrAdd (elemSize : Nat) (p : PtrVal)
    (count : Nat) : PtrVal :=
  { p with offsetBytes := UInt64.ofNat (p.offsetBytes.toNat + count * elemSize) }

/-- Thin pointer cast identity on runtime `PtrVal`. -/
@[expose] def specPtrCast (p : PtrVal) : PtrVal := p

private theorem u64_ofNat_toNat_eq (x : UInt64) :
    UInt64.ofNat x.toNat = x :=
  u64_eq_of_toNat_eq (u64_toNat_ofNat_of_lt (u64_toNat_lt x))

theorem specPtrIsNull_iff (p : PtrVal) :
    specPtrIsNull p = true ↔ p.allocId = none ∧ p.offsetBytes.toNat = 0 := by
  cases h : p.allocId with
  | none =>
    unfold specPtrIsNull
    rw [h]
    dsimp only
    constructor
    · intro hEq
      exact ⟨rfl, (nat_beq_iff p.offsetBytes.toNat 0).mp hEq⟩
    · intro ⟨_, hZ⟩
      exact (nat_beq_iff p.offsetBytes.toNat 0).mpr hZ
  | some aid =>
    unfold specPtrIsNull
    rw [h]
    dsimp only
    constructor
    · intro ht; cases ht
    · intro ⟨hNone, _⟩; cases hNone

theorem specPtrIsNull_of_some (aid : AllocId) (off : UInt64) (w : IntWidth) :
    specPtrIsNull ⟨some aid, off, w⟩ = false := rfl

theorem specPtrIsNull_none_false_iff {off : UInt64} {w : IntWidth} :
    specPtrIsNull ⟨none, off, w⟩ = false ↔ 0 < off.toNat := by
  constructor
  · intro h
    cases Nat.eq_zero_or_pos off.toNat with
    | inl hZero =>
      have ht : specPtrIsNull ⟨none, off, w⟩ = true :=
        (specPtrIsNull_iff _).mpr ⟨rfl, hZero⟩
      rw [h] at ht
      cases ht
    | inr hPos => exact hPos
  · intro hPos
    cases h : specPtrIsNull ⟨none, off, w⟩ with
    | false => rfl
    | true =>
      have hZero := ((specPtrIsNull_iff _).mp h).2
      rw [hZero] at hPos
      exact False.elim (Nat.lt_irrefl 0 hPos)

theorem specPtrIsNull_withoutProvenance_zero :
    specPtrIsNull (specPtrWithoutProvenance 0) = true := rfl

theorem specPtrWithoutProvenance_offset {addr : Nat}
    (hLt : addr < uintMod .isize) :
    specPtrOffset (specPtrWithoutProvenance addr) = addr := by
  unfold specPtrOffset specPtrWithoutProvenance
  exact u64_toNat_ofNat_of_lt hLt

theorem specPtrIsNull_withoutProvenance_of_pos {addr : Nat}
    (hPos : 0 < addr) (hLt : addr < uintMod .isize) :
    specPtrIsNull (specPtrWithoutProvenance addr) = false := by
  refine specPtrIsNull_none_false_iff.mpr ?_
  change 0 < (UInt64.ofNat addr).toNat
  rw [u64_toNat_ofNat_of_lt hLt]
  exact hPos

theorem specPtrAdd_zero (elemSize : Nat) (p : PtrVal) :
    specPtrAdd elemSize p 0 = p := by
  unfold specPtrAdd
  rw [Nat.zero_mul, Nat.add_zero, u64_ofNat_toNat_eq]

theorem specPtrAdd_zero_size (p : PtrVal) (count : Nat) :
    specPtrAdd 0 p count = p := by
  unfold specPtrAdd
  rw [Nat.mul_zero, Nat.add_zero, u64_ofNat_toNat_eq]

theorem specPtrAdd_preserves_prov (elemSize : Nat) (p : PtrVal) (count : Nat) :
    (specPtrAdd elemSize p count).allocId = p.allocId ∧
      (specPtrAdd elemSize p count).width = p.width :=
  ⟨rfl, rfl⟩

/-! ## Pure `ptrAddInMem` Laws -/

/-- `ptrAddInMem` on a provenance-free pointer with `count = 0` succeeds and
returns the pointer unchanged. -/
theorem ptrAddInMem_zero_noProv (m : MemoryState) (elemSize : Nat)
    (off : UInt64) (w : IntWidth) :
    ptrAddInMem m elemSize ⟨none, off, w⟩ 0 = .ok ⟨none, off, w⟩ := by
  unfold ptrAddInMem
  dsimp only
  have hZero : 0 * elemSize = 0 := Nat.zero_mul elemSize
  rw [hZero]
  rfl

/-- `ptrAddInMem` on a provenance-free pointer with nonzero byte delta faults
with `.undefined`. -/
theorem ptrAddInMem_nonzero_noProv_err (m : MemoryState) {elemSize count : Nat}
    (hCount : 0 < count) (hElem : 0 < elemSize) (off : UInt64) (w : IntWidth) :
    ptrAddInMem m elemSize ⟨none, off, w⟩ count = .error .undefined := by
  unfold ptrAddInMem
  dsimp only
  cases hLt : Nat.blt (count * elemSize) isizeMaxBytes with
  | false => rfl
  | true =>
    have hMulPos : 0 < count * elemSize := Nat.mul_pos hCount hElem
    have hNe : Nat.beq (count * elemSize) 0 = false := by
      cases hEq : Nat.beq (count * elemSize) 0 with
      | false => rfl
      | true =>
        have hz := Nat.eq_of_beq_eq_true hEq
        rw [hz] at hMulPos
        exact False.elim (Nat.lt_irrefl 0 hMulPos)
    rw [hNe]
    rfl

/-- `ptrAddInMem` faults with `.undefined` when `count * elemSize` reaches or
exceeds `isizeMaxBytes`. -/
theorem ptrAddInMem_overflow_err (m : MemoryState) {elemSize count : Nat}
    (p : PtrVal) (hGe : isizeMaxBytes ≤ count * elemSize) :
    ptrAddInMem m elemSize p count = .error .undefined := by
  unfold ptrAddInMem
  dsimp only
  rw [nat_blt_false hGe]
  rfl

/-- `ptrAddInMem` faults with `.undefined` when the pointer's provenance is
missing from `m.allocations`. -/
theorem ptrAddInMem_missing_alloc_err (m : MemoryState) (elemSize count : Nat)
    {aid : AllocId} (off : UInt64) (w : IntWidth)
    (hMiss : findAllocation aid m.allocations = none) :
    ptrAddInMem m elemSize ⟨some aid, off, w⟩ count = .error .undefined := by
  unfold ptrAddInMem
  dsimp only
  cases Nat.blt (count * elemSize) isizeMaxBytes with
  | false => rfl
  | true =>
    rw [hMiss]
    rfl

/-- `ptrAddInMem` faults with `.undefined` when the allocation is dead. -/
theorem ptrAddInMem_dead_alloc_err (m : MemoryState) (elemSize count : Nat)
    {aid : AllocId} (off : UInt64) (w : IntWidth) {a : Allocation}
    (hFind : findAllocation aid m.allocations = some a)
    (hDead : a.live = false) :
    ptrAddInMem m elemSize ⟨some aid, off, w⟩ count = .error .undefined := by
  unfold ptrAddInMem
  dsimp only
  cases Nat.blt (count * elemSize) isizeMaxBytes with
  | false => rfl
  | true =>
    rw [hFind]
    dsimp only
    rw [hDead]
    rfl

/-- `ptrAddInMem` faults with `.undefined` when `offset + count * elemSize`
exceeds the allocation's byte length. -/
theorem ptrAddInMem_oob_err (m : MemoryState) (elemSize count : Nat)
    {aid : AllocId} (off : UInt64) (w : IntWidth) {a : Allocation}
    (hFind : findAllocation aid m.allocations = some a)
    (hOob : a.bytes.length < off.toNat + count * elemSize) :
    ptrAddInMem m elemSize ⟨some aid, off, w⟩ count = .error .undefined := by
  unfold ptrAddInMem
  dsimp only
  cases Nat.blt (count * elemSize) isizeMaxBytes with
  | false => rfl
  | true =>
    rw [hFind]
    dsimp only
    rw [nat_ble_false hOob]
    cases a.live <;> rfl

/-- `ptrAddInMem` succeeds with `specPtrAdd` for a live, in-bounds
provenance-backed pointer when `count * elemSize < isizeMaxBytes`. -/
theorem ptrAddInMem_inBounds_ok (m : MemoryState) {elemSize count : Nat}
    {aid : AllocId} (off : UInt64) (w : IntWidth) {a : Allocation}
    (hDelta : count * elemSize < isizeMaxBytes)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hInB : off.toNat + count * elemSize ≤ a.bytes.length) :
    ptrAddInMem m elemSize ⟨some aid, off, w⟩ count =
      .ok (specPtrAdd elemSize ⟨some aid, off, w⟩ count) := by
  unfold ptrAddInMem specPtrAdd
  dsimp only
  rw [nat_blt_true hDelta]
  rw [Bool.not_true, ite_bool_false rfl]
  rw [hFind]
  dsimp only
  rw [hLive, nat_ble_true hInB]
  rfl

/-- `ptrAddInMem` depends only on `m.allocations`. -/
theorem ptrAddInMem_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (elemSize : Nat) (p : PtrVal)
    (count : Nat) :
    ptrAddInMem m1 elemSize p count = ptrAddInMem m2 elemSize p count := by
  unfold ptrAddInMem
  rw [hEq]

/-! ## Trusted `CoreCallOp` Bridges (`ptrCast`, `ptrAdd`) -/

/-- `CoreCallOp.ptrCast` on thin raw pointers preserves address and provenance
whenever mutability matches and neither pointee is unsized. -/
theorem coreCall_ptrCast_thin (m : MemoryState)
    (reqMut argMut dstMut : Mutability) (argPt dstPt : MirTy) (p : PtrVal)
    (hArgMut : Mutability.beq reqMut argMut = true)
    (hDstMut : Mutability.beq reqMut dstMut = true)
    (hSizedArg : isUnsizedTy argPt = false)
    (hSizedDst : isUnsizedTy dstPt = false) :
    execCoreCallOp m (.ptrCast reqMut) [(.rawPtr argMut argPt, .ptr p)]
        (.rawPtr dstMut dstPt) =
      .ok (.ptr (specPtrCast p)) := by
  unfold execCoreCallOp specPtrCast
  dsimp only
  rw [hArgMut, hDstMut, hSizedDst]
  simp only [Bool.not_true, Bool.false_or]
  rw [ite_bool_false rfl]
  cases argPt with
  | slice _ | str => cases hSizedArg
  | _ =>
    rw [hSizedArg, ite_bool_false rfl]

/-- `CoreCallOp.ptrCast` on slice raw pointers (`*const [T]` / `*mut [T]`)
drops length metadata and preserves the data `PtrVal`. -/
theorem coreCall_ptrCast_slice_as_ptr (m : MemoryState)
    (reqMut argMut dstMut : Mutability) (elem dstPt : MirTy)
    (p : PtrVal) (len : UInt64)
    (hArgMut : Mutability.beq reqMut argMut = true)
    (hDstMut : Mutability.beq reqMut dstMut = true)
    (hSizedDst : isUnsizedTy dstPt = false) :
    execCoreCallOp m (.ptrCast reqMut)
        [(.rawPtr argMut (.slice elem), .slicePtr p len)]
        (.rawPtr dstMut dstPt) =
      .ok (.ptr (specPtrCast p)) := by
  unfold execCoreCallOp specPtrCast
  dsimp only
  rw [hArgMut, hDstMut, hSizedDst]
  rfl

/-- `CoreCallOp.ptrCast` fails closed with `.error .unsupported` on mismatched
argument or destination mutability. -/
theorem coreCall_ptrCast_mutMismatch_err (m : MemoryState)
    (reqMut argMut dstMut : Mutability) (argPt dstPt : MirTy) (argVal : Val)
    (hMis : Mutability.beq reqMut argMut = false ∨
      Mutability.beq reqMut dstMut = false) :
    execCoreCallOp m (.ptrCast reqMut) [(.rawPtr argMut argPt, argVal)]
        (.rawPtr dstMut dstPt) =
      .error .unsupported := by
  unfold execCoreCallOp
  dsimp only
  cases hMis with
  | inl h => rw [h]; rfl
  | inr h =>
    rw [h]
    cases Mutability.beq reqMut argMut <;> rfl

/-- `CoreCallOp.ptrAdd` delegates directly to `ptrAddInMem`. -/
theorem coreCall_ptrAdd_ok (m : MemoryState)
    (reqMut argMut dstMut : Mutability) (pointee argPt dstPt : MirTy)
    (p p' : PtrVal) (countSv : ScalarVal) (lay : LayoutData)
    (hArgMut : Mutability.beq reqMut argMut = true)
    (hPt : MirTy.beq pointee argPt = true)
    (hDst : MirTy.beq (.rawPtr dstMut dstPt) (.rawPtr reqMut pointee) = true)
    (hSized : isUnsizedTy pointee = false)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hAdd : ptrAddInMem m lay.size p countSv.bits.toNat = .ok p') :
    execCoreCallOp m (.ptrAdd reqMut pointee)
        [(.rawPtr argMut argPt, .ptr p), (.int .isize false, .scalar countSv)]
        (.rawPtr dstMut dstPt) =
      .ok (.ptr p') := by
  unfold execCoreCallOp
  dsimp only
  rw [hArgMut, hPt, hDst, hSized]
  simp only [Bool.not_true, Bool.false_or]
  rw [ite_bool_false rfl]
  rw [hLay]
  dsimp only
  rw [hAdd]

/-- `CoreCallOp.ptrAdd` propagates `ptrAddInMem` faults (`.undefined` on OOB,
dead allocation, missing provenance on nonzero delta, or overflow). -/
theorem coreCall_ptrAdd_err (m : MemoryState)
    (reqMut argMut dstMut : Mutability) (pointee argPt dstPt : MirTy)
    (p : PtrVal) (countSv : ScalarVal) (lay : LayoutData) (k : FaultKind)
    (hArgMut : Mutability.beq reqMut argMut = true)
    (hPt : MirTy.beq pointee argPt = true)
    (hDst : MirTy.beq (.rawPtr dstMut dstPt) (.rawPtr reqMut pointee) = true)
    (hSized : isUnsizedTy pointee = false)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hAdd : ptrAddInMem m lay.size p countSv.bits.toNat = .error k) :
    execCoreCallOp m (.ptrAdd reqMut pointee)
        [(.rawPtr argMut argPt, .ptr p), (.int .isize false, .scalar countSv)]
        (.rawPtr dstMut dstPt) =
      .error k := by
  unfold execCoreCallOp
  dsimp only
  rw [hArgMut, hPt, hDst, hSized]
  simp only [Bool.not_true, Bool.false_or]
  rw [ite_bool_false rfl]
  rw [hLay]
  dsimp only
  rw [hAdd]

/-- `CoreCallOp.ptrIsNull` on a provenance-free thin raw pointer agrees with
`specPtrIsNull`. -/
theorem coreCall_ptrIsNull_noProv (m : MemoryState)
    (reqMut argMut : Mutability) (pointee argPt : MirTy)
    (off : UInt64) (w : IntWidth)
    (hArgMut : Mutability.beq reqMut argMut = true)
    (hPt : MirTy.beq pointee argPt = true)
    (hSupp : isSupportedV2LocalTy (.rawPtr reqMut pointee) = true)
    (hSized : isUnsizedTy pointee = false)
    (hWidth : IntWidth.beq w .isize = true) :
    execCoreCallOp m (.ptrIsNull reqMut pointee)
        [(.rawPtr argMut argPt, .ptr ⟨none, off, w⟩)] .bool =
      .ok (.bool (specPtrIsNull ⟨none, off, w⟩)) := by
  unfold execCoreCallOp specPtrIsNull
  dsimp only
  rw [hArgMut, hPt, hSupp, show MirTy.beq .bool .bool = true from rfl]
  simp only [Bool.not_true, Bool.false_or]
  rw [ite_bool_false rfl]
  cases pointee with
  | slice _ | str => cases hSized
  | _ =>
    rw [hSized]
    dsimp only
    rw [hWidth]
    rfl

/-- `CoreCallOp.ptrIsNull` on a thin raw pointer carrying provenance in a known
allocation with an in-bounds or one-past-the-end offset returns
`.ok (.bool false)` (`specPtrIsNull`). -/
theorem coreCall_ptrIsNull_inBounds (m : MemoryState)
    (reqMut argMut : Mutability) (pointee argPt : MirTy)
    (aid : AllocId) (off : UInt64) (w : IntWidth) (a : Allocation)
    (hArgMut : Mutability.beq reqMut argMut = true)
    (hPt : MirTy.beq pointee argPt = true)
    (hSupp : isSupportedV2LocalTy (.rawPtr reqMut pointee) = true)
    (hSized : isUnsizedTy pointee = false)
    (hWidth : IntWidth.beq w .isize = true)
    (hFind : findAllocation aid m.allocations = some a)
    (hInB : off.toNat ≤ a.bytes.length) :
    execCoreCallOp m (.ptrIsNull reqMut pointee)
        [(.rawPtr argMut argPt, .ptr ⟨some aid, off, w⟩)] .bool =
      .ok (.bool (specPtrIsNull ⟨some aid, off, w⟩)) := by
  unfold execCoreCallOp specPtrIsNull
  dsimp only
  rw [hArgMut, hPt, hSupp, show MirTy.beq .bool .bool = true from rfl]
  simp only [Bool.not_true, Bool.false_or]
  rw [ite_bool_false rfl]
  cases pointee with
  | slice _ | str => cases hSized
  | _ =>
    rw [hSized]
    dsimp only
    rw [hWidth]
    simp only [Bool.not_true, ite_bool_false rfl]
    rw [hFind]
    dsimp only
    rw [nat_ble_true hInB]
    rfl

/-- `CoreCallOp.ptrIsNull` fails closed with `.error .unsupported` on an
out-of-bounds offset even when the allocation is known, since wrapping
arithmetic can alias address `0` at runtime. -/
theorem coreCall_ptrIsNull_oob_err (m : MemoryState)
    (reqMut argMut : Mutability) (pointee argPt : MirTy)
    (aid : AllocId) (off : UInt64) (w : IntWidth) (a : Allocation)
    (hArgMut : Mutability.beq reqMut argMut = true)
    (hPt : MirTy.beq pointee argPt = true)
    (hSupp : isSupportedV2LocalTy (.rawPtr reqMut pointee) = true)
    (hSized : isUnsizedTy pointee = false)
    (hWidth : IntWidth.beq w .isize = true)
    (hFind : findAllocation aid m.allocations = some a)
    (hOob : a.bytes.length < off.toNat) :
    execCoreCallOp m (.ptrIsNull reqMut pointee)
        [(.rawPtr argMut argPt, .ptr ⟨some aid, off, w⟩)] .bool =
      .error .unsupported := by
  unfold execCoreCallOp
  dsimp only
  rw [hArgMut, hPt, hSupp, show MirTy.beq .bool .bool = true from rfl]
  simp only [Bool.not_true, Bool.false_or]
  rw [ite_bool_false rfl]
  cases pointee with
  | slice _ | str => cases hSized
  | _ =>
    rw [hSized]
    dsimp only
    rw [hWidth]
    simp only [Bool.not_true, ite_bool_false rfl]
    rw [hFind]
    dsimp only
    rw [nat_ble_false hOob]
    rfl

/-! ## Raw-Pointer Profile v2 State & Return Helpers -/

private theorem isRodataAllocId_of_allocations_eq {cm : CallerMemory}
    {mem : MemoryState} (hEq : mem.allocations = cm.allocations)
    (aid : AllocId) :
    isRodataAllocId cm mem aid = false := by
  unfold isRodataAllocId
  rw [hEq]
  cases findAllocation aid cm.allocations <;> rfl

private theorem anyRodataAllocId_of_allocations_eq {cm : CallerMemory}
    {mem : MemoryState} (hEq : mem.allocations = cm.allocations) :
    ∀ ids : List AllocId, anyRodataAllocId cm mem ids = false
  | [] => rfl
  | aid :: rest => by
    unfold anyRodataAllocId
    rw [isRodataAllocId_of_allocations_eq hEq aid,
      anyRodataAllocId_of_allocations_eq hEq rest]
    rfl

private theorem hasEscapingRodataPtr_of_allocations_eq {cm : CallerMemory}
    {mem : MemoryState} (hEq : mem.allocations = cm.allocations)
    (ty : MirTy) (v : Val) :
    hasEscapingRodataPtr cm mem ty v = false :=
  anyRodataAllocId_of_allocations_eq hEq (ptrOrRefAllocIds ty v)

private theorem extractReturnMemoryV2_of_allocations_eq {cm : CallerMemory}
    {mem : MemoryState} (hCM : validCallerMemory cm = true)
    (hEq : mem.allocations = cm.allocations) (locals : List LocalSlot) :
    extractReturnMemoryV2 cm mem locals = cm := by
  have hSub : ∀ a, a ∈ mem.allocations → a.allocId ∈ allocIdsOf cm.allocations :=
    fun _ ha => mem_allocIdsOf (hEq ▸ ha)
  rw [extractReturnMemoryV2_of_sub locals hSub]
  cases mem with
  | mk nid allocs exp =>
    dsimp only at hEq
    subst hEq
    have hApp := extractCallerMemory_append (cm := cm) (n := nid) (exp := exp) [] hCM
    rw [List.append_nil] at hApp
    exact hApp

private noncomputable def ptrEntryMem (cm : CallerMemory) (body : Body)
    (args : List Val) : MemoryState :=
  entryMemoryForArgsV2 cm ((body.locals.drop 1).take body.argumentCount) args

private noncomputable def ptrState (cm : CallerMemory) (body : Body)
    (args : List Val) (blk stmt : Nat) (locs : List LocalSlot) : State :=
  stateV2 (frameV2 0 blk stmt locs) cm (ptrEntryMem cm body args)

private theorem ptrEntryMem_allocations_eq (cm : CallerMemory) (body : Body)
    (args : List Val) :
    (ptrEntryMem cm body args).allocations = cm.allocations :=
  entryMemoryForArgsV2_allocations_eq cm
    ((body.locals.drop 1).take body.argumentCount) args

mutual
  private theorem tyHasDynV2_false_of_isSupportedV2DataTy :
      ∀ (ty : MirTy), isSupportedV2DataTy ty = true → tyHasDynV2 ty = false
    | .array elem _, h => tyHasDynV2_false_of_isSupportedV2DataTy elem h
    | .struct_ _ fs, h => tyListHasDynV2_false_of_isSupportedV2DataTyList fs h
    | .adtEnum _ vs, h => tyListHasDynV2_false_of_isSupportedV2DataTyList vs h
    | .bool, _ | .int _ _, _ | .nonZero _ _, _ | .float _, _ | .simd _ _ _, _ | .char, _
    | .ordering, _ | .unit, _ | .never, _ | .enum _, _ => rfl
    | .tuple fs, h => by
      change (!isOverflowPairTy (.tuple fs) && isOverflowPairTy (.tuple fs)) = true at h
      cases hOv : isOverflowPairTy (.tuple fs) with
      | true => rw [hOv] at h; cases h
      | false => rw [hOv] at h; cases h
    | .vec _, h | .box _, h | .ref _ _, h | .rawPtr _ _, h
    | .slice _, h | .unsupported, h | .str, h | .rangeTo _, h | .rangeFrom _, h
    | .range _, h | .option _, h | .recAdt _ _, h | .recSelf _, h
    | .dynTrait _, h | .dynMetadata _, h | .fmtFormatter, h => by
      unfold isSupportedV2DataTy isOverflowPairTy isSupportedScalarOrUnitTy at h
      cases h

  private theorem tyListHasDynV2_false_of_isSupportedV2DataTyList :
      ∀ (ts : List MirTy), isSupportedV2DataTyList ts = true →
        tyListHasDynV2 ts = false
    | [], _ => rfl
    | t :: ts, h => by
      unfold isSupportedV2DataTyList at h
      have ht : isSupportedV2DataTy t = true := by
        cases h1 : isSupportedV2DataTy t with
        | true => rfl
        | false => rw [h1] at h; cases h
      have hts : isSupportedV2DataTyList ts = true := by
        rw [ht] at h; exact h
      unfold tyListHasDynV2
      rw [tyHasDynV2_false_of_isSupportedV2DataTy t ht,
          tyListHasDynV2_false_of_isSupportedV2DataTyList ts hts]
      rfl
end

private theorem tyHasDynV2_false_of_rawPtr_sized {m : Mutability} {pt : MirTy}
    (hSupp : isSupportedV2LocalTy (.rawPtr m pt) = true)
    (hSized : isUnsizedTy pt = false) :
    tyHasDynV2 (.rawPtr m pt) = false := by
  have hPt : isSupportedV2PointeeTy pt = true := by
    cases pt with
    | slice _ | str | dynTrait _ => cases hSized
    | _ => exact hSupp
  unfold isSupportedV2PointeeTy at hPt
  unfold tyHasDynV2
  cases h1 : isSizedNoRefV2Ty pt with
  | true => exact tyHasDynV2_false_of_isSizedNoRefV2Ty pt h1
  | false =>
    rw [h1] at hPt
    exact tyHasDynV2_false_of_isSupportedV2DataTy pt hPt

private theorem ptr_init_ok {body : Body} {args : List Val}
    {cm : CallerMemory} {locs : List LocalSlot}
    (hCM : validCallerMemory cm = true)
    (hNonEmpty : body.basicBlocks.isEmpty = false)
    (hArgLt : Nat.blt body.argumentCount body.locals.length = true)
    (hSto : storageAnnotationsInBounds body = true)
    (hDiscr : discriminantTypesValidV2 body = true)
    (hCast : castTypesValid body = true)
    (hAct : assertConditionTypesValid body = true)
    (hLocs : body.locals.all isSupportedV2LocalTy = true)
    (hArgs : checkArgsMatchV2 args
      ((body.locals.drop 1).take body.argumentCount) = true)
    (hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      ((body.locals.drop 1).take body.argumentCount) args = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm)
      ((body.locals.drop 1).take body.argumentCount) args) = true)
    (hNotExt : body.isExternal = false)
    (hInitLocs : initLocalsLoop body args 0 body.locals = locs)
    (hNoDyn : tyListHasDynV2 ((body.locals.drop 1).take body.argumentCount) =
      false := by rfl)
    (hVt : ((stdlibProg body).vtables.isEmpty && body.vtables.isEmpty) ||
      vtableDescListBeq body.vtables (stdlibProg body).vtables = true := by rfl) :
    initStateV2 (stdlibProg body) { args := args, callerMem := cm } =
      .ok (ptrState cm body args 0 0 locs) := by
  have h := initStateV2_ok_of (p := stdlibProg body)
    (q := { args := args, callerMem := cm }) (body := body)
    rfl rfl hCM rfl hNonEmpty hArgLt hSto hDiscr hCast hAct hLocs
    hArgs hRefs hDisj hNotExt hNoDyn hVt
  rw [hInitLocs] at h
  exact h

private theorem ptr_return_ok {body : Body} {bb : BasicBlock}
    {b i : Nat} {l : List LocalSlot} {args : List Val}
    {cm : CallerMemory} {retTy : MirTy} {retVal : Val}
    (hCM : validCallerMemory cm = true)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? l 0 =
      some (.immediate (some retVal)))
    (hStay : refsStayInCallerMem cm retTy retVal = true)
    (hValid : refsValidInMem (ptrEntryMem cm body args) retTy retVal = true)
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpans (ptrEntryMem cm body args) retTy retVal) = true)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalStepV2 (stdlibProg body) (ptrState cm body args b i l) =
      .done (.returned ⟨retVal, cm⟩) := by
  have hAllocs := ptrEntryMem_allocations_eq cm body args
  have hNoRodata := hasEscapingRodataPtr_of_allocations_eq hAllocs retTy retVal
  have hRet := evalStepV2_return_ok_of_noRodata (p := stdlibProg body)
    (body := body) (defId := 0) (b := b) (i := i)
    (m := ptrEntryMem cm body args) rfl hBB hStmt hEnd hTerm
    hCleanup hRetTy hRetSlot hNoRodata hStay hValid hDisj hNoDyn
  rw [extractReturnMemoryV2_of_allocations_eq hCM hAllocs l] at hRet
  exact hRet

/-! ## Pure-MIR Pointer Models (Zero `CoreCallOp`) -/

/-- Pure-MIR `Body` for thin raw-pointer casting (`ptr as *const/*mut U`) via
`CastKind.ptrToPtr`. Locals: `_0 : *<dstMut> dstPt`, `_1 : *<srcMut> srcPt`. -/
@[expose] noncomputable def ptrCastThinBody (srcMut dstMut : Mutability)
    (srcPt dstPt : MirTy) : Body :=
  { identity := "anneal::stdlib_model::ptr::cast_thin"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.rawPtr dstMut dstPt, .rawPtr srcMut srcPt]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩
            (.cast .ptrToPtr (.copy ⟨1, []⟩) (.rawPtr dstMut dstPt))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `<*[E]>::as_ptr` / `<*mut [E]>::as_mut_ptr`
(`ptr as *const/*mut U`), dropping slice length metadata via
`CastKind.ptrToPtr`. Locals: `_0 : *<dstMut> dstPt`, `_1 : *<srcMut> [elem]`. -/
@[expose] noncomputable def ptrSliceAsPtrBody (srcMut dstMut : Mutability)
    (elem dstPt : MirTy) : Body :=
  { identity := "anneal::stdlib_model::ptr::slice_as_ptr"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.rawPtr dstMut dstPt, .rawPtr srcMut (.slice elem)]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩
            (.cast .ptrToPtr (.copy ⟨1, []⟩) (.rawPtr dstMut dstPt))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `<*[E]>::len` via `UnOp.ptrMetadata` (without
dereferencing the pointer). Locals: `_0 : usize`, `_1 : *<ptrMut> [elem]`. -/
@[expose] noncomputable def ptrSliceLenBody (ptrMut : Mutability)
    (elem : MirTy) : Body :=
  { identity := "anneal::stdlib_model::ptr::slice_len"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .isize false, .rawPtr ptrMut (.slice elem)]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.unaryOp .ptrMetadata (.copy ⟨1, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` modeling `core::ptr::without_provenance` via
`CastKind.intToPtr` (note: in Rust source, `addr as *const/*mut T` lowers to
`CastKind::PointerWithExposedProvenance`, which coincides with
`without_provenance` here only because Anneal's trusted `CastKind.intToPtr`
semantics produces provenance-free pointers with `allocId = none`).
Locals: `_0 : *<ptrMut> pt`, `_1 : usize`. -/
@[expose] noncomputable def ptrWithoutProvenanceBody (ptrMut : Mutability)
    (pt : MirTy) : Body :=
  { identity := "anneal::stdlib_model::ptr::without_provenance"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.rawPtr ptrMut pt, .int .isize false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩
            (.cast .intToPtr (.copy ⟨1, []⟩) (.rawPtr ptrMut pt))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `core::ptr::null` / `core::ptr::null_mut`
(`0usize as *const/*mut T`) via `CastKind.intToPtr`.
Locals: `_0 : *<ptrMut> pt`. -/
@[expose] noncomputable def ptrNullBody (ptrMut : Mutability) (pt : MirTy) :
    Body :=
  { identity := "anneal::stdlib_model::ptr::null"
    argumentCount := 0
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.rawPtr ptrMut pt]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩
            (.cast .intToPtr (.constant ⟨.int .isize false, .scalar 0⟩)
              (.rawPtr ptrMut pt))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `<*const/*mut T>::offset` via `BinOp.offset`.
Locals: `_0 : *<ptrMut> pt`, `_1 : *<ptrMut> pt`, `_2 : isize`. -/
@[expose] noncomputable def ptrOffsetBody (ptrMut : Mutability) (pt : MirTy) :
    Body :=
  { identity := "anneal::stdlib_model::ptr::offset"
    argumentCount := 2
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [.rawPtr ptrMut pt, .rawPtr ptrMut pt, .int .isize true]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩
            (.binaryOp .offset (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-! ## Operational Execution Proofs (Profile v2) -/

private theorem mutability_const_to_mut_false {srcMut dstMut : Mutability}
    {srcPt : MirTy}
    (hNoEsc : !(Mutability.beq srcMut .shared && Mutability.beq dstMut .mut) = true) :
    (isConstRawPtrTy (.rawPtr srcMut srcPt) && Mutability.beq dstMut .mut) = false := by
  cases srcMut with
  | «mut» => cases dstMut <;> rfl
  | shared =>
    cases dstMut with
    | shared => rfl
    | «mut» => cases hNoEsc

/-- Thin pointer cast `ptr as *<dstMut> dstPt` succeeds whenever not escalating
`*const` to `*mut`, preserving `PtrVal` unchanged (`specPtrCast`). -/
private theorem mirTy_beq_fmtFormatter_false_of_rawPtr_supp {m : Mutability}
    {pt : MirTy} (hSupp : isSupportedV2LocalTy (.rawPtr m pt) = true) :
    MirTy.beq pt .fmtFormatter = false := by
  cases pt <;> first | rfl | cases hSupp

theorem ptrCastThin_exec (cm : CallerMemory) (srcMut dstMut : Mutability)
    (srcPt dstPt : MirTy) (p : PtrVal)
    (hCM : validCallerMemory cm = true)
    (hSrcSupp : isSupportedV2LocalTy (.rawPtr srcMut srcPt) = true)
    (hDstSupp : isSupportedV2LocalTy (.rawPtr dstMut dstPt) = true)
    (hSrcSized : isUnsizedTy srcPt = false)
    (hDstSized : isUnsizedTy dstPt = false)
    (hNoEsc : !(Mutability.beq srcMut .shared && Mutability.beq dstMut .mut) = true)
    (hChk : checkValV2 (.ptr p) (.rawPtr srcMut srcPt) = true) :
    PureStdlibResultV2 (ptrCastThinBody srcMut dstMut srcPt dstPt)
      { args := [.ptr p], callerMem := cm } (.ptr (specPtrCast p)) := by
  let b := ptrCastThinBody srcMut dstMut srcPt dstPt
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy (.rawPtr dstMut dstPt) &&
      (isSupportedV2LocalTy (.rawPtr srcMut srcPt) && true) = true
    rw [hDstSupp, hSrcSupp]
    rfl
  have hArgs : checkArgsMatchV2 [.ptr p]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.ptr p) (.rawPtr srcMut srcPt) && true = true
    rw [hChk]
    rfl
  have hInit := ptr_init_ok (body := b) hCM rfl rfl rfl rfl rfl rfl hLocs hArgs
    rfl rfl rfl rfl
    (by change (tyHasDynV2 (.rawPtr srcMut srcPt) || false) = false
        rw [tyHasDynV2_false_of_rawPtr_sized hSrcSupp hSrcSized]; rfl)
  have hSrcTyRefl : MirTy.beq (.rawPtr srcMut srcPt) (.rawPtr srcMut srcPt) = true :=
    mirTy_beq_refl _
  have hDstTyRefl : MirTy.beq (.rawPtr dstMut dstPt) (.rawPtr dstMut dstPt) = true :=
    mirTy_beq_refl _
  have hDstNot : (!MirTy.beq (.rawPtr dstMut dstPt) (.rawPtr dstMut dstPt)) = false := by
    rw [hDstTyRefl]; rfl
  have hSrcNot : (!isSupportedV2LocalTy (.rawPtr srcMut srcPt)) = false := by
    rw [hSrcSupp]; rfl
  have hWidth : IntWidth.beq p.width .isize = true := by
    unfold checkValV2 at hChk
    rw [mirTy_beq_fmtFormatter_false_of_rawPtr_supp hSrcSupp, hSrcSized] at hChk
    cases hW : IntWidth.beq p.width .isize with
    | true => rfl
    | false => rw [hW] at hChk; cases hChk
  have hChkOut : checkValV2 (.ptr p) (.rawPtr dstMut dstPt) = true := by
    unfold checkValV2
    rw [mirTy_beq_fmtFormatter_false_of_rawPtr_supp hDstSupp, hDstSized, hWidth]
    rfl
  have hRv : evalRvalueV2 b.locals [.immediate none, .immediate (some (.ptr p))]
      (ptrEntryMem cm b [.ptr p]) (.rawPtr dstMut dstPt)
      (.cast .ptrToPtr (.copy ⟨1, []⟩) (.rawPtr dstMut dstPt)) =
      .ok (.ptr p, [.immediate none, .immediate (some (.ptr p))],
        ptrEntryMem cm b [.ptr p]) := by
    have hOp : evalOperandToSlotV2 b.locals [.immediate none, .immediate (some (.ptr p))]
        (ptrEntryMem cm b [.ptr p]) (.copy ⟨1, []⟩) =
        .ok (.rawPtr srcMut srcPt, some (.ptr p),
          [.immediate none, .immediate (some (.ptr p))],
          ptrEntryMem cm b [.ptr p]) := by
      unfold evalOperandToSlotV2 readPlaceV2
      dsimp only [b, ptrCastThinBody, Trusted.MirSemantics.getElem?]
      rw [hSrcNot]
      rfl
    have hCast : evalPtrToPtrCastV2 (.rawPtr srcMut srcPt) (.ptr p)
        (.rawPtr dstMut dstPt) = .ok (.ptr p) := by
      unfold evalPtrToPtrCastV2
      dsimp only
      rw [mutability_const_to_mut_false hNoEsc, ite_bool_false rfl]
      rw [hSrcSized, hDstSized]
      rfl
    unfold evalRvalueV2
    dsimp only
    rw [hDstNot, ite_bool_false rfl, hOp]
    dsimp only
    rw [hCast]
  have hWr : writePlaceDestV2 [.immediate none, .immediate (some (.ptr p))]
      (ptrEntryMem cm b [.ptr p]) (.local 0) (.rawPtr dstMut dstPt) (.ptr p) =
      .ok ([.immediate (some (.ptr p)), .immediate (some (.ptr p))],
        ptrEntryMem cm b [.ptr p]) :=
    stdlib_writePlaceDestV2_local_imm hChkOut rfl rfl
  have hStep0 := evalStepV2_assign_local (p := stdlibProg b) (body := b)
    (defId := 0) (b := 0) (i := 0) (cm := cm)
    (m := ptrEntryMem cm b [.ptr p]) rfl rfl rfl rfl hRv hWr rfl
  have hStep1 := ptr_return_ok (body := b) (b := 0) (i := 1)
    (l := [.immediate (some (.ptr p)), .immediate (some (.ptr p))])
    (args := [.ptr p]) (retTy := .rawPtr dstMut dstPt) (retVal := .ptr p)
    hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (tyHasDynV2_false_of_rawPtr_sized hDstSupp hDstSized)
  exact pureStdlibResultV2_of_runs hInit (runsV2_step hStep0 (runsV2_done hStep1 rfl))

/-- Negative soundness: `ptrCastThinBody .shared .mut` (`*const T as *mut U`)
never produces a return outcome (`evalPtrToPtrCastV2` rejects mutability
escalation `.error .unsupported`). -/
theorem ptrCastThin_constToMut_no_ret (cm : CallerMemory) (srcPt dstPt : MirTy)
    (p : PtrVal) (ret : Val)
    (hCM : validCallerMemory cm = true)
    (hSrcSupp : isSupportedV2LocalTy (.rawPtr .shared srcPt) = true)
    (hDstSupp : isSupportedV2LocalTy (.rawPtr .mut dstPt) = true)
    (hChk : checkValV2 (.ptr p) (.rawPtr .shared srcPt) = true) :
    ¬ PureStdlibResultV2 (ptrCastThinBody .shared .mut srcPt dstPt)
        { args := [.ptr p], callerMem := cm } ret := by
  intro ⟨hWf, _, _⟩
  let b := ptrCastThinBody .shared .mut srcPt dstPt
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy (.rawPtr .mut dstPt) &&
      (isSupportedV2LocalTy (.rawPtr .shared srcPt) && true) = true
    rw [hDstSupp, hSrcSupp]
    rfl
  have hArgs : checkArgsMatchV2 [.ptr p]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.ptr p) (.rawPtr .shared srcPt) && true = true
    rw [hChk]
    rfl
  have hSrcSized : isUnsizedTy srcPt = false := by
    cases hU : isUnsizedTy srcPt with
    | false => rfl
    | true =>
      unfold checkValV2 at hChk
      rw [mirTy_beq_fmtFormatter_false_of_rawPtr_supp hSrcSupp, hU] at hChk
      cases hChk
  have hInit := ptr_init_ok (body := b)
    (locs := [.immediate none, .immediate (some (.ptr p))])
    hCM rfl rfl rfl rfl rfl rfl hLocs hArgs rfl rfl rfl rfl
    (by change (tyHasDynV2 (.rawPtr .shared srcPt) || false) = false
        rw [tyHasDynV2_false_of_rawPtr_sized hSrcSupp hSrcSized]; rfl)
  have hDstNot : (!MirTy.beq (.rawPtr .mut dstPt) (.rawPtr .mut dstPt)) = false := by
    rw [mirTy_beq_refl (.rawPtr .mut dstPt)]; rfl
  have hSrcNot : (!isSupportedV2LocalTy (.rawPtr .shared srcPt)) = false := by
    rw [hSrcSupp]; rfl
  have hOp : evalOperandToSlotV2 b.locals [.immediate none, .immediate (some (.ptr p))]
      (ptrEntryMem cm b [.ptr p]) (.copy ⟨1, []⟩) =
      .ok (.rawPtr .shared srcPt, some (.ptr p),
        [.immediate none, .immediate (some (.ptr p))],
        ptrEntryMem cm b [.ptr p]) := by
    unfold evalOperandToSlotV2 readPlaceV2
    dsimp only [b, ptrCastThinBody, Trusted.MirSemantics.getElem?]
    rw [hSrcNot]
    rfl
  have hStTy : placeStaticTyV2 b.locals ⟨0, []⟩ = some (.rawPtr .mut dstPt) := rfl
  have hRes0 : resolvePlaceDestV2 b.locals
      [.immediate none, .immediate (some (.ptr p))]
      (ptrEntryMem cm b [.ptr p]) ⟨0, []⟩ (.rawPtr .mut dstPt) = .ok (.local 0) :=
    rfl
  have hFault : evalStepV2 (stdlibProg b) (ptrState cm b [.ptr p] 0 0
      [.immediate none, .immediate (some (.ptr p))]) = .fault .unsupported := by
    change evalStepV2 (stdlibProg b) (stateV2 (frameV2 0 0 0
        [.immediate none, .immediate (some (.ptr p))]) cm
      (ptrEntryMem cm b [.ptr p])) = .fault .unsupported
    rw [evalStepV2_stmt (p := stdlibProg b) (body := b) (defId := 0) rfl rfl rfl]
    unfold evalStatementV2 evalRvalueV2
    dsimp only [stdlibProg, stdlibProgWith, frameV2]
    rw [hStTy]
    dsimp only
    rw [hRes0]
    dsimp only
    rw [hDstNot, ite_bool_false rfl, hOp]
    rfl
  have hReaches : ReachesResultV2 (stdlibProg b) { args := [.ptr p], callerMem := cm }
      (.fault .unsupported) := by
    unfold ReachesResultV2
    rw [hInit]
    have hNoFmt : programHasNoFmtWriteStr (stdlibProg b) = true := rfl
    exact ⟨_, .refl _, ⟨0, validChoiceV2_zero _ _,
      by rw [evalStepV2Choice_eq_of_noFmt hNoFmt, hFault]⟩⟩
  exact hWf.2 .unsupported hReaches

/-- Wide-to-thin slice pointer cast (`<*[elem]>::as_ptr` / `as_mut_ptr`)
succeeds when not escalating `*const` to `*mut` and `dstPt` is sized. -/
theorem ptrSliceAsPtr_exec (cm : CallerMemory) (srcMut dstMut : Mutability)
    (elem dstPt : MirTy) (p : PtrVal) (len : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hDstSupp : isSupportedV2LocalTy (.rawPtr dstMut dstPt) = true)
    (hDstSized : isUnsizedTy dstPt = false)
    (hNoEsc : !(Mutability.beq srcMut .shared && Mutability.beq dstMut .mut) = true)
    (hWidth : IntWidth.beq p.width .isize = true) :
    PureStdlibResultV2 (ptrSliceAsPtrBody srcMut dstMut elem dstPt)
      { args := [.slicePtr p len], callerMem := cm } (.ptr (specPtrCast p)) := by
  let b := ptrSliceAsPtrBody srcMut dstMut elem dstPt
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy (.rawPtr dstMut dstPt) &&
      ((isSizedNoRefV2Ty elem || isSupportedV2DataTy elem) && true) = true
    rw [hDstSupp, hElem]
    rfl
  have hArgs : checkArgsMatchV2 [.slicePtr p len]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change IntWidth.beq p.width .isize && true = true
    rw [hWidth]
    rfl
  have hInit := ptr_init_ok (body := b) hCM rfl rfl rfl rfl rfl rfl hLocs hArgs
    rfl rfl rfl rfl
    (by change (tyHasDynV2 elem || false) = false
        rw [tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem]; rfl)
  have hDstNot : (!MirTy.beq (.rawPtr dstMut dstPt) (.rawPtr dstMut dstPt)) = false := by
    rw [mirTy_beq_refl (.rawPtr dstMut dstPt)]; rfl
  have hSrcNot : (!isSupportedV2LocalTy (.rawPtr srcMut (.slice elem))) = false := by
    change (!(isSizedNoRefV2Ty elem || isSupportedV2DataTy elem)) = false
    rw [hElem]
    rfl
  have hChkOut : checkValV2 (.ptr p) (.rawPtr dstMut dstPt) = true := by
    unfold checkValV2
    rw [mirTy_beq_fmtFormatter_false_of_rawPtr_supp hDstSupp, hDstSized, hWidth]
    rfl
  have hRv : evalRvalueV2 b.locals [.immediate none, .immediate (some (.slicePtr p len))]
      (ptrEntryMem cm b [.slicePtr p len]) (.rawPtr dstMut dstPt)
      (.cast .ptrToPtr (.copy ⟨1, []⟩) (.rawPtr dstMut dstPt)) =
      .ok (.ptr p, [.immediate none, .immediate (some (.slicePtr p len))],
        ptrEntryMem cm b [.slicePtr p len]) := by
    have hOp : evalOperandToSlotV2 b.locals
        [.immediate none, .immediate (some (.slicePtr p len))]
        (ptrEntryMem cm b [.slicePtr p len]) (.copy ⟨1, []⟩) =
        .ok (.rawPtr srcMut (.slice elem), some (.slicePtr p len),
          [.immediate none, .immediate (some (.slicePtr p len))],
          ptrEntryMem cm b [.slicePtr p len]) := by
      unfold evalOperandToSlotV2 readPlaceV2
      dsimp only [b, ptrSliceAsPtrBody, Trusted.MirSemantics.getElem?]
      rw [hSrcNot]
      rfl
    have hCast : evalPtrToPtrCastV2 (.rawPtr srcMut (.slice elem)) (.slicePtr p len)
        (.rawPtr dstMut dstPt) = .ok (.ptr p) := by
      unfold evalPtrToPtrCastV2
      dsimp only
      rw [mutability_const_to_mut_false hNoEsc, ite_bool_false rfl]
      cases dstPt with
      | slice _ | str | dynTrait _ => cases hDstSized
      | _ =>
        exact rfl
    unfold evalRvalueV2
    dsimp only
    rw [hDstNot, ite_bool_false rfl, hOp]
    dsimp only
    rw [hCast]
  have hWr : writePlaceDestV2 [.immediate none, .immediate (some (.slicePtr p len))]
      (ptrEntryMem cm b [.slicePtr p len]) (.local 0) (.rawPtr dstMut dstPt) (.ptr p) =
      .ok ([.immediate (some (.ptr p)), .immediate (some (.slicePtr p len))],
        ptrEntryMem cm b [.slicePtr p len]) :=
    stdlib_writePlaceDestV2_local_imm hChkOut rfl rfl
  have hStep0 := evalStepV2_assign_local (p := stdlibProg b) (body := b)
    (defId := 0) (b := 0) (i := 0) (cm := cm)
    (m := ptrEntryMem cm b [.slicePtr p len]) rfl rfl rfl rfl hRv hWr rfl
  have hStep1 := ptr_return_ok (body := b) (b := 0) (i := 1)
    (l := [.immediate (some (.ptr p)), .immediate (some (.slicePtr p len))])
    (args := [.slicePtr p len]) (retTy := .rawPtr dstMut dstPt) (retVal := .ptr p)
    hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (tyHasDynV2_false_of_rawPtr_sized hDstSupp hDstSized)
  exact pureStdlibResultV2_of_runs hInit (runsV2_step hStep0 (runsV2_done hStep1 rfl))

/-- `<*[E]>::len` executes `UnOp.ptrMetadata` without dereferencing and
returns `len.toNat : usize`. -/
theorem ptrSliceLen_exec (cm : CallerMemory) (ptrMut : Mutability)
    (elem : MirTy) (p : PtrVal) (len : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hWidth : IntWidth.beq p.width .isize = true) :
    PureStdlibResultV2 (ptrSliceLenBody ptrMut elem)
      { args := [.slicePtr p len], callerMem := cm }
      (.scalar (mkUint .isize len.toNat)) := by
  let b := ptrSliceLenBody ptrMut elem
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change true && ((isSizedNoRefV2Ty elem || isSupportedV2DataTy elem) && true) = true
    rw [hElem]
    rfl
  have hArgs : checkArgsMatchV2 [.slicePtr p len]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change IntWidth.beq p.width .isize && true = true
    rw [hWidth]
    rfl
  have hInit := ptr_init_ok (body := b) hCM rfl rfl rfl rfl rfl rfl hLocs hArgs
    rfl rfl rfl rfl
    (by change (tyHasDynV2 elem || false) = false
        rw [tyHasDynV2_false_of_isSizedNoRefV2Ty elem hElem]; rfl)
  have hSrcNot : (!isSupportedV2LocalTy (.rawPtr ptrMut (.slice elem))) = false := by
    change (!(isSizedNoRefV2Ty elem || isSupportedV2DataTy elem)) = false
    rw [hElem]
    rfl
  have hRv : evalRvalueV2 b.locals [.immediate none, .immediate (some (.slicePtr p len))]
      (ptrEntryMem cm b [.slicePtr p len]) (.int .isize false)
      (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)) =
      .ok (.scalar (mkUint .isize len.toNat),
        [.immediate none, .immediate (some (.slicePtr p len))],
        ptrEntryMem cm b [.slicePtr p len]) := by
    have hOp : evalOperandToSlotV2 b.locals
        [.immediate none, .immediate (some (.slicePtr p len))]
        (ptrEntryMem cm b [.slicePtr p len]) (.copy ⟨1, []⟩) =
        .ok (.rawPtr ptrMut (.slice elem), some (.slicePtr p len),
          [.immediate none, .immediate (some (.slicePtr p len))],
          ptrEntryMem cm b [.slicePtr p len]) := by
      unfold evalOperandToSlotV2 readPlaceV2
      dsimp only [b, ptrSliceLenBody, Trusted.MirSemantics.getElem?]
      rw [hSrcNot]
      rfl
    unfold evalRvalueV2
    dsimp only
    rw [hOp]
    rfl
  have hWr : writePlaceDestV2 [.immediate none, .immediate (some (.slicePtr p len))]
      (ptrEntryMem cm b [.slicePtr p len]) (.local 0) (.int .isize false)
      (.scalar (mkUint .isize len.toNat)) =
      .ok ([.immediate (some (.scalar (mkUint .isize len.toNat))),
          .immediate (some (.slicePtr p len))],
        ptrEntryMem cm b [.slicePtr p len]) :=
    stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat) rfl rfl
  have hStep0 := evalStepV2_assign_local (p := stdlibProg b) (body := b)
    (defId := 0) (b := 0) (i := 0) (cm := cm)
    (m := ptrEntryMem cm b [.slicePtr p len]) rfl rfl rfl rfl hRv hWr rfl
  have hStep1 := ptr_return_ok (body := b) (b := 0) (i := 1)
    (l := [.immediate (some (.scalar (mkUint .isize len.toNat))),
      .immediate (some (.slicePtr p len))])
    (args := [.slicePtr p len]) (retTy := .int .isize false)
    (retVal := .scalar (mkUint .isize len.toNat))
    hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact pureStdlibResultV2_of_runs hInit (runsV2_step hStep0 (runsV2_done hStep1 rfl))

/-- `core::ptr::without_provenance` (`addr as *<ptrMut> pt`) produces
`specPtrWithoutProvenance (uintVal addrSv)` for any well-formed `addrSv : usize`
and sized supported pointee `pt`. -/
theorem ptrWithoutProvenance_exec (cm : CallerMemory) (ptrMut : Mutability)
    (pt : MirTy) (addrSv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hPtSupp : isSupportedV2LocalTy (.rawPtr ptrMut pt) = true)
    (hPtSized : isUnsizedTy pt = false)
    (hChk : checkValV2 (.scalar addrSv) (.int .isize false) = true) :
    PureStdlibResultV2 (ptrWithoutProvenanceBody ptrMut pt)
      { args := [.scalar addrSv], callerMem := cm }
      (.ptr (specPtrWithoutProvenance (uintVal addrSv))) := by
  let b := ptrWithoutProvenanceBody ptrMut pt
  let outPtr := specPtrWithoutProvenance (uintVal addrSv)
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy (.rawPtr ptrMut pt) && true = true
    rw [hPtSupp]
    rfl
  have hArgs : checkArgsMatchV2 [.scalar addrSv]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.scalar addrSv) (.int .isize false) && true = true
    rw [hChk]
    rfl
  have hInit := ptr_init_ok (body := b) hCM rfl rfl rfl rfl rfl rfl hLocs hArgs
    rfl rfl rfl rfl
  let ⟨hW, hS, hWf⟩ := checkVal_uint_elim hChk
  have hTrunc : truncateBits .isize addrSv.bits = addrSv.bits := by
    have h1 := hWf
    unfold ScalarVal.wf at h1
    rw [hW] at h1
    exact eq_of_beq h1
  have hBitsToNat : addrSv.bits.toNat = uintVal addrSv := by
    unfold uintVal
    rw [hW, hTrunc]
  have hDstNot : (!MirTy.beq (.rawPtr ptrMut pt) (.rawPtr ptrMut pt)) = false := by
    rw [mirTy_beq_refl (.rawPtr ptrMut pt)]; rfl
  have hChkOut : checkValV2 (.ptr outPtr) (.rawPtr ptrMut pt) = true := by
    unfold checkValV2 outPtr specPtrWithoutProvenance
    rw [mirTy_beq_fmtFormatter_false_of_rawPtr_supp hPtSupp, hPtSized]
    rfl
  have hRv : evalRvalueV2 b.locals [.immediate none, .immediate (some (.scalar addrSv))]
      (ptrEntryMem cm b [.scalar addrSv]) (.rawPtr ptrMut pt)
      (.cast .intToPtr (.copy ⟨1, []⟩) (.rawPtr ptrMut pt)) =
      .ok (.ptr outPtr, [.immediate none, .immediate (some (.scalar addrSv))],
        ptrEntryMem cm b [.scalar addrSv]) := by
    have hOp : evalOperandToSlotV2 b.locals
        [.immediate none, .immediate (some (.scalar addrSv))]
        (ptrEntryMem cm b [.scalar addrSv]) (.copy ⟨1, []⟩) =
        .ok (.int .isize false, some (.scalar addrSv),
          [.immediate none, .immediate (some (.scalar addrSv))],
          ptrEntryMem cm b [.scalar addrSv]) := by
      unfold evalOperandToSlotV2 readPlaceV2
      dsimp only [b, ptrWithoutProvenanceBody, Trusted.MirSemantics.getElem?]
      rfl
    unfold evalRvalueV2
    dsimp only
    rw [hDstNot, ite_bool_false rfl, hPtSized, ite_bool_false rfl, hOp]
    dsimp only
    rw [hBitsToNat]
    rfl
  have hWr : writePlaceDestV2 [.immediate none, .immediate (some (.scalar addrSv))]
      (ptrEntryMem cm b [.scalar addrSv]) (.local 0) (.rawPtr ptrMut pt)
      (.ptr outPtr) =
      .ok ([.immediate (some (.ptr outPtr)), .immediate (some (.scalar addrSv))],
        ptrEntryMem cm b [.scalar addrSv]) :=
    stdlib_writePlaceDestV2_local_imm hChkOut rfl rfl
  have hStep0 := evalStepV2_assign_local (p := stdlibProg b) (body := b)
    (defId := 0) (b := 0) (i := 0) (cm := cm)
    (m := ptrEntryMem cm b [.scalar addrSv]) rfl rfl rfl rfl hRv hWr rfl
  have hStep1 := ptr_return_ok (body := b) (b := 0) (i := 1)
    (l := [.immediate (some (.ptr outPtr)), .immediate (some (.scalar addrSv))])
    (args := [.scalar addrSv]) (retTy := .rawPtr ptrMut pt) (retVal := .ptr outPtr)
    hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (tyHasDynV2_false_of_rawPtr_sized hPtSupp hPtSized)
  exact pureStdlibResultV2_of_runs hInit (runsV2_step hStep0 (runsV2_done hStep1 rfl))

/-- `core::ptr::null` / `core::ptr::null_mut` produces
`specPtrWithoutProvenance 0` with `specPtrIsNull = true`. -/
theorem ptrNull_exec (cm : CallerMemory) (ptrMut : Mutability) (pt : MirTy)
    (hCM : validCallerMemory cm = true)
    (hPtSupp : isSupportedV2LocalTy (.rawPtr ptrMut pt) = true)
    (hPtSized : isUnsizedTy pt = false) :
    PureStdlibResultV2 (ptrNullBody ptrMut pt)
      { args := [], callerMem := cm } (.ptr (specPtrWithoutProvenance 0)) := by
  let b := ptrNullBody ptrMut pt
  let outPtr := specPtrWithoutProvenance 0
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy (.rawPtr ptrMut pt) && true = true
    rw [hPtSupp]
    rfl
  have hInit : initStateV2 (stdlibProg b) { args := [], callerMem := cm } =
      .ok (ptrState cm b [] 0 0 [.immediate none]) :=
    ptr_init_ok (body := b) (locs := [.immediate none])
      hCM rfl rfl rfl rfl rfl rfl hLocs rfl rfl rfl rfl rfl
  have hDstNot : (!MirTy.beq (.rawPtr ptrMut pt) (.rawPtr ptrMut pt)) = false := by
    rw [mirTy_beq_refl (.rawPtr ptrMut pt)]; rfl
  have hTr0 : truncateBits .isize 0 = 0 :=
    stdlib_truncateBits_ofNat_of_lt (uintMod_pos .isize)
  have hBne0 : (truncateBits .isize 0 != 0) = false := by
    rw [hTr0]; unfold bne; rw [beq_self_eq_true]; rfl
  have hOp0 : evalOperandToSlotV2 b.locals [.immediate none]
      (ptrEntryMem cm b []) (.constant ⟨.int .isize false, .scalar 0⟩) =
      .ok (.int .isize false,
        some (.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩),
        [.immediate none], ptrEntryMem cm b []) := by
    unfold evalOperandToSlotV2 evalConstLit
    dsimp only
    rw [hBne0, hTr0]
    rfl
  have hChkOut : checkValV2 (.ptr outPtr) (.rawPtr ptrMut pt) = true := by
    unfold checkValV2 outPtr specPtrWithoutProvenance
    rw [mirTy_beq_fmtFormatter_false_of_rawPtr_supp hPtSupp, hPtSized]
    rfl
  have hRv : evalRvalueV2 b.locals [.immediate none] (ptrEntryMem cm b [])
      (.rawPtr ptrMut pt)
      (.cast .intToPtr (.constant ⟨.int .isize false, .scalar 0⟩)
        (.rawPtr ptrMut pt)) =
      .ok (.ptr outPtr, [.immediate none], ptrEntryMem cm b []) := by
    unfold evalRvalueV2
    dsimp only
    rw [hDstNot, ite_bool_false rfl, hPtSized, ite_bool_false rfl, hOp0]
    rfl
  have hWr : writePlaceDestV2 [.immediate none] (ptrEntryMem cm b [])
      (.local 0) (.rawPtr ptrMut pt) (.ptr outPtr) =
      .ok ([.immediate (some (.ptr outPtr))], ptrEntryMem cm b []) :=
    stdlib_writePlaceDestV2_local_imm hChkOut rfl rfl
  have hStep0 := evalStepV2_assign_local (p := stdlibProg b) (body := b)
    (defId := 0) (b := 0) (i := 0) (cm := cm)
    (m := ptrEntryMem cm b []) rfl rfl rfl rfl hRv hWr rfl
  have hStep1 := ptr_return_ok (body := b) (b := 0) (i := 1)
    (l := [.immediate (some (.ptr outPtr))]) (args := [])
    (retTy := .rawPtr ptrMut pt) (retVal := .ptr outPtr)
    hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (tyHasDynV2_false_of_rawPtr_sized hPtSupp hPtSized)
  exact pureStdlibResultV2_of_runs hInit (runsV2_step hStep0 (runsV2_done hStep1 rfl))

/-- Non-negative `<*<ptrMut> pt>::offset` (`count : isize` with
`decodeScalar countSv = .ofNat n`) evaluates `ptrAddInMem` and returns
`.ptr p'` with unchanged caller memory. -/
theorem ptrOffset_nonneg_exec (cm : CallerMemory) (ptrMut : Mutability)
    (pt : MirTy) (p p' : PtrVal) (countSv : ScalarVal) (lay : LayoutData)
    (n : Nat)
    (hCM : validCallerMemory cm = true)
    (hPtSupp : isSupportedV2LocalTy (.rawPtr ptrMut pt) = true)
    (hPtSized : isUnsizedTy pt = false)
    (hLay : layoutOfTyV2 pt = some lay)
    (hChkPtr : checkValV2 (.ptr p) (.rawPtr ptrMut pt) = true)
    (hChkCnt : checkValV2 (.scalar countSv) (.int .isize true) = true)
    (hNonNeg : decodeScalar countSv = .ofNat n)
    (hAdd : ptrAddInMem (entryMemoryWithCaller cm) lay.size p n = .ok p') :
    PureStdlibResultV2 (ptrOffsetBody ptrMut pt)
      { args := [.ptr p, .scalar countSv], callerMem := cm } (.ptr p') := by
  let b := ptrOffsetBody ptrMut pt
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy (.rawPtr ptrMut pt) &&
      (isSupportedV2LocalTy (.rawPtr ptrMut pt) && true) = true
    rw [hPtSupp]
    rfl
  have hArgs : checkArgsMatchV2 [.ptr p, .scalar countSv]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.ptr p) (.rawPtr ptrMut pt) &&
      (checkValV2 (.scalar countSv) (.int .isize true) && true) = true
    rw [hChkPtr, hChkCnt]
    rfl
  have hInit := ptr_init_ok (body := b)
    (locs := [.immediate none, .immediate (some (.ptr p)),
      .immediate (some (.scalar countSv))])
    hCM rfl rfl rfl rfl rfl rfl hLocs hArgs rfl rfl rfl rfl
    (by change (tyHasDynV2 (.rawPtr ptrMut pt) || false) = false
        rw [tyHasDynV2_false_of_rawPtr_sized hPtSupp hPtSized]; rfl)
  have hSrcNot : (!isSupportedV2LocalTy (.rawPtr ptrMut pt)) = false := by
    rw [hPtSupp]; rfl
  have hCntW : IntWidth.beq countSv.width .isize = true := by
    change checkVal (.scalar countSv) (.int .isize true) = true at hChkCnt
    let ⟨_, hEq, _⟩ := checkVal_int_iff.mp hChkCnt
    injection hEq with hSv
    rw [hSv]
    rfl
  have hPWidth : IntWidth.beq p.width .isize = true := by
    unfold checkValV2 at hChkPtr
    rw [mirTy_beq_fmtFormatter_false_of_rawPtr_supp hPtSupp, hPtSized] at hChkPtr
    cases hW : IntWidth.beq p.width .isize with
    | true => rfl
    | false => rw [hW] at hChkPtr; cases hChkPtr
  have hP'Width : IntWidth.beq p'.width .isize = true := by
    have hAllocEq := ptrEntryMem_allocations_eq cm b [.ptr p, .scalar countSv]
    unfold ptrAddInMem at hAdd
    dsimp only at hAdd
    cases hLt : Nat.blt (n * lay.size) isizeMaxBytes with
    | false => rw [hLt] at hAdd; cases hAdd
    | true =>
      rw [hLt] at hAdd
      cases hAid : p.allocId with
      | none =>
        rw [hAid] at hAdd
        dsimp only at hAdd
        cases hZ : Nat.beq (n * lay.size) 0 with
        | false => rw [hZ] at hAdd; cases hAdd
        | true =>
          rw [hZ] at hAdd
          injection hAdd with hP
          rw [← hP]; exact hPWidth
      | some aid =>
        rw [hAid] at hAdd
        dsimp only at hAdd
        cases hF : findAllocation aid (entryMemoryWithCaller cm).allocations with
        | none => rw [hF] at hAdd; cases hAdd
        | some a =>
          rw [hF] at hAdd
          dsimp only at hAdd
          cases hBad : (!a.live || !Nat.ble (p.offsetBytes.toNat + n * lay.size)
              a.bytes.length) with
          | true => rw [hBad] at hAdd; cases hAdd
          | false =>
            rw [hBad] at hAdd
            injection hAdd with hP
            rw [← hP]; exact hPWidth
  have hChkOut : checkValV2 (.ptr p') (.rawPtr ptrMut pt) = true := by
    unfold checkValV2
    rw [mirTy_beq_fmtFormatter_false_of_rawPtr_supp hPtSupp, hPtSized, hP'Width]
    rfl
  have hTyRefl : MirTy.beq (.rawPtr ptrMut pt) (.rawPtr ptrMut pt) = true :=
    mirTy_beq_refl _
  have hNotDst : (isUnsizedTy pt || !MirTy.beq (.rawPtr ptrMut pt) (.rawPtr ptrMut pt)) =
      false := by
    rw [hPtSized, hTyRefl]
    rfl
  let locs0 : List LocalSlot :=
    [.immediate none, .immediate (some (.ptr p)),
      .immediate (some (.scalar countSv))]
  let m0 := ptrEntryMem cm b [.ptr p, .scalar countSv]
  have hAddM0 : ptrAddInMem m0 lay.size p n = .ok p' := by
    have hM0 : m0.allocations = (entryMemoryWithCaller cm).allocations :=
      ptrEntryMem_allocations_eq cm b [.ptr p, .scalar countSv]
    rw [ptrAddInMem_allocations_eq hM0 lay.size p n]
    exact hAdd
  have hRv : evalRvalueV2 b.locals locs0 m0 (.rawPtr ptrMut pt)
      (.binaryOp .offset (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)) =
      .ok (.ptr p', locs0, m0) := by
    have hOp1 : evalOperandToSlotV2 b.locals locs0 m0 (.copy ⟨1, []⟩) =
        .ok (.rawPtr ptrMut pt, some (.ptr p), locs0, m0) := by
      unfold evalOperandToSlotV2 readPlaceV2
      dsimp only [b, ptrOffsetBody, locs0, Trusted.MirSemantics.getElem?]
      rw [hSrcNot]
      rfl
    have hOp2 : evalOperandToSlotV2 b.locals locs0 m0 (.copy ⟨2, []⟩) =
        .ok (.int .isize true, some (.scalar countSv), locs0, m0) := by
      unfold evalOperandToSlotV2 readPlaceV2
      dsimp only [b, ptrOffsetBody, locs0, Trusted.MirSemantics.getElem?]
      rfl
    have hOff : evalPtrOffsetV2 m0 lay.size p (.scalar countSv) =
        .ok (.ptr p') := by
      unfold evalPtrOffsetV2
      dsimp only
      rw [hCntW]
      rw [hNonNeg]
      dsimp only
      rw [hAddM0]
      rfl
    unfold evalRvalueV2
    dsimp only
    rw [hOp1]
    dsimp only
    rw [hNotDst, ite_bool_false rfl, hLay]
    dsimp only
    rw [hOp2]
    dsimp only
    rw [hOff]
  have hWr : writePlaceDestV2 locs0 m0 (.local 0) (.rawPtr ptrMut pt) (.ptr p') =
      .ok ([.immediate (some (.ptr p')), .immediate (some (.ptr p)),
        .immediate (some (.scalar countSv))], m0) :=
    stdlib_writePlaceDestV2_local_imm hChkOut rfl rfl
  have hStep0 := evalStepV2_assign_local (p := stdlibProg b) (body := b)
    (defId := 0) (b := 0) (i := 0) (cm := cm) (m := m0) rfl rfl rfl rfl hRv hWr rfl
  have hStep1 := ptr_return_ok (body := b) (b := 0) (i := 1)
    (l := [.immediate (some (.ptr p')), .immediate (some (.ptr p)),
      .immediate (some (.scalar countSv))])
    (args := [.ptr p, .scalar countSv]) (retTy := .rawPtr ptrMut pt) (retVal := .ptr p')
    hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (tyHasDynV2_false_of_rawPtr_sized hPtSupp hPtSized)
  exact pureStdlibResultV2_of_runs hInit (runsV2_step hStep0 (runsV2_done hStep1 rfl))

/-- Negative soundness: positive-count `.offset` on a provenance-free pointer
with nonzero pointee size faults with `.undefined` and never satisfies
`PureStdlibResultV2`. -/
theorem ptrOffset_nonzero_noProv_no_ret (cm : CallerMemory)
    (ptrMut : Mutability) (pt : MirTy) (off : UInt64) (w : IntWidth)
    (countSv : ScalarVal) (lay : LayoutData) (n : Nat) (ret : Val)
    (hCM : validCallerMemory cm = true)
    (hPtSupp : isSupportedV2LocalTy (.rawPtr ptrMut pt) = true)
    (hPtSized : isUnsizedTy pt = false)
    (hLay : layoutOfTyV2 pt = some lay)
    (hElem : 0 < lay.size)
    (hCountPos : 0 < n)
    (hChkPtr : checkValV2 (.ptr ⟨none, off, w⟩) (.rawPtr ptrMut pt) = true)
    (hChkCnt : checkValV2 (.scalar countSv) (.int .isize true) = true)
    (hNonNeg : decodeScalar countSv = .ofNat n) :
    ¬ PureStdlibResultV2 (ptrOffsetBody ptrMut pt)
        { args := [.ptr ⟨none, off, w⟩, .scalar countSv], callerMem := cm }
        ret := by
  intro ⟨hWf, _, _⟩
  let b := ptrOffsetBody ptrMut pt
  let p : PtrVal := ⟨none, off, w⟩
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy (.rawPtr ptrMut pt) &&
      (isSupportedV2LocalTy (.rawPtr ptrMut pt) && true) = true
    rw [hPtSupp]
    rfl
  have hArgs : checkArgsMatchV2 [.ptr p, .scalar countSv]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 (.ptr p) (.rawPtr ptrMut pt) &&
      (checkValV2 (.scalar countSv) (.int .isize true) && true) = true
    rw [hChkPtr, hChkCnt]
    rfl
  have hInit := ptr_init_ok (body := b)
    (locs := [.immediate none, .immediate (some (.ptr p)),
      .immediate (some (.scalar countSv))])
    hCM rfl rfl rfl rfl rfl rfl hLocs hArgs rfl rfl rfl rfl
    (by change (tyHasDynV2 (.rawPtr ptrMut pt) || false) = false
        rw [tyHasDynV2_false_of_rawPtr_sized hPtSupp hPtSized]; rfl)
  have hSrcNot : (!isSupportedV2LocalTy (.rawPtr ptrMut pt)) = false := by
    rw [hPtSupp]; rfl
  have hCntW : IntWidth.beq countSv.width .isize = true := by
    change checkVal (.scalar countSv) (.int .isize true) = true at hChkCnt
    let ⟨_, hEq, _⟩ := checkVal_int_iff.mp hChkCnt
    injection hEq with hSv
    rw [hSv]
    rfl
  have hTyRefl : MirTy.beq (.rawPtr ptrMut pt) (.rawPtr ptrMut pt) = true :=
    mirTy_beq_refl _
  have hNotDst : (isUnsizedTy pt || !MirTy.beq (.rawPtr ptrMut pt) (.rawPtr ptrMut pt)) =
      false := by
    rw [hPtSized, hTyRefl]
    rfl
  let locs0 : List LocalSlot :=
    [.immediate none, .immediate (some (.ptr p)),
      .immediate (some (.scalar countSv))]
  let m0 := ptrEntryMem cm b [.ptr p, .scalar countSv]
  have hOp1 : evalOperandToSlotV2 b.locals locs0 m0 (.copy ⟨1, []⟩) =
      .ok (.rawPtr ptrMut pt, some (.ptr p), locs0, m0) := by
    unfold evalOperandToSlotV2 readPlaceV2
    dsimp only [b, ptrOffsetBody, locs0, Trusted.MirSemantics.getElem?]
    rw [hSrcNot]
    rfl
  have hOp2 : evalOperandToSlotV2 b.locals locs0 m0 (.copy ⟨2, []⟩) =
      .ok (.int .isize true, some (.scalar countSv), locs0, m0) := by
    unfold evalOperandToSlotV2 readPlaceV2
    dsimp only [b, ptrOffsetBody, locs0, Trusted.MirSemantics.getElem?]
    rfl
  have hOffErr : evalPtrOffsetV2 m0 lay.size p (.scalar countSv) =
      .error .undefined := by
    unfold evalPtrOffsetV2
    dsimp only
    rw [hCntW]
    rw [Bool.not_true, ite_bool_false rfl]
    rw [hNonNeg]
    dsimp only
    rw [ptrAddInMem_nonzero_noProv_err m0 hCountPos hElem off w]
  have hStTy : placeStaticTyV2 b.locals ⟨0, []⟩ = some (.rawPtr ptrMut pt) := rfl
  have hRes0 : resolvePlaceDestV2 b.locals locs0 m0 ⟨0, []⟩ (.rawPtr ptrMut pt) =
      .ok (.local 0) := rfl
  have hFault : evalStepV2 (stdlibProg b) (ptrState cm b [.ptr p, .scalar countSv]
      0 0 locs0) = .fault .undefined := by
    change evalStepV2 (stdlibProg b) (stateV2 (frameV2 0 0 0 locs0) cm m0) =
      .fault .undefined
    rw [evalStepV2_stmt (p := stdlibProg b) (body := b) (defId := 0) rfl rfl rfl]
    unfold evalStatementV2 evalRvalueV2
    dsimp only [stdlibProg, stdlibProgWith, frameV2]
    rw [hStTy]
    dsimp only
    rw [hRes0]
    dsimp only
    rw [hOp1]
    dsimp only
    rw [hNotDst, ite_bool_false rfl, hLay]
    dsimp only
    rw [hOp2]
    dsimp only
    rw [hOffErr]
  have hReaches : ReachesResultV2 (stdlibProg b)
      { args := [.ptr p, .scalar countSv], callerMem := cm }
      (.fault .undefined) := by
    unfold ReachesResultV2
    rw [hInit]
    have hFault' : evalStepV2 (stdlibProg b) (ptrState cm b [.ptr p, .scalar countSv]
        0 0 [.immediate none, .immediate (some (.ptr p)),
          .immediate (some (.scalar countSv))]) = .fault .undefined := hFault
    have hNe : evalStepV2 (stdlibProg b) (ptrState cm b [.ptr p, .scalar countSv]
        0 0 [.immediate none, .immediate (some (.ptr p)),
          .immediate (some (.scalar countSv))]) ≠ .fault .unsupported := by
      rw [hFault']; intro h; cases h
    exact ⟨_, .refl _, ⟨0, validChoiceV2_zero _ _,
      by rw [evalStepV2Choice_eq_of_ne_unsupported 0 hNe, hFault']⟩⟩
  exact hWf.2 .undefined hReaches

end Anneal.Stdlib.Ptr

end
