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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.Simd.Layout

public section

namespace Anneal.Simd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-!
# Zero-TCB SIMD Byte Codec, Core Ops & Lane Algebra (`Anneal.Simd.Codec`)

Pass-1 kernel-pure byte-level codec theorems, `CoreCallOp` operational
characterizations (`simdSplat`, `simdFromArray`, `simdToArray`), transmute
admissibility lemmas, and pure lane-wise vector combinators for packed
fixed-width SIMD values (`MirTy.simd`).
-/

/-! ## 1. Self-Contained List Length Helpers -/

private theorem simdList_length_map {α β : Type} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (simdList_length_map f rest)

private theorem simdList_length_append {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: xs, ys => by
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [simdList_length_append xs ys, Nat.succ_add]

private theorem simdList_length_reverseAux {α : Type} :
    ∀ (xs acc : List α), (List.reverseAux xs acc).length = xs.length + acc.length
  | [], acc => (Nat.zero_add acc.length).symm
  | x :: xs, acc => by
    change (List.reverseAux xs (x :: acc)).length = (xs.length + 1) + acc.length
    rw [simdList_length_reverseAux xs (x :: acc)]
    change xs.length + (acc.length + 1) = (xs.length + 1) + acc.length
    rw [Nat.add_comm acc.length 1, ← Nat.add_assoc]

private theorem simdList_length_reverse {α : Type} (xs : List α) :
    xs.reverse.length = xs.length := by
  change (List.reverseAux xs []).length = xs.length
  rw [simdList_length_reverseAux xs []]
  exact Nat.add_zero xs.length

private theorem simdList_length_replicate {α : Type} (x : α) :
    ∀ (n : Nat), (List.replicate n x).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (simdList_length_replicate x n)

private theorem leBytesOfNat_length :
    ∀ (n v : Nat), (leBytesOfNat n v).length = n
  | 0, _ => rfl
  | n + 1, v => congrArg Nat.succ (leBytesOfNat_length n (Nat.div v 256))

private theorem encodeUInt_length (endian : TargetEndian) (n v : Nat) :
    (encodeUInt endian n v).length = n := by
  cases endian with
  | little => exact leBytesOfNat_length n v
  | big =>
    unfold encodeUInt
    rw [simdList_length_reverse, leBytesOfNat_length]

/-! ## 2. Byte-Level Codec Theorems -/

/-- Every successful single-lane encoding `encodeSimdLaneV2` produces exactly
`elem.byteSize` bytes. -/
theorem encodeSimdLaneV2_length (endian : TargetEndian) (elem : SimdElemTy)
    (v : Val) (bs : List AllocByte)
    (h : encodeSimdLaneV2 endian elem v = .ok bs) :
    bs.length = elem.byteSize := by
  cases elem with
  | int w s =>
    cases v with
    | scalar sv =>
      dsimp only [encodeSimdLaneV2] at h
      cases hC : checkSimdLaneVal (.int w s) (.scalar sv) with
      | false => rw [hC] at h; cases h
      | true =>
        rw [hC] at h
        injection h with hEq
        rw [← hEq, simdList_length_map, encodeUInt_length]
        rfl
    | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | dynPtr _ _ | dynMeta _ | rangeTo _ | rangeFrom _
    | range _ _ | optionVal _ | tuple _ | array _ | vec _ _ _ | boxPtr _ _
    | adtVal _ _ | bytes _ => cases h
  | float w =>
    cases v with
    | scalar sv =>
      dsimp only [encodeSimdLaneV2] at h
      cases hC : checkSimdLaneVal (.float w) (.scalar sv) with
      | false => rw [hC] at h; cases h
      | true =>
        rw [hC] at h
        injection h with hEq
        rw [← hEq, simdList_length_map, encodeUInt_length]
        rfl
    | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | dynPtr _ _ | dynMeta _ | rangeTo _ | rangeFrom _
    | range _ _ | optionVal _ | tuple _ | array _ | vec _ _ _ | boxPtr _ _
    | adtVal _ _ | bytes _ => cases h

/-- Concatenated fixed-width encoding via `encodeValListWith` produces
`vs.length * k` bytes. -/
theorem encodeValListWith_length {f : Val → Except FaultKind (List AllocByte)}
    {k : Nat} (hf : ∀ v bs, f v = .ok bs → bs.length = k) :
    ∀ (vs : List Val) (out : List AllocByte),
      encodeValListWith f vs = .ok out → out.length = vs.length * k
  | [], out, h => by
    unfold encodeValListWith at h
    injection h with hEq
    rw [← hEq]
    exact (Nat.zero_mul k).symm
  | v :: vs, out, h => by
    unfold encodeValListWith at h
    cases h1 : f v with
    | error err => rw [h1] at h; cases h
    | ok b1 =>
      rw [h1] at h
      cases h2 : encodeValListWith f vs with
      | error err => rw [h2] at h; cases h
      | ok b2 =>
        rw [h2] at h
        injection h with hEq
        rw [← hEq, simdList_length_append, hf v b1 h1,
          encodeValListWith_length hf vs b2 h2]
        change k + vs.length * k = (vs.length + 1) * k
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Every successful Profile v2 byte encoding of a packed SIMD vector has exact
byte length `lanes * elem.byteSize`. -/
theorem encodeValV2_simd_length (endian : TargetEndian) (elem : SimdElemTy)
    (lanes alignLog2 : Nat) (v : Val) (bs : List AllocByte)
    (h : encodeValV2 endian (.simd elem lanes alignLog2) v = .ok bs) :
    bs.length = lanes * elem.byteSize := by
  unfold encodeValV2 at h
  cases hChk : checkValV2 v (.simd elem lanes alignLog2) with
  | false => rw [hChk] at h; cases h
  | true =>
    rw [hChk] at h
    cases v with
    | array vs =>
      dsimp only at h
      cases hBad : (!simdAdmitted elem lanes alignLog2 ||
          !Nat.beq vs.length lanes) with
      | true => rw [hBad] at h; cases h
      | false =>
        rw [hBad] at h
        have hLenB := bool_not_false_eq_true (bool_or_eq_false hBad).2
        have hLen : vs.length = lanes := (nat_beq_iff vs.length lanes).mp hLenB
        have hEnc := encodeValListWith_length
          (fun x b hx => encodeSimdLaneV2_length endian elem x b hx) vs bs h
        rw [hLen] at hEnc
        exact hEnc
    | optionVal o => cases o <;> cases hChk
    | boxPtr _ l => cases l <;> cases hChk
    | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | dynPtr _ _ | dynMeta _ | rangeTo _ | rangeFrom _
    | range _ _ | tuple _ | vec _ _ _ | adtVal _ _ | bytes _ =>
      cases hChk

/-- Decoding a packed SIMD vector from a byte slice whose length differs from
`lanes * elem.byteSize` fails closed with `.error .unsupported`. -/
theorem decodeValV2_simd_wrong_len (endian : TargetEndian) (elem : SimdElemTy)
    (lanes alignLog2 : Nat) (bytes : List AllocByte)
    (hLen : Nat.beq bytes.length (lanes * elem.byteSize) = false) :
    decodeValV2 endian (.simd elem lanes alignLog2) bytes =
      .error .unsupported := by
  dsimp only [decodeValV2]
  rw [hLen]
  cases simdAdmitted elem lanes alignLog2 <;> rfl

/-- Decoding an unadmitted SIMD descriptor always fails closed with
`.error .unsupported`. -/
theorem decodeValV2_simd_unadmitted (endian : TargetEndian) (elem : SimdElemTy)
    (lanes alignLog2 : Nat) (bytes : List AllocByte)
    (hAdm : simdAdmitted elem lanes alignLog2 = false) :
    decodeValV2 endian (.simd elem lanes alignLog2) bytes =
      .error .unsupported := by
  dsimp only [decodeValV2]
  rw [hAdm]
  rfl

/-- Both an admitted packed SIMD vector and its lane-matched array `[T; N]` are
transmute-admitted Profile v2 plain data types. -/
theorem simd_transmute_array_admitted {elem : SimdElemTy}
    {lanes alignLog2 : Nat} (hAdm : simdAdmitted elem lanes alignLog2 = true) :
    isTransmuteDataTyV2 (.simd elem lanes alignLog2) = true ∧
    isTransmuteDataTyV2 (.array elem.toMirTy lanes) = true := by
  refine ⟨hAdm, ?_⟩
  cases elem <;> rfl

/-- Both an admitted packed SIMD vector and its byte array
`[u8; N * size_of(T)]` are transmute-admitted Profile v2 plain data types. -/
theorem simd_transmute_bytes_admitted {elem : SimdElemTy}
    {lanes alignLog2 : Nat} (hAdm : simdAdmitted elem lanes alignLog2 = true) :
    isTransmuteDataTyV2 (.simd elem lanes alignLog2) = true ∧
    isTransmuteDataTyV2 (.array (.int .i8 false) (lanes * elem.byteSize)) =
      true :=
  ⟨hAdm, rfl⟩

/-! ## 3. Operational Laws for `simdSplat`, `simdFromArray`, `simdToArray` -/

/-- Exact operational characterization of `CoreCallOp.simdSplat`. -/
theorem execCoreCallOp_simdSplat_ok (m : MemoryState) (elem : SimdElemTy)
    (lanes alignLog2 : Nat) (v : Val)
    (hAdm : simdAdmitted elem lanes alignLog2 = true)
    (hLane : checkSimdLaneVal elem v = true) :
    execCoreCallOp m (.simdSplat (.simd elem lanes alignLog2))
      [(elem.toMirTy, v)] (.simd elem lanes alignLog2) =
      .ok (.array (List.replicate lanes v)) := by
  dsimp only [execCoreCallOp]
  rw [mirTy_beq_simd_refl, mirTy_beq_simdElem_toMirTy_refl, hAdm, hLane]
  rfl

/-- Exact operational characterization of `CoreCallOp.simdFromArray`. -/
theorem execCoreCallOp_simdFromArray_ok (m : MemoryState) (elem : SimdElemTy)
    (lanes alignLog2 : Nat) (vs : List Val)
    (hAdm : simdAdmitted elem lanes alignLog2 = true)
    (hChk : checkValV2 (.array vs) (.simd elem lanes alignLog2) = true) :
    execCoreCallOp m (.simdFromArray (.simd elem lanes alignLog2))
      [(.array elem.toMirTy lanes, .array vs)] (.simd elem lanes alignLog2) =
      .ok (.array vs) := by
  dsimp only [execCoreCallOp]
  rw [mirTy_beq_simd_refl, mirTy_beq_simdElem_toMirTy_refl, nat_beq_refl,
    hAdm, hChk]
  rfl

/-- Exact operational characterization of `CoreCallOp.simdToArray`. -/
theorem execCoreCallOp_simdToArray_ok (m : MemoryState) (elem : SimdElemTy)
    (lanes alignLog2 : Nat) (vs : List Val)
    (hAdm : simdAdmitted elem lanes alignLog2 = true)
    (hChk : checkValV2 (.array vs) (.simd elem lanes alignLog2) = true) :
    execCoreCallOp m (.simdToArray (.simd elem lanes alignLog2))
      [(.simd elem lanes alignLog2, .array vs)] (.array elem.toMirTy lanes) =
      .ok (.array vs) := by
  dsimp only [execCoreCallOp]
  rw [mirTy_beq_simd_refl, mirTy_beq_array_simdElem_refl, hAdm, hChk]
  rfl

/-- Round-trip identity: `Simd::to_array (Simd::from_array vs) = vs`. -/
theorem simdToArray_after_fromArray (m : MemoryState) (elem : SimdElemTy)
    (lanes alignLog2 : Nat) (vs : List Val)
    (hAdm : simdAdmitted elem lanes alignLog2 = true)
    (hChk : checkValV2 (.array vs) (.simd elem lanes alignLog2) = true) :
    ∃ vec : Val,
      execCoreCallOp m (.simdFromArray (.simd elem lanes alignLog2))
        [(.array elem.toMirTy lanes, .array vs)] (.simd elem lanes alignLog2) =
        .ok vec ∧
      execCoreCallOp m (.simdToArray (.simd elem lanes alignLog2))
        [(.simd elem lanes alignLog2, vec)] (.array elem.toMirTy lanes) =
        .ok (.array vs) :=
  ⟨.array vs,
   execCoreCallOp_simdFromArray_ok m elem lanes alignLog2 vs hAdm hChk,
   execCoreCallOp_simdToArray_ok m elem lanes alignLog2 vs hAdm hChk⟩

/-! ## 4. Pure Lane-Wise SIMD Vector Combinators -/

/-- Replicate a lane value `x` across `lanes` lanes. -/
@[expose] def splatLanes {α : Type} (lanes : Nat) (x : α) : List α :=
  List.replicate lanes x

/-- Apply a unary scalar operation uniformly across every lane. -/
@[expose] def laneMap {α β : Type} (f : α → β) (xs : List α) : List β :=
  xs.map f

/-- Apply a binary scalar operation lane-wise across two equal-length
vectors. -/
@[expose] def laneZipWith {α β γ : Type} (f : α → β → γ) :
    List α → List β → List γ
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => f x y :: laneZipWith f xs ys

/-- Read lane `idx` (`none` if out of bounds). -/
@[expose] def extractLane? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, idx + 1 => extractLane? xs idx

/-- Replace lane `idx` with `v` (no-op if out of bounds). -/
@[expose] def insertLane {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, idx + 1, v => x :: insertLane xs idx v

/-- Select lanes from `xs` using index vector `idxs` with fallback `dflt`. -/
@[expose] def shuffleLanes {α : Type} (dflt : α) (xs : List α)
    (idxs : List Nat) : List α :=
  idxs.map (fun i => match extractLane? xs i with | some v => v | none => dflt)

theorem splatLanes_length {α : Type} (lanes : Nat) (x : α) :
    (splatLanes lanes x).length = lanes :=
  simdList_length_replicate x lanes

theorem laneMap_length {α β : Type} (f : α → β) (xs : List α) :
    (laneMap f xs).length = xs.length :=
  simdList_length_map f xs

theorem laneMap_splat {α β : Type} (f : α → β) (x : α) :
    ∀ (n : Nat), laneMap f (splatLanes n x) = splatLanes n (f x)
  | 0 => rfl
  | n + 1 => congrArg (List.cons (f x)) (laneMap_splat f x n)

theorem laneZipWith_splat {α β γ : Type} (f : α → β → γ) (x : α) (y : β) :
    ∀ (n : Nat),
      laneZipWith f (splatLanes n x) (splatLanes n y) = splatLanes n (f x y)
  | 0 => rfl
  | n + 1 => congrArg (List.cons (f x y)) (laneZipWith_splat f x y n)

theorem laneMap_comp {α β γ : Type} (g : β → γ) (f : α → β) :
    ∀ (xs : List α), laneMap g (laneMap f xs) = laneMap (fun x => g (f x)) xs
  | [] => rfl
  | x :: xs => congrArg (List.cons (g (f x))) (laneMap_comp g f xs)

theorem laneMap_id {α : Type} :
    ∀ (xs : List α), laneMap (fun x => x) xs = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (laneMap_id xs)

theorem insertLane_length {α : Type} :
    ∀ (xs : List α) (idx : Nat) (v : α), (insertLane xs idx v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, idx + 1, v => congrArg Nat.succ (insertLane_length xs idx v)

theorem extractLane?_insertLane_same {α : Type} :
    ∀ (xs : List α) (idx : Nat) (v : α),
      idx < xs.length → extractLane? (insertLane xs idx v) idx = some v
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, idx + 1, v, h =>
    extractLane?_insertLane_same xs idx v (Nat.lt_of_succ_lt_succ h)

theorem shuffleLanes_length {α : Type} (dflt : α) (xs : List α)
    (idxs : List Nat) :
    (shuffleLanes dflt xs idxs).length = idxs.length :=
  simdList_length_map _ idxs

end Anneal.Simd

end
