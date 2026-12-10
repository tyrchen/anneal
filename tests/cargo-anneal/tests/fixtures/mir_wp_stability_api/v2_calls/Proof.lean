-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Int.Order
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
public import Expected
import Anneal.MirWp
import Anneal.MirWp.LeBytesBridge
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.LeBytesBridge

/-! ## Types & Shared Value/Memory Helpers -/

private abbrev u32Ty : MirTy := .int .i32 false
private abbrev u64Ty : MirTy := .int .i64 false
private abbrev wrapTy : MirTy := .struct_ ⟨2072207497, 4, 2, [0]⟩ [u32Ty]
private abbrev refWrapTy : MirTy := .ref .shared wrapTy
private abbrev boxWrapTy : MirTy := .box wrapTy

private theorem lay_u32 : layoutOfTyV2 u32Ty = some ⟨4, 2⟩ := rfl
private theorem lay_wrap : layoutOfTyV2 wrapTy = some ⟨4, 2⟩ := rfl
private theorem lay_refWrap : layoutOfTyV2 refWrapTy = some ⟨8, 3⟩ := rfl
private theorem lay_boxWrap : layoutOfTyV2 boxWrapTy = some ⟨8, 3⟩ := rfl

private theorem refsValid_cons_inv {m : MemoryState} {t : MirTy}
    {ts : List MirTy} {v : Val} {vs : List Val}
    (h : refsValidInMemList m (t :: ts) (v :: vs) = true) :
    refsValidInMem m t v = true ∧ refsValidInMemList m ts vs = true := by
  change (refsValidInMem m t v && refsValidInMemList m ts vs) = true at h
  cases h1 : refsValidInMem m t v with
  | false => rw [h1] at h; cases h
  | true => rw [h1] at h; exact ⟨rfl, h⟩

private theorem refValid_of_refsValid {m : MemoryState} {reqMut : Mutability}
    {pt : MirTy} {v : Val}
    (h : refsValidInMem m (.ref reqMut pt) v = true) :
    refValidInMem m reqMut pt v = .ok () := by
  unfold refsValidInMem at h
  cases hR : refValidInMem m reqMut pt v with
  | error _ => rw [hR] at h; cases h
  | ok u => cases u; rfl

private theorem initBytes_map_init (prov : Option AllocId) :
    ∀ bs : List UInt8,
      initBytes? (bs.map (fun b => AllocByte.init b prov)) = some bs
  | [] => rfl
  | b :: bs => by
    change (match initBytes? (bs.map (fun b => AllocByte.init b prov)) with
      | some rest => some (b :: rest)
      | none => none) = some (b :: bs)
    rw [initBytes_map_init prov bs]

private theorem readPtrProv_all_eq (prov : Option AllocId) :
    ∀ bs : List UInt8, bs ≠ [] →
      readPtrProv? (bs.map (fun b => AllocByte.init b prov)) = some prov
  | [], h => absurd rfl h
  | _ :: bs, _ => by
    have hLoop : ∀ xs : List UInt8,
        provMatch prov (xs.map (fun x => AllocByte.init x prov)) =
          some prov := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ ys ih =>
        cases prov with
        | none => exact ih
        | some aid =>
          change provMatch (if Nat.beq aid aid then some aid else none)
            (ys.map (fun x => AllocByte.init x (some aid))) = some (some aid)
          rw [Nat.beq_refl]
          exact ih
    exact hLoop bs

private theorem toNat_bvOfNat_128_lt {n : Nat} (hLt : n < Nat.pow 2 128) :
    (BitVec.ofNat 128 n).toNat = n :=
  Nat.mod_eq_of_lt hLt

private theorem intWidthModulus_eq_pow (w : IntWidth) :
    intWidthModulus w = Nat.pow 2 w.bitWidth := by
  cases w <;> rfl

private theorem bits_lt_of_trunc {w : IntWidth} {b : BitVec 128}
    (hT : truncateBits w b = b) : b.toNat < Nat.pow 2 w.bitWidth := by
  have hEq := congrArg BitVec.toNat hT
  rw [toNat_truncateBits, intWidthModulus_eq_pow] at hEq
  rw [← hEq]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))

private theorem initBytes4_inv : ∀ {bs : List AllocByte} {raw : List UInt8},
    initBytes? bs = some raw → bs.length = 4 →
    ∃ (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId),
      bs = [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3]
  | [a0, a1, a2, a3], _, h, _ => by
    cases a0 with
    | uninit => cases h
    | init x0 p0 =>
      cases a1 with
      | uninit => cases h
      | init x1 p1 =>
        cases a2 with
        | uninit => cases h
        | init x2 p2 =>
          cases a3 with
          | uninit => cases h
          | init x3 p3 => exact ⟨x0, x1, x2, x3, p0, p1, p2, p3, rfl⟩
  | [], _, _, hl => by cases hl
  | [_], _, _, hl => by cases hl
  | [_, _], _, _, hl => by cases hl
  | [_, _, _], _, _, hl => by cases hl
  | _ :: _ :: _ :: _ :: _ :: _, _, _, hl => by cases hl

private noncomputable def u32Bytes (b : BitVec 128) : List AllocByte :=
  (encodeUInt profileV2TargetEndian 4 b.toNat).map (fun x => AllocByte.init x none)

private theorem u32Bytes_len (b : BitVec 128) : (u32Bytes b).length = 4 := rfl

private theorem encodeValV2_wrap {b : BitVec 128}
    (hT : truncateBits .i32 b = b) :
    encodeValV2 profileV2TargetEndian wrapTy
        (.tuple [.scalar ⟨.i32, false, b⟩]) = .ok (u32Bytes b) := by
  have hChkS : checkValV2 (.scalar ⟨.i32, false, b⟩) u32Ty = true :=
    checkValV2_int_iff.mpr ⟨b, rfl, hT⟩
  have hChkW : checkValV2 (.tuple [.scalar ⟨.i32, false, b⟩]) wrapTy = true :=
    checkValV2_struct_iff.mpr ⟨[.scalar ⟨.i32, false, b⟩], rfl,
      checkValV2List_cons_iff.mpr ⟨.scalar ⟨.i32, false, b⟩, [], rfl, hChkS,
        checkValV2List_nil_iff.mpr rfl⟩⟩
  have hEncU32 : encodeValV2 profileV2TargetEndian u32Ty
      (.scalar ⟨.i32, false, b⟩) = .ok (u32Bytes b) := by
    change (if !checkValV2 (.scalar ⟨.i32, false, b⟩) u32Ty then
        Except.error FaultKind.unsupported
      else encodeVal profileV2TargetEndian u32Ty (.scalar ⟨.i32, false, b⟩)) = _
    rw [ite_bool_false (by rw [hChkS]; rfl)]
    unfold encodeVal
    have hV1 : checkVal (.scalar ⟨.i32, false, b⟩) u32Ty = true := hChkS
    rw [ite_bool_false (by rw [hV1]; rfl)]
    rfl
  unfold encodeValV2
  dsimp only
  rw [ite_bool_false (by rw [hChkW]; rfl), lay_wrap]
  dsimp only [encodeStructFieldsV2]
  rw [hEncU32]
  rfl

private theorem list_take_eq_self : ∀ {α : Type} {n : Nat} {l : List α},
    l.length = n → l.take n = l
  | _, 0, [], _ => rfl
  | _, _ + 1, x :: xs, h =>
    congrArg (x :: ·) (list_take_eq_self (Nat.succ.inj h))
  | _, 0, _ :: _, h => by cases h
  | _, _ + 1, [], h => by cases h

private theorem decodeValV2_u32_bytes {b : BitVec 128}
    (hT : truncateBits .i32 b = b) :
    decodeValV2 profileV2TargetEndian u32Ty (u32Bytes b) =
      .ok (some (.scalar ⟨.i32, false, b⟩)) := by
  have hLt32 : b.toNat < Nat.pow 2 32 := bits_lt_of_trunc hT
  have hDec : decodeUInt profileV2TargetEndian
      (encodeUInt profileV2TargetEndian 4 b.toNat) = b.toNat := by
    rw [decodeUInt_encodeUInt]
    exact Nat.mod_eq_of_lt hLt32
  have hBv : BitVec.ofNat 128 b.toNat = b :=
    bitVec_eq_of_toNat_eq (toNat_bvOfNat_128_lt (Nat.lt_trans hLt32 (by decide)))
  change decodeVal profileV2TargetEndian u32Ty (u32Bytes b) = _
  unfold decodeVal
  dsimp only [layoutOfTy, intLayout]
  rw [ite_bool_false (by rw [u32Bytes_len]; rfl),
    ite_bool_false (b := Nat.beq 4 0) rfl]
  dsimp only [u32Bytes]
  rw [initBytes_map_init]
  unfold evalConstLit
  dsimp only
  rw [hDec, hBv, hT]
  rw [ite_bool_false (bv128_bne_self_eq_false _)]

private theorem decodeValV2_wrap_of_u32 {bs : List AllocByte} {v : Val}
    (hLen : bs.length = 4)
    (hU32 : decodeValV2 profileV2TargetEndian u32Ty bs = .ok (some v)) :
    decodeValV2 profileV2TargetEndian wrapTy bs = .ok (some (.tuple [v])) := by
  unfold decodeValV2
  dsimp only [wrapTy]
  rw [lay_wrap]
  dsimp only
  rw [ite_bool_false (by rw [hLen]; rfl)]
  unfold decodeStructFieldsV2
  dsimp only [lay_u32, List.drop]
  rw [list_take_eq_self hLen, hU32]
  rfl

private theorem decodeValV2_u32_inv {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian u32Ty bs = .ok (some v)) :
    ∃ sv : ScalarVal, v = .scalar sv ∧ sv.width = .i32 ∧ sv.signed = false ∧
      truncateBits .i32 sv.bits = sv.bits := by
  change decodeVal profileV2TargetEndian u32Ty bs = .ok (some v) at h
  unfold decodeVal at h
  dsimp only [layoutOfTy, intLayout] at h
  cases hLen : Nat.beq bs.length 4 with
  | false => rw [hLen] at h; cases h
  | true =>
    rw [hLen] at h
    dsimp only [Bool.not, Nat.beq] at h
    rw [ite_bool_false rfl, ite_bool_false rfl] at h
    cases hInit : initBytes? bs with
    | none => rw [hInit] at h; cases h
    | some raw =>
      rw [hInit] at h
      unfold evalConstLit at h
      dsimp only at h
      cases hTr : (truncateBits .i32
          (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) !=
          BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) with
      | true => rw [hTr] at h; cases h
      | false =>
        rw [hTr] at h
        injection h with hSome
        injection hSome with hVal
        have hEq : truncateBits .i32
            (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) =
            BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw) := by
          cases hB : (truncateBits .i32
              (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) ==
              BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) with
          | true => exact beq_iff_eq.mp hB
          | false =>
            have hT : (truncateBits .i32
                (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) !=
                BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) = true := by
              change (!(_ == _)) = true; rw [hB]; rfl
            rw [hT] at hTr; cases hTr
        refine ⟨_, hVal.symm, rfl, rfl, ?_⟩
        dsimp only
        rw [hEq]; exact hEq

private theorem decodeValV2_wrap_inv {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian wrapTy bs = .ok (some v)) :
    bs.length = 4 ∧
    ∃ sv : ScalarVal,
      v = .tuple [.scalar sv] ∧
      decodeValV2 profileV2TargetEndian u32Ty bs = .ok (some (.scalar sv)) ∧
      sv.width = .i32 ∧ sv.signed = false ∧
      truncateBits .i32 sv.bits = sv.bits := by
  unfold decodeValV2 at h
  dsimp only [wrapTy] at h
  rw [lay_wrap] at h
  dsimp only at h
  cases hLen : Nat.beq bs.length 4 with
  | false => rw [hLen] at h; cases h
  | true =>
    have hBsLen : bs.length = 4 := Nat.eq_of_beq_eq_true hLen
    rw [hLen] at h
    dsimp only [Bool.not] at h
    rw [ite_bool_false rfl] at h
    dsimp only [decodeStructFieldsV2, lay_u32, List.drop] at h
    rw [list_take_eq_self hBsLen] at h
    cases hD : decodeValV2 profileV2TargetEndian u32Ty bs with
    | error k => rw [hD] at h; cases h
    | ok ov =>
      rw [hD] at h
      cases ov with
      | none => cases h
      | some w =>
        injection h with hSome
        injection hSome with hEqV
        let ⟨sv, hw, hW, hS, hT⟩ := decodeValV2_u32_inv hD
        exact ⟨hBsLen, sv,
          hEqV.symm.trans (congrArg (fun u => Val.tuple [u]) hw),
          congrArg (Except.ok ∘ some) hw, hW, hS, hT⟩

private theorem refValid_wrap_inv {m : MemoryState} {p : PtrVal}
    (h : refValidInMem m .shared wrapTy (.ptr p) = .ok ()) :
    ∃ (aid : AllocId) (a : Allocation) (sv : ScalarVal),
      p.allocId = some aid ∧
      findAllocation aid m.allocations = some a ∧
      a.live = true ∧
      isInBounds a p.offsetBytes.toNat 4 = true ∧
      isAligned a p.offsetBytes.toNat 2 = true ∧
      decodeValV2 profileV2TargetEndian u32Ty
        ((a.bytes.drop p.offsetBytes.toNat).take 4) = .ok (some (.scalar sv)) ∧
      loadIndirectV2 m u32Ty ⟨aid, p.offsetBytes.toNat⟩ =
        .ok (some (.scalar sv)) ∧
      sv.width = .i32 ∧ sv.signed = false ∧
      truncateBits .i32 sv.bits = sv.bits := by
  unfold refValidInMem at h
  dsimp only [wrapTy] at h
  rw [ite_bool_false (by decide), lay_wrap] at h
  dsimp only at h
  cases hAid : p.allocId with
  | none =>
    rw [hAid] at h
    dsimp only [Nat.blt, Nat.ble] at h
    cases hZ : Nat.beq p.offsetBytes.toNat 0 <;> rw [hZ] at h <;> cases h
  | some aid =>
    rw [hAid] at h
    dsimp only at h
    cases hFind : findAllocation aid m.allocations with
    | none => rw [hFind] at h; cases h
    | some a =>
      rw [hFind] at h
      dsimp only at h
      cases hLive : a.live with
      | false => rw [hLive] at h; cases h
      | true =>
        rw [hLive] at h
        cases hBnd : isInBounds a p.offsetBytes.toNat 4 with
        | false => rw [hBnd] at h; cases h
        | true =>
          rw [hBnd] at h
          cases hAl : isAligned a p.offsetBytes.toNat 2 with
          | false => rw [hAl] at h; cases h
          | true =>
            rw [hAl] at h
            dsimp only [Mutability.beq] at h
            cases hDec : decodeValV2 profileV2TargetEndian wrapTy
                ((a.bytes.drop p.offsetBytes.toNat).take 4) with
            | error k => rw [hDec] at h; cases h
            | ok ov =>
              rw [hDec] at h
              cases ov with
              | none => cases h
              | some v =>
                let ⟨_, sv, _, hDU32, hW, hS, hT⟩ := decodeValV2_wrap_inv hDec
                have hLoad : loadIndirectV2 m u32Ty ⟨aid, p.offsetBytes.toNat⟩ =
                    .ok (some (.scalar sv)) := by
                  unfold loadIndirectV2
                  rw [lay_u32]
                  dsimp only
                  rw [readBytes_ok_of_alloc hFind hLive hBnd hAl]
                  exact hDU32
                exact ⟨aid, a, sv, rfl, hFind, hLive, hBnd, hAl, hDU32,
                  hLoad, hW, hS, hT⟩

private theorem refValid_wrap_of {m : MemoryState} {p : PtrVal} {aid : AllocId}
    {a : Allocation} {sv : ScalarVal}
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : isInBounds a p.offsetBytes.toNat 4 = true)
    (hAl : isAligned a p.offsetBytes.toNat 2 = true)
    (hSliceLen : ((a.bytes.drop p.offsetBytes.toNat).take 4).length = 4)
    (hDU32 : decodeValV2 profileV2TargetEndian u32Ty
      ((a.bytes.drop p.offsetBytes.toNat).take 4) = .ok (some (.scalar sv))) :
    refValidInMem m .shared wrapTy (.ptr p) = .ok () := by
  unfold refValidInMem
  dsimp only [wrapTy]
  rw [ite_bool_false (by decide), lay_wrap]
  dsimp only
  rw [hAid]
  dsimp only
  rw [hFind]
  dsimp only
  rw [ite_bool_false (by rw [hLive, hBnd, hAl]; rfl)]
  rw [ite_bool_false (by rfl)]
  rw [decodeValV2_wrap_of_u32 hSliceLen hDU32]
  rfl

private theorem ptrValid_wrap_of {m : MemoryState} {outerVis : List AllocId}
    {p : PtrVal} {aid : AllocId}
    {a : Allocation} {sv : ScalarVal}
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : isInBounds a p.offsetBytes.toNat 4 = true)
    (hAl : isAligned a p.offsetBytes.toNat 2 = true)
    (hSliceLen : ((a.bytes.drop p.offsetBytes.toNat).take 4).length = 4)
    (hDU32 : decodeValV2 profileV2TargetEndian u32Ty
      ((a.bytes.drop p.offsetBytes.toNat).take 4) = .ok (some (.scalar sv))) :
    ptrValidInMemFromV2 m false outerVis wrapTy p = .ok () := by
  unfold ptrValidInMemFromV2
  dsimp only [wrapTy]
  rw [ite_bool_false (by decide), lay_wrap]
  dsimp only
  rw [hAid]
  dsimp only
  rw [hFind]
  dsimp only
  rw [ite_bool_false (by rw [hLive, hBnd, hAl]; rfl)]
  rw [ite_bool_false (by rfl)]
  rw [decodeValV2_wrap_of_u32 hSliceLen hDU32]
  rfl

private theorem take4_len_of_inBounds {a : Allocation} {off : Nat}
    (hBnd : isInBounds a off 4 = true) :
    ((a.bytes.drop off).take 4).length = 4 := by
  have hLe : off + 4 ≤ a.bytes.length := Nat.le_of_ble_eq_true hBnd
  exact list_drop_take_four_len off a.bytes hLe

private theorem evalBinOp_eq_u32 {ba bb : BitVec 128}
    (hTa : truncateBits .i32 ba = ba) (hTb : truncateBits .i32 bb = bb) :
    evalBinOp .eq (.scalar ⟨.i32, false, ba⟩) (.scalar ⟨.i32, false, bb⟩) =
      .ok (.bool (Nat.beq ba.toNat bb.toNat)) := by
  have hDa : decodeScalar ⟨.i32, false, ba⟩ = Int.ofNat ba.toNat := by
    unfold decodeScalar; rw [hTa]; rfl
  have hDb : decodeScalar ⟨.i32, false, bb⟩ = Int.ofNat bb.toNat := by
    unfold decodeScalar; rw [hTb]; rfl
  rw [(evalBinOp_cmp_eq .i32 false ba bb).1, hDa, hDb]
  apply congrArg (Except.ok ∘ Val.bool)
  cases hB : Nat.beq ba.toNat bb.toNat with
  | true =>
    rw [Nat.eq_of_beq_eq_true hB]; exact beq_self_eq_true _
  | false =>
    have hNe : Int.ofNat ba.toNat ≠ Int.ofNat bb.toNat := fun h => by
      have hEq := Int.ofNat.inj h
      rw [hEq, Nat.beq_refl] at hB; cases hB
    exact beq_false_of_ne hNe

private theorem natNotElem_cons_ne {x y : AllocId} {xs : List AllocId}
    (hNe : x ≠ y) :
    natNotElem x (y :: xs) = natNotElem x xs := by
  change (!Nat.beq x y && natNotElem x xs) = natNotElem x xs
  have hB : Nat.beq x y = false := by
    cases h : Nat.beq x y with
    | false => rfl
    | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true h))
  rw [hB]; rfl

private theorem natNotElem_cons_self (x : AllocId) (xs : List AllocId) :
    natNotElem x (x :: xs) = false := by
  unfold natNotElem
  rw [Nat.beq_refl]; rfl

private theorem nat_beq_lt_false {a b : Nat} (h : a < b) :
    Nat.beq a b = false := by
  cases hE : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (Nat.ne_of_lt h (Nat.eq_of_beq_eq_true hE))

private theorem nat_beq_gt_false {a b : Nat} (h : b < a) :
    Nat.beq a b = false := by
  cases hE : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (Nat.ne_of_gt h (Nat.eq_of_beq_eq_true hE))

private theorem readDerefWrapField0 {locals : List LocalSlot} {m : MemoryState}
    {pv : PtrVal} {aid : AllocId} {a : Allocation} {sv : ScalarVal}
    (hAid : pv.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : isInBounds a pv.offsetBytes.toNat 4 = true)
    (hAl : isAligned a pv.offsetBytes.toNat 2 = true)
    (hLoad : loadIndirectV2 m u32Ty ⟨aid, pv.offsetBytes.toNat⟩ =
      .ok (some (.scalar sv))) :
    readDerefProjectedV2 locals m true wrapTy (.immediate (some (.ptr pv)))
      [.field 0 u32Ty] = .ok (u32Ty, some (.scalar sv), locals, m) := by
  have hProj : projectMemoryLayoutV2 wrapTy [.field 0 u32Ty] = .ok (u32Ty, 0) :=
    rfl
  have hUns : isUnsizedTy wrapTy = false := rfl
  unfold readDerefProjectedV2
  rw [ite_bool_false hUns, lay_wrap]
  dsimp only
  rw [hProj]
  dsimp only
  rw [lay_u32]
  dsimp only
  rw [hAid]; dsimp only; rw [hFind]; dsimp only
  have hLt64 : Nat.blt (pv.offsetBytes.toNat + 0) (Nat.pow 2 64) = true := by
    rw [Nat.add_zero]
    exact Nat.blt_eq.mpr pv.offsetBytes.toBitVec.isLt
  have hG : (!isAligned a pv.offsetBytes.toNat 2 ||
      (true && (!a.live || !isInBounds a pv.offsetBytes.toNat 4)) ||
      (!true && Nat.blt 0 4 && !a.live) ||
      !Nat.blt (pv.offsetBytes.toNat + 0) (Nat.pow 2 64)) = false := by
    rw [hAl, hLive, hBnd, hLt64]; rfl
  rw [ite_bool_false hG]
  unfold loadPlaceLeafAtV2
  rw [show underAlignedPlaceAlignV2 (.rawPtr .shared wrapTy)
      [.deref, .field 0 u32Ty] = none from rfl]
  dsimp only
  rw [Nat.add_zero, hLoad]

private theorem readPlaceV2_deref_wrap_field0 {bodyLocals : List MirTy}
    {locals : List LocalSlot} {m : MemoryState} {lid : LocalId}
    {pv : PtrVal} {aid : AllocId} {a : Allocation} {sv : ScalarVal}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some refWrapTy)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some (.ptr pv))))
    (hAid : pv.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : isInBounds a pv.offsetBytes.toNat 4 = true)
    (hAl : isAligned a pv.offsetBytes.toNat 2 = true)
    (hLoad : loadIndirectV2 m u32Ty ⟨aid, pv.offsetBytes.toNat⟩ =
      .ok (some (.scalar sv))) :
    readPlaceV2 bodyLocals locals m false ⟨lid, [.deref, .field 0 u32Ty]⟩ =
      .ok (u32Ty, some (.scalar sv), locals, m) := by
  have hFalse : false = false := rfl
  have hTrue : (!List.isEmpty ([.field 0 u32Ty] : List ProjectionElem)) = true :=
    rfl
  unfold readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  rw [ite_bool_false hFalse, ite_bool_true hTrue]
  dsimp only [resolveIndexProjsV2]
  exact readDerefWrapField0 hAid hFind hLive hBnd hAl hLoad

/-! ## Reusable Runs for `body_0` (`Wrap::clone`) and `body_1` (`Wrap::eq`) -/

private theorem body0_run (entryId : DefId) {callers : List FrameState}
    {cm : CallerMemory} {m : MemoryState} {pv : PtrVal} {aid : AllocId}
    {a : Allocation} {sv : ScalarVal}
    {rd : Option Place} {rt : Option BasicBlockId}
    (hAid : pv.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : isInBounds a pv.offsetBytes.toNat 4 = true)
    (hAl : isAligned a pv.offsetBytes.toNat 2 = true)
    (hLoad : loadIndirectV2 m u32Ty ⟨aid, pv.offsetBytes.toNat⟩ =
      .ok (some (.scalar sv)))
    (hW : sv.width = .i32) (hS : sv.signed = false)
    (hT : truncateBits .i32 sv.bits = sv.bits) :
    RunsToV2 (entryProgForBody Captured.program entryId)
      (stackStateV2 (callFrameV2 0 0 0
        [.immediate none, .immediate (some (.ptr pv)), .dead] rd rt :: callers)
        cm m)
      (stackStateV2 (callFrameV2 0 0 4
        [.immediate (some (.tuple [.scalar sv])),
          .immediate (some (.ptr pv)), .dead] rd rt :: callers) cm m) := by
  cases sv with
  | mk sw ss sb =>
    dsimp only at hW hS hT
    subst hW hS
    have hChkS : checkValV2 (.scalar ⟨.i32, false, sb⟩) u32Ty = true :=
      checkValV2_int_iff.mpr ⟨sb, rfl, hT⟩
    have hChkList : checkValV2List [.scalar ⟨.i32, false, sb⟩] [u32Ty] = true :=
      checkValV2List_cons_iff.mpr ⟨.scalar ⟨.i32, false, sb⟩, [], rfl, hChkS,
        checkValV2List_nil_iff.mpr rfl⟩
    have hChkW : checkValV2 (.tuple [.scalar ⟨.i32, false, sb⟩]) wrapTy = true :=
      checkValV2_struct_iff.mpr ⟨[.scalar ⟨.i32, false, sb⟩], rfl, hChkList⟩
    let prg := entryProgForBody Captured.program entryId
    let f0 : FrameState :=
      callFrameV2 0 0 0 [.immediate none, .immediate (some (.ptr pv)), .dead] rd rt
    let f1 : FrameState :=
      callFrameV2 0 0 1 [.immediate none, .immediate (some (.ptr pv)),
        .immediate none] rd rt
    let f2 : FrameState :=
      callFrameV2 0 0 2 [.immediate none, .immediate (some (.ptr pv)),
        .immediate (some (.scalar ⟨.i32, false, sb⟩))] rd rt
    let f3 : FrameState :=
      callFrameV2 0 0 3 [.immediate (some (.tuple [.scalar ⟨.i32, false, sb⟩])),
        .immediate (some (.ptr pv)), .immediate none] rd rt
    let f4 : FrameState :=
      callFrameV2 0 0 4 [.immediate (some (.tuple [.scalar ⟨.i32, false, sb⟩])),
        .immediate (some (.ptr pv)), .dead] rd rt
    have hS0 : evalStepV2 prg (stackStateV2 (f0 :: callers) cm m) =
        .step (stackStateV2 (f1 :: callers) cm m) :=
      evalStepV2_stmt_callers rfl rfl rfl rfl
    have hRv1 : evalRvalueV2 Captured.body_0.locals f1.locals m u32Ty
        (.use (.copy ⟨1, [.deref, .field 0 u32Ty]⟩)) =
        .ok (.scalar ⟨.i32, false, sb⟩, f1.locals, m) := by
      have hNT : (!MirTy.beq u32Ty u32Ty) = false := rfl
      have hRd := readPlaceV2_deref_wrap_field0
        (bodyLocals := Captured.body_0.locals) (locals := f1.locals) (lid := 1)
        rfl rfl hAid hFind hLive hBnd hAl hLoad
      unfold evalRvalueV2 evalOperandToSlotV2
      dsimp only
      rw [hRd]
      dsimp only
      rw [ite_bool_false hNT]
    have hS1 : evalStepV2 prg (stackStateV2 (f1 :: callers) cm m) =
        .step (stackStateV2 (f2 :: callers) cm m) :=
      evalStepV2_assign_local_callers rfl rfl rfl rfl hRv1
        (writePlaceDestV2_immediate_ok hChkS rfl rfl)
    have hRv2 : evalRvalueV2 Captured.body_0.locals f2.locals m wrapTy
        (.aggregateStruct wrapTy [.move ⟨2, []⟩]) =
        .ok (.tuple [.scalar ⟨.i32, false, sb⟩],
          [.immediate none, .immediate (some (.ptr pv)), .immediate none], m) := by
      have hArgs : evalArgOperandsV2 Captured.body_0.locals f2.locals m
          [.move ⟨2, []⟩] =
          .ok ([(u32Ty, .scalar ⟨.i32, false, sb⟩)],
            [.immediate none, .immediate (some (.ptr pv)), .immediate none], m) :=
        rfl
      have hG1 : (!MirTy.beq wrapTy wrapTy) = false := rfl
      have hTM : typedArgsMatchV2 [(u32Ty, .scalar ⟨.i32, false, sb⟩)] [u32Ty] =
          true := rfl
      have hG2 : (!typedArgsMatchV2 [(u32Ty, .scalar ⟨.i32, false, sb⟩)] [u32Ty] ||
          !checkValV2List [.scalar ⟨.i32, false, sb⟩] [u32Ty]) = false := by
        rw [hTM, hChkList]; rfl
      have hAV : argValues [(u32Ty, .scalar ⟨.i32, false, sb⟩)] =
          [.scalar ⟨.i32, false, sb⟩] := rfl
      unfold evalRvalueV2
      dsimp only
      rw [ite_bool_false hG1, hArgs]
      dsimp only
      rw [hAV, ite_bool_false hG2]
    have hS2 : evalStepV2 prg (stackStateV2 (f2 :: callers) cm m) =
        .step (stackStateV2 (f3 :: callers) cm m) :=
      evalStepV2_assign_local_callers rfl rfl rfl rfl hRv2
        (writePlaceDestV2_immediate_ok hChkW rfl rfl)
    have hS3 : evalStepV2 prg (stackStateV2 (f3 :: callers) cm m) =
        .step (stackStateV2 (f4 :: callers) cm m) :=
      evalStepV2_stmt_callers rfl rfl rfl rfl
    exact .step hS0 <| .step hS1 <| .step hS2 <| .step hS3 (.refl _)

private theorem body1_run (entryId : DefId) {callers : List FrameState}
    {cm : CallerMemory} {m : MemoryState} {pa pb : PtrVal} {aidA aidB : AllocId}
    {aA aB : Allocation} {sa sb : ScalarVal}
    {rd : Option Place} {rt : Option BasicBlockId}
    (hAidA : pa.allocId = some aidA) (hAidB : pb.allocId = some aidB)
    (hFindA : findAllocation aidA m.allocations = some aA)
    (hFindB : findAllocation aidB m.allocations = some aB)
    (hLiveA : aA.live = true) (hLiveB : aB.live = true)
    (hBndA : isInBounds aA pa.offsetBytes.toNat 4 = true)
    (hBndB : isInBounds aB pb.offsetBytes.toNat 4 = true)
    (hAlA : isAligned aA pa.offsetBytes.toNat 2 = true)
    (hAlB : isAligned aB pb.offsetBytes.toNat 2 = true)
    (hLoadA : loadIndirectV2 m u32Ty ⟨aidA, pa.offsetBytes.toNat⟩ =
      .ok (some (.scalar sa)))
    (hLoadB : loadIndirectV2 m u32Ty ⟨aidB, pb.offsetBytes.toNat⟩ =
      .ok (some (.scalar sb)))
    (hWa : sa.width = .i32) (hSa : sa.signed = false)
    (hTa : truncateBits .i32 sa.bits = sa.bits)
    (hWb : sb.width = .i32) (hSb : sb.signed = false)
    (hTb : truncateBits .i32 sb.bits = sb.bits) :
    RunsToV2 (entryProgForBody Captured.program entryId)
      (stackStateV2 (callFrameV2 1 0 0
        [.immediate none, .immediate (some (.ptr pa)),
          .immediate (some (.ptr pb)), .dead, .dead] rd rt :: callers) cm m)
      (stackStateV2 (callFrameV2 1 0 7
        [.immediate (some (.bool (Nat.beq sa.bits.toNat sb.bits.toNat))),
          .immediate (some (.ptr pa)), .immediate (some (.ptr pb)),
          .dead, .dead] rd rt :: callers) cm m) := by
  cases sa with
  | mk swa ssa ba =>
    cases sb with
    | mk swb ssb bb =>
      dsimp only at hWa hSa hTa hWb hSb hTb
      subst hWa hSa hWb hSb
      have hChkA : checkValV2 (.scalar ⟨.i32, false, ba⟩) u32Ty = true :=
        checkValV2_int_iff.mpr ⟨ba, rfl, hTa⟩
      have hChkB : checkValV2 (.scalar ⟨.i32, false, bb⟩) u32Ty = true :=
        checkValV2_int_iff.mpr ⟨bb, rfl, hTb⟩
      let prg := entryProgForBody Captured.program entryId
      let f0 : FrameState := callFrameV2 1 0 0
        [.immediate none, .immediate (some (.ptr pa)),
          .immediate (some (.ptr pb)), .dead, .dead] rd rt
      let f1 : FrameState := callFrameV2 1 0 1
        [.immediate none, .immediate (some (.ptr pa)),
          .immediate (some (.ptr pb)), .immediate none, .dead] rd rt
      let f2 : FrameState := callFrameV2 1 0 2
        [.immediate none, .immediate (some (.ptr pa)),
          .immediate (some (.ptr pb)), .immediate (some (.scalar ⟨.i32, false, ba⟩)),
          .dead] rd rt
      let f3 : FrameState := callFrameV2 1 0 3
        [.immediate none, .immediate (some (.ptr pa)),
          .immediate (some (.ptr pb)), .immediate (some (.scalar ⟨.i32, false, ba⟩)),
          .immediate none] rd rt
      let f4 : FrameState := callFrameV2 1 0 4
        [.immediate none, .immediate (some (.ptr pa)),
          .immediate (some (.ptr pb)), .immediate (some (.scalar ⟨.i32, false, ba⟩)),
          .immediate (some (.scalar ⟨.i32, false, bb⟩))] rd rt
      let resB : Bool := Nat.beq ba.toNat bb.toNat
      let f5 : FrameState := callFrameV2 1 0 5
        [.immediate (some (.bool resB)), .immediate (some (.ptr pa)),
          .immediate (some (.ptr pb)), .immediate none, .immediate none] rd rt
      let f6 : FrameState := callFrameV2 1 0 6
        [.immediate (some (.bool resB)), .immediate (some (.ptr pa)),
          .immediate (some (.ptr pb)), .immediate none, .dead] rd rt
      let f7 : FrameState := callFrameV2 1 0 7
        [.immediate (some (.bool resB)), .immediate (some (.ptr pa)),
          .immediate (some (.ptr pb)), .dead, .dead] rd rt
      have hS0 : evalStepV2 prg (stackStateV2 (f0 :: callers) cm m) =
          .step (stackStateV2 (f1 :: callers) cm m) :=
        evalStepV2_stmt_callers rfl rfl rfl rfl
      have hRv1 : evalRvalueV2 Captured.body_1.locals f1.locals m u32Ty
          (.use (.copy ⟨1, [.deref, .field 0 u32Ty]⟩)) =
          .ok (.scalar ⟨.i32, false, ba⟩, f1.locals, m) := by
        have hNT : (!MirTy.beq u32Ty u32Ty) = false := rfl
        have hRd := readPlaceV2_deref_wrap_field0
          (bodyLocals := Captured.body_1.locals) (locals := f1.locals) (lid := 1)
          rfl rfl hAidA hFindA hLiveA hBndA hAlA hLoadA
        unfold evalRvalueV2 evalOperandToSlotV2
        dsimp only
        rw [hRd]
        dsimp only
        rw [ite_bool_false hNT]
      have hS1 : evalStepV2 prg (stackStateV2 (f1 :: callers) cm m) =
          .step (stackStateV2 (f2 :: callers) cm m) :=
        evalStepV2_assign_local_callers rfl rfl rfl rfl hRv1
          (writePlaceDestV2_immediate_ok hChkA rfl rfl)
      have hS2 : evalStepV2 prg (stackStateV2 (f2 :: callers) cm m) =
          .step (stackStateV2 (f3 :: callers) cm m) :=
        evalStepV2_stmt_callers rfl rfl rfl rfl
      have hRv3 : evalRvalueV2 Captured.body_1.locals f3.locals m u32Ty
          (.use (.copy ⟨2, [.deref, .field 0 u32Ty]⟩)) =
          .ok (.scalar ⟨.i32, false, bb⟩, f3.locals, m) := by
        have hNT : (!MirTy.beq u32Ty u32Ty) = false := rfl
        have hRd := readPlaceV2_deref_wrap_field0
          (bodyLocals := Captured.body_1.locals) (locals := f3.locals) (lid := 2)
          rfl rfl hAidB hFindB hLiveB hBndB hAlB hLoadB
        unfold evalRvalueV2 evalOperandToSlotV2
        dsimp only
        rw [hRd]
        dsimp only
        rw [ite_bool_false hNT]
      have hS3 : evalStepV2 prg (stackStateV2 (f3 :: callers) cm m) =
          .step (stackStateV2 (f4 :: callers) cm m) :=
        evalStepV2_assign_local_callers rfl rfl rfl rfl hRv3
          (writePlaceDestV2_immediate_ok hChkB rfl rfl)
      have hRv4 : evalRvalueV2 Captured.body_1.locals f4.locals m .bool
          (.binaryOp .eq (.move ⟨3, []⟩) (.move ⟨4, []⟩)) =
          .ok (.bool resB,
            [.immediate none, .immediate (some (.ptr pa)),
             .immediate (some (.ptr pb)), .immediate none, .immediate none], m) := by
        have hL : evalPrimitiveOperandV2 Captured.body_1.locals f4.locals m
            (.move ⟨3, []⟩) =
            .ok (.scalar ⟨.i32, false, ba⟩,
              [.immediate none, .immediate (some (.ptr pa)),
               .immediate (some (.ptr pb)), .immediate none,
               .immediate (some (.scalar ⟨.i32, false, bb⟩))], m) := rfl
        have hR : evalPrimitiveOperandV2 Captured.body_1.locals
            [.immediate none, .immediate (some (.ptr pa)),
             .immediate (some (.ptr pb)), .immediate none,
             .immediate (some (.scalar ⟨.i32, false, bb⟩))] m
            (.move ⟨4, []⟩) =
            .ok (.scalar ⟨.i32, false, bb⟩,
              [.immediate none, .immediate (some (.ptr pa)),
               .immediate (some (.ptr pb)), .immediate none, .immediate none], m) :=
          rfl
        unfold evalRvalueV2
        dsimp only
        rw [hL]; dsimp only; rw [hR]; dsimp only
        rw [evalBinOp_eq_u32 hTa hTb]
      have hS4 : evalStepV2 prg (stackStateV2 (f4 :: callers) cm m) =
          .step (stackStateV2 (f5 :: callers) cm m) :=
        evalStepV2_assign_local_callers rfl rfl rfl rfl hRv4
          (writePlaceDestV2_immediate_ok rfl rfl rfl)
      have hS5 : evalStepV2 prg (stackStateV2 (f5 :: callers) cm m) =
          .step (stackStateV2 (f6 :: callers) cm m) :=
        evalStepV2_stmt_callers rfl rfl rfl rfl
      have hS6 : evalStepV2 prg (stackStateV2 (f6 :: callers) cm m) =
          .step (stackStateV2 (f7 :: callers) cm m) :=
        evalStepV2_stmt_callers rfl rfl rfl rfl
      exact .step hS0 <| .step hS1 <| .step hS2 <| .step hS3 <|
        .step hS4 <| .step hS5 <| .step hS6 (.refl _)

/-! ## `body_0`: `<Wrap as Clone>::clone` -/

private theorem wrapClone_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    match q.args with
    | [.ptr self] =>
      ∃ (aid : AllocId) (x : Val),
        self.allocId = some aid ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) u32Ty
          ⟨aid, self.offsetBytes.toNat⟩ = .ok (some x) ∧
        BehaviorV2 (entryProgForBody Captured.program 0) q
          (TerminalOut.returned ⟨.tuple [x], q.callerMem⟩)
    | _ => False := by
  have hCM := hValid.1
  let ⟨v0, r0, hC0, hv0, hR0⟩ := checkArgsMatchV2_cons_iff.mp hValid.2.1
  have hNil := checkArgsMatchV2_nil_iff.mp hR0
  subst hNil
  let ⟨pv, hv0Eq, _⟩ := (checkValV2_ref_sized_iff rfl).mp hv0
  subst hv0Eq
  have hArgsEq : q.args = [.ptr pv] := hC0
  have hRefs := hValid.2.2.1
  rw [hArgsEq] at hRefs
  let ⟨hRefB, _⟩ := refsValid_cons_inv hRefs
  let ⟨aid, a, sv, hAid, hFind, hLive, hBnd, hAl, _, hLoad, hW, hS, hT⟩ :=
    refValid_wrap_inv (refValid_of_refsValid hRefB)
  let cm := q.callerMem
  let m0 := entryMemoryWithCaller cm
  let prg := entryProgForBody Captured.program 0
  let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl
    (by unfold BodyStaticAdmittedV2; decide) hValid
  rw [hArgsEq] at hInit
  have hRun := body0_run 0 (callers := []) (cm := cm) (m := m0) (pv := pv)
    (rd := none) (rt := none) hAid hFind hLive hBnd hAl hLoad hW hS hT
  have hRet := evalStepV2_return_entry_ok (p := prg) (body := Captured.body_0)
    (defId := 0) (b := 0) (i := 4)
    (l := [.immediate (some (.tuple [.scalar sv])), .immediate (some (.ptr pv)), .dead])
    hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hRes := wellFormed_and_behaviorV2_of_runsV2 hInit
    (runsToV2_runsV2 hRun (runsV2_done hRet rfl))
  refine ⟨hRes.1, ?_⟩
  rw [hArgsEq]
  exact ⟨aid, .scalar sv, hAid, hLoad, hRes.2⟩

/-! ## `body_1`: `<Wrap as PartialEq>::eq` -/

private theorem wrapEq_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    match q.args with
    | [.ptr pa, .ptr pb] =>
      ∃ (aidA aidB : AllocId) (sa sb : ScalarVal),
        pa.allocId = some aidA ∧
        pb.allocId = some aidB ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) u32Ty
          ⟨aidA, pa.offsetBytes.toNat⟩ = .ok (some (.scalar sa)) ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) u32Ty
          ⟨aidB, pb.offsetBytes.toNat⟩ = .ok (some (.scalar sb)) ∧
        BehaviorV2 (entryProgForBody Captured.program 1) q
          (TerminalOut.returned
            ⟨.bool (Nat.beq sa.bits.toNat sb.bits.toNat), q.callerMem⟩)
    | _ => False := by
  have hCM := hValid.1
  let ⟨v0, r0, hC0, hv0, hR0⟩ := checkArgsMatchV2_cons_iff.mp hValid.2.1
  let ⟨v1, r1, hC1, hv1, hR1⟩ := checkArgsMatchV2_cons_iff.mp hR0
  have hNil := checkArgsMatchV2_nil_iff.mp hR1
  subst hNil hC1
  let ⟨pa, hv0Eq, _⟩ := (checkValV2_ref_sized_iff rfl).mp hv0
  let ⟨pb, hv1Eq, _⟩ := (checkValV2_ref_sized_iff rfl).mp hv1
  subst hv0Eq hv1Eq
  have hArgsEq : q.args = [.ptr pa, .ptr pb] := hC0
  have hRefs := hValid.2.2.1
  rw [hArgsEq] at hRefs
  let ⟨hRefA, hRf1⟩ := refsValid_cons_inv hRefs
  let ⟨hRefB, _⟩ := refsValid_cons_inv hRf1
  let ⟨aidA, aA, sa, hAidA, hFindA, hLiveA, hBndA, hAlA, _, hLoadA, hWa, hSa, hTa⟩ :=
    refValid_wrap_inv (refValid_of_refsValid hRefA)
  let ⟨aidB, aB, sb, hAidB, hFindB, hLiveB, hBndB, hAlB, _, hLoadB, hWb, hSb, hTb⟩ :=
    refValid_wrap_inv (refValid_of_refsValid hRefB)
  let cm := q.callerMem
  let m0 := entryMemoryWithCaller cm
  let prg := entryProgForBody Captured.program 1
  let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl
    (by unfold BodyStaticAdmittedV2; decide) hValid
  rw [hArgsEq] at hInit
  have hRun := body1_run 1 (callers := []) (cm := cm) (m := m0)
    (pa := pa) (pb := pb) (rd := none) (rt := none)
    hAidA hAidB hFindA hFindB hLiveA hLiveB hBndA hBndB hAlA hAlB
    hLoadA hLoadB hWa hSa hTa hWb hSb hTb
  have hRet := evalStepV2_return_entry_ok (p := prg) (body := Captured.body_1)
    (defId := 1) (b := 0) (i := 7)
    (l := [.immediate (some (.bool (Nat.beq sa.bits.toNat sb.bits.toNat))),
      .immediate (some (.ptr pa)), .immediate (some (.ptr pb)), .dead, .dead])
    hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hRes := wellFormed_and_behaviorV2_of_runsV2 hInit
    (runsToV2_runsV2 hRun (runsV2_done hRet rfl))
  refine ⟨hRes.1, ?_⟩
  rw [hArgsEq]
  exact ⟨aidA, aidB, sa, sb, hAidA, hAidB, hLoadA, hLoadB, hRes.2⟩

/-! ## `body_2`: `eq_ref` (`callVia (.refPartialEq false)`) -/

private noncomputable def ptrBytes (p : PtrVal) : List AllocByte :=
  (encodeUInt .little 8 p.offsetBytes.toNat).map
    (fun b => AllocByte.init b p.allocId)

private theorem ptrBytes_len (p : PtrVal) : (ptrBytes p).length = 8 := rfl

private theorem encodeValV2_refWrap (p : PtrVal) (hW : p.width = .isize) :
    encodeValV2 profileV2TargetEndian refWrapTy (.ptr p) = .ok (ptrBytes p) := by
  cases p with
  | mk prov off w => cases hW; rfl

private theorem decodeValV2_ptrBytes_refWrap (p : PtrVal)
    (hW : p.width = .isize) :
    decodeValV2 profileV2TargetEndian refWrapTy (ptrBytes p) =
      .ok (some (.ptr p)) := by
  cases p with
  | mk prov off w =>
    cases hW
    have hNe : encodeUInt .little 8 off.toNat ≠ [] := by intro h; cases h
    have hDec : decodeUInt .little (encodeUInt .little 8 off.toNat) = off.toNat := by
      rw [decodeUInt_encodeUInt]
      exact Nat.mod_eq_of_lt off.toBitVec.isLt
    have hU64 : UInt64.ofNat off.toNat = off := by
      cases off with
      | ofBitVec bv =>
        exact congrArg UInt64.ofBitVec
          (bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt bv.isLt))
    dsimp only [ptrBytes, decodeValV2, decodePtrLikeV2, isUnsizedTy,
      profileV2TargetEndian, refWrapTy, wrapTy]
    rw [ite_bool_false (by rfl), initBytes_map_init, readPtrProv_all_eq prov _ hNe]
    dsimp only
    rw [hDec, hU64]
    rfl

private theorem evalRvalueV2_ref_local_of_store
    {bodyLocals : List MirTy} {locals locals1 : List LocalSlot}
    {m m1 : MemoryState} {localId : LocalId} {localTy : MirTy}
    {lay : LayoutData} {v : Val} {vtables : List VTableDesc}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals localId = some localTy)
    (hSlot : Trusted.MirSemantics.getElem? locals localId =
      some (.immediate (some v)))
    (hLay : layoutOfTyV2 localTy = some lay)
    (hStore : storeIndirectV2
      ⟨m.nextAllocId + 1, m.allocations ++
        [⟨m.nextAllocId, lay.alignLog2, .mut, List.replicate lay.size .uninit, true⟩], m.exposedAllocs⟩
      localTy ⟨m.nextAllocId, 0⟩ v = .ok m1)
    (hSet : setElem? locals localId (.indirect ⟨m.nextAllocId, 0⟩) = some locals1)
    (hRef : refValidInMem m1 .shared localTy
      (.ptr ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩) = .ok ()) :
    evalRvalueV2 bodyLocals locals m (.ref .shared localTy)
      (.ref .shared ⟨localId, []⟩) vtables =
      .ok (.ptr ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩, locals1, m1) := by
  have hProm : promoteLocalToMemory bodyLocals locals m localId =
      .ok (localTy, ⟨m.nextAllocId, 0⟩, locals1, m1) := by
    unfold promoteLocalToMemory
    rw [hTy, hSlot]
    dsimp only
    rw [hLay]
    dsimp only [allocateStack, MemoryState.reserveAllocId]
    rw [hStore]
    dsimp only
    rw [hSet]
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only [List.isEmpty]
  rw [hProm]
  dsimp only
  have hBeq : (!MirTy.beq (.ref .shared localTy) (.ref .shared localTy)) = false := by
    rw [MirTy.beq_iff.mpr rfl]; rfl
  rw [ite_bool_false hBeq, hRef]

private theorem store_refWrap_fresh {pref : List Allocation} {nidX : AllocId}
    {pIn : PtrVal} (hLt : ∀ a ∈ pref, a.allocId < nidX)
    (hW : pIn.width = .isize) :
    storeIndirectV2
      ⟨nidX + 1, pref ++ [⟨nidX, 3, .mut, List.replicate 8 .uninit, true⟩], []⟩
      refWrapTy ⟨nidX, 0⟩ (.ptr pIn) =
      .ok ⟨nidX + 1, pref ++ [⟨nidX, 3, .mut, ptrBytes pIn, true⟩], []⟩ := by
  unfold storeIndirectV2
  rw [lay_refWrap, encodeValV2_refWrap pIn hW]
  dsimp only
  have hFind : findAllocation nidX
      (pref ++ [⟨nidX, 3, .mut, List.replicate 8 .uninit, true⟩]) =
      some ⟨nidX, 3, .mut, List.replicate 8 .uninit, true⟩ := by
    rw [findAllocation_append_of_lt hLt]
    exact findAllocation_cons_eq (Nat.beq_refl nidX)
  rw [writeBytes_nonempty_ok_of_alloc rfl hFind rfl rfl rfl rfl]
  dsimp only [List.take, List.nil_append]
  rw [ptrBytes_len]
  rw [show (List.replicate 8 AllocByte.uninit).drop 8 = [] from rfl, List.append_nil]
  rw [replaceAllocation_append_of_lt hLt]
  rw [replaceAllocation_cons_eq (Nat.beq_refl nidX)]

private theorem outerRefValid_wrap_of {m : MemoryState} {p : PtrVal}
    {aid : AllocId} {a : Allocation} {pIn : PtrVal}
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : isInBounds a p.offsetBytes.toNat 8 = true)
    (hAl : isAligned a p.offsetBytes.toNat 3 = true)
    (hSlice : (a.bytes.drop p.offsetBytes.toNat).take 8 = ptrBytes pIn)
    (hW : pIn.width = .isize)
    (hIn : ptrValidInMemFromV2 m false [aid] wrapTy pIn = .ok ()) :
    refValidInMem m .shared refWrapTy (.ptr p) = .ok () := by
  unfold refValidInMem
  dsimp only [refWrapTy, wrapTy, Mutability.beq, isNestedRefInnerPointeeV2]
  rw [hAid]; dsimp only; rw [hFind]; dsimp only
  rw [ite_bool_false (by rw [hLive, hBnd, hAl]; rfl)]
  rw [hSlice, decodeValV2_ptrBytes_refWrap pIn hW]
  exact hIn

private theorem loadOuter_wrap_of {m : MemoryState} {aid : AllocId}
    {a : Allocation} {pIn : PtrVal}
    (hFind : findAllocation aid m.allocations = some a)
    (hLive : a.live = true)
    (hBnd : isInBounds a 0 8 = true)
    (hAl : isAligned a 0 3 = true)
    (hSlice : a.bytes.take 8 = ptrBytes pIn)
    (hW : pIn.width = .isize) :
    loadIndirectV2 m refWrapTy ⟨aid, 0⟩ = .ok (some (.ptr pIn)) := by
  unfold loadIndirectV2
  rw [lay_refWrap]; dsimp only
  rw [readBytes_ok_of_alloc hFind hLive hBnd hAl]
  dsimp only [List.drop]
  rw [hSlice]
  exact decodeValV2_ptrBytes_refWrap pIn hW

private theorem eqRef_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    WellFormedV2 (entryProgForBody Captured.program 2) q ∧
    match q.args with
    | [.ptr pa, .ptr pb] =>
      ∃ (aidA aidB : AllocId) (sa sb : ScalarVal),
        pa.allocId = some aidA ∧
        pb.allocId = some aidB ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) u32Ty
          ⟨aidA, pa.offsetBytes.toNat⟩ = .ok (some (.scalar sa)) ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) u32Ty
          ⟨aidB, pb.offsetBytes.toNat⟩ = .ok (some (.scalar sb)) ∧
        BehaviorV2 (entryProgForBody Captured.program 2) q
          (TerminalOut.returned
            ⟨.bool (Nat.beq sa.bits.toNat sb.bits.toNat), q.callerMem⟩)
    | _ => False := by
  have hCM := hValid.1
  let ⟨v0, r0, hC0, hv0, hR0⟩ := checkArgsMatchV2_cons_iff.mp hValid.2.1
  let ⟨v1, r1, hC1, hv1, hR1⟩ := checkArgsMatchV2_cons_iff.mp hR0
  have hNil := checkArgsMatchV2_nil_iff.mp hR1
  subst hNil hC1
  let ⟨pa, hv0Eq, hWa⟩ := (checkValV2_ref_sized_iff rfl).mp hv0
  let ⟨pb, hv1Eq, hWb⟩ := (checkValV2_ref_sized_iff rfl).mp hv1
  subst hv0Eq hv1Eq
  have hArgsEq : q.args = [.ptr pa, .ptr pb] := hC0
  have hRefs := hValid.2.2.1
  have hDisj := hValid.2.2.2.1
  rw [hArgsEq] at hRefs hDisj
  let ⟨hRefA, hRf1⟩ := refsValid_cons_inv hRefs
  let ⟨hRefB, _⟩ := refsValid_cons_inv hRf1
  let ⟨aidA, aA, sa, hAidA, hFindA, hLiveA, hBndA, hAlA, hDU32A, hLoadA,
    hWsa, hSsa, hTsa⟩ := refValid_wrap_inv (refValid_of_refsValid hRefA)
  let ⟨aidB, aB, sb, hAidB, hFindB, hLiveB, hBndB, hAlB, hDU32B, hLoadB,
    hWsb, hSsb, hTsb⟩ := refValid_wrap_inv (refValid_of_refsValid hRefB)
  let cm := q.callerMem
  let m0 := entryMemoryWithCaller cm
  let nid := m0.nextAllocId
  let a1 : Allocation := ⟨nid, 3, .mut, ptrBytes pa, true⟩
  let a2 : Allocation := ⟨nid + 1, 3, .mut, ptrBytes pb, true⟩
  let m1 : MemoryState := ⟨nid + 1, cm.allocations ++ [a1], []⟩
  let m2 : MemoryState := ⟨nid + 1 + 1, cm.allocations ++ [a1, a2], []⟩
  let p1 : PtrVal := ⟨some nid, UInt64.ofNat 0, .isize⟩
  let p2 : PtrVal := ⟨some (nid + 1), UInt64.ofNat 0, .isize⟩
  let prg := entryProgForBody Captured.program 2
  have hLt0 := entry_allocId_lt cm
  have hLt1 : ∀ a ∈ cm.allocations ++ [a1], a.allocId < nid + 1 :=
    allocId_lt_append_single hLt0 rfl
  have hStore1 := store_refWrap_fresh hLt0 hWa
  have hStore2 : storeIndirectV2
      ⟨nid + 1 + 1, m1.allocations ++
        [⟨nid + 1, 3, .mut, List.replicate 8 .uninit, true⟩], []⟩
      refWrapTy ⟨nid + 1, 0⟩ (.ptr pb) = .ok m2 := by
    refine (store_refWrap_fresh hLt1 hWb).trans ?_
    rw [List.append_assoc]; rfl
  have hFindA1 : findAllocation aidA m1.allocations = some aA :=
    findAllocation_append_left hFindA
  have hFindA2 : findAllocation aidA m2.allocations = some aA :=
    findAllocation_append_left hFindA
  have hFindB2 : findAllocation aidB m2.allocations = some aB :=
    findAllocation_append_left hFindB
  have hFind1_m1 : findAllocation nid m1.allocations = some a1 := by
    change findAllocation nid (cm.allocations ++ [a1]) = some a1
    rw [findAllocation_append_of_lt hLt0]
    exact findAllocation_cons_eq (Nat.beq_refl nid)
  have hFind1_m2 : findAllocation nid m2.allocations = some a1 := by
    change findAllocation nid (cm.allocations ++ [a1, a2]) = some a1
    rw [findAllocation_append_of_lt hLt0]
    exact findAllocation_cons_eq (Nat.beq_refl nid)
  have hFind2_m2 : findAllocation (nid + 1) m2.allocations = some a2 := by
    change findAllocation (nid + 1) (cm.allocations ++ [a1, a2]) = some a2
    rw [findAllocation_append_of_lt (entry_allocId_lt_add cm 1)]
    rw [findAllocation_cons_ne (Nat.ne_of_lt (Nat.lt_succ_self nid))]
    exact findAllocation_cons_eq (Nat.beq_refl (nid + 1))
  have hLoadA2 : loadIndirectV2 m2 u32Ty ⟨aidA, pa.offsetBytes.toNat⟩ =
      .ok (some (.scalar sa)) := by
    unfold loadIndirectV2; rw [lay_u32]; dsimp only
    rw [readBytes_ok_of_alloc hFindA2 hLiveA hBndA hAlA]; exact hDU32A
  have hLoadB2 : loadIndirectV2 m2 u32Ty ⟨aidB, pb.offsetBytes.toNat⟩ =
      .ok (some (.scalar sb)) := by
    unfold loadIndirectV2; rw [lay_u32]; dsimp only
    rw [readBytes_ok_of_alloc hFindB2 hLiveB hBndB hAlB]; exact hDU32B
  have hSlA := take4_len_of_inBounds hBndA
  have hSlB := take4_len_of_inBounds hBndB
  have hOuter1 : refValidInMem m1 .shared refWrapTy (.ptr p1) = .ok () :=
    outerRefValid_wrap_of rfl hFind1_m1 rfl rfl rfl
      (list_take_eq_self (ptrBytes_len pa)) hWa
      (ptrValid_wrap_of hAidA hFindA1 hLiveA hBndA hAlA hSlA hDU32A)
  have hOuter1_2 : refValidInMem m2 .shared refWrapTy (.ptr p1) = .ok () :=
    outerRefValid_wrap_of rfl hFind1_m2 rfl rfl rfl
      (list_take_eq_self (ptrBytes_len pa)) hWa
      (ptrValid_wrap_of hAidA hFindA2 hLiveA hBndA hAlA hSlA hDU32A)
  have hOuter2 : refValidInMem m2 .shared refWrapTy (.ptr p2) = .ok () :=
    outerRefValid_wrap_of rfl hFind2_m2 rfl rfl rfl
      (list_take_eq_self (ptrBytes_len pb)) hWb
      (ptrValid_wrap_of hAidB hFindB2 hLiveB hBndB hAlB hSlB hDU32B)
  have hLoadO1 : loadIndirectV2 m2 refWrapTy ⟨nid, 0⟩ = .ok (some (.ptr pa)) :=
    loadOuter_wrap_of hFind1_m2 rfl rfl rfl
      (list_take_eq_self (ptrBytes_len pa)) hWa
  have hLoadO2 : loadIndirectV2 m2 refWrapTy ⟨nid + 1, 0⟩ = .ok (some (.ptr pb)) :=
    loadOuter_wrap_of hFind2_m2 rfl rfl rfl
      (list_take_eq_self (ptrBytes_len pb)) hWb
  let ctx : BodyCtx := ⟨Captured.program, 2, Captured.body_2⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl
    (by unfold BodyStaticAdmittedV2; decide) hValid
  rw [hArgsEq] at hInit
  let L1 : List LocalSlot :=
    [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some (.ptr pb)),
     .immediate (some (.ptr p1)), .dead]
  let L2 : List LocalSlot :=
    [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
     .immediate (some (.ptr p1)), .immediate (some (.ptr p2))]
  let L3 : List LocalSlot :=
    [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
     .immediate none, .immediate none]
  let resB : Bool := Nat.beq sa.bits.toNat sb.bits.toNat
  let L4 : List LocalSlot :=
    [.immediate (some (.bool resB)), .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
     .immediate none, .immediate none]
  let L5 : List LocalSlot :=
    [.immediate (some (.bool resB)), .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
     .dead, .dead]
  have hS1 : evalStepV2 prg
      (stateV2 (frameV2 2 0 1
        [.immediate none, .immediate (some (.ptr pa)),
         .immediate (some (.ptr pb)), .immediate none, .dead]) cm m0) =
      .step (stateV2 (frameV2 2 0 2 L1) cm m1) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_local_of_store rfl rfl lay_refWrap hStore1 rfl hOuter1)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)
  have hS3 : evalStepV2 prg
      (stateV2 (frameV2 2 0 3
        [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some (.ptr pb)),
         .immediate (some (.ptr p1)), .immediate none]) cm m1) =
      .step (stateV2 (frameV2 2 0 4 L2) cm m2) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_local_of_store rfl rfl lay_refWrap hStore2 rfl hOuter2)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)
  let outerArgs : List (MirTy × Val) :=
    [(.ref .shared refWrapTy, .ptr p1), (.ref .shared refWrapTy, .ptr p2)]
  have hEvalArgs : evalArgOperandsV2 Captured.body_2.locals L2 m2
      [.move ⟨3, []⟩, .move ⟨4, []⟩] = .ok (outerArgs, L3, m2) := rfl
  have hORefs : refsValidInMemList m2 (argTypes outerArgs) (argValues outerArgs) =
      true := by
    change (refsValidInMem m2 (.ref .shared refWrapTy) (.ptr p1) &&
      (refsValidInMem m2 (.ref .shared refWrapTy) (.ptr p2) && true)) = true
    rw [refsValidInMem_of_refValid hOuter1_2, refsValidInMem_of_refValid hOuter2]
    rfl
  have hDeref : derefSharedRefArgsV2 m2 outerArgs =
      .ok [(refWrapTy, .ptr pa), (refWrapTy, .ptr pb)] := by
    have hZ0 : (UInt64.ofNat 0).toNat = 0 := rfl
    dsimp only [outerArgs, derefSharedRefArgsV2, p1, p2]
    rw [hZ0, hLoadO1]; dsimp only; rw [hLoadO2]
  have hRefsC : refsValidInMemList m2 [refWrapTy, refWrapTy]
      [.ptr pa, .ptr pb] = true := by
    change (refsValidInMem m2 refWrapTy (.ptr pa) &&
      (refsValidInMem m2 refWrapTy (.ptr pb) && true)) = true
    rw [refsValidInMem_of_refValid
        (refValid_wrap_of hAidA hFindA2 hLiveA hBndA hAlA hSlA hDU32A),
      refsValidInMem_of_refValid
        (refValid_wrap_of hAidB hFindB2 hLiveB hBndB hAlB hSlB hDU32B)]
    rfl
  have hCall : evalStepV2 prg (stateV2 (frameV2 2 0 4 L2) cm m2) =
      .step (stackStateV2
        [{ defId := 1, blockIdx := 0, stmtIdx := 0,
           locals := [.immediate none, .immediate (some (.ptr pa)),
             .immediate (some (.ptr pb)), .dead, .dead],
           retDst? := some ⟨0, []⟩, retTarget? := some 1 },
         frameV2 2 0 4 L3] cm m2) :=
    evalStepV2_callVia_refPartialEq_ok (callers := []) (calleeBody := Captured.body_1)
      (neg := false) (outerArgs := outerArgs)
      (typedArgs := [(refWrapTy, .ptr pa), (refWrapTy, .ptr pb)])
      rfl rfl rfl rfl rfl rfl rfl (by decide) rfl rfl hEvalArgs rfl hORefs rfl
      hDeref rfl (by have hM := hValid.2.1; rw [hArgsEq] at hM; exact hM) hRefsC hDisj rfl rfl rfl
  have hCallee := body1_run 2 (callers := [frameV2 2 0 4 L3]) (cm := cm) (m := m2)
    (pa := pa) (pb := pb) (rd := some ⟨0, []⟩) (rt := some 1)
    hAidA hAidB hFindA2 hFindB2 hLiveA hLiveB hBndA hBndB hAlA hAlB
    hLoadA2 hLoadB2 hWsa hSsa hTsa hWsb hSsb hTsb
  have hRetCall : evalStepV2 prg
      (stackStateV2
        [{ defId := 1, blockIdx := 0, stmtIdx := 7,
           locals := [.immediate (some (.bool resB)),
             .immediate (some (.ptr pa)), .immediate (some (.ptr pb)),
             .dead, .dead],
           retDst? := some ⟨0, []⟩, retTarget? := some 1 },
         frameV2 2 0 4 L3] cm m2) =
      .step (stateV2 (frameV2 2 1 0 L4) cm m2) :=
    evalStepV2_return_callVia_refPartialEq_ok (rest := []) (neg := false) (b := resB)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (writePlaceV2_immediate_ok rfl rfl rfl)
  have hRetFinal : evalStepV2 prg (stateV2 (frameV2 2 1 2 L5) cm m2) =
      .done (.returned ⟨.bool resB, cm⟩) := by
    have hStep := evalStepV2_return_ok (p := prg) (body := Captured.body_2)
      (defId := 2) (b := 1) (i := 2)
      (l := L5) (cm := cm) (m := m2) (retTy := .bool) (retVal := .bool resB)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [extractReturnMemoryV2_append hCM] at hStep
    have hF1 : natNotElem nid (frameLocalAllocIds L5) = false :=
      natNotElem_cons_self nid [nid + 1]
    have hF2 : natNotElem (nid + 1) (frameLocalAllocIds L5) = false := by
      rw [show frameLocalAllocIds L5 = [nid, nid + 1] from rfl]
      rw [natNotElem_cons_ne (Nat.ne_of_gt (Nat.lt_succ_self nid))]
      exact natNotElem_cons_self (nid + 1) []
    rw [calleeLiveAllocations_cons_frame hF1,
      calleeLiveAllocations_cons_frame hF2] at hStep
    have hCmNil : ∀ c : CallerMemory, ⟨c.allocations ++ []⟩ = c :=
      fun ⟨a⟩ => congrArg CallerMemory.mk (List.append_nil a)
    change evalStepV2 prg (stateV2 (frameV2 2 1 2 L5) cm m2) =
      .done (.returned ⟨.bool resB, ⟨cm.allocations ++ []⟩⟩) at hStep
    rw [hCmNil cm] at hStep
    exact hStep
  have hRuns : RunsV2 prg (fun o => o = .returned ⟨.bool resB, cm⟩)
      (stateV2 (frameV2 2 0 0
        [.immediate none, .immediate (some (.ptr pa)),
         .immediate (some (.ptr pb)), .dead, .dead]) cm m0) :=
    runsV2_step rfl <| runsV2_step hS1 <| runsV2_step rfl <|
    runsV2_step hS3 <| runsV2_step hCall <|
    runsToV2_runsV2 hCallee <|
    runsV2_step hRetCall <| runsV2_step rfl <| runsV2_step rfl <|
    runsV2_done hRetFinal rfl
  have hRes := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨hRes.1, ?_⟩
  rw [hArgsEq]
  exact ⟨aidA, aidB, sa, sb, hAidA, hAidB, hLoadA, hLoadB, hRes.2⟩

/-! ## `body_3`: `ne_val` (`callNe`) -/

private theorem store_wrap_fresh {pref : List Allocation} {nidX : AllocId}
    {b : BitVec 128} (hLt : ∀ a ∈ pref, a.allocId < nidX)
    (hT : truncateBits .i32 b = b) :
    storeIndirectV2
      ⟨nidX + 1, pref ++ [⟨nidX, 2, .mut, List.replicate 4 .uninit, true⟩], []⟩
      wrapTy ⟨nidX, 0⟩ (.tuple [.scalar ⟨.i32, false, b⟩]) =
      .ok ⟨nidX + 1, pref ++ [⟨nidX, 2, .mut, u32Bytes b, true⟩], []⟩ := by
  unfold storeIndirectV2
  rw [lay_wrap, encodeValV2_wrap hT]
  dsimp only
  have hFind : findAllocation nidX
      (pref ++ [⟨nidX, 2, .mut, List.replicate 4 .uninit, true⟩]) =
      some ⟨nidX, 2, .mut, List.replicate 4 .uninit, true⟩ := by
    rw [findAllocation_append_of_lt hLt]
    exact findAllocation_cons_eq (Nat.beq_refl nidX)
  rw [writeBytes_nonempty_ok_of_alloc rfl hFind rfl rfl rfl rfl]
  dsimp only [List.take, List.nil_append]
  rw [u32Bytes_len]
  rw [show (List.replicate 4 AllocByte.uninit).drop 4 = [] from rfl, List.append_nil]
  rw [replaceAllocation_append_of_lt hLt]
  rw [replaceAllocation_cons_eq (Nat.beq_refl nidX)]

private theorem neVal_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_3 q) :
    WellFormedV2 (entryProgForBody Captured.program 3) q ∧
    match q.args with
    | [.tuple [.scalar sa], .tuple [.scalar sb]] =>
      BehaviorV2 (entryProgForBody Captured.program 3) q
        (TerminalOut.returned
          ⟨.bool (!Nat.beq sa.bits.toNat sb.bits.toNat), q.callerMem⟩)
    | _ => False := by
  have hCM := hValid.1
  let ⟨v0, r0, hC0, hv0, hR0⟩ := checkArgsMatchV2_cons_iff.mp hValid.2.1
  let ⟨v1, r1, hC1, hv1, hR1⟩ := checkArgsMatchV2_cons_iff.mp hR0
  have hNil := checkArgsMatchV2_nil_iff.mp hR1
  subst hNil hC1
  let ⟨fsA, hv0Eq, hFsA⟩ := checkValV2_struct_iff.mp hv0
  let ⟨fa, frA, hFsAC, hFa, hFrA⟩ := checkValV2List_cons_iff.mp hFsA
  have hFrAN := checkValV2List_nil_iff.mp hFrA
  let ⟨ba, hFaEq, hTa⟩ := checkValV2_int_iff.mp hFa
  let ⟨fsB, hv1Eq, hFsB⟩ := checkValV2_struct_iff.mp hv1
  let ⟨fb, frB, hFsBC, hFb, hFrB⟩ := checkValV2List_cons_iff.mp hFsB
  have hFrBN := checkValV2List_nil_iff.mp hFrB
  let ⟨bb, hFbEq, hTb⟩ := checkValV2_int_iff.mp hFb
  subst hFrAN hFsAC hFaEq hv0Eq hFrBN hFsBC hFbEq hv1Eq
  let waV : Val := .tuple [.scalar ⟨.i32, false, ba⟩]
  let wbV : Val := .tuple [.scalar ⟨.i32, false, bb⟩]
  have hArgsEq : q.args = [waV, wbV] := hC0
  let cm := q.callerMem
  let m0 := entryMemoryWithCaller cm
  let nid := m0.nextAllocId
  let a1 : Allocation := ⟨nid, 2, .mut, u32Bytes ba, true⟩
  let a2 : Allocation := ⟨nid + 1, 2, .mut, u32Bytes bb, true⟩
  let m1 : MemoryState := ⟨nid + 1, cm.allocations ++ [a1], []⟩
  let m2 : MemoryState := ⟨nid + 1 + 1, cm.allocations ++ [a1, a2], []⟩
  let p1 : PtrVal := ⟨some nid, UInt64.ofNat 0, .isize⟩
  let p2 : PtrVal := ⟨some (nid + 1), UInt64.ofNat 0, .isize⟩
  let prg := entryProgForBody Captured.program 3
  have hLt0 := entry_allocId_lt cm
  have hLt1 : ∀ a ∈ cm.allocations ++ [a1], a.allocId < nid + 1 :=
    allocId_lt_append_single hLt0 rfl
  have hStore1 := store_wrap_fresh hLt0 hTa
  have hStore2 : storeIndirectV2
      ⟨nid + 1 + 1, m1.allocations ++
        [⟨nid + 1, 2, .mut, List.replicate 4 .uninit, true⟩], []⟩
      wrapTy ⟨nid + 1, 0⟩ wbV = .ok m2 := by
    refine (store_wrap_fresh hLt1 hTb).trans ?_
    rw [List.append_assoc]; rfl
  have hFind1_m1 : findAllocation nid m1.allocations = some a1 := by
    change findAllocation nid (cm.allocations ++ [a1]) = some a1
    rw [findAllocation_append_of_lt hLt0]
    exact findAllocation_cons_eq (Nat.beq_refl nid)
  have hFind1_m2 : findAllocation nid m2.allocations = some a1 := by
    change findAllocation nid (cm.allocations ++ [a1, a2]) = some a1
    rw [findAllocation_append_of_lt hLt0]
    exact findAllocation_cons_eq (Nat.beq_refl nid)
  have hFind2_m2 : findAllocation (nid + 1) m2.allocations = some a2 := by
    change findAllocation (nid + 1) (cm.allocations ++ [a1, a2]) = some a2
    rw [findAllocation_append_of_lt (entry_allocId_lt_add cm 1)]
    rw [findAllocation_cons_ne (Nat.ne_of_lt (Nat.lt_succ_self nid))]
    exact findAllocation_cons_eq (Nat.beq_refl (nid + 1))
  have hDU32A := decodeValV2_u32_bytes hTa
  have hDU32B := decodeValV2_u32_bytes hTb
  have hRef1_m1 : refValidInMem m1 .shared wrapTy (.ptr p1) = .ok () :=
    refValid_wrap_of rfl hFind1_m1 rfl rfl rfl rfl hDU32A
  have hRef1_m2 : refValidInMem m2 .shared wrapTy (.ptr p1) = .ok () :=
    refValid_wrap_of rfl hFind1_m2 rfl rfl rfl rfl hDU32A
  have hRef2_m2 : refValidInMem m2 .shared wrapTy (.ptr p2) = .ok () :=
    refValid_wrap_of rfl hFind2_m2 rfl rfl rfl rfl hDU32B
  have hLoadA2 : loadIndirectV2 m2 u32Ty ⟨nid, 0⟩ =
      .ok (some (.scalar ⟨.i32, false, ba⟩)) := by
    unfold loadIndirectV2; rw [lay_u32]; dsimp only
    rw [readBytes_ok_of_alloc hFind1_m2 rfl rfl rfl]; exact hDU32A
  have hLoadB2 : loadIndirectV2 m2 u32Ty ⟨nid + 1, 0⟩ =
      .ok (some (.scalar ⟨.i32, false, bb⟩)) := by
    unfold loadIndirectV2; rw [lay_u32]; dsimp only
    rw [readBytes_ok_of_alloc hFind2_m2 rfl rfl rfl]; exact hDU32B
  let ctx : BodyCtx := ⟨Captured.program, 3, Captured.body_3⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl
    (by unfold BodyStaticAdmittedV2; decide) hValid
  rw [hArgsEq] at hInit
  let L1 : List LocalSlot :=
    [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some wbV),
     .immediate (some (.ptr p1)), .dead]
  let L2 : List LocalSlot :=
    [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
     .immediate (some (.ptr p1)), .immediate (some (.ptr p2))]
  let L3 : List LocalSlot :=
    [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
     .immediate none, .immediate none]
  let eqB : Bool := Nat.beq ba.toNat bb.toNat
  let L4 : List LocalSlot :=
    [.immediate (some (.bool !eqB)), .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
     .immediate none, .immediate none]
  let L5 : List LocalSlot :=
    [.immediate (some (.bool !eqB)), .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
     .dead, .dead]
  have hS1 : evalStepV2 prg
      (stateV2 (frameV2 3 0 1
        [.immediate none, .immediate (some waV), .immediate (some wbV),
         .immediate none, .dead]) cm m0) =
      .step (stateV2 (frameV2 3 0 2 L1) cm m1) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_local_of_store rfl rfl lay_wrap hStore1 rfl hRef1_m1)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)
  have hS3 : evalStepV2 prg
      (stateV2 (frameV2 3 0 3
        [.immediate none, .indirect ⟨nid, 0⟩, .immediate (some wbV),
         .immediate (some (.ptr p1)), .immediate none]) cm m1) =
      .step (stateV2 (frameV2 3 0 4 L2) cm m2) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_local_of_store rfl rfl lay_wrap hStore2 rfl hRef2_m2)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)
  have hRefsC : refsValidInMemList m2 [refWrapTy, refWrapTy]
      [.ptr p1, .ptr p2] = true := by
    change (refsValidInMem m2 refWrapTy (.ptr p1) &&
      (refsValidInMem m2 refWrapTy (.ptr p2) && true)) = true
    rw [refsValidInMem_of_refValid hRef1_m2, refsValidInMem_of_refValid hRef2_m2]
    rfl
  have hCall : evalStepV2 prg (stateV2 (frameV2 3 0 4 L2) cm m2) =
      .step (stackStateV2
        [{ defId := 1, blockIdx := 0, stmtIdx := 0,
           locals := [.immediate none, .immediate (some (.ptr p1)),
             .immediate (some (.ptr p2)), .dead, .dead],
           retDst? := some ⟨0, []⟩, retTarget? := some 1 },
         frameV2 3 0 4 L3] cm m2) :=
    evalStepV2_callNe_ok_imm (callers := []) (calleeBody := Captured.body_1)
      (typedArgs := [(refWrapTy, .ptr p1), (refWrapTy, .ptr p2)])
      (vals := [.ptr p1, .ptr p2])
      rfl rfl rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl rfl rfl hRefsC
      rfl rfl rfl rfl rfl
  have hCallee := body1_run 3 (callers := [frameV2 3 0 4 L3]) (cm := cm) (m := m2)
    (pa := p1) (pb := p2) (rd := some ⟨0, []⟩) (rt := some 1)
    rfl rfl hFind1_m2 hFind2_m2 rfl rfl rfl rfl rfl rfl
    hLoadA2 hLoadB2 rfl rfl hTa rfl rfl hTb
  have hRetCall : evalStepV2 prg
      (stackStateV2
        [{ defId := 1, blockIdx := 0, stmtIdx := 7,
           locals := [.immediate (some (.bool eqB)),
             .immediate (some (.ptr p1)), .immediate (some (.ptr p2)),
             .dead, .dead],
           retDst? := some ⟨0, []⟩, retTarget? := some 1 },
         frameV2 3 0 4 L3] cm m2) =
      .step (stateV2 (frameV2 3 1 0 L4) cm m2) :=
    evalStepV2_return_callNe_ok (rest := []) (b := eqB)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (writePlaceV2_immediate_ok rfl rfl rfl)
  have hRetFinal : evalStepV2 prg (stateV2 (frameV2 3 1 2 L5) cm m2) =
      .done (.returned ⟨.bool !eqB, cm⟩) := by
    have hStep := evalStepV2_return_ok (p := prg) (body := Captured.body_3)
      (defId := 3) (b := 1) (i := 2)
      (l := L5) (cm := cm) (m := m2) (retTy := .bool) (retVal := .bool !eqB)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [extractReturnMemoryV2_append hCM] at hStep
    have hF1 : natNotElem nid (frameLocalAllocIds L5) = false :=
      natNotElem_cons_self nid [nid + 1]
    have hF2 : natNotElem (nid + 1) (frameLocalAllocIds L5) = false := by
      rw [show frameLocalAllocIds L5 = [nid, nid + 1] from rfl]
      rw [natNotElem_cons_ne (Nat.ne_of_gt (Nat.lt_succ_self nid))]
      exact natNotElem_cons_self (nid + 1) []
    rw [calleeLiveAllocations_cons_frame hF1,
      calleeLiveAllocations_cons_frame hF2] at hStep
    have hCmNil : ∀ c : CallerMemory, ⟨c.allocations ++ []⟩ = c :=
      fun ⟨a⟩ => congrArg CallerMemory.mk (List.append_nil a)
    change evalStepV2 prg (stateV2 (frameV2 3 1 2 L5) cm m2) =
      .done (.returned ⟨.bool !eqB, ⟨cm.allocations ++ []⟩⟩) at hStep
    rw [hCmNil cm] at hStep
    exact hStep
  have hRuns : RunsV2 prg (fun o => o = .returned ⟨.bool !eqB, cm⟩)
      (stateV2 (frameV2 3 0 0
        [.immediate none, .immediate (some waV), .immediate (some wbV),
         .dead, .dead]) cm m0) :=
    runsV2_step rfl <| runsV2_step hS1 <| runsV2_step rfl <|
    runsV2_step hS3 <| runsV2_step hCall <|
    runsToV2_runsV2 hCallee <|
    runsV2_step hRetCall <| runsV2_step rfl <| runsV2_step rfl <|
    runsV2_done hRetFinal rfl
  have hRes := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨hRes.1, ?_⟩
  rw [hArgsEq]
  exact hRes.2

/-! ## `body_4`: `eq_direct` (direct `.call`) -/

private theorem eqDirect_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_4 q) :
    WellFormedV2 (entryProgForBody Captured.program 4) q ∧
    match q.args with
    | [.ptr pa, .ptr pb] =>
      ∃ (aidA aidB : AllocId) (sa sb : ScalarVal),
        pa.allocId = some aidA ∧
        pb.allocId = some aidB ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) u32Ty
          ⟨aidA, pa.offsetBytes.toNat⟩ = .ok (some (.scalar sa)) ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) u32Ty
          ⟨aidB, pb.offsetBytes.toNat⟩ = .ok (some (.scalar sb)) ∧
        BehaviorV2 (entryProgForBody Captured.program 4) q
          (TerminalOut.returned
            ⟨.bool (Nat.beq sa.bits.toNat sb.bits.toNat), q.callerMem⟩)
    | _ => False := by
  have hCM := hValid.1
  let ⟨v0, r0, hC0, hv0, hR0⟩ := checkArgsMatchV2_cons_iff.mp hValid.2.1
  let ⟨v1, r1, hC1, hv1, hR1⟩ := checkArgsMatchV2_cons_iff.mp hR0
  have hNil := checkArgsMatchV2_nil_iff.mp hR1
  subst hNil hC1
  let ⟨pa, hv0Eq, _⟩ := (checkValV2_ref_sized_iff rfl).mp hv0
  let ⟨pb, hv1Eq, _⟩ := (checkValV2_ref_sized_iff rfl).mp hv1
  subst hv0Eq hv1Eq
  have hArgsEq : q.args = [.ptr pa, .ptr pb] := hC0
  have hRefs := hValid.2.2.1
  have hDisj := hValid.2.2.2.1
  rw [hArgsEq] at hRefs hDisj
  let ⟨hRefAB, hRf1⟩ := refsValid_cons_inv hRefs
  let ⟨hRefBB, _⟩ := refsValid_cons_inv hRf1
  have hRefA := refValid_of_refsValid hRefAB
  have hRefB := refValid_of_refsValid hRefBB
  let ⟨aidA, aA, sa, hAidA, _, _, _, _, _, hLoadA, hWa, hSa, hTa⟩ :=
    refValid_wrap_inv hRefA
  let ⟨aidB, aB, sb, hAidB, _, _, _, _, _, hLoadB, hWb, hSb, hTb⟩ :=
    refValid_wrap_inv hRefB
  let cm := q.callerMem
  let m0 := entryMemoryWithCaller cm
  let prg := entryProgForBody Captured.program 4
  let ctx : BodyCtx := ⟨Captured.program, 4, Captured.body_4⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl
    (by unfold BodyStaticAdmittedV2; decide) hValid
  rw [hArgsEq] at hInit
  let L2 : List LocalSlot :=
    [.immediate none, .immediate (some (.ptr pa)), .immediate (some (.ptr pb)),
     .immediate (some (.ptr pa)), .immediate (some (.ptr pb))]
  let L3 : List LocalSlot :=
    [.immediate none, .immediate (some (.ptr pa)), .immediate (some (.ptr pb)),
     .immediate none, .immediate none]
  let resB : Bool := Nat.beq sa.bits.toNat sb.bits.toNat
  let L4 : List LocalSlot :=
    [.immediate (some (.bool resB)), .immediate (some (.ptr pa)),
     .immediate (some (.ptr pb)), .immediate none, .immediate none]
  let L5 : List LocalSlot :=
    [.immediate (some (.bool resB)), .immediate (some (.ptr pa)),
     .immediate (some (.ptr pb)), .dead, .dead]
  have hS1 : evalStepV2 prg
      (stateV2 (frameV2 4 0 1
        [.immediate none, .immediate (some (.ptr pa)),
         .immediate (some (.ptr pb)), .immediate none, .dead]) cm m0) =
      .step (stateV2 (frameV2 4 0 2
        [.immediate none, .immediate (some (.ptr pa)),
         .immediate (some (.ptr pb)), .immediate (some (.ptr pa)), .dead]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl hRefA)
      (writePlaceDestV2_immediate_ok hv0 rfl rfl)
  have hS3 : evalStepV2 prg
      (stateV2 (frameV2 4 0 3
        [.immediate none, .immediate (some (.ptr pa)),
         .immediate (some (.ptr pb)), .immediate (some (.ptr pa)),
         .immediate none]) cm m0) =
      .step (stateV2 (frameV2 4 0 4 L2) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl hRefB)
      (writePlaceDestV2_immediate_ok hv1 rfl rfl)
  have hCall : evalStepV2 prg (stateV2 (frameV2 4 0 4 L2) cm m0) =
      .step (stackStateV2
        [{ defId := 1, blockIdx := 0, stmtIdx := 0,
           locals := [.immediate none, .immediate (some (.ptr pa)),
             .immediate (some (.ptr pb)), .dead, .dead],
           retDst? := some ⟨0, []⟩, retTarget? := some 1 },
         frameV2 4 0 4 L3] cm m0) :=
    evalStepV2_call_ok_imm (callers := []) (calleeBody := Captured.body_1)
      (typedArgs := [(refWrapTy, .ptr pa), (refWrapTy, .ptr pb)])
      (vals := [.ptr pa, .ptr pb])
      rfl rfl rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl rfl
      (by have hM := hValid.2.1; rw [hArgsEq] at hM; exact hM) hRefs hDisj rfl rfl rfl rfl
  have hCallee := body1_run 4 (callers := [frameV2 4 0 4 L3]) (cm := cm) (m := m0)
    (pa := pa) (pb := pb) (rd := some ⟨0, []⟩) (rt := some 1)
    hAidA hAidB ‹findAllocation aidA m0.allocations = some aA›
    ‹findAllocation aidB m0.allocations = some aB›
    ‹aA.live = true› ‹aB.live = true›
    ‹isInBounds aA pa.offsetBytes.toNat 4 = true›
    ‹isInBounds aB pb.offsetBytes.toNat 4 = true›
    ‹isAligned aA pa.offsetBytes.toNat 2 = true›
    ‹isAligned aB pb.offsetBytes.toNat 2 = true›
    hLoadA hLoadB hWa hSa hTa hWb hSb hTb
  have hRetCall : evalStepV2 prg
      (stackStateV2
        [{ defId := 1, blockIdx := 0, stmtIdx := 7,
           locals := [.immediate (some (.bool resB)),
             .immediate (some (.ptr pa)), .immediate (some (.ptr pb)),
             .dead, .dead],
           retDst? := some ⟨0, []⟩, retTarget? := some 1 },
         frameV2 4 0 4 L3] cm m0) =
      .step (stateV2 (frameV2 4 1 0 L4) cm m0) :=
    evalStepV2_return_call_ok (rest := []) (retVal := .bool resB)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (writePlaceV2_immediate_ok rfl rfl rfl)
  have hRetFinal := evalStepV2_return_entry_ok (p := prg) (body := Captured.body_4)
    (defId := 4) (b := 1) (i := 2) (l := L5) hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hRuns : RunsV2 prg (fun o => o = .returned ⟨.bool resB, cm⟩)
      (stateV2 (frameV2 4 0 0
        [.immediate none, .immediate (some (.ptr pa)),
         .immediate (some (.ptr pb)), .dead, .dead]) cm m0) :=
    runsV2_step rfl <| runsV2_step hS1 <| runsV2_step rfl <|
    runsV2_step hS3 <| runsV2_step hCall <|
    runsToV2_runsV2 hCallee <|
    runsV2_step hRetCall <| runsV2_step rfl <| runsV2_step rfl <|
    runsV2_done hRetFinal rfl
  have hRes := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨hRes.1, ?_⟩
  rw [hArgsEq]
  exact ⟨aidA, aidB, sa, sb, hAidA, hAidB, hLoadA, hLoadB, hRes.2⟩

/-! ## `body_5`: `dup_box` (`callVia (.boxClone wrapTy)`) -/

private noncomputable def xBits (x0 x1 x2 x3 : UInt8) : BitVec 128 :=
  BitVec.ofNat 128 (decodeUInt profileV2TargetEndian [x0, x1, x2, x3])

private theorem xBits_trunc (x0 x1 x2 x3 : UInt8) :
    truncateBits .i32 (xBits x0 x1 x2 x3) = xBits x0 x1 x2 x3 :=
  truncateBits_i32_of_lt (decodeUInt_little_four_lt x0 x1 x2 x3)

private theorem decU32_4 (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId) :
    decodeValV2 profileV2TargetEndian u32Ty
      [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] =
      .ok (some (.scalar ⟨.i32, false, xBits x0 x1 x2 x3⟩)) := by
  show (match (if truncateBits .i32 (xBits x0 x1 x2 x3) != xBits x0 x1 x2 x3
      then Except.error FaultKind.unsupported
      else Except.ok (Val.scalar
        ⟨.i32, false, truncateBits .i32 (xBits x0 x1 x2 x3)⟩)) with
    | .ok v => Except.ok (some v)
    | .error k => Except.error k) = _
  rw [xBits_trunc, bv128_bne_self_eq_false]; rfl

private theorem u32Bytes_xBits (x0 x1 x2 x3 : UInt8) :
    u32Bytes (xBits x0 x1 x2 x3) =
      [.init x0 none, .init x1 none, .init x2 none, .init x3 none] := by
  unfold u32Bytes
  have hN : (xBits x0 x1 x2 x3).toNat =
      decodeUInt .little [x0, x1, x2, x3] :=
    toNat_bvOfNat_128_lt
      (Nat.lt_trans (decodeUInt_little_four_lt x0 x1 x2 x3) (by decide))
  rw [hN]
  have hLe := encodeUInt_decodeUInt .little [x0, x1, x2, x3]
  change (encodeUInt .little [x0, x1, x2, x3].length
      (decodeUInt .little [x0, x1, x2, x3])).map
    (fun b => AllocByte.init b none) = _
  rw [hLe]; rfl

private theorem ownedHeap_wrap_inv {m : MemoryState} {p : PtrVal}
    (h : ownedHeapBufValidInMem m false wrapTy p 1 1 = .ok ()) :
    ∃ (bAid : AllocId) (mB : Mutability)
      (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId),
      p = ⟨some bAid, UInt64.ofNat 0, .isize⟩ ∧
      findAllocation bAid m.allocations =
        some ⟨bAid, 2, mB,
          [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3], true⟩ := by
  unfold ownedHeapBufValidInMem heapBufValidInMem at h
  cases hW : p.width with
  | i8 | i16 | i32 | i64 | i128 =>
    rw [ite_bool_true (by rw [hW]; rfl)] at h; cases h
  | isize =>
    rw [ite_bool_false (by rw [hW]; rfl)] at h
    dsimp only at h
    rw [lay_wrap] at h
    dsimp only at h
    rw [ite_bool_false (by decide), ite_bool_false (by decide),
      ite_bool_false (by decide), ite_bool_false (by decide)] at h
    cases hAid : p.allocId with
    | none => rw [hAid] at h; cases h
    | some bAid =>
      rw [hAid] at h
      dsimp only at h
      cases hFind : findAllocation bAid m.allocations with
      | none => rw [hFind] at h; cases h
      | some a =>
        rw [hFind] at h
        dsimp only at h
        have hCap4 : UInt64.toNat 1 * 4 = 4 := rfl
        rw [hCap4] at h
        cases hLive : a.live with
        | false => rw [hLive] at h; cases h
        | true =>
          rw [hLive] at h
          cases hBnd : isInBounds a p.offsetBytes.toNat 4 with
          | false => rw [hBnd] at h; cases h
          | true =>
            rw [hBnd] at h
            cases hAl : isAligned a p.offsetBytes.toNat 2 with
            | false => rw [hAl] at h; cases h
            | true =>
              rw [hAl] at h
              have hT1 : (!true || !true || !true) = false := rfl
              have hMut : (false && !Mutability.beq a.mutability .mut) = false := rfl
              have hNotInt : isIntMirTy wrapTy = false := rfl
              have hOne : UInt64.toNat 1 = 1 := rfl
              rw [ite_bool_false hT1, ite_bool_false hMut,
                ite_bool_false hNotInt, hOne] at h
              cases hDec : sliceElemsValidV2 wrapTy 4 1
                  ((a.bytes.drop p.offsetBytes.toNat).take 4) with
              | error k => rw [hDec] at h; cases h
              | ok u =>
                cases u
                rw [hDec] at h
                dsimp only at h
                rw [ite_bool_false (by decide)] at h
                cases hOff : Nat.beq p.offsetBytes.toNat 0 with
                | false => rw [hOff] at h; cases h
                | true =>
                  cases hLen : Nat.beq a.bytes.length 4 with
                  | false => rw [hOff, hLen] at h; cases h
                  | true =>
                    cases hAlEq : Nat.beq a.alignLog2 2 with
                    | false => rw [hOff, hLen, hAlEq] at h; cases h
                    | true =>
                      have hOff0 : p.offsetBytes.toNat = 0 := Nat.eq_of_beq_eq_true hOff
                      have hLen4 : a.bytes.length = 4 := Nat.eq_of_beq_eq_true hLen
                      have hAl2 : a.alignLog2 = 2 := Nat.eq_of_beq_eq_true hAlEq
                      have hOffU64 : p.offsetBytes = UInt64.ofNat 0 := by
                        cases hP : p.offsetBytes with
                        | ofBitVec bv =>
                          rw [hP] at hOff0
                          exact congrArg UInt64.ofBitVec (bitVec_eq_of_toNat_eq hOff0)
                      have hId := findAllocation_allocId_eq hFind
                      rw [hOff0] at hDec
                      unfold sliceElemsValidV2 at hDec
                      dsimp only [List.drop] at hDec
                      rw [list_take_eq_self hLen4, list_take_eq_self hLen4] at hDec
                      cases hDW : decodeValV2 profileV2TargetEndian wrapTy a.bytes with
                      | error k => rw [hDW] at hDec; cases hDec
                      | ok ov =>
                        rw [hDW] at hDec
                        cases ov with
                        | none => cases hDec
                        | some wv =>
                          let ⟨_, _, _, hDU32, _, _, _⟩ := decodeValV2_wrap_inv hDW
                          change decodeVal profileV2TargetEndian u32Ty a.bytes = _ at hDU32
                          unfold decodeVal at hDU32
                          dsimp only [layoutOfTy, intLayout] at hDU32
                          have hG : (!Nat.beq a.bytes.length 4) = false := by rw [hLen4]; rfl
                          rw [ite_bool_false hG] at hDU32
                          dsimp only [Nat.beq] at hDU32
                          rw [ite_bool_false rfl] at hDU32
                          cases hInit : initBytes? a.bytes with
                          | none => rw [hInit] at hDU32; cases hDU32
                          | some raw =>
                            let ⟨x0, x1, x2, x3, p0, p1, p2, p3, hBytes⟩ :=
                              initBytes4_inv hInit hLen4
                            cases p with
                            | mk pA pO pW =>
                              dsimp only at hAid hOffU64 hW
                              subst hAid hOffU64 hW
                              cases a with
                              | mk aId aAl aMut aBs aLv =>
                                dsimp only at hId hAl2 hBytes hLive
                                subst hId hAl2 hBytes hLive
                                exact ⟨aId, aMut, x0, x1, x2, x3, p0, p1, p2, p3,
                                  rfl, hFind⟩

private theorem ownedHeap_wrap_ok {m : MemoryState} {bAid : AllocId}
    {mB : Mutability} {isMut : Bool}
    {x0 x1 x2 x3 : UInt8} {p0 p1 p2 p3 : Option AllocId}
    (hFind : findAllocation bAid m.allocations =
      some ⟨bAid, 2, mB, [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3],
        true⟩)
    (hMut : (isMut && !Mutability.beq mB .mut) = false) :
    ownedHeapBufValidInMem m isMut wrapTy
      ⟨some bAid, UInt64.ofNat 0, .isize⟩ 1 1 = .ok () := by
  unfold ownedHeapBufValidInMem heapBufValidInMem
  have hW : (!IntWidth.beq
      ({ allocId := some bAid, offsetBytes := UInt64.ofNat 0, width := .isize } :
        PtrVal).width .isize) = false := rfl
  rw [ite_bool_false hW]
  dsimp only
  rw [lay_wrap]
  dsimp only
  rw [ite_bool_false (by decide), ite_bool_false (by decide),
    ite_bool_false (by decide), ite_bool_false (by decide)]
  rw [hFind]
  dsimp only
  have hOff0 : (UInt64.ofNat 0).toNat = 0 := rfl
  have hCap4 : UInt64.toNat 1 * 4 = 4 := rfl
  rw [hOff0, hCap4]
  have hBnd : isInBounds
      ⟨bAid, 2, mB, [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3], true⟩
      0 4 = true := rfl
  have hAl : isAligned
      ⟨bAid, 2, mB, [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3], true⟩
      0 2 = true := rfl
  rw [hBnd, hAl]
  have hChk : (!true || !true || !true) = false := rfl
  have hNotInt : isIntMirTy wrapTy = false := rfl
  have hOne : UInt64.toNat 1 = 1 := rfl
  rw [ite_bool_false hChk, ite_bool_false hMut, ite_bool_false hNotInt, hOne]
  unfold sliceElemsValidV2
  dsimp only [List.drop, List.take]
  rw [decodeValV2_wrap_of_u32 rfl (decU32_4 x0 x1 x2 x3 p0 p1 p2 p3)]
  dsimp only
  have hHdr : (!Nat.beq 0 0 ||
      !Nat.beq [AllocByte.init x0 p0, AllocByte.init x1 p1,
        AllocByte.init x2 p2, AllocByte.init x3 p3].length 4 ||
      !Nat.beq 2 2) = false := rfl
  rw [ite_bool_false hHdr]
  rfl

private theorem decBox_inv {bs : List AllocByte} {hv : Val}
    (h : decodeValV2 profileV2TargetEndian boxWrapTy bs = .ok (some hv)) :
    ∃ (prov : Option AllocId) (off : UInt64),
      hv = .boxPtr ⟨prov, off, .isize⟩ none := by
  have h' : (if !Nat.beq bs.length 8 then Except.error FaultKind.unsupported
      else
        match initBytes? bs, readPtrProv? bs with
        | some pRaw, some prov =>
          Except.ok (some (Val.boxPtr
            ⟨prov, UInt64.ofNat (decodeUInt profileV2TargetEndian pRaw), .isize⟩
            none))
        | _, _ => Except.ok none) = .ok (some hv) := h
  cases hN : Nat.beq bs.length 8 with
  | false => rw [hN] at h'; cases h'
  | true =>
    rw [hN] at h'
    dsimp only [Bool.not] at h'
    rw [ite_bool_false rfl] at h'
    cases hI : initBytes? bs with
    | none => rw [hI] at h'; cases h'
    | some pRaw =>
      cases hP : readPtrProv? bs with
      | none => rw [hI, hP] at h'; cases h'
      | some prov =>
        rw [hI, hP] at h'
        injection h' with h'
        injection h' with h'
        exact ⟨prov, _, h'.symm⟩

private theorem recOwnedValidV2_boxWrap_iff {m : MemoryState} {isMut : Bool}
    {p : PtrVal} :
    recOwnedValidV2 m isMut boxWrapTy (.boxPtr p none) = .ok () ↔
      ownedHeapBufValidInMem m isMut wrapTy p 1 1 = .ok () := by
  unfold recOwnedValidV2
  dsimp only [recOwnedValidAtV2]
  unfold recOwnedWalkV2
  dsimp only [boxWrapTy, recResolveV2]
  have hWf : recTyWfV2 none wrapTy = true := rfl
  rw [ite_bool_true hWf]
  dsimp only
  have hUns : isUnsizedTy wrapTy = false := rfl
  rw [ite_bool_false hUns]
  unfold recEnterBufV2
  dsimp only
  have hNoHeap : (!tyHasHeapHandleV2 wrapTy) = true := rfl
  cases hAid : p.allocId with
  | none =>
    dsimp only
    cases hO : ownedHeapBufValidInMem m isMut wrapTy p 1 1 with
    | error k => constructor <;> intro h <;> cases h
    | ok u =>
      cases u
      rw [ite_bool_true hNoHeap]
  | some aid =>
    have hNotIn : allocIdListContains aid [] = false := rfl
    dsimp only
    rw [ite_bool_false hNotIn]
    dsimp only
    cases hO : ownedHeapBufValidInMem m isMut wrapTy p 1 1 with
    | error k => constructor <;> intro h <;> cases h
    | ok u =>
      cases u
      rw [ite_bool_true hNoHeap]

private theorem recOwnedValidFromV2_boxWrap_imp {m : MemoryState} {isMut : Bool}
    {vis : List AllocId} {p : PtrVal}
    (h : recOwnedValidFromV2 m isMut vis boxWrapTy (.boxPtr p none) = .ok ()) :
    ownedHeapBufValidInMem m isMut wrapTy p 1 1 = .ok () := by
  unfold recOwnedValidFromV2 at h
  dsimp only [recOwnedValidAtV2] at h
  unfold recOwnedWalkV2 at h
  dsimp only [boxWrapTy, recResolveV2] at h
  have hWf : recTyWfV2 none wrapTy = true := rfl
  rw [ite_bool_true hWf] at h
  dsimp only at h
  have hUns : isUnsizedTy wrapTy = false := rfl
  rw [ite_bool_false hUns] at h
  unfold recEnterBufV2 at h
  dsimp only at h
  cases hAid : p.allocId with
  | none =>
    rw [hAid] at h
    dsimp only at h
    cases hO : ownedHeapBufValidInMem m isMut wrapTy p 1 1 with
    | error k => rw [hO] at h; cases h
    | ok u => cases u; rfl
  | some aid =>
    rw [hAid] at h
    dsimp only at h
    cases hIn : allocIdListContains aid vis with
    | true => rw [ite_bool_true hIn] at h; cases h
    | false =>
      rw [ite_bool_false hIn] at h
      dsimp only at h
      cases hO : ownedHeapBufValidInMem m isMut wrapTy p 1 1 with
      | error k => rw [hO] at h; cases h
      | ok u => cases u; rfl

private theorem dupBox_entry {q : Query}
    (hValid : ValidEntryArgsV2 Captured.body_5 q) :
    ∃ (r : PtrVal) (aid bAid : AllocId) (mB : Mutability)
      (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId),
      q.args = [.ptr r] ∧ r.width = .isize ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared boxWrapTy (.ptr r) =
        .ok () ∧
      r.allocId = some aid ∧
      loadIndirectV2 (entryMemoryWithCaller q.callerMem) boxWrapTy
        ⟨aid, r.offsetBytes.toNat⟩ =
        .ok (some (.boxPtr ⟨some bAid, UInt64.ofNat 0, .isize⟩ none)) ∧
      findAllocation bAid q.callerMem.allocations =
        some ⟨bAid, 2, mB,
          [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3], true⟩ := by
  let ⟨v0, r0, hC0, hv0, hR0⟩ := checkArgsMatchV2_cons_iff.mp hValid.2.1
  have hNil := checkArgsMatchV2_nil_iff.mp hR0
  subst hNil
  let ⟨r, hv0Eq, hWr⟩ := (checkValV2_ref_sized_iff rfl).mp hv0
  subst hv0Eq
  have hArgsEq : q.args = [.ptr r] := hC0
  have hRefs := hValid.2.2.1
  rw [hArgsEq] at hRefs
  let ⟨hRefB, _⟩ := refsValid_cons_inv hRefs
  have hRef0 := refValid_of_refsValid hRefB
  have hRef := hRef0
  unfold refValidInMem at hRef
  dsimp only at hRef
  rw [ite_bool_false (by decide), lay_boxWrap] at hRef
  dsimp only at hRef
  cases hAid : r.allocId with
  | none =>
    rw [hAid] at hRef
    dsimp only [Nat.blt, Nat.ble] at hRef
    cases hZ : Nat.beq r.offsetBytes.toNat 0 <;> rw [hZ] at hRef <;> cases hRef
  | some aid =>
    rw [hAid] at hRef
    dsimp only at hRef
    cases hFind : findAllocation aid (entryMemoryWithCaller q.callerMem).allocations with
    | none => rw [hFind] at hRef; cases hRef
    | some a =>
      rw [hFind] at hRef
      dsimp only at hRef
      cases hLive : a.live with
      | false => rw [hLive] at hRef; cases hRef
      | true =>
        rw [hLive] at hRef
        cases hBnd : isInBounds a r.offsetBytes.toNat 8 with
        | false => rw [hBnd] at hRef; cases hRef
        | true =>
          rw [hBnd] at hRef
          cases hAl : isAligned a r.offsetBytes.toNat 3 with
          | false => rw [hAl] at hRef; cases hRef
          | true =>
            rw [hAl] at hRef
            cases hDec : decodeValV2 profileV2TargetEndian boxWrapTy
                ((a.bytes.drop r.offsetBytes.toNat).take 8) with
            | error k => rw [hDec] at hRef; cases hRef
            | ok ov =>
              rw [hDec] at hRef
              cases ov with
              | none => cases hRef
              | some hv =>
                let ⟨prov, off, hHv⟩ := decBox_inv hDec
                rw [hHv] at hRef hDec
                have hLiveG : (!true || !true || !true) = false := rfl
                have hMutG : (Mutability.beq .shared .mut && Nat.blt 0 8 &&
                    !Mutability.beq a.mutability .mut) = false := rfl
                rw [ite_bool_false hLiveG, ite_bool_false hMutG] at hRef
                dsimp only [Mutability.beq] at hRef
                have hOwn : ownedHeapBufValidInMem
                    (entryMemoryWithCaller q.callerMem) false wrapTy
                    ⟨prov, off, .isize⟩ 1 1 = .ok () :=
                  recOwnedValidFromV2_boxWrap_imp hRef
                let ⟨bAid, mB, x0, x1, x2, x3, p0, p1, p2, p3, hP, hFB⟩ :=
                  ownedHeap_wrap_inv hOwn
                rw [hP] at hDec
                have hLoad : loadIndirectV2 (entryMemoryWithCaller q.callerMem)
                    boxWrapTy ⟨aid, r.offsetBytes.toNat⟩ =
                    .ok (some (.boxPtr ⟨some bAid, UInt64.ofNat 0, .isize⟩ none)) := by
                  unfold loadIndirectV2
                  rw [lay_boxWrap]; dsimp only
                  rw [readBytes_ok_of_alloc hFind hLive hBnd hAl]
                  exact hDec
                exact ⟨r, aid, bAid, mB, x0, x1, x2, x3, p0, p1, p2, p3,
                  hArgsEq, hWr, hRef0, hAid, hLoad, hFB⟩

private theorem dupBox_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_5 q) :
    WellFormedV2 (entryProgForBody Captured.program 5) q ∧
    match q.args with
    | [.ptr b] =>
      ∃ (src : PtrVal) (srcId bId : AllocId) (srcAlloc : Allocation)
        (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId),
        readBoxFromRef (entryMemoryWithCaller q.callerMem) false wrapTy b =
          .ok ⟨wrapTy, src, none⟩ ∧
        src.allocId = some srcId ∧
        findAllocation srcId q.callerMem.allocations = some srcAlloc ∧
        srcAlloc.bytes =
          [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] ∧
        (∀ a : Allocation, a ∈ q.callerMem.allocations → a.allocId < bId) ∧
        BehaviorV2 (entryProgForBody Captured.program 5) q
          (TerminalOut.returned
            ⟨.boxPtr ⟨some bId, UInt64.ofNat 0, .isize⟩ none,
              ⟨q.callerMem.allocations ++
                [⟨bId, 2, .mut,
                  [.init x0 none, .init x1 none, .init x2 none,
                    .init x3 none], true⟩]⟩⟩)
    | _ => False := by
  have hCM := hValid.1
  let ⟨r, aid, bAid, mB, x0, x1, x2, x3, p0, p1, p2, p3, hArgsEq, hWr, hRef,
    hAid, hLoad, hFB⟩ := dupBox_entry hValid
  let cm := q.callerMem
  let m0 := entryMemoryWithCaller cm
  let nid := m0.nextAllocId
  let bp : PtrVal := ⟨some bAid, UInt64.ofNat 0, .isize⟩
  let nb : PtrVal := ⟨some nid, UInt64.ofNat 0, .isize⟩
  let A0 : Allocation := ⟨nid, 2, .mut, List.replicate 4 .uninit, true⟩
  let A1 : Allocation := ⟨nid, 2, .mut,
    [.init x0 none, .init x1 none, .init x2 none, .init x3 none], true⟩
  let m2 : MemoryState := ⟨nid + 1, cm.allocations ++ [A0], []⟩
  let m3 : MemoryState := ⟨nid + 1, cm.allocations ++ [A1], []⟩
  let prg := entryProgForBody Captured.program 5
  let L1 : List LocalSlot :=
    [.immediate none, .immediate (some (.ptr r)), .immediate none]
  let L2 : List LocalSlot :=
    [.immediate none, .immediate (some (.ptr r)), .immediate (some (.ptr r))]
  let L3 : List LocalSlot :=
    [.immediate (some (.boxPtr nb none)), .immediate (some (.ptr r)),
     .immediate none]
  let L4 : List LocalSlot :=
    [.immediate (some (.boxPtr nb none)), .immediate (some (.ptr r)), .dead]
  have hFB2 : findAllocation bAid m2.allocations =
      some ⟨bAid, 2, mB,
        [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3], true⟩ :=
    findAllocation_append_left hFB
  have hRead : readBoxFromRef m0 false wrapTy r = .ok ⟨wrapTy, bp, none⟩ := by
    have hOwnData : (!isOwnedDataTyV2 wrapTy) = false := rfl
    have hUns : isUnsizedTy wrapTy = false := rfl
    have hBox : boxValidInMem m0 false ⟨wrapTy, bp, none⟩ = .ok () := by
      unfold boxValidInMem boxPointeeValidInMem
      dsimp only
      rw [ite_bool_false hOwnData, ite_bool_false hUns]
      exact ownedHeap_wrap_ok (isMut := false) (m := m0) hFB rfl
    unfold readBoxFromRef
    rw [ite_bool_false rfl]; dsimp only
    rw [hRef]; dsimp only
    rw [hAid]; dsimp only
    rw [hLoad]; dsimp only
    rw [hBox]
  let ctx : BodyCtx := ⟨Captured.program, 5, Captured.body_5⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl
    (by unfold BodyStaticAdmittedV2; decide) hValid
  rw [hArgsEq] at hInit
  have hChkR : checkValV2 (.ptr r) (.ref .shared boxWrapTy) = true :=
    (checkValV2_ref_sized_iff rfl).mpr ⟨r, rfl, hWr⟩
  have hS1 : evalStepV2 prg (stateV2 (frameV2 5 0 1 L1) cm m0) =
      .step (stateV2 (frameV2 5 0 2 L2) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl hRef)
      (writePlaceDestV2_immediate_ok hChkR rfl rfl)
  have hRefs1 : refsValidInMemList m0 [.ref .shared boxWrapTy] [.ptr r] = true := by
    change (refsValidInMem m0 (.ref .shared boxWrapTy) (.ptr r) && true) = true
    rw [refsValidInMem_of_refValid hRef]; rfl
  have hDisj1 : spansPairwiseDisjoint
      (refAccessSpansList [.ref .shared boxWrapTy] [.ptr r]) = true := by
    change spansPairwiseDisjoint (refAccessSpans (.ref .shared boxWrapTy) (.ptr r) ++ []) = true
    rw [List.append_nil]; exact spansDisjoint_single
  have hRefBp2 : refValidInMem m2 .shared wrapTy (.ptr bp) = .ok () :=
    refValid_wrap_of rfl hFB2 rfl rfl rfl rfl (decU32_4 x0 x1 x2 x3 p0 p1 p2 p3)
  have hRefs2 : refsValidInMemList m2 [refWrapTy] [.ptr bp] = true := by
    change (refsValidInMem m2 refWrapTy (.ptr bp) && true) = true
    rw [refsValidInMem_of_refValid hRefBp2]; rfl
  have hCall : evalStepV2 prg (stateV2 (frameV2 5 0 2 L2) cm m0) =
      .step (stackStateV2
        [{ defId := 0, blockIdx := 0, stmtIdx := 0,
           locals := [.immediate none, .immediate (some (.ptr bp)), .dead],
           retDst? := some ⟨0, []⟩, retTarget? := some 1 },
         frameV2 5 0 2 L3] cm m2) :=
    evalStepV2_callVia_boxClone_ok (callers := []) (calleeBody := Captured.body_0)
      (pointee := wrapTy) (pt := wrapTy) (dstTy := boxWrapTy) (retTy := wrapTy)
      (lay := ⟨4, 2⟩) (selfPtr := r) (newPtr := nb) (b := ⟨wrapTy, bp, none⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide) lay_wrap
      rfl rfl (by intro h; cases h) hRefs1 hDisj1 rfl hRead rfl rfl rfl
      (writePlaceV2_immediate_ok rfl rfl rfl) rfl rfl hRefs2 rfl rfl
  have hLoadSrc : loadIndirectV2 m2 u32Ty ⟨bAid, 0⟩ =
      .ok (some (.scalar ⟨.i32, false, xBits x0 x1 x2 x3⟩)) := by
    unfold loadIndirectV2; rw [lay_u32]; dsimp only
    rw [readBytes_ok_of_alloc hFB2 rfl rfl rfl]
    exact decU32_4 x0 x1 x2 x3 p0 p1 p2 p3
  have hCallee := body0_run 5 (callers := [frameV2 5 0 2 L3]) (cm := cm) (m := m2)
    (pv := bp) (rd := some ⟨0, []⟩) (rt := some 1)
    rfl hFB2 rfl rfl rfl hLoadSrc rfl rfl (xBits_trunc x0 x1 x2 x3)
  have hLt0 := entry_allocId_lt cm
  have hFA0 : findAllocation nid m2.allocations = some A0 := by
    change findAllocation nid (cm.allocations ++ [A0]) = some A0
    rw [findAllocation_append_of_lt hLt0]
    exact findAllocation_cons_eq (Nat.beq_refl nid)
  have hWrBytes : writeBytes m2 ⟨nid, (UInt64.ofNat 0).toNat⟩ 2
      [.init x0 none, .init x1 none, .init x2 none, .init x3 none] = .ok m3 := by
    rw [writeBytes_nonempty_ok_of_alloc rfl hFA0 rfl rfl rfl rfl]
    dsimp only [List.take, List.drop, List.nil_append, List.append_nil]
    change Except.ok ⟨nid + 1, replaceAllocation A1 (cm.allocations ++ [A0]), []⟩ = .ok m3
    rw [replaceAllocation_append_of_lt hLt0,
      replaceAllocation_cons_eq (Nat.beq_refl nid)]
  have hChkRet : checkValV2 (.tuple [.scalar ⟨.i32, false, xBits x0 x1 x2 x3⟩])
      wrapTy = true :=
    checkValV2_struct_iff.mpr ⟨[.scalar ⟨.i32, false, xBits x0 x1 x2 x3⟩], rfl,
      checkValV2List_cons_iff.mpr ⟨.scalar ⟨.i32, false, xBits x0 x1 x2 x3⟩, [],
        rfl, checkValV2_int_iff.mpr ⟨_, rfl, xBits_trunc x0 x1 x2 x3⟩,
        checkValV2List_nil_iff.mpr rfl⟩⟩
  have hEncRet : encodeValV2 profileV2TargetEndian wrapTy
      (.tuple [.scalar ⟨.i32, false, xBits x0 x1 x2 x3⟩]) =
      .ok [.init x0 none, .init x1 none, .init x2 none, .init x3 none] := by
    rw [encodeValV2_wrap (xBits_trunc x0 x1 x2 x3), u32Bytes_xBits]
  have hRetCall : evalStepV2 prg
      (stackStateV2
        [{ defId := 0, blockIdx := 0, stmtIdx := 4,
           locals := [.immediate (some (.tuple [.scalar ⟨.i32, false, xBits x0 x1 x2 x3⟩])),
             .immediate (some (.ptr bp)), .dead],
           retDst? := some ⟨0, []⟩, retTarget? := some 1 },
         frameV2 5 0 2 L3] cm m2) =
      .step (stateV2 (frameV2 5 1 0 L3) cm m3) :=
    evalStepV2_return_callVia_boxClone_ok (rest := []) (pointee := wrapTy)
      (lay := ⟨4, 2⟩) (pB := nb) (aid := nid)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by rw [hChkRet]; rfl) rfl lay_wrap rfl rfl hEncRet hWrBytes
  have hFA1 : findAllocation nid m3.allocations = some A1 := by
    change findAllocation nid (cm.allocations ++ [A1]) = some A1
    rw [findAllocation_append_of_lt hLt0]
    exact findAllocation_cons_eq (Nat.beq_refl nid)
  have hRefs3 : refsValidInMem m3 boxWrapTy (.boxPtr nb none) = true := by
    unfold refsValidInMem ownedValidInMem
    rw [recOwnedValidV2_boxWrap_iff.mpr (ownedHeap_wrap_ok (isMut := true) hFA1 rfl)]
  have hRetFinal : evalStepV2 prg (stateV2 (frameV2 5 1 1 L4) cm m3) =
      .done (.returned ⟨.boxPtr nb none, ⟨cm.allocations ++ [A1]⟩⟩) := by
    have hStep := evalStepV2_return_ok (p := prg) (body := Captured.body_5)
      (defId := 5) (b := 1) (i := 1)
      (l := L4) (cm := cm) (m := m3) (retTy := boxWrapTy)
      (retVal := .boxPtr nb none)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hRefs3 rfl
    rw [extractReturnMemoryV2_append hCM,
      calleeLiveAllocations_cons_keep (a := A1) rfl
        (natNotElem_entry_callerIds cm 0) rfl rfl] at hStep
    exact hStep
  have hRuns : RunsV2 prg
      (fun o => o = .returned ⟨.boxPtr nb none, ⟨cm.allocations ++ [A1]⟩⟩)
      (stateV2 (frameV2 5 0 0
        [.immediate none, .immediate (some (.ptr r)), .dead]) cm m0) :=
    runsV2_step rfl <| runsV2_step hS1 <| runsV2_step hCall <|
    runsToV2_runsV2 hCallee <|
    runsV2_step hRetCall <| runsV2_step rfl <|
    runsV2_done hRetFinal rfl
  have hRes := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨hRes.1, ?_⟩
  rw [hArgsEq]
  exact ⟨bp, bAid, nid,
    ⟨bAid, 2, mB, [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3], true⟩,
    x0, x1, x2, x3, p0, p1, p2, p3, hRead, rfl, hFB, rfl,
    entry_allocId_lt cm, hRes.2⟩

/-! ## `body_6`: `checked_sum_or_abort` (`panicAbort` + `wrappingAdd`) -/

private theorem u64_sub_max_eq {bb : BitVec 128}
    (hTb : truncateBits .i64 bb = bb) :
    evalBinOp .sub (.scalar ⟨.i64, false, BitVec.ofNat 128 18446744073709551615⟩)
        (.scalar ⟨.i64, false, bb⟩) =
      .ok (.scalar ⟨.i64, false,
        BitVec.ofNat 128 (18446744073709551615 - bb.toNat)⟩) := by
  have hLt64 : bb.toNat < intWidthModulus .i64 := by
    rw [intWidthModulus_eq_pow]; exact bits_lt_of_trunc hTb
  have hMaxLt : (BitVec.ofNat 128 18446744073709551615).toNat <
      intWidthModulus .i64 := by decide
  rw [evalBinOp_sub_unsigned_eq .i64 hMaxLt hLt64]
  apply congrArg (Except.ok ∘ Val.scalar ∘ ScalarVal.mk .i64 false ∘ BitVec.ofNat 128)
  have hLeMax : bb.toNat ≤ 18446744073709551615 := Nat.le_pred_of_lt hLt64
  have hLeMod : bb.toNat ≤ 18446744073709551616 := Nat.le_of_lt hLt64
  have hDiffLt : 18446744073709551615 - bb.toNat < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  change (18446744073709551615 + (18446744073709551616 - bb.toNat)) %
      18446744073709551616 = 18446744073709551615 - bb.toNat
  have hSumEq : 18446744073709551615 + (18446744073709551616 - bb.toNat) =
      (18446744073709551615 - bb.toNat) + 18446744073709551616 := by
    have h1 : 18446744073709551615 + (18446744073709551616 - bb.toNat) =
        (18446744073709551615 - bb.toNat) + bb.toNat +
          (18446744073709551616 - bb.toNat) := by
      rw [Nat.sub_add_cancel hLeMax]
    rw [h1, Nat.add_assoc, Nat.add_comm bb.toNat, Nat.sub_add_cancel hLeMod]
  rw [hSumEq, Nat.add_mod_right, Nat.mod_eq_of_lt hDiffLt]

private theorem u64_le_eq {ba bd : BitVec 128}
    (hTa : truncateBits .i64 ba = ba) (hTd : truncateBits .i64 bd = bd) :
    evalBinOp .le (.scalar ⟨.i64, false, ba⟩) (.scalar ⟨.i64, false, bd⟩) =
      .ok (.bool (Nat.ble ba.toNat bd.toNat)) := by
  have hDa : decodeScalar ⟨.i64, false, ba⟩ = Int.ofNat ba.toNat := by
    unfold decodeScalar; rw [hTa]; rfl
  have hDd : decodeScalar ⟨.i64, false, bd⟩ = Int.ofNat bd.toNat := by
    unfold decodeScalar; rw [hTd]; rfl
  rw [(evalBinOp_cmp_eq .i64 false ba bd).2.2.2.1, hDa, hDd]
  apply congrArg (Except.ok ∘ Val.bool)
  cases hB : Nat.ble ba.toNat bd.toNat with
  | true =>
    exact decide_eq_true (Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hB))
  | false =>
    refine decide_eq_false (fun hIntLe => ?_)
    rw [Nat.ble_eq_true_of_le (Int.ofNat_le.mp hIntLe)] at hB
    cases hB

private theorem u64_wrappingAdd_inBounds {ba bb : BitVec 128}
    (hTa : truncateBits .i64 ba = ba) (hTb : truncateBits .i64 bb = bb)
    (hSum : ba.toNat + bb.toNat < Nat.pow 2 64) :
    evalBinOp (sysrootNumBinOp .wrappingAdd)
        (.scalar ⟨.i64, false, ba⟩) (.scalar ⟨.i64, false, bb⟩) =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 (ba.toNat + bb.toNat)⟩) := by
  have hLtA : ba.toNat < intWidthModulus .i64 := by
    rw [intWidthModulus_eq_pow]; exact bits_lt_of_trunc hTa
  have hLtB : bb.toNat < intWidthModulus .i64 := by
    rw [intWidthModulus_eq_pow]; exact bits_lt_of_trunc hTb
  dsimp only [sysrootNumBinOp]
  rw [evalBinOp_add_unsigned_eq .i64 hLtA hLtB, intWidthModulus_eq_pow]
  exact congrArg
    (Except.ok ∘ Val.scalar ∘ ScalarVal.mk .i64 false ∘ BitVec.ofNat 128)
    (Nat.mod_eq_of_lt hSum)

private theorem checkedSum_runs (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_6 q) :
    ∃ (ba bb : BitVec 128),
      q.args = [.scalar ⟨.i64, false, ba⟩, .scalar ⟨.i64, false, bb⟩] ∧
      truncateBits .i64 ba = ba ∧ truncateBits .i64 bb = bb ∧
      let ok := Nat.ble ba.toNat (18446744073709551615 - bb.toNat)
      let out : TerminalOut :=
        if ok = true then
          .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (ba.toNat + bb.toNat)⟩,
            q.callerMem⟩
        else
          .aborted q.callerMem
      WellFormedV2 (entryProgForBody Captured.program 6) q ∧
      BehaviorV2 (entryProgForBody Captured.program 6) q out ∧
      ∀ o, BehaviorV2 (entryProgForBody Captured.program 6) q o → o = out := by
  have hCM := hValid.1
  let ⟨v0, r0, hC0, hv0, hR0⟩ := checkArgsMatchV2_cons_iff.mp hValid.2.1
  let ⟨v1, r1, hC1, hv1, hR1⟩ := checkArgsMatchV2_cons_iff.mp hR0
  have hNil := checkArgsMatchV2_nil_iff.mp hR1
  subst hNil hC1
  let ⟨ba, hv0Eq, hTa⟩ := checkValV2_int_iff.mp hv0
  let ⟨bb, hv1Eq, hTb⟩ := checkValV2_int_iff.mp hv1
  subst hv0Eq hv1Eq
  have hArgsEq : q.args = [.scalar ⟨.i64, false, ba⟩, .scalar ⟨.i64, false, bb⟩] :=
    hC0
  let cm := q.callerMem
  let m0 := entryMemoryWithCaller cm
  let prg := entryProgForBody Captured.program 6
  let va : Val := .scalar ⟨.i64, false, ba⟩
  let vb : Val := .scalar ⟨.i64, false, bb⟩
  let diffN : Nat := 18446744073709551615 - bb.toNat
  let diffB : BitVec 128 := BitVec.ofNat 128 diffN
  let diffV : Val := .scalar ⟨.i64, false, diffB⟩
  have hDiffLt64 : diffN < Nat.pow 2 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  have hDiffToNat : diffB.toNat = diffN :=
    toNat_bvOfNat_128_lt (Nat.lt_trans hDiffLt64 (by decide))
  have hTdiff : truncateBits .i64 diffB = diffB := by
    apply bitVec_eq_of_toNat_eq
    rw [toNat_truncateBits, intWidthModulus_eq_pow, hDiffToNat]
    exact Nat.mod_eq_of_lt hDiffLt64
  have hChkDiff : checkValV2 diffV u64Ty = true :=
    checkValV2_int_iff.mpr ⟨diffB, rfl, hTdiff⟩
  let ok : Bool := Nat.ble ba.toNat diffN
  let ctx : BodyCtx := ⟨Captured.program, 6, Captured.body_6⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl
    (by unfold BodyStaticAdmittedV2; decide) hValid
  rw [hArgsEq] at hInit
  have hS3 : evalStepV2 prg
      (stateV2 (frameV2 6 0 3
        [.immediate none, .immediate (some va), .immediate (some vb),
         .immediate (some .unit), .immediate none, .immediate none,
         .dead, .dead, .dead, .dead, .dead]) cm m0) =
      .step (stateV2 (frameV2 6 0 4
        [.immediate none, .immediate (some va), .immediate (some vb),
         .immediate (some .unit), .immediate none, .immediate (some va),
         .dead, .dead, .dead, .dead, .dead]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok hv0 rfl rfl)
  have hS6 : evalStepV2 prg
      (stateV2 (frameV2 6 0 6
        [.immediate none, .immediate (some va), .immediate (some vb),
         .immediate (some .unit), .immediate none, .immediate (some va),
         .immediate none, .immediate none, .dead, .dead, .dead]) cm m0) =
      .step (stateV2 (frameV2 6 0 7
        [.immediate none, .immediate (some va), .immediate (some vb),
         .immediate (some .unit), .immediate none, .immediate (some va),
         .immediate none, .immediate (some vb), .dead, .dead, .dead]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok hv1 rfl rfl)
  have hS7 : evalStepV2 prg
      (stateV2 (frameV2 6 0 7
        [.immediate none, .immediate (some va), .immediate (some vb),
         .immediate (some .unit), .immediate none, .immediate (some va),
         .immediate none, .immediate (some vb), .dead, .dead, .dead]) cm m0) =
      .step (stateV2 (frameV2 6 0 8
        [.immediate none, .immediate (some va), .immediate (some vb),
         .immediate (some .unit), .immediate none, .immediate (some va),
         .immediate (some diffV), .immediate none, .dead, .dead, .dead]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl (by
      have hConst : evalPrimitiveOperandV2 Captured.body_6.locals
          [.immediate none, .immediate (some va), .immediate (some vb),
           .immediate (some .unit), .immediate none, .immediate (some va),
           .immediate none, .immediate (some vb), .dead, .dead, .dead] m0
          (.constant ⟨u64Ty, .scalar (BitVec.ofNat 128 18446744073709551615)⟩) =
          .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 18446744073709551615⟩,
            [.immediate none, .immediate (some va), .immediate (some vb),
             .immediate (some .unit), .immediate none, .immediate (some va),
             .immediate none, .immediate (some vb), .dead, .dead, .dead], m0) :=
        rfl
      have hMove : evalPrimitiveOperandV2 Captured.body_6.locals
          [.immediate none, .immediate (some va), .immediate (some vb),
           .immediate (some .unit), .immediate none, .immediate (some va),
           .immediate none, .immediate (some vb), .dead, .dead, .dead] m0
          (.move ⟨7, []⟩) =
          .ok (vb,
            [.immediate none, .immediate (some va), .immediate (some vb),
             .immediate (some .unit), .immediate none, .immediate (some va),
             .immediate none, .immediate none, .dead, .dead, .dead], m0) := rfl
      unfold evalRvalueV2
      dsimp only
      rw [hConst]; dsimp only; rw [hMove]; dsimp only
      rw [u64_sub_max_eq hTb])
      (writePlaceDestV2_immediate_ok hChkDiff rfl rfl)
  have hS9 : evalStepV2 prg
      (stateV2 (frameV2 6 0 9
        [.immediate none, .immediate (some va), .immediate (some vb),
         .immediate (some .unit), .immediate none, .immediate (some va),
         .immediate (some diffV), .dead, .dead, .dead, .dead]) cm m0) =
      .step (stateV2 (frameV2 6 0 10
        [.immediate none, .immediate (some va), .immediate (some vb),
         .immediate (some .unit), .immediate (some (.bool ok)), .immediate none,
         .immediate none, .dead, .dead, .dead, .dead]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl (by
      have hL : evalPrimitiveOperandV2 Captured.body_6.locals
          [.immediate none, .immediate (some va), .immediate (some vb),
           .immediate (some .unit), .immediate none, .immediate (some va),
           .immediate (some diffV), .dead, .dead, .dead, .dead] m0
          (.move ⟨5, []⟩) =
          .ok (va,
            [.immediate none, .immediate (some va), .immediate (some vb),
             .immediate (some .unit), .immediate none, .immediate none,
             .immediate (some diffV), .dead, .dead, .dead, .dead], m0) := rfl
      have hR : evalPrimitiveOperandV2 Captured.body_6.locals
          [.immediate none, .immediate (some va), .immediate (some vb),
           .immediate (some .unit), .immediate none, .immediate none,
           .immediate (some diffV), .dead, .dead, .dead, .dead] m0
          (.move ⟨6, []⟩) =
          .ok (diffV,
            [.immediate none, .immediate (some va), .immediate (some vb),
             .immediate (some .unit), .immediate none, .immediate none,
             .immediate none, .dead, .dead, .dead, .dead], m0) := rfl
      unfold evalRvalueV2
      dsimp only
      rw [hL]; dsimp only; rw [hR]; dsimp only
      rw [u64_le_eq hTa hTdiff, hDiffToNat])
      (writePlaceDestV2_immediate_ok rfl rfl rfl)
  refine ⟨ba, bb, hArgsEq, hTa, hTb, ?_⟩
  cases hOk : ok with
  | true =>
    have hLeDiff : ba.toNat ≤ 18446744073709551615 - bb.toNat :=
      Nat.le_of_ble_eq_true hOk
    have hSumLt : ba.toNat + bb.toNat < Nat.pow 2 64 := by
      have hBbLt : bb.toNat < Nat.pow 2 64 := bits_lt_of_trunc hTb
      have hBbLe : bb.toNat ≤ 18446744073709551615 := Nat.le_pred_of_lt hBbLt
      have hSumLe : ba.toNat + bb.toNat ≤ 18446744073709551615 := by
        have h1 := Nat.add_le_add_right hLeDiff bb.toNat
        rw [Nat.sub_add_cancel hBbLe] at h1
        exact h1
      exact Nat.lt_of_le_of_lt hSumLe (by decide)
    let sumB : BitVec 128 := BitVec.ofNat 128 (ba.toNat + bb.toNat)
    let sumV : Val := .scalar ⟨.i64, false, sumB⟩
    have hTsum : truncateBits .i64 sumB = sumB := by
      apply bitVec_eq_of_toNat_eq
      rw [toNat_truncateBits, intWidthModulus_eq_pow,
        toNat_bvOfNat_128_lt (Nat.lt_trans hSumLt (by decide))]
      exact Nat.mod_eq_of_lt hSumLt
    have hChkSum : checkValV2 sumV u64Ty = true :=
      checkValV2_int_iff.mpr ⟨sumB, rfl, hTsum⟩
    have hB1s6 : evalStepV2 prg
        (stateV2 (frameV2 6 1 6
          [.immediate none, .immediate (some va), .immediate (some vb),
           .dead, .dead, .dead, .dead, .dead, .dead,
           .immediate none, .dead]) cm m0) =
        .step (stateV2 (frameV2 6 1 7
          [.immediate none, .immediate (some va), .immediate (some vb),
           .dead, .dead, .dead, .dead, .dead, .dead,
           .immediate (some va), .dead]) cm m0) :=
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_copy_ok rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hv0 rfl rfl)
    have hB1s8 : evalStepV2 prg
        (stateV2 (frameV2 6 1 8
          [.immediate none, .immediate (some va), .immediate (some vb),
           .dead, .dead, .dead, .dead, .dead, .dead,
           .immediate (some va), .immediate none]) cm m0) =
        .step (stateV2 (frameV2 6 1 9
          [.immediate none, .immediate (some va), .immediate (some vb),
           .dead, .dead, .dead, .dead, .dead, .dead,
           .immediate (some va), .immediate (some vb)]) cm m0) :=
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_copy_ok rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hv1 rfl rfl)
    have hB1term : evalStepV2 prg
        (stateV2 (frameV2 6 1 9
          [.immediate none, .immediate (some va), .immediate (some vb),
           .dead, .dead, .dead, .dead, .dead, .dead,
           .immediate (some va), .immediate (some vb)]) cm m0) =
        .step (stateV2 (frameV2 6 3 0
          [.immediate (some sumV), .immediate (some va), .immediate (some vb),
           .dead, .dead, .dead, .dead, .dead, .dead,
           .immediate none, .immediate none]) cm m0) :=
      evalStepV2_sysrootNum_ok rfl rfl rfl rfl rfl rfl
        (u64_wrappingAdd_inBounds hTa hTb hSumLt)
        (writePlaceV2_immediate_ok hChkSum rfl rfl)
    have hRuns : RunsV2 prg (fun o => o = .returned ⟨sumV, cm⟩)
        (stateV2 (frameV2 6 0 0
          [.immediate none, .immediate (some va), .immediate (some vb),
           .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) cm m0) :=
      runsV2_step rfl <| runsV2_step rfl <| runsV2_step rfl <|
      runsV2_step hS3 <| runsV2_step rfl <| runsV2_step rfl <|
      runsV2_step hS6 <| runsV2_step hS7 <| runsV2_step rfl <|
      runsV2_step (by rw [hOk] at hS9; exact hS9) <|
      runsV2_step rfl <|
      runsV2_step rfl <| runsV2_step rfl <| runsV2_step rfl <|
      runsV2_step rfl <| runsV2_step rfl <| runsV2_step rfl <|
      runsV2_step hB1s6 <| runsV2_step rfl <| runsV2_step hB1s8 <|
      runsV2_step hB1term <|
      runsV2_step rfl <| runsV2_step rfl <|
      runsV2_done
        (evalStepV2_return_entry_ok (p := prg) (body := Captured.body_6)
          (defId := 6) (b := 3) (i := 2) hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        rfl
    have hRes := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
    dsimp only
    rw [ite_bool_true hOk]
    exact ⟨hRes.1, hRes.2, fun _ hB => behaviorV2_eq_of_runsV2 hInit hRuns hB⟩
  | false =>
    have hAbort : evalStepV2 prg
        (stateV2 (frameV2 6 2 3
          [.immediate none, .immediate (some va), .immediate (some vb),
           .immediate (some .unit), .immediate none, .dead, .dead, .dead,
           .immediate none, .dead, .dead]) cm m0) =
        .done (.aborted cm) :=
      evalStepV2_coreCall_panicAbort_rodata_entry_ok (callers := []) hCM
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hRuns : RunsV2 prg (fun o => o = .aborted cm)
        (stateV2 (frameV2 6 0 0
          [.immediate none, .immediate (some va), .immediate (some vb),
           .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]) cm m0) :=
      runsV2_step rfl <| runsV2_step rfl <| runsV2_step rfl <|
      runsV2_step hS3 <| runsV2_step rfl <| runsV2_step rfl <|
      runsV2_step hS6 <| runsV2_step hS7 <| runsV2_step rfl <|
      runsV2_step (by rw [hOk] at hS9; exact hS9) <|
      runsV2_step rfl <|
      runsV2_step rfl <| runsV2_step rfl <| runsV2_step rfl <|
      runsV2_done hAbort rfl
    have hRes := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
    dsimp only
    rw [ite_bool_false hOk]
    exact ⟨hRes.1, hRes.2, fun _ hB => behaviorV2_eq_of_runsV2 hInit hRuns hB⟩

private theorem checkedSum_allowAbort :
    BodySatisfiesSafeContractV2 Captured.program 6 Captured.body_6
      Spec.checkedSumAllowAbort := by
  refine ⟨rfl, by unfold BodyStaticAdmittedV2; decide, fun q hValid _ => ?_⟩
  let ⟨ba, bb, hArgsEq, hTa, hTb, hWf, _, hUnique⟩ := checkedSum_runs q hValid
  refine ⟨hWf, fun o hBeh => ?_⟩
  have hO := hUnique o hBeh
  subst hO
  cases hOk : Nat.ble ba.toNat (18446744073709551615 - bb.toNat) with
  | true =>
    have hLeDiff : ba.toNat ≤ 18446744073709551615 - bb.toNat :=
      Nat.le_of_ble_eq_true hOk
    have hBbLe : bb.toNat ≤ 18446744073709551615 :=
      Nat.le_pred_of_lt (bits_lt_of_trunc hTb)
    have hSumLe : ba.toNat + bb.toNat ≤ 18446744073709551615 := by
      have h1 := Nat.add_le_add_right hLeDiff bb.toNat
      rw [Nat.sub_add_cancel hBbLe] at h1; exact h1
    have hSumLt128 : ba.toNat + bb.toNat < Nat.pow 2 128 :=
      Nat.lt_of_le_of_lt hSumLe (by decide)
    unfold SafeContractV2.post Spec.checkedSumAllowAbort Spec.checkedSumPostReturn
    dsimp only
    rw [hArgsEq]
    exact ⟨rfl, rfl, toNat_bvOfNat_128_lt hSumLt128, rfl⟩
  | false =>
    have hGtDiff : 18446744073709551615 - bb.toNat < ba.toNat := by
      cases Nat.lt_or_ge (18446744073709551615 - bb.toNat) ba.toNat with
      | inl h => exact h
      | inr h => rw [Nat.ble_eq_true_of_le h] at hOk; cases hOk
    have hBbLe : bb.toNat ≤ 18446744073709551615 :=
      Nat.le_pred_of_lt (bits_lt_of_trunc hTb)
    have hGe64 : Nat.pow 2 64 ≤ ba.toNat + bb.toNat := by
      have h1 := Nat.add_lt_add_right hGtDiff bb.toNat
      rw [Nat.sub_add_cancel hBbLe] at h1
      exact h1
    unfold SafeContractV2.post Spec.checkedSumAllowAbort
    dsimp only
    rw [hArgsEq]
    exact ⟨rfl, hGe64, rfl⟩

private theorem checkedSum_noAbort :
    BodySatisfiesSafeContractV2 Captured.program 6 Captured.body_6
      Spec.checkedSumNoAbort := by
  refine ⟨rfl, by unfold BodyStaticAdmittedV2; decide, fun q hValid hPre => ?_⟩
  let ⟨ba, bb, hArgsEq, hTa, hTb, hWf, _, hUnique⟩ := checkedSum_runs q hValid
  unfold Spec.checkedSumNoAbort Spec.checkedSumInBounds at hPre
  dsimp only at hPre
  rw [hArgsEq] at hPre
  have hLeDiff : ba.toNat ≤ 18446744073709551615 - bb.toNat := by
    have hLeMax : ba.toNat + bb.toNat ≤ 18446744073709551615 :=
      Nat.le_pred_of_lt hPre
    exact Nat.le_sub_of_add_le hLeMax
  have hOk : Nat.ble ba.toNat (18446744073709551615 - bb.toNat) = true :=
    Nat.ble_eq_true_of_le hLeDiff
  refine ⟨hWf, fun o hBeh => ?_⟩
  have hO := hUnique o hBeh
  subst hO
  rw [ite_bool_true hOk]
  unfold SafeContractV2.post Spec.checkedSumNoAbort Spec.checkedSumPostReturn
  dsimp only
  rw [hArgsEq]
  exact ⟨rfl, rfl,
    toNat_bvOfNat_128_lt (Nat.lt_trans hPre (by decide)), rfl⟩

/-! ## Top-Level Crate Verification Theorem -/

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
        fun q hV _ => (wrapClone_correct q hV).1⟩
    | succ d1 =>
      cases d1 with
      | zero =>
        cases hBody
        exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
          fun q hV _ => (wrapEq_correct q hV).1⟩
      | succ d2 =>
        cases d2 with
        | zero =>
          cases hBody
          exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
            fun q hV _ => (eqRef_correct q hV).1⟩
        | succ d3 =>
          cases d3 with
          | zero =>
            cases hBody
            exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
              fun q hV _ => (neVal_correct q hV).1⟩
          | succ d4 =>
            cases d4 with
            | zero =>
              cases hBody
              exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
                fun q hV _ => (eqDirect_correct q hV).1⟩
            | succ d5 =>
              cases d5 with
              | zero =>
                cases hBody
                exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
                  fun q hV _ => (dupBox_correct q hV).1⟩
              | succ d6 =>
                cases d6 with
                | zero =>
                  cases hBody
                  exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
                    fun q hV _ => (checkedSum_allowAbort.2.2 q hV trivial).1⟩
                | succ _ => cases hBody
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, checkedSum_allowAbort, checkedSum_noAbort⟩
    · intro q hV; exact (wrapClone_correct q hV).2
    · intro q hV; exact (wrapEq_correct q hV).2
    · intro q hV; exact (eqRef_correct q hV).2
    · intro q hV; exact (neVal_correct q hV).2
    · intro q hV; exact (eqDirect_correct q hV).2
    · intro q hV; exact (dupBox_correct q hV).2

end Proof
