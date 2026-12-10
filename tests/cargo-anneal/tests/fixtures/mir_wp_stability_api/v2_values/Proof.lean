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
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
public import Expected
import Anneal.MirWp
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Shared Helpers -/

private abbrev u32Ty : MirTy := .int .i32 false
private abbrev u8Ty : MirTy := .int .i8 false
private abbrev usizeTy : MirTy := .int .isize false

private abbrev tagLayout : AdtEnumLayout := {
  id := 224816979
  size := 8
  alignLog2 := 2
  discrWidth := .isize
  discrSigned := true
  discriminants := [0, 1]
  tagOffset := 0
  tagWidth := .i32
  tagSigned := false
  tagValidStart := 0
  tagValidEnd := 1
  encoding := .direct
}

private abbrev tagEmptyTy : MirTy := .struct_ ⟨45632958, 8, 2, []⟩ []
private abbrev tagValueTy : MirTy := .struct_ ⟨1702639841, 8, 2, [4]⟩ [u32Ty]
private abbrev tagTy : MirTy := .adtEnum tagLayout [tagEmptyTy, tagValueTy]
private abbrev pairTy : MirTy :=
  .struct_ ⟨3293440332, 32, 3, [0, 24]⟩ [.vec u8Ty, .box u32Ty]

private theorem u32_bits_lt {b : BitVec 128} (hT : truncateBits .i32 b = b) :
    b.toNat < Nat.pow 2 32 := by
  have hMod : b.toNat % Nat.pow 2 32 = b.toNat := by
    have hEq := congrArg BitVec.toNat hT
    rw [toNat_truncateBits] at hEq
    exact hEq
  rw [← hMod]
  exact Nat.mod_lt _ (by decide)

private theorem toNat_bvOfNat_128_lt {n : Nat} (hLt : n < Nat.pow 2 128) :
    (BitVec.ofNat 128 n).toNat = n :=
  Nat.mod_eq_of_lt hLt

private theorem truncateBits_i32_ofNat_mod (n : Nat) :
    truncateBits .i32 (BitVec.ofNat 128 (n % Nat.pow 2 32)) =
      BitVec.ofNat 128 (n % Nat.pow 2 32) := by
  have hLt32 : n % Nat.pow 2 32 < Nat.pow 2 32 := Nat.mod_lt _ (by decide)
  exact truncateBits_i32_of_lt hLt32

private theorem wrappingAdd_u32_eq {b₁ b₂ : BitVec 128}
    (hT₁ : truncateBits .i32 b₁ = b₁) (hT₂ : truncateBits .i32 b₂ = b₂) :
    evalBinOp (sysrootNumBinOp .wrappingAdd)
        (.scalar ⟨.i32, false, b₁⟩) (.scalar ⟨.i32, false, b₂⟩) =
      .ok (.scalar ⟨.i32, false,
        BitVec.ofNat 128 ((b₁.toNat + b₂.toNat) % Nat.pow 2 32)⟩) := by
  dsimp only [sysrootNumBinOp]
  exact evalBinOp_add_unsigned_eq .i32 (u32_bits_lt hT₁) (u32_bits_lt hT₂)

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

private theorem refValid_u32_inv {m : MemoryState} {p : PtrVal}
    (h : refValidInMem m .shared u32Ty (.ptr p) = .ok ()) :
    ∃ (aid : AllocId) (sr : ScalarVal),
      p.allocId = some aid ∧
      loadIndirectV2 m u32Ty ⟨aid, p.offsetBytes.toNat⟩ =
        .ok (some (.scalar sr)) ∧
      sr.width = .i32 ∧ sr.signed = false ∧
      truncateBits .i32 sr.bits = sr.bits := by
  have hSup : (!isSupportedV2PointeeTy u32Ty && !isOwnedDataTyV2 u32Ty) = false := rfl
  have hLay : layoutOfTyV2 u32Ty = some ⟨4, 2⟩ := rfl
  unfold refValidInMem at h
  dsimp only at h
  rw [ite_bool_false hSup, hLay] at h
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
            have hT1 : (!true || !true || !true) = false := rfl
            have hT2 : (Mutability.beq .shared .mut && Nat.blt 0 4 &&
                !Mutability.beq a.mutability .mut) = false := rfl
            rw [ite_bool_false hT1, ite_bool_false hT2] at h
            cases hDec : decodeValV2 profileV2TargetEndian u32Ty
                ((a.bytes.drop p.offsetBytes.toNat).take 4) with
        | error k => rw [hDec] at h; cases h
        | ok optV =>
          rw [hDec] at h
          cases optV with
          | none => cases h
          | some v =>
            let ⟨sr, hV, hW, hS, hT⟩ := decodeValV2_u32_inv hDec
            subst hV
            have hLoad : loadIndirectV2 m u32Ty ⟨aid, p.offsetBytes.toNat⟩ =
                .ok (some (.scalar sr)) := by
              unfold loadIndirectV2
              rw [show layoutOfTyV2 u32Ty = some ⟨4, 2⟩ from rfl]
              dsimp only
              rw [readBytes_ok_of_alloc hFind hLive hBnd hAl]
              exact hDec
            exact ⟨aid, sr, rfl, hLoad, hW, hS, hT⟩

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

/-! ## `body_0`: `eval_packet` -/

private theorem evalPacket_stage1 {cm : CallerMemory} {bn br : BitVec 128}
    {flag : Bool} {pr : PtrVal} {aid : AllocId} {v3 v4 : Val}
    (hTn : truncateBits .i32 bn = bn) (hTsr : truncateBits .i32 br = br)
    (hAid : pr.allocId = some aid)
    (hLoad : loadIndirectV2 (entryMemoryWithCaller cm) u32Ty
      ⟨aid, pr.offsetBytes.toNat⟩ = .ok (some (.scalar ⟨.i32, false, br⟩))) :
    let m0 := entryMemoryWithCaller cm
    let prg := entryProgForBody Captured.program 0
    let sn : Val := .scalar ⟨.i32, false, bn⟩
    let sf : Val := .bool flag
    let sp : Val := .ptr pr
    ∃ baseB : BitVec 128,
      truncateBits .i32 baseB = baseB ∧
      baseB.toNat = (if flag then br.toNat else bn.toNat) ∧
      RunsToV2 prg
        (stateV2 (frameV2 0 0 0
          [.immediate none, .immediate (some sn), .immediate (some sf),
           .immediate (some sp), .immediate (some v3), .immediate (some v4),
           .dead, .dead, .dead, .immediate none, .dead, .dead, .immediate none, .dead,
           .dead, .dead, .dead, .dead]) cm m0)
        (stateV2 (frameV2 0 3 0
          [.immediate none, .immediate (some sn), .immediate (some sf),
           .immediate (some sp), .immediate (some v3), .immediate (some v4),
           .immediate (some (.scalar ⟨.i32, false, baseB⟩)), .immediate none,
           .dead, .immediate none, .dead, .dead, .immediate none, .dead,
           .dead, .dead, .dead, .dead]) cm m0) := by
  intro m0 prg sn sf sp
  have hChkR : checkValV2 (.scalar ⟨.i32, false, br⟩) u32Ty = true :=
    checkValV2_int_iff.mpr ⟨br, rfl, hTsr⟩
  have hChkN : checkValV2 sn u32Ty = true :=
    checkValV2_int_iff.mpr ⟨bn, rfl, hTn⟩
  have hB0s2 : evalStepV2 prg
      (stateV2 (frameV2 0 0 2
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate none, .immediate none,
         .dead, .immediate none, .dead, .dead, .immediate none, .dead,
         .dead, .dead, .dead, .dead]) cm m0) =
      .step (stateV2 (frameV2 0 0 3
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate none, .immediate (some sf),
         .dead, .immediate none, .dead, .dead, .immediate none, .dead,
         .dead, .dead, .dead, .dead]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)
  cases flag with
  | true =>
    let srV : Val := .scalar ⟨.i32, false, br⟩
    have hReadDeref : evalRvalueV2 Captured.body_0.locals
        [.immediate none, .immediate (some sn), .immediate (some (.bool true)),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate none, .immediate none,
         .dead, .immediate none, .dead, .dead, .immediate none, .dead,
         .dead, .dead, .dead, .dead] m0 u32Ty
        (.use (.copy ⟨3, [.deref]⟩)) =
        .ok (srV,
          [.immediate none, .immediate (some sn), .immediate (some (.bool true)),
           .immediate (some sp), .immediate (some v3), .immediate (some v4),
           .immediate none, .immediate none,
           .dead, .immediate none, .dead, .dead, .immediate none, .dead,
           .dead, .dead, .dead, .dead], m0) := by
      have hTy : Trusted.MirSemantics.getElem? Captured.body_0.locals 3 =
          some (.ref .shared u32Ty) := rfl
      have hSlot : Trusted.MirSemantics.getElem?
          ([.immediate none, .immediate (some sn), .immediate (some (.bool true)),
           .immediate (some sp), .immediate (some v3), .immediate (some v4),
           .immediate none, .immediate none,
           .dead, .immediate none, .dead, .dead, .immediate none, .dead,
           .dead, .dead, .dead, .dead] : List LocalSlot) 3 =
          some (.immediate (some sp)) := rfl
      have hF : false = false := rfl
      have hE : (!([] : List ProjectionElem).isEmpty) = false := rfl
      have hUns : isUnsizedTy u32Ty = false := rfl
      have hLay : layoutOfTyV2 u32Ty = some ⟨4, 2⟩ := rfl
      have hNT : (!MirTy.beq u32Ty u32Ty) = false := rfl
      unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
      dsimp only
      rw [hTy, hSlot]
      dsimp only
      rw [ite_bool_false hF, ite_bool_false hE]
      rw [ite_bool_false hUns, hLay]
      dsimp only [sp]
      rw [hAid]
      dsimp only
      rw [hLoad]
      dsimp only
      rw [ite_bool_false hNT]
    have hB1s0 : evalStepV2 prg
        (stateV2 (frameV2 0 1 0
          [.immediate none, .immediate (some sn), .immediate (some (.bool true)),
           .immediate (some sp), .immediate (some v3), .immediate (some v4),
           .immediate none, .immediate none,
           .dead, .immediate none, .dead, .dead, .immediate none, .dead,
           .dead, .dead, .dead, .dead]) cm m0) =
        .step (stateV2 (frameV2 0 1 1
          [.immediate none, .immediate (some sn), .immediate (some (.bool true)),
           .immediate (some sp), .immediate (some v3), .immediate (some v4),
           .immediate (some srV), .immediate none,
           .dead, .immediate none, .dead, .dead, .immediate none, .dead,
           .dead, .dead, .dead, .dead]) cm m0) :=
      evalStepV2_assign_local rfl rfl rfl rfl hReadDeref
        (writePlaceDestV2_immediate_ok hChkR rfl rfl)
    exact ⟨br, hTsr, rfl,
      .step rfl <| .step rfl <| .step hB0s2 <| .step rfl <|
      .step hB1s0 <| .step (evalStepV2_goto (defId := 0) (b := 1) (i := 1) rfl rfl rfl rfl rfl) (.refl _)⟩
  | false =>
    have hB2s0 : evalStepV2 prg
        (stateV2 (frameV2 0 2 0
          [.immediate none, .immediate (some sn), .immediate (some (.bool false)),
           .immediate (some sp), .immediate (some v3), .immediate (some v4),
           .immediate none, .immediate none,
           .dead, .immediate none, .dead, .dead, .immediate none, .dead,
           .dead, .dead, .dead, .dead]) cm m0) =
        .step (stateV2 (frameV2 0 2 1
          [.immediate none, .immediate (some sn), .immediate (some (.bool false)),
           .immediate (some sp), .immediate (some v3), .immediate (some v4),
           .immediate (some sn), .immediate none,
           .dead, .immediate none, .dead, .dead, .immediate none, .dead,
           .dead, .dead, .dead, .dead]) cm m0) :=
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_copy_ok rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hChkN rfl rfl)
    exact ⟨bn, hTn, rfl,
      .step rfl <| .step rfl <| .step hB0s2 <| .step rfl <|
      .step hB2s0 <| .step (evalStepV2_goto (defId := 0) (b := 2) (i := 1) rfl rfl rfl rfl rfl) (.refl _)⟩

private theorem evalPacket_stage2 {cm : CallerMemory} {sn sf sp v3 v4 baseV : Val}
    (hv3 : checkValV2 v3 (.option u32Ty) = true) :
    let m0 := entryMemoryWithCaller cm
    let prg := entryProgForBody Captured.program 0
    ∃ extraB : BitVec 128,
      truncateBits .i32 extraB = extraB ∧
      extraB.toNat = Spec.optionBonus v3 ∧
      RunsToV2 prg
        (stateV2 (frameV2 0 3 0
          [.immediate none, .immediate (some sn), .immediate (some sf),
           .immediate (some sp), .immediate (some v3), .immediate (some v4),
           .immediate (some baseV), .immediate none,
           .dead, .immediate none, .dead, .dead, .immediate none, .dead,
           .dead, .dead, .dead, .dead]) cm m0)
        (stateV2 (frameV2 0 7 0
          [.immediate none, .immediate (some sn), .immediate (some sf),
           .immediate (some sp), .immediate (some v3), .immediate (some v4),
           .immediate (some baseV), .dead,
           .immediate (some (.scalar ⟨.i32, false, extraB⟩)), .immediate none,
           .dead, .dead, .immediate none, .dead,
           .dead, .dead, .dead, .dead]) cm m0) := by
  intro m0 prg
  let l30 : List LocalSlot :=
    [.immediate none, .immediate (some sn), .immediate (some sf),
     .immediate (some sp), .immediate (some v3), .immediate (some v4),
     .immediate (some baseV), .immediate none,
     .dead, .immediate none, .dead, .dead, .immediate none, .dead,
     .dead, .dead, .dead, .dead]
  let l31 : List LocalSlot :=
    [.immediate none, .immediate (some sn), .immediate (some sf),
     .immediate (some sp), .immediate (some v3), .immediate (some v4),
     .immediate (some baseV), .dead,
     .dead, .immediate none, .dead, .dead, .immediate none, .dead,
     .dead, .dead, .dead, .dead]
  let l32 : List LocalSlot :=
    [.immediate none, .immediate (some sn), .immediate (some sf),
     .immediate (some sp), .immediate (some v3), .immediate (some v4),
     .immediate (some baseV), .dead,
     .immediate none, .immediate none, .dead, .dead, .immediate none, .dead,
     .dead, .dead, .dead, .dead]
  have h30 : evalStepV2 prg (stateV2 (frameV2 0 3 0 l30) cm m0) =
      .step (stateV2 (frameV2 0 3 1 l31) cm m0) :=
    evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
  have h31 : evalStepV2 prg (stateV2 (frameV2 0 3 1 l31) cm m0) =
      .step (stateV2 (frameV2 0 3 2 l32) cm m0) :=
    evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  have h32 : evalStepV2 prg (stateV2 (frameV2 0 3 2 l32) cm m0) =
      .step (stateV2 (frameV2 0 3 3 l32) cm m0) :=
    evalStepV2_nop rfl rfl rfl
  cases checkValV2_option_iff.mp hv3 with
  | inl hNone =>
    subst hNone
    let l51 : List LocalSlot :=
      [.immediate none, .immediate (some sn), .immediate (some sf),
       .immediate (some sp), .immediate (some (.optionVal none)), .immediate (some v4),
       .immediate (some baseV), .dead,
       .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩)), .immediate none,
       .dead, .dead, .immediate none, .dead,
       .dead, .dead, .dead, .dead]
    have h33_50 : RunsToV2 prg (stateV2 (frameV2 0 3 3 l32) cm m0)
        (stateV2 (frameV2 0 5 0 l32) cm m0) :=
      .step rfl (.step rfl (.refl _))
    have h50 : evalStepV2 prg (stateV2 (frameV2 0 5 0 l32) cm m0) =
        .step (stateV2 (frameV2 0 5 1 l51) cm m0) := rfl
    have h51 : evalStepV2 prg (stateV2 (frameV2 0 5 1 l51) cm m0) =
        .step (stateV2 (frameV2 0 7 0 l51) cm m0) :=
      evalStepV2_goto (defId := 0) (b := 5) (i := 1) rfl rfl rfl rfl rfl
    exact ⟨BitVec.ofNat 128 0, rfl, rfl,
      .step h30 <| .step h31 <| .step h32 <|
      runsToV2_trans h33_50 (.step h50 (.step h51 (.refl _)))⟩
  | inr hSome =>
    let ⟨w, hv3Eq, hwChk⟩ := hSome
    let ⟨bOpt, hwEq, hTopt⟩ := checkValV2_int_iff.mp hwChk
    subst hv3Eq hwEq
    let optSV : Val := .scalar ⟨.i32, false, bOpt⟩
    let l61 : List LocalSlot :=
      [.immediate none, .immediate (some sn), .immediate (some sf),
       .immediate (some sp), .immediate (some (.optionVal (some optSV))),
       .immediate (some v4), .immediate (some baseV), .dead,
       .immediate none, .immediate none, .immediate none,
       .dead, .immediate none, .dead, .dead, .dead, .dead, .dead]
    let l62 : List LocalSlot :=
      [.immediate none, .immediate (some sn), .immediate (some sf),
       .immediate (some sp), .immediate (some (.optionVal (some optSV))),
       .immediate (some v4), .immediate (some baseV), .dead,
       .immediate none, .immediate none, .immediate (some optSV),
       .dead, .immediate none, .dead, .dead, .dead, .dead, .dead]
    let l63 : List LocalSlot :=
      [.immediate none, .immediate (some sn), .immediate (some sf),
       .immediate (some sp), .immediate (some (.optionVal (some optSV))),
       .immediate (some v4), .immediate (some baseV), .dead,
       .immediate (some optSV), .immediate none, .immediate (some optSV),
       .dead, .immediate none, .dead, .dead, .dead, .dead, .dead]
    let l64 : List LocalSlot :=
      [.immediate none, .immediate (some sn), .immediate (some sf),
       .immediate (some sp), .immediate (some (.optionVal (some optSV))),
       .immediate (some v4), .immediate (some baseV), .dead,
       .immediate (some optSV), .immediate none, .dead,
       .dead, .immediate none, .dead, .dead, .dead, .dead, .dead]
    let l34 : List LocalSlot :=
      [.immediate none, .immediate (some sn), .immediate (some sf),
       .immediate (some sp), .immediate (some (.optionVal (some optSV))),
       .immediate (some v4), .immediate (some baseV), .dead,
       .immediate none, .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .dead, .dead, .immediate none, .dead, .dead, .dead, .dead, .dead]
    have h33 : evalStepV2 prg (stateV2 (frameV2 0 3 3 l32) cm m0) =
        .step (stateV2 (frameV2 0 3 4 l34) cm m0) :=
      evalStepV2_assign_local (l1 := l32) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok
          (checkValV2_int_iff.mpr ⟨BitVec.ofNat 128 1, rfl, by decide⟩) rfl rfl)
    have h34 : evalStepV2 prg (stateV2 (frameV2 0 3 4 l34) cm m0) =
        .step (stateV2 (frameV2 0 6 0 l32) cm m0) := rfl
    have h60 : evalStepV2 prg (stateV2 (frameV2 0 6 0 l32) cm m0) =
        .step (stateV2 (frameV2 0 6 1 l61) cm m0) :=
      evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
    have hB6s1 : evalStepV2 prg (stateV2 (frameV2 0 6 1 l61) cm m0) =
        .step (stateV2 (frameV2 0 6 2 l62) cm m0) :=
      evalStepV2_assign_local (l1 := l61) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hwChk rfl rfl)
    have hB6s2 : evalStepV2 prg (stateV2 (frameV2 0 6 2 l62) cm m0) =
        .step (stateV2 (frameV2 0 6 3 l63) cm m0) :=
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_copy_ok rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hwChk rfl rfl)
    have h63 : evalStepV2 prg (stateV2 (frameV2 0 6 3 l63) cm m0) =
        .step (stateV2 (frameV2 0 6 4 l64) cm m0) :=
      evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
    have h64 : evalStepV2 prg (stateV2 (frameV2 0 6 4 l64) cm m0) =
        .step (stateV2 (frameV2 0 7 0 l64) cm m0) :=
      evalStepV2_goto (defId := 0) (b := 6) (i := 4) rfl rfl rfl rfl rfl
    exact ⟨bOpt, hTopt, rfl,
      .step h30 <| .step h31 <| .step h32 <| .step h33 <| .step h34 <|
      .step h60 <| .step hB6s1 <| .step hB6s2 <| .step h63 <| .step h64 (.refl _)⟩

private theorem evalPacket_stage3 {cm : CallerMemory}
    {sn sf sp v3 v4 baseV extraV : Val}
    (hv4 : checkValV2 v4 tagTy = true) :
    let m0 := entryMemoryWithCaller cm
    let prg := entryProgForBody Captured.program 0
    ∃ bonusB : BitVec 128,
      truncateBits .i32 bonusB = bonusB ∧
      bonusB.toNat = Spec.tagBonus v4 ∧
      RunsToV2 prg
        (stateV2 (frameV2 0 7 0
          [.immediate none, .immediate (some sn), .immediate (some sf),
           .immediate (some sp), .immediate (some v3), .immediate (some v4),
           .immediate (some baseV), .dead,
           .immediate (some extraV), .immediate none,
           .dead, .dead, .immediate none, .dead,
           .dead, .dead, .dead, .dead]) cm m0)
        (stateV2 (frameV2 0 10 0
          [.immediate none, .immediate (some sn), .immediate (some sf),
           .immediate (some sp), .immediate (some v3), .immediate (some v4),
           .immediate (some baseV), .dead,
           .immediate (some extraV), .immediate none, .dead,
           .immediate (some (.scalar ⟨.i32, false, bonusB⟩)), .immediate none,
           .dead, .dead, .dead, .dead, .dead]) cm m0) := by
  intro m0 prg
  let l70 : List LocalSlot :=
    [.immediate none, .immediate (some sn), .immediate (some sf),
     .immediate (some sp), .immediate (some v3), .immediate (some v4),
     .immediate (some baseV), .dead,
     .immediate (some extraV), .immediate none,
     .dead, .dead, .immediate none, .dead,
     .dead, .dead, .dead, .dead]
  let l71 : List LocalSlot :=
    [.immediate none, .immediate (some sn), .immediate (some sf),
     .immediate (some sp), .immediate (some v3), .immediate (some v4),
     .immediate (some baseV), .dead,
     .immediate (some extraV), .immediate none,
     .dead, .immediate none, .immediate none, .dead,
     .dead, .dead, .dead, .dead]
  have h70 : evalStepV2 prg (stateV2 (frameV2 0 7 0 l70) cm m0) =
      .step (stateV2 (frameV2 0 7 1 l71) cm m0) :=
    evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
  have h71 : evalStepV2 prg (stateV2 (frameV2 0 7 1 l71) cm m0) =
      .step (stateV2 (frameV2 0 7 2 l71) cm m0) :=
    evalStepV2_nop rfl rfl rfl
  let ⟨idx, payload, hv4Eq, hNth⟩ := checkValV2_adtEnum_iff.mp hv4
  let ⟨varTy, hGetVar, hPayChk⟩ := checkValV2Nth_iff.mp hNth
  cases idx with
  | zero =>
    cases hGetVar
    let ⟨fvs, hPayEq, hFvs⟩ := checkValV2_struct_iff.mp hPayChk
    have hFvsNil := checkValV2List_nil_iff.mp hFvs
    subst hFvsNil hPayEq hv4Eq
    let l91 : List LocalSlot :=
      [.immediate none, .immediate (some sn), .immediate (some sf),
       .immediate (some sp), .immediate (some v3), .immediate (some (.adtVal 0 (.tuple []))),
       .immediate (some baseV), .dead,
       .immediate (some extraV), .immediate none, .dead,
       .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩)), .immediate none,
       .dead, .dead, .dead, .dead, .dead]
    have h72_90 : RunsToV2 prg (stateV2 (frameV2 0 7 2 l71) cm m0)
        (stateV2 (frameV2 0 9 0 l71) cm m0) :=
      .step rfl (.step rfl (.refl _))
    have h90 : evalStepV2 prg (stateV2 (frameV2 0 9 0 l71) cm m0) =
        .step (stateV2 (frameV2 0 9 1 l91) cm m0) := rfl
    have h91 : evalStepV2 prg (stateV2 (frameV2 0 9 1 l91) cm m0) =
        .step (stateV2 (frameV2 0 10 0 l91) cm m0) :=
      evalStepV2_goto (defId := 0) (b := 9) (i := 1) rfl rfl rfl rfl rfl
    exact ⟨BitVec.ofNat 128 0, rfl, rfl,
      .step h70 <| .step h71 <|
      runsToV2_trans h72_90 (.step h90 (.step h91 (.refl _)))⟩
  | succ idx1 =>
    cases idx1 with
    | zero =>
      cases hGetVar
      let ⟨fvs, hPayEq, hFvs⟩ := checkValV2_struct_iff.mp hPayChk
      let ⟨fv0, fRest, hFvsCons, hFv0, hFRest⟩ := checkValV2List_cons_iff.mp hFvs
      have hFRestNil := checkValV2List_nil_iff.mp hFRest
      let ⟨bTag, hFv0Eq, hTtag⟩ := checkValV2_int_iff.mp hFv0
      subst hFRestNil hFvsCons hFv0Eq hPayEq hv4Eq
      let tagSV : Val := .scalar ⟨.i32, false, bTag⟩
      let l81 : List LocalSlot :=
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3),
         .immediate (some (.adtVal 1 (.tuple [tagSV]))),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate none, .immediate none, .immediate none,
         .dead, .dead, .dead, .dead]
      let l82 : List LocalSlot :=
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3),
         .immediate (some (.adtVal 1 (.tuple [tagSV]))),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate none, .immediate none, .immediate (some tagSV),
         .dead, .dead, .dead, .dead]
      let l83 : List LocalSlot :=
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3),
         .immediate (some (.adtVal 1 (.tuple [tagSV]))),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate (some tagSV), .immediate none, .immediate (some tagSV),
         .dead, .dead, .dead, .dead]
      let l84 : List LocalSlot :=
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3),
         .immediate (some (.adtVal 1 (.tuple [tagSV]))),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate (some tagSV), .immediate none, .dead,
         .dead, .dead, .dead, .dead]
      have h72_80 : RunsToV2 prg (stateV2 (frameV2 0 7 2 l71) cm m0)
          (stateV2 (frameV2 0 8 0 l71) cm m0) :=
        .step rfl (.step rfl (.refl _))
      have h80 : evalStepV2 prg (stateV2 (frameV2 0 8 0 l71) cm m0) =
          .step (stateV2 (frameV2 0 8 1 l81) cm m0) :=
        evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl
      have hB8s1 : evalStepV2 prg (stateV2 (frameV2 0 8 1 l81) cm m0) =
          .step (stateV2 (frameV2 0 8 2 l82) cm m0) :=
        evalStepV2_assign_local (l1 := l81) rfl rfl rfl rfl rfl
          (writePlaceDestV2_immediate_ok hFv0 rfl rfl)
      have hB8s2 : evalStepV2 prg (stateV2 (frameV2 0 8 2 l82) cm m0) =
          .step (stateV2 (frameV2 0 8 3 l83) cm m0) :=
        evalStepV2_assign_local rfl rfl rfl rfl
          (evalRvalueV2_use_copy_ok rfl rfl rfl)
          (writePlaceDestV2_immediate_ok hFv0 rfl rfl)
      have h83 : evalStepV2 prg (stateV2 (frameV2 0 8 3 l83) cm m0) =
          .step (stateV2 (frameV2 0 8 4 l84) cm m0) :=
        evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl
      have h84 : evalStepV2 prg (stateV2 (frameV2 0 8 4 l84) cm m0) =
          .step (stateV2 (frameV2 0 10 0 l84) cm m0) :=
        evalStepV2_goto (defId := 0) (b := 8) (i := 4) rfl rfl rfl rfl rfl
      exact ⟨bTag, hTtag, rfl,
        .step h70 <| .step h71 <|
        runsToV2_trans h72_80
          (.step h80 <| .step hB8s1 <| .step hB8s2 <| .step h83 <| .step h84 (.refl _))⟩
    | succ _ => cases hGetVar

private theorem evalPacket_stage4 {cm : CallerMemory} {sn sf sp v3 v4 : Val}
    {baseB extraB bonusB : BitVec 128}
    (hCM : validCallerMemory cm = true)
    (hTbase : truncateBits .i32 baseB = baseB)
    (hTextra : truncateBits .i32 extraB = extraB)
    (hTbonus : truncateBits .i32 bonusB = bonusB) :
    let m0 := entryMemoryWithCaller cm
    let prg := entryProgForBody Captured.program 0
    let baseV : Val := .scalar ⟨.i32, false, baseB⟩
    let extraV : Val := .scalar ⟨.i32, false, extraB⟩
    let bonusV : Val := .scalar ⟨.i32, false, bonusB⟩
    let totalNat : Nat :=
      (baseB.toNat + extraB.toNat + bonusB.toNat) % Nat.pow 2 32
    let sum2V : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 totalNat⟩
    RunsV2 prg (fun o => o = .returned ⟨sum2V, cm⟩)
      (stateV2 (frameV2 0 10 0
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate (some bonusV), .immediate none, .dead,
         .dead, .dead, .dead, .dead]) cm m0) := by
  intro m0 prg baseV extraV bonusV totalNat sum2V
  have hChkBase : checkValV2 baseV u32Ty = true :=
    checkValV2_int_iff.mpr ⟨baseB, rfl, hTbase⟩
  have hChkExtra : checkValV2 extraV u32Ty = true :=
    checkValV2_int_iff.mpr ⟨extraB, rfl, hTextra⟩
  have hChkBonus : checkValV2 bonusV u32Ty = true :=
    checkValV2_int_iff.mpr ⟨bonusB, rfl, hTbonus⟩
  let sum1B : BitVec 128 :=
    BitVec.ofNat 128 ((baseB.toNat + extraB.toNat) % Nat.pow 2 32)
  let sum1V : Val := .scalar ⟨.i32, false, sum1B⟩
  have hTsum1 : truncateBits .i32 sum1B = sum1B :=
    truncateBits_i32_ofNat_mod _
  have hChkSum1 : checkValV2 sum1V u32Ty = true :=
    checkValV2_int_iff.mpr ⟨sum1B, rfl, hTsum1⟩
  have hSum2Nat : (sum1B.toNat + bonusB.toNat) % Nat.pow 2 32 = totalNat := by
    have hS1 : sum1B.toNat = (baseB.toNat + extraB.toNat) % Nat.pow 2 32 :=
      toNat_bvOfNat_128_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    rw [hS1, Nat.mod_add_mod]
  have hTsum2 : truncateBits .i32 (BitVec.ofNat 128 totalNat) =
      BitVec.ofNat 128 totalNat :=
    truncateBits_i32_ofNat_mod _
  have hChkSum2 : checkValV2 sum2V u32Ty = true :=
    checkValV2_int_iff.mpr ⟨BitVec.ofNat 128 totalNat, rfl, hTsum2⟩
  have hB10s2 : evalStepV2 prg
      (stateV2 (frameV2 0 10 2
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate (some bonusV), .immediate none, .dead,
         .immediate none, .immediate none, .dead, .dead]) cm m0) =
      .step (stateV2 (frameV2 0 10 3
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate (some bonusV), .immediate none, .dead,
         .immediate none, .immediate (some baseV), .dead, .dead]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok hChkBase rfl rfl)
  have hB10s4 : evalStepV2 prg
      (stateV2 (frameV2 0 10 4
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate (some bonusV), .immediate none, .dead,
         .immediate none, .immediate (some baseV), .immediate none, .dead]) cm m0) =
      .step (stateV2 (frameV2 0 10 5
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate (some bonusV), .immediate none, .dead,
         .immediate none, .immediate (some baseV), .immediate (some extraV), .dead]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok hChkExtra rfl rfl)
  have hB10term : evalStepV2 prg
      (stateV2 (frameV2 0 10 5
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate (some bonusV), .immediate none, .dead,
         .immediate none, .immediate (some baseV), .immediate (some extraV), .dead]) cm m0) =
      .step (stateV2 (frameV2 0 11 0
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate (some bonusV), .immediate none, .dead,
         .immediate (some sum1V), .immediate none, .immediate none, .dead]) cm m0) :=
    evalStepV2_sysrootNum_ok rfl rfl rfl rfl rfl rfl
      (wrappingAdd_u32_eq hTbase hTextra)
      (writePlaceV2_immediate_ok hChkSum1 rfl rfl)
  have hB11s3 : evalStepV2 prg
      (stateV2 (frameV2 0 11 3
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate (some bonusV), .immediate none, .dead,
         .immediate (some sum1V), .dead, .dead, .immediate none]) cm m0) =
      .step (stateV2 (frameV2 0 11 4
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate (some bonusV), .immediate none, .dead,
         .immediate (some sum1V), .dead, .dead, .immediate (some bonusV)]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok hChkBonus rfl rfl)
  have hBin2 : evalBinOp (sysrootNumBinOp .wrappingAdd) sum1V bonusV = .ok sum2V := by
    rw [wrappingAdd_u32_eq hTsum1 hTbonus, hSum2Nat]
  have hB11term : evalStepV2 prg
      (stateV2 (frameV2 0 11 4
        [.immediate none, .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate (some bonusV), .immediate none, .dead,
         .immediate (some sum1V), .dead, .dead, .immediate (some bonusV)]) cm m0) =
      .step (stateV2 (frameV2 0 12 0
        [.immediate (some sum2V), .immediate (some sn), .immediate (some sf),
         .immediate (some sp), .immediate (some v3), .immediate (some v4),
         .immediate (some baseV), .dead,
         .immediate (some extraV), .immediate none, .dead,
         .immediate (some bonusV), .immediate none, .dead,
         .immediate none, .dead, .dead, .immediate none]) cm m0) :=
    evalStepV2_sysrootNum_ok rfl rfl rfl rfl rfl rfl hBin2
      (writePlaceV2_immediate_ok hChkSum2 rfl rfl)
  exact runsV2_step rfl <| runsV2_step rfl <| runsV2_step hB10s2 <|
    runsV2_step rfl <| runsV2_step hB10s4 <| runsV2_step hB10term <|
    runsV2_step rfl <| runsV2_step rfl <| runsV2_step rfl <|
    runsV2_step hB11s3 <| runsV2_step hB11term <|
    runsV2_step rfl <| runsV2_step rfl <| runsV2_step rfl <|
    runsV2_step rfl <| runsV2_step rfl <|
    runsV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      rfl

private theorem evalPacket_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    match q.args with
    | [.scalar sn, .bool flag, .ptr pr, optV, tagV] =>
      ∃ (aid : AllocId) (sr : ScalarVal),
        pr.allocId = some aid ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) u32Ty
          ⟨aid, pr.offsetBytes.toNat⟩ = .ok (some (.scalar sr)) ∧
        let base := if flag then sr.bits.toNat else sn.bits.toNat
        let total := Nat.mod (base + Spec.optionBonus optV + Spec.tagBonus tagV)
          (Nat.pow 2 32)
        BehaviorV2 (entryProgForBody Captured.program 0) q
          (TerminalOut.returned
            ⟨.scalar ⟨.i32, false, BitVec.ofNat 128 total⟩, q.callerMem⟩)
    | _ => False := by
  have hCM := hValid.1
  have hMatch := hValid.2.1
  have hRefs := hValid.2.2.1
  -- Unpack all 5 arguments strictly via `checkArgsMatchV2_*_iff` +
  -- `checkValV2_*_iff` (zero `Val` case splits).
  let ⟨v0, r0, hC0, hv0, hR0⟩ := checkArgsMatchV2_cons_iff.mp hMatch
  let ⟨v1, r1, hC1, hv1, hR1⟩ := checkArgsMatchV2_cons_iff.mp hR0
  let ⟨v2, r2, hC2, hv2, hR2⟩ := checkArgsMatchV2_cons_iff.mp hR1
  let ⟨v3, r3, hC3, hv3, hR3⟩ := checkArgsMatchV2_cons_iff.mp hR2
  let ⟨v4, r4, hC4, hv4, hR4⟩ := checkArgsMatchV2_cons_iff.mp hR3
  have hNil := checkArgsMatchV2_nil_iff.mp hR4
  subst hNil hC4 hC3 hC2 hC1
  let ⟨bn, hvn, hTn⟩ := checkValV2_int_iff.mp hv0
  let ⟨flag, hvf⟩ := checkValV2_bool_iff.mp hv1
  let ⟨pr, hvr, hWpr⟩ := (checkValV2_ref_sized_iff rfl).mp hv2
  subst hvn hvf hvr
  have hArgsEq : q.args = [.scalar ⟨.i32, false, bn⟩, .bool flag, .ptr pr, v3, v4] :=
    hC0
  rw [hArgsEq] at hRefs
  let ⟨_, hRf1⟩ := refsValid_cons_inv hRefs
  let ⟨_, hRf2⟩ := refsValid_cons_inv hRf1
  let ⟨hRefPrB, _⟩ := refsValid_cons_inv hRf2
  have hRefPr : refValidInMem (entryMemoryWithCaller q.callerMem) .shared u32Ty
      (.ptr pr) = .ok () := refValid_of_refsValid hRefPrB
  let ⟨aid, sr, hAid, hLoad, hWsr, hSsr, hTsr⟩ := refValid_u32_inv hRefPr
  cases sr with
  | mk srW srS br =>
    dsimp only at hWsr hSsr hTsr
    subst hWsr hSsr
    let ctx : BodyCtx := ⟨Captured.program, 0, Captured.body_0⟩
    have hInit := ctx.initStateV2_ok_frameV2 rfl
      (by unfold BodyStaticAdmittedV2; decide) hValid
    rw [hArgsEq] at hInit
    let ⟨baseB, hTbase, hBaseNat, hRun1⟩ :=
      evalPacket_stage1 (flag := flag) (v3 := v3) (v4 := v4) hTn hTsr hAid hLoad
    let ⟨extraB, hTextra, hExtraNat, hRun2⟩ :=
      evalPacket_stage2 (cm := q.callerMem)
        (sn := .scalar ⟨.i32, false, bn⟩) (sf := .bool flag) (sp := .ptr pr)
        (v4 := v4) (baseV := .scalar ⟨.i32, false, baseB⟩) hv3
    let ⟨bonusB, hTbonus, hBonusNat, hRun3⟩ :=
      evalPacket_stage3 (cm := q.callerMem)
        (sn := .scalar ⟨.i32, false, bn⟩) (sf := .bool flag) (sp := .ptr pr)
        (v3 := v3) (baseV := .scalar ⟨.i32, false, baseB⟩)
        (extraV := .scalar ⟨.i32, false, extraB⟩) hv4
    have hRun4 := evalPacket_stage4
      (sn := .scalar ⟨.i32, false, bn⟩) (sf := .bool flag) (sp := .ptr pr)
      (v3 := v3) (v4 := v4) hCM hTbase hTextra hTbonus
    have hAll :=
      runsToV2_runsV2 (runsToV2_trans hRun1 (runsToV2_trans hRun2 hRun3)) hRun4
    have hRes := wellFormed_and_behaviorV2_of_runsV2 hInit hAll
    refine ⟨hRes.1, ?_⟩
    rw [hArgsEq]
    dsimp only
    refine ⟨aid, ⟨.i32, false, br⟩, hAid, hLoad, ?_⟩
    dsimp only
    have hTotEq :
        Nat.mod ((if flag then br.toNat else bn.toNat) +
          Spec.optionBonus v3 + Spec.tagBonus v4) (Nat.pow 2 32) =
        (baseB.toNat + extraB.toNat + bonusB.toNat) % Nat.pow 2 32 := by
      rw [← hBaseNat, ← hExtraNat, ← hBonusNat]
      rfl
    rw [hTotEq]
    exact hRes.2

/-! ## `body_1`: `pass_vec_and_box` -/

private theorem passVecAndBox_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    match q.args with
    | [v, b] =>
      BehaviorV2 (entryProgForBody Captured.program 1) q
        (TerminalOut.returned ⟨.tuple [v, b], q.callerMem⟩)
    | _ => False := by
  have hCM := hValid.1
  have hMatch := hValid.2.1
  have hRefs := hValid.2.2.1
  have hDisj := hValid.2.2.2.1
  let ⟨v0, r0, hC0, hv0, hR0⟩ := checkArgsMatchV2_cons_iff.mp hMatch
  let ⟨v1, r1, hC1, hv1, hR1⟩ := checkArgsMatchV2_cons_iff.mp hR0
  have hNil := checkArgsMatchV2_nil_iff.mp hR1
  subst hNil hC1
  let ⟨pv, cap, len, hv0Eq, hWpv, _⟩ := checkValV2_vec_iff.mp hv0
  let ⟨pb, hv1Eq, hWpb⟩ := (checkValV2_boxPtr_iff rfl).mp hv1
  subst hv0Eq hv1Eq
  have hArgsEq : q.args = [.vec pv cap len, .boxPtr pb none] := hC0
  rw [hArgsEq] at hRefs hDisj
  let ⟨hRefV, hRf1⟩ := refsValid_cons_inv hRefs
  let ⟨hRefB, _⟩ := refsValid_cons_inv hRf1
  let cm := q.callerMem
  let m0 := entryMemoryWithCaller cm
  let prg := entryProgForBody Captured.program 1
  let vv : Val := .vec pv cap len
  let vb : Val := .boxPtr pb none
  let ctx : BodyCtx := ⟨Captured.program, 1, Captured.body_1⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl
    (by unfold BodyStaticAdmittedV2; decide) hValid
  rw [hArgsEq] at hInit
  have hRv1 : evalRvalueV2 Captured.body_1.locals
      [.immediate none, .immediate (some vv), .immediate (some vb),
       .immediate none, .dead] m0 (.vec u8Ty) (.use (.move ⟨1, []⟩)) =
      .ok (vv,
        [.immediate none, .immediate none, .immediate (some vb),
         .immediate none, .dead], m0) := rfl
  have hS1 : evalStepV2 prg
      (stateV2 (frameV2 1 0 1
        [.immediate none, .immediate (some vv), .immediate (some vb),
         .immediate none, .dead]) cm m0) =
      .step (stateV2 (frameV2 1 0 2
        [.immediate none, .immediate none, .immediate (some vb),
         .immediate (some vv), .dead]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl hRv1
      (writePlaceDestV2_immediate_ok hv0 rfl rfl)
  have hRvRetag : evalRvalueV2 Captured.body_1.locals
      [.immediate none, .immediate none, .immediate (some vb),
       .immediate (some vv), .immediate none] m0 (.box u32Ty)
      (.useRetag (.move ⟨2, []⟩)) =
      .ok (vb,
        [.immediate none, .immediate none, .immediate none,
         .immediate (some vv), .immediate none], m0) := by
    have hOp : evalOperandToSlotV2 Captured.body_1.locals
        [.immediate none, .immediate none, .immediate (some vb),
         .immediate (some vv), .immediate none] m0 (.move ⟨2, []⟩) =
        .ok (.box u32Ty, some vb,
          [.immediate none, .immediate none, .immediate none,
           .immediate (some vv), .immediate none], m0) := rfl
    unfold evalRvalueV2
    dsimp only
    rw [hOp]
    dsimp only [MirTy.beq, IntWidth.beq]
    rw [hRefB]
    rfl
  have hS3 : evalStepV2 prg
      (stateV2 (frameV2 1 0 3
        [.immediate none, .immediate none, .immediate (some vb),
         .immediate (some vv), .immediate none]) cm m0) =
      .step (stateV2 (frameV2 1 0 4
        [.immediate none, .immediate none, .immediate none,
         .immediate (some vv), .immediate (some vb)]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl hRvRetag
      (writePlaceDestV2_immediate_ok hv1 rfl rfl)
  have hChkList : checkValV2List [vv, vb] [.vec u8Ty, .box u32Ty] = true :=
    checkValV2List_cons_iff.mpr ⟨vv, [vb], rfl, hv0,
      checkValV2List_cons_iff.mpr ⟨vb, [], rfl, hv1,
        checkValV2List_nil_iff.mpr rfl⟩⟩
  have hChkPair : checkValV2 (.tuple [vv, vb]) pairTy = true :=
    checkValV2_struct_iff.mpr ⟨[vv, vb], rfl, hChkList⟩
  have hRvAgg : evalRvalueV2 Captured.body_1.locals
      [.immediate none, .immediate none, .immediate none,
       .immediate (some vv), .immediate (some vb)] m0 pairTy
      (.aggregateStruct pairTy [.move ⟨3, []⟩, .move ⟨4, []⟩]) =
      .ok (.tuple [vv, vb],
        [.immediate none, .immediate none, .immediate none,
         .immediate none, .immediate none], m0) := by
    have hArgs : evalArgOperandsV2 Captured.body_1.locals
        [.immediate none, .immediate none, .immediate none,
         .immediate (some vv), .immediate (some vb)] m0
        [.move ⟨3, []⟩, .move ⟨4, []⟩] =
        .ok ([(.vec u8Ty, vv), (.box u32Ty, vb)],
          [.immediate none, .immediate none, .immediate none,
           .immediate none, .immediate none], m0) := rfl
    have hG1 : (!MirTy.beq pairTy pairTy) = false := rfl
    have hTM : typedArgsMatchV2 [(.vec u8Ty, vv), (.box u32Ty, vb)]
        [.vec u8Ty, .box u32Ty] = true := rfl
    have hG2 : (!typedArgsMatchV2 [(.vec u8Ty, vv), (.box u32Ty, vb)]
        [.vec u8Ty, .box u32Ty] || !checkValV2List [vv, vb] [.vec u8Ty, .box u32Ty]) =
        false := by
      rw [hTM, hChkList]; rfl
    have hAV : argValues [(.vec u8Ty, vv), (.box u32Ty, vb)] = [vv, vb] := rfl
    unfold evalRvalueV2
    dsimp only
    rw [ite_bool_false hG1, hArgs]
    dsimp only
    rw [hAV, ite_bool_false hG2]
  have hS4 : evalStepV2 prg
      (stateV2 (frameV2 1 0 4
        [.immediate none, .immediate none, .immediate none,
         .immediate (some vv), .immediate (some vb)]) cm m0) =
      .step (stateV2 (frameV2 1 0 5
        [.immediate (some (.tuple [vv, vb])), .immediate none, .immediate none,
         .immediate none, .immediate none]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl hRvAgg
      (writePlaceDestV2_immediate_ok hChkPair rfl rfl)
  have hPairRefs : refsValidInMem m0 pairTy (.tuple [vv, vb]) = true := by
    change (refsValidInMem m0 (.vec u8Ty) vv &&
      (refsValidInMem m0 (.box u32Ty) vb && true)) = true
    rw [hRefV, hRefB]; rfl
  have hPairDisj :
      spansPairwiseDisjoint (valueAccessSpans m0 pairTy (.tuple [vv, vb])) =
        true := hDisj
  have hRuns : RunsV2 prg (fun o => o = .returned ⟨.tuple [vv, vb], cm⟩)
      (stateV2 (frameV2 1 0 0
        [.immediate none, .immediate (some vv), .immediate (some vb),
         .dead, .dead]) cm m0) :=
    runsV2_step rfl <| runsV2_step hS1 <| runsV2_step rfl <|
    runsV2_step hS3 <| runsV2_step hS4 <| runsV2_step rfl <| runsV2_step rfl <|
    runsV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hPairRefs hPairDisj)
      rfl
  have hRes := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨hRes.1, ?_⟩
  rw [hArgsEq]
  exact hRes.2

/-! ## `body_2`: `new_empty_vec` -/

private theorem newEmptyVec_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_2 q) :
    WellFormedV2 (entryProgForBody Captured.program 2) q ∧
    BehaviorV2 (entryProgForBody Captured.program 2) q
      (TerminalOut.returned
        ⟨.vec (danglingAligned 0) (UInt64.ofNat 0) (UInt64.ofNat 0),
          q.callerMem⟩) := by
  have hCM := hValid.1
  have hNil := checkArgsMatchV2_nil_iff.mp hValid.2.1
  let cm := q.callerMem
  let m0 := entryMemoryWithCaller cm
  let prg := entryProgForBody Captured.program 2
  let emptyVec : Val :=
    .vec (danglingAligned 0) (UInt64.ofNat 0) (UInt64.ofNat 0)
  let ctx : BodyCtx := ⟨Captured.program, 2, Captured.body_2⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl
    (by unfold BodyStaticAdmittedV2; decide) hValid
  rw [hNil] at hInit
  have hVecNew : evalStepV2 prg
      (stateV2 (frameV2 2 0 0 [.immediate none]) cm m0) =
      .step (stateV2 (frameV2 2 1 0 [.immediate (some emptyVec)]) cm m0) :=
    evalStepV2_coreCall_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (writePlaceV2_immediate_ok rfl rfl rfl)
  have hRuns : RunsV2 prg (fun o => o = .returned ⟨emptyVec, cm⟩)
      (stateV2 (frameV2 2 0 0 [.immediate none]) cm m0) :=
    runsV2_step hVecNew <|
    runsV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      rfl
  exact wellFormed_and_behaviorV2_of_runsV2 hInit hRuns

/-! ## `body_3`: `slice_len` -/

private theorem sliceLen_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_3 q) :
    WellFormedV2 (entryProgForBody Captured.program 3) q ∧
    match q.args with
    | [.slicePtr _ len] =>
      BehaviorV2 (entryProgForBody Captured.program 3) q
        (TerminalOut.returned
          ⟨.scalar ⟨.isize, false,
            truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩,
            q.callerMem⟩)
    | _ => False := by
  have hCM := hValid.1
  let ⟨v0, r0, hC0, hv0, hR0⟩ := checkArgsMatchV2_cons_iff.mp hValid.2.1
  have hNil := checkArgsMatchV2_nil_iff.mp hR0
  subst hNil
  let ⟨ps, len, hv0Eq, hWps⟩ := checkValV2_slicePtr_iff.mp hv0
  subst hv0Eq
  have hArgsEq : q.args = [.slicePtr ps len] := hC0
  have hRefs := hValid.2.2.1
  rw [hArgsEq] at hRefs
  let ⟨hRefSlB, _⟩ := refsValid_cons_inv hRefs
  have hRefSl : refValidInMem (entryMemoryWithCaller q.callerMem) .shared
      (.slice u8Ty) (.slicePtr ps len) = .ok () :=
    refValid_of_refsValid hRefSlB
  let cm := q.callerMem
  let m0 := entryMemoryWithCaller cm
  let prg := entryProgForBody Captured.program 3
  let slV : Val := .slicePtr ps len
  let lenB : BitVec 128 := truncateBits .isize (BitVec.ofNat 128 len.toNat)
  let lenV : Val := .scalar ⟨.isize, false, lenB⟩
  have hChkLen : checkValV2 lenV usizeTy = true :=
    checkValV2_int_iff.mpr ⟨lenB, rfl, truncateBits_idem .isize _⟩
  let ctx : BodyCtx := ⟨Captured.program, 3, Captured.body_3⟩
  have hInit := ctx.initStateV2_ok_frameV2 rfl
    (by unfold BodyStaticAdmittedV2; decide) hValid
  rw [hArgsEq] at hInit
  have hReb : evalStepV2 prg
      (stateV2 (frameV2 3 0 1
        [.immediate none, .immediate (some slV), .immediate none]) cm m0) =
      .step (stateV2 (frameV2 3 0 2
        [.immediate none, .immediate (some slV), .immediate (some slV)]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl hRefSl)
      (writePlaceDestV2_immediate_ok hv0 rfl rfl)
  have hSliceCall : execCoreCallWithMemOutcome m0 .sliceLen
      [(.ref .shared (.slice u8Ty), slV)] usizeTy = .ok lenV m0 := by
    unfold execCoreCallWithMemOutcome execCoreCallOp
    dsimp only [MirTy.beq, IntWidth.beq, slV]
    rw [hRefSl]
    rfl
  have hCallStep : evalStepV2 prg
      (stateV2 (frameV2 3 0 2
        [.immediate none, .immediate (some slV), .immediate (some slV)]) cm m0) =
      .step (stateV2 (frameV2 3 1 0
        [.immediate (some lenV), .immediate (some slV), .immediate none]) cm m0) :=
    evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
      hSliceCall (writePlaceV2_immediate_ok hChkLen rfl rfl)
  have hRuns : RunsV2 prg (fun o => o = .returned ⟨lenV, cm⟩)
      (stateV2 (frameV2 3 0 0
        [.immediate none, .immediate (some slV), .dead]) cm m0) :=
    runsV2_step rfl <| runsV2_step hReb <| runsV2_step hCallStep <|
    runsV2_step rfl <|
    runsV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      rfl
  have hRes := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨hRes.1, ?_⟩
  rw [hArgsEq]
  exact hRes.2

/-! ## `body_4`: `pass_raw_ptr` -/

private theorem passRawPtr_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_4 q) :
    WellFormedV2 (entryProgForBody Captured.program 4) q ∧
    match q.args with
    | [.ptr pv] =>
      BehaviorV2 (entryProgForBody Captured.program 4) q
        (TerminalOut.returned ⟨.ptr pv, q.callerMem⟩)
    | _ => False := by
  have hCM := hValid.1
  let ⟨v0, r0, hC0, hv0, hR0⟩ := checkArgsMatchV2_cons_iff.mp hValid.2.1
  have hNil := checkArgsMatchV2_nil_iff.mp hR0
  subst hNil
  let ⟨pv, hv0Eq, hWpv⟩ := (checkValV2_rawPtr_sized_iff rfl).mp hv0
  subst hv0Eq
  have hArgsEq : q.args = [.ptr pv] := hC0
  let cm := q.callerMem
  let paramTys := (Captured.body_4.locals.drop 1).take Captured.body_4.argumentCount
  let m0 := entryMemoryForArgsV2 cm paramTys [.ptr pv]
  let prg := entryProgForBody Captured.program 4
  let ctx : BodyCtx := ⟨Captured.program, 4, Captured.body_4⟩
  have hInit := ctx.initStateV2_ok_frameV2_forArgs rfl
    (by unfold BodyStaticAdmittedV2; decide) hValid
  rw [hArgsEq] at hInit
  have hS0 : evalStepV2 prg
      (stateV2 (frameV2 4 0 0
        [.immediate none, .immediate (some (.ptr pv))]) cm m0) =
      .step (stateV2 (frameV2 4 0 1
        [.immediate (some (.ptr pv)), .immediate (some (.ptr pv))]) cm m0) :=
    evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok hv0 rfl rfl)
  have hAllocEq : m0.allocations = cm.allocations :=
    entryMemoryForArgsV2_allocations_eq cm paramTys [.ptr pv]
  have hNoRo : hasEscapingRodataPtr cm m0 (.rawPtr .shared u32Ty) (.ptr pv) =
      false :=
    hasEscapingRodataPtr_false_of_allocations_eq hAllocEq _ _
  have hMemEq : m0 = ⟨m0.nextAllocId, cm.allocations ++ [], m0.exposedAllocs⟩ := by
    cases hM : m0 with
    | mk nid allocs exp =>
      rw [hM] at hAllocEq
      dsimp only at hAllocEq ⊢
      rw [List.append_nil, hAllocEq]
  have hRetStep : evalStepV2 prg
      (stateV2 (frameV2 4 0 1
        [.immediate (some (.ptr pv)), .immediate (some (.ptr pv))]) cm m0) =
      .done (.returned ⟨.ptr pv, cm⟩) := by
    have hStep := evalStepV2_return_ok_of_noRodata
      (p := prg) (body := Captured.body_4) (defId := 4) (b := 0) (i := 1)
      (l := [.immediate (some (.ptr pv)), .immediate (some (.ptr pv))])
      (cm := cm) (m := ⟨m0.nextAllocId, cm.allocations ++ [], m0.exposedAllocs⟩)
      (retTy := .rawPtr .shared u32Ty) (retVal := .ptr pv)
      rfl rfl rfl rfl rfl rfl rfl rfl
      (by rw [← hMemEq]; exact hNoRo) rfl rfl rfl
    rw [extractReturnMemoryV2_append hCM, ← hMemEq] at hStep
    have hCmNil : ∀ c : CallerMemory, ⟨c.allocations ++ []⟩ = c :=
      fun ⟨a⟩ => congrArg CallerMemory.mk (List.append_nil a)
    change evalStepV2 prg
        (stateV2 (frameV2 4 0 1
          [.immediate (some (.ptr pv)), .immediate (some (.ptr pv))]) cm m0) =
        .done (.returned ⟨.ptr pv, ⟨cm.allocations ++ []⟩⟩) at hStep
    rw [hCmNil cm] at hStep
    exact hStep
  have hRuns : RunsV2 prg (fun o => o = .returned ⟨.ptr pv, cm⟩)
      (stateV2 (frameV2 4 0 0
        [.immediate none, .immediate (some (.ptr pv))]) cm m0) :=
    runsV2_step hS0 (runsV2_done hRetStep rfl)
  have hRes := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨hRes.1, ?_⟩
  rw [hArgsEq]
  exact hRes.2

/-! ## Top-Level Crate Verification Theorem -/

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
        fun q hV _ => (evalPacket_correct q hV).1⟩
    | succ d1 =>
      cases d1 with
      | zero =>
        cases hBody
        exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
          fun q hV _ => (passVecAndBox_correct q hV).1⟩
      | succ d2 =>
        cases d2 with
        | zero =>
          cases hBody
          exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
            fun q hV _ => (newEmptyVec_correct q hV).1⟩
        | succ d3 =>
          cases d3 with
          | zero =>
            cases hBody
            exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
              fun q hV _ => (sliceLen_correct q hV).1⟩
          | succ d4 =>
            cases d4 with
            | zero =>
              cases hBody
              exact ⟨rfl, by unfold BodyStaticAdmittedV2; decide,
                fun q hV _ => (passRawPtr_correct q hV).1⟩
            | succ _ => cases hBody
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q hV; exact (evalPacket_correct q hV).2
    · intro q hV; exact (passVecAndBox_correct q hV).2
    · intro q hV; exact (newEmptyVec_correct q hV).2
    · intro q hV; exact (sliceLen_correct q hV).2
    · intro q hV; exact (passRawPtr_correct q hV).2

end Proof
