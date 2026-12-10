-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.PureExecV2
public import Anneal.VecFrameV2

public section

namespace Anneal.SetterExecV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.CallSummaryV2 Anneal.WlpStepV2 Anneal.PureExecV2
open Anneal.VecFrameV2 Anneal.WlpInvV2

/-!
# Calls That Write Only Through a Pointer Argument (`Anneal.SetterExecV2`)

A *setter* body (`SetBodyW w`) makes no calls, never moves, assigns, or
re-initializes its pointer local `w`, keeps every local out of memory, and
writes memory only by `*_w = move _j`. `setterCall_summaryAt` shows that a
call to such a body writes only the allocation that the entry frame's local
`w` points into (`SetQ`), keeping `FreshV2` and `nextAllocId`, and that its
only terminal outcome is an abort. It reuses the memory-pure rvalue, operand,
and return lemmas of `Anneal.PureExecV2`, adding that every operand and
rvalue in the fragment keeps local `w`.
-/

/-! ## Operands That Keep a Local -/

/-- Operands that keep local `w`: copies, unprojected moves of other locals,
and scalar, zero-sized and rodata-bytes constants. -/
@[expose] def OpOkW (w : LocalId) : Operand → Bool
  | .copy _ => true
  | .move ⟨k, []⟩ => !(Nat.beq k w)
  | .move _ => false
  | .constant c =>
    match c.lit with
    | .scalar _ | .zeroSized | .rodataBytes _ => true
    | _ => false

theorem bool_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

theorem opOkW_ok {w : LocalId} {o : Operand} (h : OpOkW w o = true) :
    OpOkV2 o = true := by
  cases o with
  | copy _ => rfl
  | move pl =>
    cases pl with
    | mk k ps =>
      cases ps with
      | nil => rfl
      | cons _ _ => cases h
  | constant c => exact h

theorem allOpOkW_ok {w : LocalId} :
    ∀ {os : List Operand}, os.all (OpOkW w) = true → os.all OpOkV2 = true
  | [], _ => rfl
  | o :: os, h => by
    have h1 := opOkW_ok (Anneal.InitLemmas.bool_and_left h)
    have h2 := allOpOkW_ok (Anneal.InitLemmas.bool_and_right h)
    change (OpOkV2 o && os.all OpOkV2) = true
    rw [h1, h2]
    rfl

theorem getElem_set_ne {α : Type} {b : α} :
    ∀ {l l1 : List α} {k j : Nat}, Nat.beq k j = false →
      Trusted.MirSemantics.setElem? l k b = some l1 →
      Trusted.MirSemantics.getElem? l1 j = Trusted.MirSemantics.getElem? l j
  | [], _, _, _, _, h => by cases h
  | _ :: _, _, 0, 0, hNe, _ => by cases hNe
  | _ :: xs, _, 0, j + 1, _, h => by
    injection h with h
    subst h
    rfl
  | x :: xs, l1, k + 1, 0, _, h => by
    unfold Trusted.MirSemantics.setElem? at h
    cases hS : Trusted.MirSemantics.setElem? xs k b with
    | none => rw [hS] at h; cases h
    | some xs' =>
      rw [hS] at h
      injection h with h
      subst h
      rfl
  | x :: xs, l1, k + 1, j + 1, hNe, h => by
    unfold Trusted.MirSemantics.setElem? at h
    cases hS : Trusted.MirSemantics.setElem? xs k b with
    | none => rw [hS] at h; cases h
    | some xs' =>
      rw [hS] at h
      injection h with h
      subst h
      exact getElem_set_ne (k := k) (j := j) hNe hS

theorem opKeep {bl : List MirTy} {l : List LocalSlot} {m : MemoryState}
    {w : LocalId} {o : Operand} {t : MirTy} {ov : Option Val}
    {l1 : List LocalSlot} {m1 : MemoryState} (hOk : OpOkW w o = true)
    (h : evalOperandToSlotV2 bl l m o = .ok (t, ov, l1, m1)) :
    Trusted.MirSemantics.getElem? l1 w = Trusted.MirSemantics.getElem? l w :=
    by
  cases o with
  | copy pl =>
    have h' : readPlaceV2 bl l m false pl = .ok (t, ov, l1, m1) := h
    rw [(Anneal.WlpInvV2.readPlaceV2_copy_frame h').1]
  | move pl =>
    cases pl with
    | mk k ps =>
      cases ps with
      | cons _ _ => cases hOk
      | nil =>
        have h' : readPlaceV2 bl l m true ⟨k, []⟩ = .ok (t, ov, l1, m1) := h
        cases readNil_cases h' with
        | inl hI =>
          let ⟨_, _, _, _, _, hS⟩ := hI
          exact getElem_set_ne (bool_not_true hOk) (hS rfl)
        | inr hI =>
          let ⟨_, _, hl, _⟩ := hI
          rw [hl]
  | constant c => rw [(constKeep (opOkW_ok hOk) h).1]

/-! ## Rvalues That Keep a Local -/

theorem primKeep {bl : List MirTy} {l : List LocalSlot} {m : MemoryState}
    {w : LocalId} {o : Operand} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState} (hOk : OpOkW w o = true)
    (h : evalPrimitiveOperandV2 bl l m o = .ok (v, l1, m1)) :
    Trusted.MirSemantics.getElem? l1 w = Trusted.MirSemantics.getElem? l w :=
  let ⟨_, hO⟩ := Anneal.WlpInvV2.evalPrimitiveOperandV2_inv h
  opKeep hOk hO

theorem argsKeep {bl : List MirTy} {w : LocalId} :
    ∀ {ops : List Operand} {l : List LocalSlot} {m : MemoryState}
      {ta : List (MirTy × Val)} {l1 : List LocalSlot} {m1 : MemoryState},
      ops.all (OpOkW w) = true →
      evalArgOperandsV2 bl l m ops = .ok (ta, l1, m1) →
      Trusted.MirSemantics.getElem? l1 w = Trusted.MirSemantics.getElem? l w
  | [], l, m, ta, l1, m1, _, h => by
    injection h with h
    injection h with _ h
    injection h with hl _
    rw [← hl]
  | op :: rest, l, m, ta, l1, m1, hAll, h => by
    have hOk := Anneal.InitLemmas.bool_and_left hAll
    have hRest := Anneal.InitLemmas.bool_and_right hAll
    unfold evalArgOperandsV2 at h
    cases hE : evalOperandToSlotV2 bl l m op with
    | error k => rw [hE] at h; nomatch h
    | ok r =>
      rw [hE] at h
      cases r with
      | mk t' r2 =>
        cases r2 with
        | mk ov' r3 =>
          cases r3 with
          | mk l' m' =>
            have hP := opKeep hOk hE
            cases ov' with
            | none => nomatch h
            | some x =>
              dsimp only at h
              cases hR : evalArgOperandsV2 bl l' m' rest with
              | error k => rw [hR] at h; nomatch h
              | ok q =>
                rw [hR] at h
                injection h with h
                injection h with _ h
                injection h with hl _
                rw [← hl, argsKeep hRest hR, hP]

/-- Rvalues that keep local `w` and memory. -/
@[expose] def RvOkW (w : LocalId) : Rvalue → Bool
  | .use o => OpOkW w o
  | .binaryOp .offset _ _ => false
  | .binaryOp _ a b => OpOkW w a && OpOkW w b
  | .unaryOp .ptrMetadata _ => false
  | .unaryOp _ o => OpOkW w o
  | .cast .intToInt o _ => OpOkW w o
  | .aggregateStruct _ fs => fs.all (OpOkW w)
  | _ => false

theorem and_ok {a b c d : Bool} (hac : a = true → c = true)
    (hbd : b = true → d = true) (h : (a && b) = true) : (c && d) = true := by
  rw [hac (Anneal.InitLemmas.bool_and_left h),
    hbd (Anneal.InitLemmas.bool_and_right h)]
  rfl

theorem rvOkW_ok {w : LocalId} {rv : Rvalue} (h : RvOkW w rv = true) :
    RvOkV2 rv = true := by
  cases rv with
  | use o => exact opOkW_ok h
  | binaryOp op a b =>
    cases op with
    | offset => cases h
    | _ => exact and_ok opOkW_ok opOkW_ok h
  | unaryOp op o =>
    cases op with
    | ptrMetadata => cases h
    | _ => exact opOkW_ok h
  | cast ck o cty =>
    cases ck with
    | intToInt => exact opOkW_ok h
    | _ => cases h
  | aggregateStruct sty fs => exact allOpOkW_ok h
  | _ => cases h

theorem rvKeep {bl : List MirTy} {l : List LocalSlot} {m : MemoryState}
    {ty : MirTy} {w : LocalId} {rv : Rvalue} {v : Val} {l1 : List LocalSlot}
    {m1 : MemoryState} {vtables : List VTableDesc}
    (hOk : RvOkW w rv = true)
    (h : evalRvalueV2 bl l m ty rv vtables = .ok (v, l1, m1)) :
    Trusted.MirSemantics.getElem? l1 w = Trusted.MirSemantics.getElem? l w :=
    by
  cases rv with
  | use o =>
    let ⟨_, hO⟩ := Anneal.WlpInvV2.evalRvalueV2_use_inv
      (h : evalRvalueV2 bl l m ty (.use o) [] = .ok (v, l1, m1))
    exact opKeep hOk hO
  | binaryOp op a b =>
    rw [evalRvalueV2_binaryOp_vtables] at h
    cases op with
    | offset => cases hOk
    | _ =>
      let ⟨_, _, _, _, _, _, hA, hB⟩ :=
        Anneal.WlpInvV2.evalRvalueV2_binaryOp_slot_inv (fun hc => by cases hc) h
      rw [opKeep (Anneal.InitLemmas.bool_and_right hOk) hB,
        opKeep (Anneal.InitLemmas.bool_and_left hOk) hA]
  | unaryOp op o =>
    cases op with
    | ptrMetadata => cases hOk
    | _ =>
      rw [evalRvalueV2_unaryOp_vtables _ _ _ _ _ _ _ (fun hc => by cases hc)] at h
      let ⟨_, _, hA⟩ := evalRvalueV2_unaryOp_inv (fun hc => by cases hc) h
      exact opKeep hOk hA
  | cast ck o cty =>
    cases ck with
    | intToInt =>
      let ⟨_, _, hE⟩ := evalRvalueV2_cast_inv (Or.inl rfl)
        (h : evalRvalueV2 bl l m ty (.cast .intToInt o cty) [] = .ok (v, l1, m1))
      exact opKeep hOk hE
    | _ => cases hOk
  | aggregateStruct sty fs =>
    let ⟨_, hE⟩ := evalRvalueV2_aggregateStruct_inv
      (h : evalRvalueV2 bl l m ty (.aggregateStruct sty fs) [] = .ok (v, l1, m1))
    exact argsKeep hOk hE
  | _ => cases hOk

/-! ## Writes Through a Pointer Local -/

/-- The allocation that local `w`, an initialized pointer, points into. -/
@[expose] def WOf (w : LocalId) (l : List LocalSlot) (aid : AllocId) : Prop :=
  ∃ q, Trusted.MirSemantics.getElem? l w = some (.immediate (some (.ptr q))) ∧
    q.allocId = some aid

/-- One memory transition writing only `W`, keeping `FreshV2` and
`nextAllocId`. -/
@[expose] def MemStepV2 (W : AllocId → Prop) (m m' : MemoryState) : Prop :=
  FramedV2 W m m' ∧ (FreshV2 m → FreshV2 m') ∧ m'.nextAllocId = m.nextAllocId

theorem MemStepV2.refl (W : AllocId → Prop) (m : MemoryState) :
    MemStepV2 W m m :=
  ⟨FramedV2.refl _ _, id, rfl⟩

theorem MemStepV2.of_eq {W : AllocId → Prop} {m m' : MemoryState}
    (h : m' = m) : MemStepV2 W m m' := by
  subst h
  exact MemStepV2.refl _ _

theorem MemStepV2.trans {W : AllocId → Prop} {m₁ m₂ m₃ : MemoryState}
    (a : MemStepV2 W m₁ m₂) (b : MemStepV2 W m₂ m₃) : MemStepV2 W m₁ m₃ :=
  ⟨FramedV2.trans a.1 b.1, fun h => b.2.1 (a.2.1 h), b.2.2.trans a.2.2⟩

theorem MemStepV2.mono {W W' : AllocId → Prop} {m m' : MemoryState}
    (h : MemStepV2 W m m') (hs : ∀ id, W id → W' id) : MemStepV2 W' m m' :=
  ⟨FramedV2.mono h.1 hs, h.2.1, h.2.2⟩

theorem store_inv {m m' : MemoryState} {ty : MirTy} {mp : MemPlace}
    {v : Val} (h : storeIndirectV2 m ty mp v = .ok m') :
    m'.nextAllocId = m.nextAllocId ∧
      FramedV2 (fun id => id = mp.allocId) m m' ∧
      (FreshV2 m → FreshV2 m') := by
  unfold storeIndirectV2 at h
  revert h
  cases layoutOfTyV2 ty with
  | none => intro h; cases h
  | some lay =>
    dsimp only
    cases encodeValV2 profileV2TargetEndian ty v with
    | error k => intro h; cases h
    | ok bs =>
      intro h
      let ⟨hN, hF, hFr, _, _⟩ := writeBytes_inv h
      exact ⟨hN, hF, hFr⟩

/-- A write destination `*_w`, where local `w` is not held in memory: the
pointer that `w` holds. -/
theorem resolveDeref {bl : List MirTy} {l : List LocalSlot} {m : MemoryState}
    {w : LocalId} {ty : MirTy} {dest : PlaceDestV2}
    (hNw : ∀ mp, Trusted.MirSemantics.getElem? l w ≠ some (.indirect mp))
    (h : resolvePlaceDestV2 bl l m ⟨w, [.deref]⟩ ty = .ok dest) :
    ∃ pt lay pv, dest = .deref pt lay pv ∧
      Trusted.MirSemantics.getElem? l w =
        some (.immediate (some (.ptr pv))) := by
  revert h
  unfold resolvePlaceDestV2
  dsimp only
  rw [show resolveIndexProjsV2 bl l m [.deref] = .ok [.deref] from rfl]
  dsimp only
  cases Trusted.MirSemantics.getElem? bl w with
  | none =>
    cases Trusted.MirSemantics.getElem? l w <;> (intro h; cases h)
  | some bt =>
    cases hz : Trusted.MirSemantics.getElem? l w with
    | none => intro h; cases h
    | some slot =>
      cases slot with
      | dead => intro h; cases h
      | indirect mp => exact absurd hz (hNw mp)
      | partialTuple _ | movedEnumDiscr _ =>
        cases bt with
        | ref mu pt =>
          dsimp only
          cases isUnsizedTy pt <;> cases MirTy.beq pt ty <;> cases mu <;>
            cases layoutOfTyV2 pt <;> (intro h; cases h)
        | rawPtr mu pt =>
          dsimp only
          cases isUnsizedTy pt <;> cases MirTy.beq pt ty <;> cases mu <;>
            cases layoutOfTyV2 pt <;> (intro h; cases h)
        | _ => intro h; cases h
      | immediate o =>
        cases bt with
        | ref mu pt =>
          dsimp only
          cases isUnsizedTy pt <;> cases MirTy.beq pt ty <;> cases mu <;>
            cases layoutOfTyV2 pt <;> cases o with
            | none => intro h; cases h
            | some x =>
              cases x <;> (intro h; (cases h) <;> exact ⟨_, _, _, rfl, rfl⟩)
        | rawPtr mu pt =>
          dsimp only
          cases isUnsizedTy pt <;> cases MirTy.beq pt ty <;> cases mu <;>
            cases layoutOfTyV2 pt <;> cases o with
            | none => intro h; cases h
            | some x =>
              cases x <;> (intro h; (cases h) <;> exact ⟨_, _, _, rfl, rfl⟩)
        | _ => intro h; cases h

theorem derefWrite_inv {l : List LocalSlot} {m : MemoryState} {pt : MirTy}
    {lay : LayoutData} {pv : PtrVal} {ty : MirTy} {v : Val}
    {l2 : List LocalSlot} {m2 : MemoryState}
    (h : writePlaceDestV2 l m (.deref pt lay pv) ty v = .ok (l2, m2)) :
    l2 = l ∧ (m2 = m ∨ ∃ aid, pv.allocId = some aid ∧
      storeIndirectV2 m pt ⟨aid, pv.offsetBytes.toNat⟩ v = .ok m2) := by
  revert h
  unfold writePlaceDestV2
  cases checkValV2 v ty with
  | false => intro h; cases h
  | true =>
    dsimp only
    cases hA : pv.allocId with
    | none =>
      dsimp only
      intro h
      have h2 := ite_err_ok (ite_err_ok h)
      revert h2
      cases encodeValV2 profileV2TargetEndian pt v with
      | error e => intro h2; cases h2
      | ok bs =>
        cases bs <;> (intro h2; (cases h2) <;> exact ⟨rfl, Or.inl rfl⟩)
    | some aid =>
      dsimp only
      cases findAllocation aid m.allocations with
      | none => intro h; cases h
      | some a =>
        dsimp only
        intro h
        have h2 := ite_err_ok (ite_err_ok h)
        revert h2
        cases hS : storeIndirectV2 m pt ⟨aid, pv.offsetBytes.toNat⟩ v with
        | error e => intro h2; cases h2
        | ok m' =>
          intro h2
          cases h2
          exact ⟨rfl, Or.inr ⟨aid, rfl, hS⟩⟩

/-! ## Statements of a Setter -/

/-- The statements a setter body may execute: memory-pure statements that
never touch local `w`, and `*_w = move _j` (`j ≠ w`). -/
@[expose] def StmtOkW (w : LocalId) : StatementKind → Bool
  | .nop => true
  | .storageLive k => !(Nat.beq k w)
  | .storageDead k => !(Nat.beq k w)
  | .assign ⟨k, []⟩ rv => !(Nat.beq k w) && RvOkW w rv
  | .assign ⟨k, [.deref]⟩ (.use (.move ⟨j, []⟩)) =>
    Nat.beq k w && !(Nat.beq j w)
  | _ => false

/-- One step of the active frame `f` alone: memory written only through
local `w`, which (like the frame's body and continuation) is kept. -/
@[expose] def SetLocalV2 (w : LocalId) (f : FrameState) (cm : CallerMemory)
    (m : MemoryState) : StepResult State TerminalOut → Prop
  | .step s' => MemStepV2 (WOf w f.locals) m s'.mem ∧ s'.callerMem = cm ∧
      ∃ f', s'.frames = [f'] ∧ SameFrV2 f f' ∧ NoIndV2 f'.locals ∧
        Trusted.MirSemantics.getElem? f'.locals w =
          Trusted.MirSemantics.getElem? f.locals w
  | .done out => ∃ c, out = .aborted c
  | .fault _ => True

theorem writeLocal_set {l : List LocalSlot} {m : MemoryState} {k : LocalId}
    {ty : MirTy} {v : Val} {l2 : List LocalSlot} {m2 : MemoryState}
    (hN : NoIndV2 l)
    (h : writePlaceDestV2 l m (.local k) ty v = .ok (l2, m2)) :
    m2 = m ∧
      Trusted.MirSemantics.setElem? l k (.immediate (some v)) = some l2 := by
  cases hk : Trusted.MirSemantics.getElem? l k with
  | none =>
    revert h
    unfold writePlaceDestV2
    dsimp only
    rw [hk]
    cases checkValV2 v ty <;> (intro h; cases h)
  | some slot =>
    cases slot with
    | dead =>
      revert h
      unfold writePlaceDestV2
      dsimp only
      rw [hk]
      cases checkValV2 v ty <;> (intro h; cases h)
    | indirect mp => exact absurd hk (hN k mp)
    | immediate o =>
      let ⟨a, b, _⟩ := Anneal.WlpInvV2.writePlaceDestV2_local_imm hk h
      exact ⟨a, b⟩
    | partialTuple fs =>
      let ⟨a, b, _⟩ := Anneal.WlpInvV2.writePlaceDestV2_local_partial hk h
      exact ⟨a, b⟩
    | movedEnumDiscr vi =>
      let ⟨a, b, _⟩ := Anneal.WlpInvV2.writePlaceDestV2_local_moved hk h
      exact ⟨a, b⟩

theorem derefStmt_set {body : Body} {f : FrameState} {m : MemoryState}
    {cm : CallerMemory} {w k j : LocalId} (hN : NoIndV2 f.locals)
    (hOk : (Nat.beq k w && !(Nat.beq j w)) = true) :
    SetLocalV2 w f cm m (evalStatementV2 body f m cm
      (.assign ⟨k, [.deref]⟩ (.use (.move ⟨j, []⟩)))) := by
  have hk := Nat.eq_of_beq_eq_true (Anneal.InitLemmas.bool_and_left hOk)
  subst hk
  have hRv : RvOkW k (.use (.move ⟨j, []⟩)) = true :=
    Anneal.InitLemmas.bool_and_right hOk
  unfold evalStatementV2
  dsimp only
  cases placeStaticTyV2 body.locals ⟨k, [.deref]⟩ with
  | none => exact True.intro
  | some ty =>
    dsimp only
    cases hD : resolvePlaceDestV2 body.locals f.locals m ⟨k, [.deref]⟩ ty with
    | error e => exact True.intro
    | ok dest =>
      let ⟨pt, lay, pv, hdest, hz⟩ := resolveDeref (hN k) hD
      subst hdest
      dsimp only
      cases hR : evalRvalueV2 body.locals f.locals m ty
          (.use (.move ⟨j, []⟩)) body.vtables with
      | error e => exact True.intro
      | ok r =>
        cases r with
        | mk v r2 =>
          cases r2 with
          | mk l1 m1 =>
            have hP := evalRvalueV2_pure hN (rvOkW_ok hRv) hR
            have hK := rvKeep hRv hR
            dsimp only
            cases hW : writePlaceDestV2 l1 m1 (.deref pt lay pv) ty v with
            | error e => exact True.intro
            | ok r3 =>
              cases r3 with
              | mk l2 m2 =>
                let ⟨hl, hm⟩ := derefWrite_inv hW
                subst hl
                have hMS : MemStepV2 (WOf k f.locals) m m2 := by
                  rw [← hP.1]
                  cases hm with
                  | inl e => exact MemStepV2.of_eq e
                  | inr hs =>
                    let ⟨aid, hAid, hS⟩ := hs
                    let ⟨hNx, hFr, hFresh⟩ := store_inv hS
                    refine ⟨FramedV2.mono hFr ?_, hFresh, hNx⟩
                    intro id hid
                    exact ⟨pv, hz, hid ▸ hAid⟩
                dsimp only
                cases checkAssignCopyHazardV2 body.locals f.locals m
                    (.deref pt lay pv) ty (.use (.move ⟨j, []⟩)) with
                | error _ => exact True.intro
                | ok _ =>
                  exact ⟨hMS, rfl, _, rfl, SameFrV2.refl f, hP.2, hK⟩

theorem stmt_set {body : Body} {f : FrameState} {m : MemoryState}
    {cm : CallerMemory} {w : LocalId} {stmt : StatementKind}
    (hN : NoIndV2 f.locals) (hOk : StmtOkW w stmt = true) :
    SetLocalV2 w f cm m (evalStatementV2 body f m cm stmt) := by
  cases stmt with
  | nop => exact ⟨MemStepV2.refl _ _, rfl, _, rfl, SameFrV2.refl f, hN, rfl⟩
  | storageLive k =>
    have hkw := bool_not_true hOk
    unfold evalStatementV2
    dsimp only
    cases Trusted.MirSemantics.getElem? body.locals k with
    | none =>
      cases Trusted.MirSemantics.getElem? f.locals k <;> exact True.intro
    | some ty =>
      cases hO : Trusted.MirSemantics.getElem? f.locals k with
      | none => exact True.intro
      | some old =>
        dsimp only
        cases hSet : Trusted.MirSemantics.setElem? f.locals k
            (liveUninitSlot ty) with
        | none => exact True.intro
        | some l1 =>
          dsimp only
          cases hD : deallocateLocal m old with
          | error e => exact True.intro
          | ok m1 =>
            exact ⟨MemStepV2.of_eq
                (Anneal.WlpInvV2.deallocateLocal_ok_of_not_indirect
                  (notInd_of_get hN hO) hD), rfl, _, rfl, SameFrV2.refl f,
              noInd_setElem (notInd_liveUninit ty) hN hSet,
              getElem_set_ne hkw hSet⟩
  | storageDead k =>
    have hkw := bool_not_true hOk
    unfold evalStatementV2
    dsimp only
    cases Nat.beq k 0 with
    | true => exact True.intro
    | false =>
      cases hO : Trusted.MirSemantics.getElem? f.locals k with
      | none => exact True.intro
      | some old =>
        dsimp only
        cases hSet : Trusted.MirSemantics.setElem? f.locals k .dead with
        | none => exact True.intro
        | some l1 =>
          dsimp only
          cases hD : deallocateLocal m old with
          | error e => exact True.intro
          | ok m1 =>
            exact ⟨MemStepV2.of_eq
                (Anneal.WlpInvV2.deallocateLocal_ok_of_not_indirect
                  (notInd_of_get hN hO) hD), rfl, _, rfl, SameFrV2.refl f,
              noInd_setElem notInd_dead hN hSet, getElem_set_ne hkw hSet⟩
  | assign dst rv =>
    cases dst with
    | mk k projs =>
      cases projs with
      | nil =>
        have hkw := bool_not_true (Anneal.InitLemmas.bool_and_left hOk)
        have hRv := Anneal.InitLemmas.bool_and_right hOk
        unfold evalStatementV2
        dsimp only
        cases placeStaticTyV2 body.locals ⟨k, []⟩ with
        | none => exact True.intro
        | some ty =>
          dsimp only
          rw [show resolvePlaceDestV2 body.locals f.locals m ⟨k, []⟩ ty =
            .ok (.local k) from rfl]
          dsimp only
          cases hR : evalRvalueV2 body.locals f.locals m ty rv body.vtables with
          | error e => exact True.intro
          | ok r =>
            cases r with
            | mk v r2 =>
              cases r2 with
              | mk l1 m1 =>
                have hP := evalRvalueV2_pure hN (rvOkW_ok hRv) hR
                have hK := rvKeep hRv hR
                dsimp only
                cases hW : writePlaceDestV2 l1 m1 (.local k) ty v with
                | error e => exact True.intro
                | ok r3 =>
                  cases r3 with
                  | mk l2 m2 =>
                    dsimp only
                    cases checkAssignCopyHazardV2 body.locals f.locals m
                        (.local k) ty rv with
                    | error _ => exact True.intro
                    | ok _ =>
                      have hQ := writeLocal_set hP.2 hW
                      exact ⟨MemStepV2.of_eq (hQ.1.trans hP.1), rfl, _, rfl,
                        SameFrV2.refl f,
                        noInd_setElem (notInd_imm _) hP.2 hQ.2,
                        (getElem_set_ne hkw hQ.2).trans hK⟩
      | cons p ps =>
        cases p with
        | deref =>
          cases ps with
          | cons _ _ => cases hOk
          | nil =>
            cases rv with
            | use o =>
              cases o with
              | move pl =>
                cases pl with
                | mk j pj =>
                  cases pj with
                  | cons _ _ => cases hOk
                  | nil => exact derefStmt_set hN hOk
              | _ => cases hOk
            | _ => cases hOk
        | _ => cases hOk
  | _ => cases hOk

/-! ## Terminators and Steps of a Setter -/

/-- The terminators a setter body may execute: no calls. -/
@[expose] noncomputable def TermOkW (w : LocalId) : TerminatorKind → Bool
  | .goto _ => true
  | .switchInt o _ => OpOkW w o
  | .assert o _ _ _ _ => OpOkW w o
  | .return_ => true
  | .unreachable => true
  | .coreCall .panicAbort _ _ none _ => true
  | _ => false

/-- Every block of `b` runs only setter statements and terminators. -/
@[expose] noncomputable def SetBodyW (w : LocalId) (b : Body) : Bool :=
  b.basicBlocks.all (fun bb =>
    bb.statements.all (StmtOkW w) && TermOkW w bb.terminator)

theorem jump_set {w : LocalId} {f f' : FrameState} {cm : CallerMemory}
    {m m' : MemoryState} {t : BasicBlockId} (hm : m' = m)
    (hs : SameFrV2 f f') (hN : NoIndV2 f'.locals)
    (hk : Trusted.MirSemantics.getElem? f'.locals w =
      Trusted.MirSemantics.getElem? f.locals w) :
    SetLocalV2 w f cm m (jumpToBlock f' m' cm t) :=
  ⟨MemStepV2.of_eq hm, rfl, _, rfl, hs, hN, hk⟩

theorem targ_set {w : LocalId} {f : FrameState} {cm : CallerMemory}
    {m : MemoryState} {e : Except FaultKind BasicBlockId}
    {K : BasicBlockId → StepResult State TerminalOut}
    (hK : ∀ t, SetLocalV2 w f cm m (K t)) :
    SetLocalV2 w f cm m (match e with
      | .error k => .fault k
      | .ok t => K t) := by
  cases e with
  | error k => exact True.intro
  | ok t => exact hK t

theorem term_set {w : LocalId} {body : Body} {bb : BasicBlock}
    {f : FrameState} {m : MemoryState} {cm : CallerMemory}
    {ps : PanicStrategy} {hp oc : Bool} (hN : NoIndV2 f.locals)
    (hOk : TermOkW w bb.terminator = true)
    (hLoc : isFrameLocalTerminatorV2 bb.terminator = true) :
    SetLocalV2 w f cm m (evalTerminatorV2 body bb f m cm ps hp oc) := by
  unfold evalTerminatorV2
  revert hOk hLoc
  cases bb.terminator with
  | goto t =>
    intro _ _
    exact jump_set rfl (SameFrV2.refl f) hN rfl
  | switchInt o tg =>
    intro hOk _
    dsimp only
    cases hE : evalPrimitiveOperandV2 body.locals f.locals m o with
    | error e => exact True.intro
    | ok r =>
      cases r with
      | mk v r2 =>
        cases r2 with
        | mk la ma =>
          have hP := evalPrimitiveOperandV2_pure hN (opOkW_ok hOk) hE
          have hK := primKeep hOk hE
          exact targ_set (fun _ =>
            jump_set hP.1 (SameFrV2.refl f) hP.2 hK)
  | assert o ex msg t u =>
    intro hOk _
    dsimp only
    cases hE : evalPrimitiveOperandV2 body.locals f.locals m o with
    | error e => exact True.intro
    | ok r =>
      cases r with
      | mk v r2 =>
        cases r2 with
        | mk la ma =>
          have hP := evalPrimitiveOperandV2_pure hN (opOkW_ok hOk) hE
          have hK := primKeep hOk hE
          cases v with
          | bool b =>
            dsimp only
            cases b == ex with
            | true => exact jump_set hP.1 (SameFrV2.refl f) hP.2 hK
            | false =>
              cases evalAssertFailure_cases msg ps u
                  (extractCallerMemory cm ma) hp oc with
              | inl hA => rw [hA]; exact ⟨_, rfl⟩
              | inr hF =>
                let ⟨k, hk⟩ := hF
                rw [hk]
                exact True.intro
          | _ => exact True.intro
  | unreachable => intro _ _; exact True.intro
  | coreCall op args dst tgt u =>
    cases op with
    | panicAbort =>
      cases tgt with
      | some t => intro hOk; cases hOk
      | none =>
        intro _ _
        dsimp only
        cases !dst.projection.isEmpty with
        | true => exact True.intro
        | false =>
          cases Trusted.MirSemantics.getElem? body.locals dst.localId with
          | none => exact True.intro
          | some ty =>
            cases ty with
            | never =>
              cases Trusted.MirSemantics.getElem? f.locals dst.localId with
              | none => exact True.intro
              | some slot =>
                cases slot with
                | immediate _ =>
                  dsimp only
                  cases evalArgOperandsV2 body.locals f.locals m args with
                  | error _ => exact True.intro
                  | ok r =>
                    cases r with
                    | mk ta r2 =>
                      cases r2 with
                      | mk _ ma =>
                        dsimp only
                        cases validatePanicAbortArgs ma ta with
                        | error _ => exact True.intro
                        | ok _ =>
                          cases corePanic_cases ps u
                              (extractCallerMemory cm ma) hp with
                          | inl hA => rw [hA]; exact ⟨_, rfl⟩
                          | inr hF =>
                            let ⟨k, hk⟩ := hF
                            rw [hk]
                            exact True.intro
                | indirect _ =>
                  dsimp only
                  cases evalArgOperandsV2 body.locals f.locals m args with
                  | error _ => exact True.intro
                  | ok r =>
                    cases r with
                    | mk ta r2 =>
                      cases r2 with
                      | mk _ ma =>
                        dsimp only
                        cases validatePanicAbortArgs ma ta with
                        | error _ => exact True.intro
                        | ok _ =>
                          cases corePanic_cases ps u
                              (extractCallerMemory cm ma) hp with
                          | inl hA => rw [hA]; exact ⟨_, rfl⟩
                          | inr hF =>
                            let ⟨k, hk⟩ := hF
                            rw [hk]
                            exact True.intro
                | _ => exact True.intro
            | _ => exact True.intro
    | _ => intro hOk; cases tgt <;> cases hOk
  | return_ => intro _ hLoc; cases hLoc
  | _ => intro hOk; cases hOk

/-- One step of setter frame `f` above `callers`. -/
@[expose] def SetNextV2 (w : LocalId) (f : FrameState)
    (callers : List FrameState) (cm : CallerMemory) (m : MemoryState) :
    StepResult State TerminalOut → Prop
  | .step s' => MemStepV2 (WOf w f.locals) m s'.mem ∧ s'.callerMem = cm ∧
      ∃ f', s'.frames = f' :: callers ∧ SameFrV2 f f' ∧ NoIndV2 f'.locals ∧
        Trusted.MirSemantics.getElem? f'.locals w =
          Trusted.MirSemantics.getElem? f.locals w
  | .done out => ∃ c, out = .aborted c
  | .fault _ => True

theorem attach_set {w : LocalId} {f : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {res : StepResult State TerminalOut} (h : SetLocalV2 w f cm m res) :
    SetNextV2 w f callers cm m (attachCallers callers res) := by
  cases res with
  | step s' =>
    let ⟨hm, hc, f', hfr, hs, hN, hk⟩ := h
    cases callers with
    | nil => exact ⟨hm, hc, f', hfr, hs, hN, hk⟩
    | cons c cs =>
      refine ⟨hm, hc, f', ?_, hs, hN, hk⟩
      change s'.frames ++ c :: cs = f' :: c :: cs
      rw [hfr]
      rfl
  | done out =>
    rw [attachCallers_done]
    exact h
  | fault k =>
    rw [attachCallers_fault]
    exact True.intro

theorem set_step {p : Program} {w : LocalId} {f : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    (hB : ∀ body, activeFrameBody p f = some body → SetBodyW w body = true)
    (hN : NoIndV2 f.locals) :
    (∃ body bb, AtRetV2 p f body bb) ∨
      SetNextV2 w f callers cm m
        (evalStepV2 p (mkStateV2 (f :: callers) cm m)) := by
  cases hBd : activeFrameBody p f with
  | none =>
    refine Or.inr ?_
    unfold evalStepV2
    dsimp only
    rw [hBd]
    exact True.intro
  | some body =>
    have hPB := hB body hBd
    cases hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx
      with
    | none =>
      refine Or.inr ?_
      unfold evalStepV2
      dsimp only
      rw [hBd]
      dsimp only
      rw [hBB]
      exact True.intro
    | some bb =>
      have hbb := all_get hPB hBB
      cases hS : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx with
      | some stmt =>
        refine Or.inr ?_
        unfold evalStepV2
        dsimp only
        rw [hBd]
        dsimp only
        rw [hBB]
        dsimp only
        rw [hS]
        exact attach_set (stmt_set hN
          (all_get (Anneal.InitLemmas.bool_and_left hbb) hS))
      | none =>
        cases hE : Nat.beq f.stmtIdx bb.statements.length with
        | false =>
          refine Or.inr ?_
          unfold evalStepV2
          dsimp only
          rw [hBd]
          dsimp only
          rw [hBB]
          dsimp only
          rw [hS]
          dsimp only
          rw [hE]
          exact True.intro
        | true =>
          have hT := Anneal.InitLemmas.bool_and_right hbb
          revert hT
          cases hTm : bb.terminator with
          | return_ =>
            intro _
            exact Or.inl ⟨body, bb, hBd, hBB, hS, hE, hTm⟩
          | _ =>
            intro hT
            first
            | refine Or.inr ?_
              have hLoc : isFrameLocalTerminatorV2 bb.terminator = true := by
                rw [hTm]
                rfl
              rw [evalStepV2_term_frame hBd hBB hS hE hLoc]
              exact attach_set (term_set hN (by rw [hTm]; exact hT) hLoc)
            | cases hT

/-! ## The Setter Summary -/

/-- Result relation of a setter call: memory is written only through the
pointer held by local `w` of the callee's entry frame, and `FreshV2` and
`nextAllocId` are kept. -/
@[expose] def SetQ (p : Program) (callee : DefId) (w : LocalId)
    (args : List Val) (m : MemoryState) (_r : Val) (m' : MemoryState) :
    Prop :=
  ∀ body, Trusted.MirSemantics.getElem? p.bodies callee = some body →
    MemStepV2 (WOf w (initLocalsLoop body args 0 body.locals)) m m'

/-- Loop invariant of a setter call: the callee frame continues `f0`,
keeps local `w`, and memory has been written only through it. -/
@[expose] def SetInvV2 (w : LocalId) (f0 : FrameState)
    (stack : List FrameState) (cm : CallerMemory) (m0 : MemoryState)
    (s : State) : Prop :=
  s.callerMem = cm ∧ ∃ f, s.frames = f :: stack ∧ SameFrV2 f0 f ∧
    NoIndV2 f.locals ∧
    Trusted.MirSemantics.getElem? f.locals w =
      Trusted.MirSemantics.getElem? f0.locals w ∧
    MemStepV2 (WOf w f0.locals) m0 s.mem

theorem wof_congr {w : LocalId} {l l' : List LocalSlot}
    (h : Trusted.MirSemantics.getElem? l w =
      Trusted.MirSemantics.getElem? l' w) :
    ∀ id, WOf w l id → WOf w l' id := by
  intro id hw
  let ⟨q, hq, ha⟩ := hw
  exact ⟨q, h.symm.trans hq, ha⟩

theorem nostep_ok {p : Program} {Inv Exit : State → Prop}
    {post : TerminalOut → Prop} {s : State}
    (h : NoStepV2 post (evalStepV2 p s)) :
    match evalStepV2 p s with
    | .step s' => Inv s' ∨ Exit s'
    | .done out => post out
    | .fault _ => True := by
  revert h
  cases evalStepV2 p s with
  | step s' => intro h; cases h
  | done out => exact id
  | fault k => intro _; exact True.intro

theorem top_set {p : Program} {callee : DefId} {w : LocalId}
    {args : List Val} {cb : Body} {dst : Place} {t : BasicBlockId}
    {stack : List FrameState} {cm : CallerMemory} {m0 m : MemoryState}
    {f : FrameState} {body : Body} {bb : BasicBlock}
    {post : TerminalOut → Prop}
    (hN : NoIndV2 f.locals) (hAt : AtRetV2 p f body bb)
    (hCal : Trusted.MirSemantics.getElem? p.bodies callee = some body)
    (hCB : Trusted.MirSemantics.getElem? p.bodies callee = some cb)
    (hd : f.retDst? = some dst) (ht : f.retTarget? = some t)
    (hMS : MemStepV2 (WOf w (initLocalsLoop cb args 0 cb.locals)) m0 m) :
    CalleeAtReturnV2 p callee dst t stack cm (SetQ p callee w args m0)
        (mkStateV2 (f :: stack) cm m) ∨
      NoStepV2 post (evalStepV2 p (mkStateV2 (f :: stack) cm m)) := by
  have hGood : (∃ k, evalStepV2 p (mkStateV2 (f :: stack) cm m) =
      .fault k) ∨ RetGoodV2 body bb f m := by
    rw [evalStepV2_ret hAt]
    cases stack with
    | nil => exact root_ret hN hAt.2.2.2.2
    | cons c rest => exact nonroot_ret hN
  cases hGood with
  | inl hF =>
    let ⟨k, hk⟩ := hF
    refine Or.inr ?_
    rw [hk]
    exact True.intro
  | inr hG =>
    let ⟨hc, retTy, r, hR, hz, _, _⟩ := hG
    let ⟨hB, hBB, hSt, hE, hT⟩ := hAt
    refine Or.inl ⟨f, body, bb, retTy, r, rfl, rfl, hd, ht, hB, hCal,
      hBB, hSt, hE, hT, hc, hR, hz, ?_⟩
    intro memD hD _ _
    have hD' : deallocateFrameLocalsV2 m f.locals = .ok memD := hD
    rw [dealloc_frame_ok m hN] at hD'
    injection hD' with hE'
    subst hE'
    intro body' hb'
    rw [hCB] at hb'
    injection hb' with hb'
    subst hb'
    exact hMS

theorem setterCall_summaryAt {p : Program} {callee : DefId} {w : LocalId}
    {P : List Val → MemoryState → Prop}
    (hB : ∀ body, Trusted.MirSemantics.getElem? p.bodies callee =
      some body → SetBodyW w body = true) :
    CallSummaryAtV2 p callee P (SetQ p callee w) AbortOnlyV2 := by
  intro cb args m dst t stack cm hCB _
  refine wlpLoopV2 (Inv := SetInvV2 w
    (calleeFrameV2 callee (initLocalsLoop cb args 0 cb.locals) dst t)
    stack cm m) ?_ ?_
  · intro s hI
    cases s with
    | mk frames cm' m' =>
      let ⟨hcm, f, hfr, hs, hN, hk, hMS⟩ := hI
      have hcm2 : cm' = cm := hcm
      have hfr2 : frames = f :: stack := hfr
      subst hcm2
      subst hfr2
      have hAB : ∀ body, activeFrameBody p f = some body →
          Trusted.MirSemantics.getElem? p.bodies callee = some body := by
        intro body hb
        revert hb
        unfold activeFrameBody
        rw [hs.1, hs.2.1]
        exact id
      cases set_step (callers := stack) (cm := cm') (m := m')
          (fun body hb => hB body (hAB body hb)) hN with
      | inl hR =>
        let ⟨body, bb, hAt⟩ := hR
        cases top_set (post := AbortOnlyV2) hN hAt (hAB body hAt.1) hCB
            hs.2.2.1 hs.2.2.2 hMS with
        | inl hX => exact Or.inl hX
        | inr hNS => exact Or.inr (step_to_until (nostep_ok hNS))
      | inr hP =>
        refine Or.inr (step_to_until ?_)
        revert hP
        cases evalStepV2 p (mkStateV2 (f :: stack) cm' m') with
        | step s' =>
          intro hP
          let ⟨hm2, hc2, f', hf', hs', hN', hk'⟩ := hP
          exact Or.inl ⟨hc2, f', hf', SameFrV2.trans hs hs', hN',
            hk'.trans hk,
            MemStepV2.trans hMS (MemStepV2.mono hm2 (wof_congr hk))⟩
        | done out => exact id
        | fault k => intro _; exact True.intro
  · exact ⟨rfl, _, rfl, SameFrV2.refl _, noInd_initLocals cb args 0 cb.locals,
      rfl, MemStepV2.refl _ _⟩

end Anneal.SetterExecV2

end
