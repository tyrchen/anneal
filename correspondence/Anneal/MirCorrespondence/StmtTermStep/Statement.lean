-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.BitVec.BasicAux
import Init.Data.Int.Basic
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Control.Except
import Trusted
import Trusted.Correspondence
import Anneal.MirWp
import Anneal.MirCorrespondence.Codec
import Anneal.MirCorrespondence.SimHelpers
import Anneal.MirCorrespondence.ScalarEquiv
import Anneal.MirCorrespondence.EnumEquiv
import Anneal.MirCorrespondence.MemRoundTrip
import Anneal.MirCorrespondence.RvalueStep
import Anneal.MirCorrespondence.StmtTermStep.Helpers

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open StmtTermStepInternal

/-!
# `StorageLive`, `StorageDead`, and `Step.evalStatement` Correspondence
(`Anneal.MirCorrespondence.StmtTermStep.Statement`)

Single-statement simulation lemmas (`storageLiveDyn_ref_eq`,
`storageDead_ref_eq`, `step_evalStatement_ref_eq`) between
`Trusted.MirSemantics` and `Miri.Interpreter.Step.evalStatement`.
-/

private theorem deallocateLocal_slot_pure (rp : RefProg) (ty : MirTy)
    (slot : LocalSlot) (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_sm : SlotMatchesTy ty slot) :
    (match slotToMiriLocalValue ty slot with
     | .live (.indirect place) =>
       (refStorageHooks rp.types).deallocateStack place.ptr st
     | _ => EStateM.Result.ok () st) = .ok () st := by
  cases slot with
  | dead => rfl
  | immediate optVal => cases optVal <;> rfl
  | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim h_sm

namespace StmtTermStepInternal
theorem storageLiveDyn_ref_eq (rp : RefProg)
    (ctx : SimFrameCtx) (rbody : RefBody) (body : Body)
    (blockIdx : BasicBlockId) (stmtIdx : Nat) (slots : List LocalSlot)
    (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (localId : LocalId)
    (h_bdec : decodeBody rp.types rbody = some body)
    (h_c_len : cache.length = body.locals.length)
    (h_inv : SlotsMatchTys body.locals slots) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals slots
      cache mem ctrl cm
    let res := Miri.Interpreter.MachineHooks.storageLiveDyn
      (refStorageHooks rp.types) localId .none st
    match MirSemantics.getElem? body.locals localId with
    | none => ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some .unsupported
    | some localTy =>
      match MirSemantics.setElem? slots localId (liveUninitSlot localTy) with
      | none => ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some .unsupported
      | some slots' =>
        res = .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals
          slots' cache mem ctrl cm) := by
  intro st res
  have h_cf := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    body.locals slots cache mem ctrl cm
  have h_len := SlotsMatchTys.length_eq h_inv
  cases h_ty : MirSemantics.getElem? body.locals localId with
  | none =>
    have h_gl := mkGenSimFrame_getLocal_none_left rp ctx rbody blockIdx stmtIdx
      body.locals slots cache localId h_ty
    have h_err :
        res = .error (.stack (.invalidLocal localId
          (liftLocalsCached rp.types body.locals slots cache).length)) st := by
      dsimp only [res, Miri.Interpreter.MachineHooks.storageLiveDyn, bind, Bind.bind,
        pure, Pure.pure]
      rw [eStateM_bind_ok h_cf, h_gl]
      rfl
    exact ⟨_, _, h_err, rfl⟩
  | some localTy =>
    dsimp only
    let ⟨slot, h_sl⟩ := getElem?_some_of_length_eq h_len.symm h_ty
    let ⟨b, h_c⟩ := getElem?_some_of_length_eq h_c_len.symm h_ty
    let ⟨slots', h_set⟩ := mirSetElem?_some_of_lt slots localId
      (liveUninitSlot localTy) (mirGetElem?_lt_of_some h_sl)
    rw [h_set]
    dsimp only
    let ⟨tid, h_rty, _⟩ := decodeBody_local_mem_types h_bdec h_ty
    have h_bl :
        (mkGenSimFrame rp ctx rbody blockIdx stmtIdx body.locals slots cache).body.locals[localId]? =
          some (canonicalTyId rp.types tid) := by
      dsimp only [mkGenSimFrame, toMiriBody]
      rw [array_getElem?_eq_mirGetElem?, mirGetElem?_map, h_rty]
      rfl
    have h_gl := mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx
      body.locals slots cache localId localTy slot b h_ty h_sl h_c
    have h_rep := mkGenSimFrame_replaceLocalValue_some rp ctx rbody blockIdx
      stmtIdx body.locals slots slots' cache localId localTy slot
      (liveUninitSlot localTy) b h_ty h_sl h_c h_set
    rw [slotToMiriLocalValue_liveUninit localTy] at h_rep
    dsimp only [res, Miri.Interpreter.MachineHooks.storageLiveDyn, bind, Bind.bind,
      pure, Pure.pure]
    rw [eStateM_bind_ok h_cf, h_gl]
    change (EStateM.bind (EStateM.pure _) _ st) = _
    rw [eStateM_bind_pure, h_bl]
    dsimp only [refStorageHooks]
    rw [eStateM_bind_pure, eStateM_bind_pure]
    dsimp only [ite_true_eq]
    rw [eStateM_bind_pure]
    dsimp only
    have h_hm : (Miri.Interpreter.MemPlaceMeta.none : Miri.Interpreter.MemPlaceMeta Miri.Memory.Provenance).hasMeta = false := rfl
    rw [h_hm, ite_false_eq]
    have h_alw := afterLocalWrite_mkGenSimState rp ctx rbody blockIdx stmtIdx
      body.locals slots cache mem ctrl cm localId true
    rw [eStateM_bind_ok h_alw, eStateM_bind_pure, eStateM_bind_ok h_cf, h_gl]
    change (EStateM.bind (EStateM.pure _) _ st) = _
    rw [eStateM_bind_pure, h_rep]
    change (EStateM.bind (EStateM.pure _) _ st) = _
    rw [eStateM_bind_pure]
    have h_scf := setCurrentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
      body.locals slots slots' cache cache mem ctrl cm
    rw [eStateM_bind_ok h_scf]
    cases slot with
    | dead => rfl
    | immediate optVal => cases optVal <;> rfl
    | indirect _ => exact False.elim (SlotsMatchTys.not_indirect h_inv h_ty h_sl)
    | partialTuple _ =>
      exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_ty h_sl)
    | movedEnumDiscr _ =>
      exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_ty h_sl)
end StmtTermStepInternal

private theorem storageDead_ref_eq (rp : RefProg)
    (ctx : SimFrameCtx) (rbody : RefBody) (body : Body)
    (blockIdx : BasicBlockId) (stmtIdx : Nat) (slots : List LocalSlot)
    (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (localId : LocalId)
    (h_c_len : cache.length = body.locals.length)
    (h_inv : SlotsMatchTys body.locals slots) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals slots
      cache mem ctrl cm
    let res := Miri.Interpreter.MachineHooks.storageDead
      (refStorageHooks rp.types) localId st
    if Nat.beq localId 0 then
      ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some .unsupported
    else
      match MirSemantics.setElem? slots localId .dead with
      | none => ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some .unsupported
      | some slots' =>
        res = .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx body.locals
          slots' cache mem ctrl cm) := by
  intro st res
  have h_cf := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    body.locals slots cache mem ctrl cm
  have h_len := SlotsMatchTys.length_eq h_inv
  cases localId with
  | zero =>
    have h_err : res = .error (.stack .cannotMakeReturnPlaceDead) st := rfl
    exact ⟨_, _, h_err, rfl⟩
  | succ n =>
    simp only [Nat.beq, Bool.false_eq_true, ite_false]
    have h_ne0 : ((n + 1) == 0) = false := rfl
    cases h_set : MirSemantics.setElem? slots (n + 1) .dead with
    | none =>
      have h_sl_none := getElem?_none_of_setElem?_none h_set
      have h_gl := mkGenSimFrame_getLocal_none_right rp ctx rbody blockIdx stmtIdx
        body.locals slots cache (n + 1) h_sl_none
      have h_err :
          res = .error (.stack (.invalidLocal (n + 1)
            (liftLocalsCached rp.types body.locals slots cache).length)) st := by
        dsimp only [res, Miri.Interpreter.MachineHooks.storageDead, bind, Bind.bind,
          pure, Pure.pure]
        rw [h_ne0, ite_false_eq, eStateM_bind_ok h_cf, h_gl]
        rfl
      exact ⟨_, _, h_err, rfl⟩
    | some slots' =>
      let ⟨slot, h_sl⟩ := getElem?_some_of_setElem?_some h_set
      let ⟨localTy, h_ty⟩ := getElem?_some_of_length_eq h_len h_sl
      let ⟨b, h_c⟩ := getElem?_some_of_length_eq h_c_len.symm h_ty
      have h_gl := mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx
        body.locals slots cache (n + 1) localTy slot b h_ty h_sl h_c
      have h_rep := mkGenSimFrame_replaceLocalValue_some rp ctx rbody blockIdx
        stmtIdx body.locals slots slots' cache (n + 1) localTy slot .dead b
        h_ty h_sl h_c h_set
      dsimp only [res, Miri.Interpreter.MachineHooks.storageDead, bind, Bind.bind,
        pure, Pure.pure]
      rw [h_ne0, ite_false_eq, eStateM_bind_ok h_cf, h_gl]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      dsimp only [slotToMiriLocalValue] at h_rep
      rw [eStateM_bind_pure, h_rep]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure]
      have h_scf := setCurrentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
        body.locals slots slots' cache cache mem ctrl cm
      rw [eStateM_bind_ok h_scf]
      cases slot with
      | dead => rfl
      | immediate optVal => cases optVal <;> rfl
      | indirect _ => exact False.elim (SlotsMatchTys.not_indirect h_inv h_ty h_sl)
      | partialTuple _ =>
        exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_ty h_sl)
      | movedEnumDiscr _ =>
        exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_ty h_sl)

namespace StmtTermStepInternal
theorem step_evalStatement_ref_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (body : Body) (f : FrameState)
    (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (amem : MemoryState) (rstmt : RefStatementKind)
    (stmt : StatementKind)
    (h_bdec : decodeBody rp.types rbody = some body)
    (h_c_len : cache.length = body.locals.length)
    (h_assign_ok :
      cache = List.replicate body.locals.length true ∨
      mirAssignStmtOk body.locals stmt = true)
    (h_arg : Nat.blt body.argumentCount body.locals.length = true)
    (h_supp : body.locals.all isSupportedScalarOrUnitTy = true)
    (h_inv : SlotsMatchTys body.locals f.locals)
    (h_st_dec : decodeStmt rp.types rstmt = some stmt)
    (h_discr_ty :
      ∀ (dst src : Place) (srcTy : MirTy) (ety : EnumTy) (dstTy : MirTy),
        stmt = .assign dst (.discriminant src) →
        dst.projection.isEmpty = true →
        src.projection.isEmpty = true →
        MirSemantics.getElem? body.locals src.localId = some srcTy →
        refAsEnumTy? srcTy = some ety →
        MirSemantics.getElem? body.locals dst.localId = some dstTy →
        enumAdmitted ety = true →
        dstTy = .int ety.discrWidth ety.discrSigned)
    (h_cast_ty :
      ∀ (dst : Place) (opnd : Operand) (castTy dstTy : MirTy),
        stmt = .assign dst (.cast .intToInt opnd castTy) →
        dst.projection.isEmpty = true →
        MirSemantics.getElem? body.locals dst.localId = some dstTy →
        dstTy = castTy) :
    let st := mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals
      f.locals cache mem ctrl cm
    let res := Miri.Interpreter.Step.evalStatement
      (Miri.Interpreter.ExecutionMachine.stepHooks (refExecutionConfig rp) refLimits)
      c (toMiriStatement rp.types rstmt) st
    match evalStatement body f amem cm stmt with
    | .fault k =>
      ∃ err st', res = (st', .error err) ∧ stepErrorFaultKind err = some k
    | .done _ => False
    | .step s' =>
      ∃ slots',
        s' = { frames := [{ f with stmtIdx := f.stmtIdx + 1, locals := slots' }],
               callerMem := cm, mem := amem } ∧
        res = (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals
          slots' (stmtCacheTouch stmt cache) mem ctrl cm, .ok ()) := by
  intro st res
  cases rstmt with
  | nop =>
    injection h_st_dec with h_eq; subst h_eq
    exact ⟨f.locals, rfl, rfl⟩
  | storageLive localId =>
    injection h_st_dec with h_eq; subst h_eq
    have h_sl := storageLiveDyn_ref_eq rp ctx rbody body f.blockIdx f.stmtIdx
      f.locals cache mem ctrl cm localId h_bdec h_c_len h_inv
    have h_res :
        res = Miri.Interpreter.MachineHooks.run
          (Miri.Interpreter.MachineHooks.storageLiveDyn (refStorageHooks rp.types)
            localId .none) st := rfl
    rw [h_res]
    dsimp only [evalStatement, Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
    cases h_ty : MirSemantics.getElem? body.locals localId with
    | none =>
      rw [h_ty] at h_sl
      let ⟨err, st', h_err, h_fk⟩ := h_sl
      rw [h_err]
      exact ⟨err, st', rfl, h_fk⟩
    | some localTy =>
      dsimp only
      rw [h_ty] at h_sl
      dsimp only at h_sl
      let ⟨old, h_old⟩ := getElem?_some_of_length_eq
        (SlotsMatchTys.length_eq h_inv).symm h_ty
      rw [h_old]
      dsimp only
      cases h_set : MirSemantics.setElem? f.locals localId (liveUninitSlot localTy) with
      | none =>
        rw [h_set] at h_sl
        let ⟨err, st', h_err, h_fk⟩ := h_sl
        rw [h_err]
        exact ⟨err, st', rfl, h_fk⟩
      | some slots' =>
        rw [h_set] at h_sl
        dsimp only
        rw [deallocateLocal_eq_ok_of_slotsMatchTys amem h_inv h_ty h_old]
        rw [h_sl]
        exact ⟨slots', rfl, rfl⟩
  | storageDead localId =>
    injection h_st_dec with h_eq; subst h_eq
    have h_sd := storageDead_ref_eq rp ctx rbody body f.blockIdx f.stmtIdx
      f.locals cache mem ctrl cm localId h_c_len h_inv
    have h_res :
        res = Miri.Interpreter.MachineHooks.run
          (Miri.Interpreter.MachineHooks.storageDead (refStorageHooks rp.types)
            localId) st := rfl
    rw [h_res]
    dsimp only [evalStatement, Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
    cases h0 : Nat.beq localId 0 with
    | true =>
      rw [h0] at h_sd
      dsimp only [ite_true_eq] at h_sd
      let ⟨err, st', h_err, h_fk⟩ := h_sd
      rw [h_err]
      exact ⟨err, st', rfl, h_fk⟩
    | false =>
      rw [h0] at h_sd
      dsimp only [ite_false_eq] at h_sd
      cases h_old : MirSemantics.getElem? f.locals localId with
      | none =>
        have h_set : MirSemantics.setElem? f.locals localId .dead = none := by
          cases h_s : MirSemantics.setElem? f.locals localId .dead with
          | none => rfl
          | some _ =>
            let ⟨_, h_g⟩ := getElem?_some_of_setElem?_some h_s
            rw [h_old] at h_g; cases h_g
        rw [h_set] at h_sd
        let ⟨err, st', h_err, h_fk⟩ := h_sd
        rw [h_err]
        exact ⟨err, st', rfl, h_fk⟩
      | some old =>
        dsimp only
        let ⟨oldTy, h_oty⟩ := getElem?_some_of_length_eq
          (SlotsMatchTys.length_eq h_inv) h_old
        cases h_set : MirSemantics.setElem? f.locals localId .dead with
        | none =>
          rw [h_set] at h_sd
          let ⟨err, st', h_err, h_fk⟩ := h_sd
          rw [h_err]
          exact ⟨err, st', rfl, h_fk⟩
        | some slots' =>
          rw [h_set] at h_sd
          dsimp only
          rw [deallocateLocal_eq_ok_of_slotsMatchTys amem h_inv h_oty h_old]
          rw [h_sd]
          exact ⟨slots', rfl, rfl⟩
  | assign rdst rrv =>
    dsimp only [decodeStmt, optMap2] at h_st_dec
    cases h_pl : decodePlace rp.types rdst with
    | none => rw [h_pl] at h_st_dec; cases h_st_dec
    | some dst =>
      cases h_rv : decodeRvalue rp.types rrv with
      | none => rw [h_pl, h_rv] at h_st_dec; cases h_st_dec
      | some rv =>
        rw [h_pl, h_rv] at h_st_dec
        injection h_st_dec with h_eq; subst h_eq
        have h_ev := evalRvalueIntoPlace_ref_eq rp c ctx rbody body f.blockIdx
          f.stmtIdx f.locals cache amem mem ctrl cm rdst dst rrv rv h_bdec
          h_c_len h_assign_ok h_supp h_inv h_pl h_rv
          (fun src srcTy ety dstTy h_eq_rv =>
            h_discr_ty dst src srcTy ety dstTy (by rw [h_eq_rv]))
          (fun opnd castTy dstTy h_eq_rv =>
            h_cast_ty dst opnd castTy dstTy (by rw [h_eq_rv]))
        have h_res :
            res = Miri.Interpreter.MachineHooks.run
              (Miri.Interpreter.evalRvalueIntoPlace
                (Miri.Interpreter.ExecutionMachine.rvalueHooks (refExecCfg rp) refLimits)
                c (toMiriRvalue rp.types rrv) (toMiriPlace rdst)) st := rfl
        rw [h_res]
        dsimp only [evalStatement, Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
        cases h_dpe : dst.projection.isEmpty with
        | false =>
          rw [h_dpe] at h_ev
          dsimp only [Bool.not, ite_true_eq] at h_ev
          dsimp only [Bool.not, ite_true_eq]
          let ⟨err, st', h_err, h_fk⟩ := h_ev
          rw [h_err]
          exact ⟨err, st', rfl, h_fk⟩
        | true =>
          rw [h_dpe] at h_ev
          dsimp only [Bool.not, ite_false_eq] at h_ev
          dsimp only [Bool.not, ite_false_eq]
          cases h_dty : MirSemantics.getElem? body.locals dst.localId with
          | none =>
            rw [h_dty] at h_ev
            let ⟨err, st', h_err, h_fk⟩ := h_ev
            rw [h_err]
            exact ⟨err, st', rfl, h_fk⟩
          | some dstTy =>
            dsimp only
            rw [h_dty] at h_ev
            dsimp only at h_ev
            cases h_er : evalRvalue body.locals f.locals amem dstTy rv with
            | error k =>
              rw [h_er] at h_ev
              let ⟨err, st', h_err, h_fk⟩ := h_ev
              rw [h_err]
              exact ⟨err, st', rfl, h_fk⟩
            | ok triple =>
              cases triple with
              | mk val rest =>
              cases rest with
              | mk localsAfterRval memAfterRval =>
                dsimp only
                rw [h_er] at h_ev
                dsimp only at h_ev
                cases h_wp : writePlace localsAfterRval memAfterRval dst.localId
                    dstTy val with
                | error k =>
                  rw [h_wp] at h_ev
                  let ⟨err, st', h_err, h_fk⟩ := h_ev
                  rw [h_err]
                  exact ⟨err, st', rfl, h_fk⟩
                | ok pair =>
                  cases pair with
                  | mk slots' amem' =>
                  rw [h_wp] at h_ev
                  rw [h_ev]
                  let ⟨h_inv₁, h_m₁⟩ := evalRvalue_slotsMatchTys h_inv h_er
                  let ⟨_, h_m₂⟩ := writePlace_slotsMatchTys h_inv₁ h_dty h_wp
                  refine ⟨slots', ?_, rfl⟩
                  rw [h_m₂, h_m₁]
  | placeMention rp' =>
    -- Profile v1 faults with `.unsupported`, and `toMiriStatement` lowers a
    -- mention to the same sentinel as `.unsupported`.
    dsimp only [decodeStmt] at h_st_dec
    cases h_p : decodePlace rp.types rp' with
    | none => rw [h_p] at h_st_dec; cases h_st_dec
    | some _ =>
      rw [h_p] at h_st_dec
      injection h_st_dec with h_eq; subst h_eq
      have h_ev := evalRvalueIntoPlace_ref_eq rp c ctx rbody body f.blockIdx
        f.stmtIdx f.locals cache amem mem ctrl cm ⟨0, []⟩ ⟨0, []⟩ .unsupported
        .unsupported h_bdec h_c_len
        (Or.inr (by dsimp only [mirAssignStmtOk]; cases MirSemantics.getElem? body.locals 0 <;> rfl))
        h_supp h_inv rfl rfl
        (fun _ _ _ _ h => by cases h)
        (fun _ _ _ h => by cases h)
      have h_res :
          res = Miri.Interpreter.MachineHooks.run
            (Miri.Interpreter.evalRvalueIntoPlace
              (Miri.Interpreter.ExecutionMachine.rvalueHooks (refExecCfg rp) refLimits)
              c (toMiriRvalue rp.types .unsupported) (toMiriPlace ⟨0, []⟩)) st := rfl
      rw [h_res]
      dsimp only [evalStatement, Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
      have h_pos : 0 < body.locals.length :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.blt_eq.mp h_arg)
      let ⟨ty₀, h_ty₀⟩ := mirGetElem?_some_of_lt h_pos
      rw [h_ty₀] at h_ev
      dsimp only [evalRvalue] at h_ev
      let ⟨err, st', h_err, h_fk⟩ := h_ev
      rw [h_err]
      exact ⟨err, st', rfl, h_fk⟩
  | intrinsicAssume rop' =>
    dsimp only [decodeStmt] at h_st_dec
    cases h_o : decodeOperand rp.types rop' with
    | none => rw [h_o] at h_st_dec; cases h_st_dec
    | some _ =>
      rw [h_o] at h_st_dec
      injection h_st_dec with h_eq; subst h_eq
      have h_ev := evalRvalueIntoPlace_ref_eq rp c ctx rbody body f.blockIdx
        f.stmtIdx f.locals cache amem mem ctrl cm ⟨0, []⟩ ⟨0, []⟩ .unsupported
        .unsupported h_bdec h_c_len
        (Or.inr (by dsimp only [mirAssignStmtOk]; cases MirSemantics.getElem? body.locals 0 <;> rfl))
        h_supp h_inv rfl rfl
        (fun _ _ _ _ h => by cases h)
        (fun _ _ _ h => by cases h)
      have h_res :
          res = Miri.Interpreter.MachineHooks.run
            (Miri.Interpreter.evalRvalueIntoPlace
              (Miri.Interpreter.ExecutionMachine.rvalueHooks (refExecCfg rp) refLimits)
              c (toMiriRvalue rp.types .unsupported) (toMiriPlace ⟨0, []⟩)) st := rfl
      rw [h_res]
      dsimp only [evalStatement, Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
      have h_pos : 0 < body.locals.length :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.blt_eq.mp h_arg)
      let ⟨ty₀, h_ty₀⟩ := mirGetElem?_some_of_lt h_pos
      rw [h_ty₀] at h_ev
      dsimp only [evalRvalue] at h_ev
      let ⟨err, st', h_err, h_fk⟩ := h_ev
      rw [h_err]
      exact ⟨err, st', rfl, h_fk⟩
  | intrinsicCopyNonoverlapping rty rsrc rdst rcnt =>
    dsimp only [decodeStmt] at h_st_dec
    cases h_t : MirSemantics.getElem? rp.types rty with
    | none => rw [h_t] at h_st_dec; cases h_st_dec
    | some _ =>
      cases h_s : decodeOperand rp.types rsrc with
      | none => rw [h_t, h_s] at h_st_dec; cases h_st_dec
      | some _ =>
        cases h_d : decodeOperand rp.types rdst with
        | none => rw [h_t, h_s, h_d] at h_st_dec; cases h_st_dec
        | some _ =>
          cases h_c : decodeOperand rp.types rcnt with
          | none => rw [h_t, h_s, h_d, h_c] at h_st_dec; cases h_st_dec
          | some _ =>
            rw [h_t, h_s, h_d, h_c] at h_st_dec
            injection h_st_dec with h_eq; subst h_eq
            have h_ev := evalRvalueIntoPlace_ref_eq rp c ctx rbody body f.blockIdx
              f.stmtIdx f.locals cache amem mem ctrl cm ⟨0, []⟩ ⟨0, []⟩ .unsupported
              .unsupported h_bdec h_c_len
              (Or.inr (by dsimp only [mirAssignStmtOk]; cases MirSemantics.getElem? body.locals 0 <;> rfl))
              h_supp h_inv rfl rfl
              (fun _ _ _ _ h => by cases h)
              (fun _ _ _ h => by cases h)
            have h_res :
                res = Miri.Interpreter.MachineHooks.run
                  (Miri.Interpreter.evalRvalueIntoPlace
                    (Miri.Interpreter.ExecutionMachine.rvalueHooks (refExecCfg rp) refLimits)
                    c (toMiriRvalue rp.types .unsupported) (toMiriPlace ⟨0, []⟩)) st := rfl
            rw [h_res]
            dsimp only [evalStatement, Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
            have h_pos : 0 < body.locals.length :=
              Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.blt_eq.mp h_arg)
            let ⟨ty₀, h_ty₀⟩ := mirGetElem?_some_of_lt h_pos
            rw [h_ty₀] at h_ev
            dsimp only [evalRvalue] at h_ev
            let ⟨err, st', h_err, h_fk⟩ := h_ev
            rw [h_err]
            exact ⟨err, st', rfl, h_fk⟩
  | unsupported =>
    injection h_st_dec with h_eq; subst h_eq
    have h_ev := evalRvalueIntoPlace_ref_eq rp c ctx rbody body f.blockIdx
      f.stmtIdx f.locals cache amem mem ctrl cm ⟨0, []⟩ ⟨0, []⟩ .unsupported
      .unsupported h_bdec h_c_len
      (Or.inr (by dsimp only [mirAssignStmtOk]; cases MirSemantics.getElem? body.locals 0 <;> rfl))
      h_supp h_inv rfl rfl
      (fun _ _ _ _ h => by cases h)
      (fun _ _ _ h => by cases h)
    have h_res :
        res = Miri.Interpreter.MachineHooks.run
          (Miri.Interpreter.evalRvalueIntoPlace
            (Miri.Interpreter.ExecutionMachine.rvalueHooks (refExecCfg rp) refLimits)
            c (toMiriRvalue rp.types .unsupported) (toMiriPlace ⟨0, []⟩)) st := rfl
    rw [h_res]
    dsimp only [evalStatement, Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
    have h_pos : 0 < body.locals.length :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.blt_eq.mp h_arg)
    let ⟨ty₀, h_ty₀⟩ := mirGetElem?_some_of_lt h_pos
    rw [h_ty₀] at h_ev
    dsimp only [evalRvalue] at h_ev
    let ⟨err, st', h_err, h_fk⟩ := h_ev
    rw [h_err]
    exact ⟨err, st', rfl, h_fk⟩
end StmtTermStepInternal

end Anneal.MirCorrespondence
