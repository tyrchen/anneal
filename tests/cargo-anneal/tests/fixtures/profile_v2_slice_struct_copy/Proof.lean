-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Spec
import Expected
import Anneal.MirWp
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2StepShield

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Helpers -/

local notation "usizeT" => MirTy.int IntWidth.isize false
local notation "i32T" => MirTy.int IntWidth.i32 true
private abbrev insnT : MirTy :=
  .struct_ ⟨733050928, 8, 2, [6, 7, 4, 0]⟩
    [.int .i8 false, .int .i8 false, .int .i16 true, .int .i32 true]
local notation "sliceRefT" => MirTy.ref Mutability.shared (MirTy.slice insnT)
local notation "insnRefT" => MirTy.ref Mutability.shared insnT

private theorem ib_false {α : Type} (c : Bool) {a b : α} (h : c = false) :
    (if c = true then a else b) = b := by
  rw [h]; rfl

private theorem ib_true {α : Type} (c : Bool) {a b : α} (h : c = true) :
    (if c = true then a else b) = a := by
  rw [h]; rfl

private theorem nat_beq_eq_true_of_eq {m n : Nat} (h : m = n) :
    Nat.beq m n = true := by
  subst h; exact Nat.beq_refl _

private theorem nat_beq_eq_false_of_ne {m n : Nat} (h : m ≠ n) :
    Nat.beq m n = false := by
  cases hb : Nat.beq m n with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem nat_blt_eq_true_of_lt {m n : Nat} (h : m < n) :
    Nat.blt m n = true :=
  Nat.ble_eq_true_of_le h

private theorem nat_blt_eq_false_of_le {m n : Nat} (h : n ≤ m) :
    Nat.blt m n = false := by
  cases hb : Nat.blt m n with
  | false => rfl
  | true =>
    exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_lt_of_le h)

private theorem decide_int_ofNat_lt (m n : Nat) :
    decide (Int.ofNat m < Int.ofNat n) = Nat.blt m n := by
  by_cases h : m < n
  · have hi : Int.ofNat m < Int.ofNat n := Int.ofNat_lt.mpr h
    rw [decide_eq_true hi, nat_blt_eq_true_of_lt h]
  · have hi : ¬ (Int.ofNat m < Int.ofNat n) := fun hlt => h (Int.ofNat_lt.mp hlt)
    rw [decide_eq_false hi, nat_blt_eq_false_of_le (Nat.le_of_not_lt h)]

private theorem layoutOfTyV2_insn : layoutOfTyV2 insnT = some ⟨8, 2⟩ := rfl
private theorem layoutOfTyV2_u8 : layoutOfTyV2 (.int .i8 false) = some ⟨1, 0⟩ := rfl
private theorem layoutOfTyV2_i16 : layoutOfTyV2 (.int .i16 true) = some ⟨2, 1⟩ := rfl
private theorem layoutOfTyV2_i32 : layoutOfTyV2 i32T = some ⟨4, 2⟩ := rfl

private theorem natNotElem_forall_ne {x : AllocId} :
    ∀ {l : List AllocId}, natNotElem x l = true → ∀ s ∈ l, x ≠ s
  | [], _, _, hs => by cases hs
  | l0 :: ls, hn, s, hs => by
    dsimp only [natNotElem] at hn
    cases hEq : Nat.beq x l0 with
    | true => rw [hEq] at hn; cases hn
    | false =>
      rw [hEq] at hn
      cases hs with
      | head _ => exact fun h => by rw [h, Nat.beq_refl] at hEq; cases hEq
      | tail _ hIn => exact natNotElem_forall_ne hn s hIn

private theorem findAllocation_in_valid_prefix {ext : List Allocation} :
    ∀ (seen : List AllocId) (pref : List Allocation),
      (∀ s ∈ seen, ∀ a ∈ pref, s ≠ a.allocId) →
      allocIdsValid seen pref = true →
      ∀ a ∈ pref, findAllocation a.allocId (pref ++ ext) = some a := by
  intro seen pref hSeen hVal a ha
  induction pref generalizing seen with
  | nil => cases ha
  | cons x xs ih =>
    dsimp only [allocIdsValid] at hVal
    cases h0 : Nat.beq x.allocId 0 with
    | true => rw [h0] at hVal; cases hVal
    | false =>
      rw [h0] at hVal
      cases hN : natNotElem x.allocId seen with
      | false => rw [hN] at hVal; cases hVal
      | true =>
        rw [hN] at hVal
        cases hB : Nat.blt x.bytes.length isizeMaxBytes with
        | false => rw [hB] at hVal; cases hVal
        | true =>
          rw [hB] at hVal
          cases hA : Nat.ble x.alignLog2 29 with
          | false => rw [hA] at hVal; cases hVal
          | true =>
            rw [hA] at hVal
            have hValidNotTail : ∀ y ∈ xs, x.allocId ≠ y.allocId := by
              have hAux : ∀ (sL : List AllocId) (ys : List Allocation),
                  x.allocId ∈ sL → allocIdsValid sL ys = true →
                  ∀ y ∈ ys, x.allocId ≠ y.allocId := by
                intro sL ys hInSL hV y hy hXY
                induction ys generalizing sL with
                | nil => cases hy
                | cons z zs ihZ =>
                  dsimp only [allocIdsValid] at hV
                  cases hz0 : Nat.beq z.allocId 0 with
                  | true => rw [hz0] at hV; cases hV
                  | false =>
                    rw [hz0] at hV
                    cases hzn : natNotElem z.allocId sL with
                    | false => rw [hzn] at hV; cases hV
                    | true =>
                      rw [hzn] at hV
                      cases hy with
                      | head _ =>
                        exact natNotElem_forall_ne hzn x.allocId hInSL hXY.symm
                      | tail _ hInZs =>
                        cases hzb : Nat.blt z.bytes.length isizeMaxBytes with
                        | false => rw [hzb] at hV; cases hV
                        | true =>
                          rw [hzb] at hV
                          cases hza : Nat.ble z.alignLog2 29 with
                          | false => rw [hza] at hV; cases hV
                          | true =>
                            rw [hza] at hV
                            exact ihZ (z.allocId :: sL)
                              (.tail z.allocId hInSL) hV hInZs
              exact hAux (x.allocId :: seen) xs (.head _) hVal
            cases ha with
            | head _ =>
              change (if Nat.beq a.allocId a.allocId then some a
                else findAllocation a.allocId (xs ++ ext)) = some a
              rw [Nat.beq_refl]; rfl
            | tail _ hInXs =>
              have hXNeA : Nat.beq x.allocId a.allocId = false := by
                cases hEq : Nat.beq x.allocId a.allocId with
                | false => rfl
                | true =>
                  exact absurd (Nat.eq_of_beq_eq_true hEq)
                    (hValidNotTail a hInXs)
              change (if Nat.beq x.allocId a.allocId then some x
                else findAllocation a.allocId (xs ++ ext)) = some a
              rw [hXNeA]
              exact ih (x.allocId :: seen)
                (fun s hs y hy => by
                  cases hs with
                  | head _ => exact hValidNotTail y hy
                  | tail _ hInS => exact hSeen s hInS y (.tail x hy))
                hVal hInXs

private theorem extractCallerMemory_append_eq {cm : CallerMemory}
    {nid' : Nat} {ext : List Allocation}
    (hCM : validCallerMemory cm = true) :
    extractCallerMemory cm ⟨nid', cm.allocations ++ ext, []⟩ = cm := by
  cases cm with
  | mk allocs =>
    have hFind := findAllocation_in_valid_prefix (ext := ext) [] allocs
      (fun _ hs => by cases hs) hCM
    have hLoop : ∀ xs : List Allocation,
        (∀ a ∈ xs, findAllocation a.allocId (allocs ++ ext) = some a) →
        extractCallerAllocations ⟨nid', allocs ++ ext, []⟩ xs = xs := by
      intro xs hF
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        dsimp only [extractCallerAllocations]
        rw [hF y (.head ys)]
        exact congrArg (y :: ·) (ih (fun a ha => hF a (.tail y ha)))
    dsimp only [extractCallerMemory]
    rw [hLoop allocs hFind]

private theorem allocId_mem_allocIdsOf {a : Allocation} :
    ∀ {l : List Allocation}, a ∈ l → a.allocId ∈ allocIdsOf l
  | [], h => by cases h
  | _ :: _, h => by
    cases h with
    | head _ => exact .head _
    | tail _ hIn => exact .tail _ (allocId_mem_allocIdsOf hIn)

private theorem natNotElem_false_of_mem {x : AllocId} :
    ∀ {l : List AllocId}, x ∈ l → natNotElem x l = false
  | [], h => by cases h
  | l0 :: ls, h => by
    dsimp only [natNotElem]
    cases hEq : Nat.beq x l0 with
    | true => rfl
    | false =>
      cases h with
      | head _ => rw [Nat.beq_refl] at hEq; cases hEq
      | tail _ hIn => exact natNotElem_false_of_mem hIn

private theorem calleeLive_caller (fIds : List AllocId)
    (cm : List Allocation) :
    ∀ l : List Allocation, (∀ a ∈ l, a ∈ cm) →
      calleeLiveAllocations (allocIdsOf cm) fIds l = []
  | [], _ => rfl
  | a :: rest, h => by
    change (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId (allocIdsOf cm) &&
        natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations (allocIdsOf cm) fIds rest
      else calleeLiveAllocations (allocIdsOf cm) fIds rest) = []
    rw [natNotElem_false_of_mem (allocId_mem_allocIdsOf (h a (.head rest)))]
    rw [Bool.and_false, Bool.false_and]
    exact calleeLive_caller fIds cm rest (fun b hb => h b (.tail a hb))

private theorem returnMem_entry {cm : CallerMemory} (locals : List LocalSlot)
    (hCM : validCallerMemory cm = true) :
    extractReturnMemoryV2 cm (entryMemoryWithCaller cm) locals = cm := by
  unfold extractReturnMemoryV2
  have hE : extractCallerMemory cm (entryMemoryWithCaller cm) = cm := by
    have h := extractCallerMemory_append_eq (cm := cm)
      (nid' := (entryMemoryWithCaller cm).nextAllocId) (ext := []) hCM
    rw [List.append_nil] at h
    exact h
  have hC : calleeLiveAllocations (allocIdsOf cm.allocations)
      (frameLocalAllocIds locals) (entryMemoryWithCaller cm).allocations = [] :=
    calleeLive_caller _ cm.allocations cm.allocations (fun _ h => h)
  rw [hE, hC, List.append_nil]

/-! ## Step & Execution Helpers -/

private inductive ChainStepV2 (p : Program) :
    State → StepResult State TerminalOut → Prop where
  | base {s : State} {r : StepResult State TerminalOut}
      (h : evalStepV2 p s = r) : ChainStepV2 p s r
  | step {s s' : State} {r : StepResult State TerminalOut}
      (h : evalStepV2 p s = .step s')
      (rest : ChainStepV2 p s' r) : ChainStepV2 p s r

private theorem chainStepV2_to_runsV2_aux {p : Program} {s : State}
    {r : StepResult State TerminalOut} (hChain : ChainStepV2 p s r) :
    ∀ {out : TerminalOut}, r = .done out → RunsV2 p (fun o => o = out) s := by
  induction hChain with
  | base h => intro out hEq; subst hEq; exact runsV2_done h rfl
  | step h _ ih => intro out hEq; exact runsV2_step h (ih hEq)

private theorem chainStepV2_to_runsV2 {p : Program} {s : State}
    {out : TerminalOut} (hChain : ChainStepV2 p s (.done out)) :
    RunsV2 p (fun o => o = out) s :=
  chainStepV2_to_runsV2_aux hChain rfl

private theorem spec_and_behaviorV2_of_chainStep {p : Program} {q : Query}
    {s₀ : State} {out : TerminalOut}
    (hInit : initStateV2 p q = .ok s₀)
    (hChain : ChainStepV2 p s₀ (.done out)) :
    WellFormedV2 p q ∧ BehaviorV2 p q out :=
  wellFormed_and_behaviorV2_of_runsV2 hInit (chainStepV2_to_runsV2 hChain)

private inductive ChainTo (p : Program) : State → State → Prop where
  | refl (s : State) : ChainTo p s s
  | step {s1 s2 s3 : State} :
      evalStepV2 p s1 = .step s2 → ChainTo p s2 s3 → ChainTo p s1 s3

private theorem chainTo_chainStepV2 {p : Program} {s1 s2 : State}
    {r : StepResult State TerminalOut}
    (h1 : ChainTo p s1 s2) (h2 : ChainStepV2 p s2 r) :
    ChainStepV2 p s1 r := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact ChainStepV2.step hs (ih h2)

private theorem initStateV2_ok_of {p : Program} {body : Body} {q : Query}
    (hEntry : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hStatic : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false := by rfl) :
    initStateV2 p q =
      .ok ⟨[⟨p.entryDefId, 0, 0, initLocalsLoop body q.args 0 body.locals,
          none, none, none⟩],
        q.callerMem, entryMemoryWithCaller q.callerMem⟩ := by
  have hMem : entryMemoryForArgsV2 q.callerMem
      ((body.locals.drop 1).take body.argumentCount) q.args =
      entryMemoryWithCaller q.callerMem := by
    unfold entryMemoryForArgsV2; rw [hNoRaw]; rfl
  have h0 := Anneal.MirWp.initStateV2_ok_of_admitted hEntry hStatic hValid
  rw [hMem] at h0
  exact h0
private theorem evalStepV2_stmt {p : Program} {frame : FrameState}
    {mem : MemoryState} {cm : CallerMemory} {body : Body}
    {bb : BasicBlock} {stmt : StatementKind}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt :
      Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = some stmt) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      evalStatementV2 body frame mem cm stmt := by
  unfold evalStepV2; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hSt]; dsimp only
  cases evalStatementV2 body frame mem cm stmt <;> rfl

private theorem evalStepV2_term {p : Program} {frame : FrameState}
    {mem : MemoryState} {cm : CallerMemory} {body : Body}
    {bb : BasicBlock}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hNone :
      Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = none)
    (hLen : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hNotCall :
      (match bb.terminator with
       | .call _ _ _ _ _ | .callNe _ _ _ _ _ | .callVia _ _ _ _ _ _ | .vtableCall _ _ _ _ _ _ => false
       | _ => true) = true) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      evalTerminatorV2 body bb frame mem cm p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks := by
  unfold evalStepV2; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hNone]; dsimp only
  rw [ib_true _ hLen]
  cases hT : bb.terminator <;> rw [hT] at hNotCall <;> try cases hNotCall
  all_goals dsimp only
  all_goals (try cases evalTerminatorV2 body bb frame mem cm p.panicStrategy p.hasLocalPanicHandler p.overflowChecks <;> rfl)

private theorem writePlaceDestV2_imm_ok {locals locals' : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {val : Val}
    {oldOpt : Option Val}
    (hChk : checkValV2 val ty = true)
    (hGet : Trusted.MirSemantics.getElem? locals lid = some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid
      (.immediate (some val)) = some locals') :
    writePlaceDestV2 locals mem (.local lid) ty val = .ok (locals', mem) := by
  unfold writePlaceDestV2
  rw [ib_false (!checkValV2 val ty) (by rw [hChk]; rfl)]
  dsimp only; rw [hGet]; dsimp only; rw [hSet]

private theorem writePlaceV2_imm_ok {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState}
    {lid : LocalId} {ty : MirTy} {val : Val} {oldOpt : Option Val}
    (hChk : checkValV2 val ty = true)
    (hGet : Trusted.MirSemantics.getElem? locals lid = some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid
      (.immediate (some val)) = some locals') :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ ty val = .ok (locals', mem) :=
  writePlaceDestV2_imm_ok hChk hGet hSet

private theorem evalStepV2_assign_local {p : Program} {frame : FrameState}
    {mem : MemoryState} {cm : CallerMemory} {body : Body}
    {bb : BasicBlock} {dst : LocalId} {rv : Rvalue} {dstTy : MirTy}
    {v : Val} {locals2 : List LocalSlot} {oldOpt : Option Val}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign ⟨dst, []⟩ rv))
    (hTy : placeStaticTyV2 body.locals ⟨dst, []⟩ = some dstTy)
    (hRv : evalRvalueV2 body.locals frame.locals mem dstTy rv body.vtables =
      .ok (v, frame.locals, mem))
    (hChk : checkValV2 v dstTy = true)
    (hGet : Trusted.MirSemantics.getElem? frame.locals dst =
      some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? frame.locals dst
      (.immediate (some v)) = some locals2)
    (hHaz : checkAssignCopyHazardV2 body.locals frame.locals mem
      (.local dst) dstTy rv = .ok () := by rfl) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals2 }],
        cm, mem⟩ := by
  rw [evalStepV2_stmt hB hBB hSt]
  unfold evalStatementV2; dsimp only
  rw [hTy]; dsimp only
  unfold resolvePlaceDestV2; dsimp only
  rw [hRv]; dsimp only
  rw [writePlaceDestV2_imm_ok hChk hGet hSet]; dsimp only
  rw [hHaz]

private theorem evalStepV2_return_imm {p : Program} {frame : FrameState}
    {mem : MemoryState} {cm : CallerMemory} {body : Body}
    {bb : BasicBlock} {retTy : MirTy} {retVal : Val}
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hNone :
      Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = none)
    (hLen : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hNoClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hNoRodata : hasEscapingRodataPtr cm mem retTy retVal = false)
    (hStay : refsStayInCallerMem cm retTy retVal = true)
    (hRefs : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalStepV2 p ⟨[frame], cm, mem⟩ =
      .done (.returned ⟨retVal, extractReturnMemoryV2 cm mem frame.locals⟩) := by
  rw [evalStepV2_term hB hBB hNone hLen (by rw [hTerm])]
  unfold evalTerminatorV2; rw [hTerm]; dsimp only
  rw [ib_false bb.cleanup hNoClean, hRetTy, hRetSlot]; dsimp only
  rw [ib_false _ hNoRodata]
  rw [ib_false _ (by
    rw [hNoDyn]
    change (!refsStayInCallerMem cm retTy retVal ||
        !refsValidInMem mem retTy retVal ||
        !spansPairwiseDisjoint (valueAccessSpans mem retTy retVal)) = false
    rw [hStay, hRefs, hDisj]; rfl)]

/-! ## Slice & Struct Decoding Lemmas -/

private theorem checkValV2_insn {v0 v1 v2 v3 : Val}
    (h0 : checkValV2 v0 (.int .i8 false) = true)
    (h1 : checkValV2 v1 (.int .i8 false) = true)
    (h2 : checkValV2 v2 (.int .i16 true) = true)
    (h3 : checkValV2 v3 i32T = true) :
    checkValV2 (.tuple [v0, v1, v2, v3]) insnT = true := by
  simp only [checkValV2, checkValV2List, h0, h1, h2, h3]; rfl

private theorem decodeValV2_scalar_ok {w : IntWidth} {s : Bool}
    {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian (.int w s) bs = .ok (some v)) :
    ∃ sv : ScalarVal, v = .scalar sv ∧ checkValV2 v (.int w s) = true := by
  change decodeVal profileV2TargetEndian (.int w s) bs = .ok (some v) at h
  unfold decodeVal at h
  dsimp only [layoutOfTy] at h
  cases hLen : Nat.beq bs.length (intLayout w).size with
  | false => rw [hLen] at h; cases h
  | true =>
    rw [ib_false (!Nat.beq bs.length (intLayout w).size) (by rw [hLen]; rfl)] at h
    rw [ib_false (Nat.beq (intLayout w).size 0) (by cases w <;> rfl)] at h
    cases hInit : initBytes? bs with
    | none => rw [hInit] at h; cases h
    | some raw =>
      rw [hInit] at h; unfold evalConstLit at h; dsimp only at h
      cases hTr : (truncateBits w
          (BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) !=
          BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)) with
      | true => rw [hTr] at h; cases h
      | false =>
        rw [hTr] at h; cases h
        refine ⟨_, rfl, ?_⟩
        unfold checkValV2 checkVal Val.ty?; dsimp only
        rw [scalarWf_truncateBits]; cases w <;> cases s <;> rfl

private theorem decodeStructFieldsV2_cons_ok {bs : List AllocByte}
    {off : Nat} {offs : List Nat} {ty : MirTy} {tys : List MirTy}
    {fl : LayoutData} {vs : List Val}
    (hLay : layoutOfTyV2 ty = some fl)
    (h : decodeStructFieldsV2 profileV2TargetEndian bs (off :: offs) (ty :: tys) = .ok (some vs)) :
    ∃ v rest, vs = v :: rest ∧
      decodeValV2 profileV2TargetEndian ty ((bs.drop off).take fl.size) = .ok (some v) ∧
      decodeStructFieldsV2 profileV2TargetEndian bs offs tys = .ok (some rest) := by
  change (match layoutOfTyV2 ty with
    | none => Except.error FaultKind.unsupported
    | some fl' =>
      match decodeValV2 profileV2TargetEndian ty ((bs.drop off).take fl'.size),
          decodeStructFieldsV2 profileV2TargetEndian bs offs tys with
      | .error k, _ => Except.error k
      | _, .error k => Except.error k
      | .ok none, _ => Except.ok none
      | _, .ok none => Except.ok none
      | .ok (some v), .ok (some vs') => Except.ok (some (v :: vs'))) = Except.ok (some vs) at h
  rw [hLay] at h; dsimp only at h
  cases h1 : decodeValV2 profileV2TargetEndian ty ((bs.drop off).take fl.size) with
  | error _ => rw [h1] at h; cases h
  | ok o1 =>
    cases h2 : decodeStructFieldsV2 profileV2TargetEndian bs offs tys with
    | error _ => rw [h1, h2] at h; cases h
    | ok o2 =>
      rw [h1, h2] at h
      cases o1 with
      | none => cases h
      | some v =>
        cases o2 with
        | none => cases h
        | some rest => cases h; exact ⟨v, rest, rfl, rfl, rfl⟩

private theorem decodeValV2_insn_inv {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian insnT bs = .ok (some v)) :
    ∃ (s0 s1 s2 s3 : ScalarVal),
      v = .tuple [.scalar s0, .scalar s1, .scalar s2, .scalar s3] ∧
      checkValV2 (.scalar s0) (.int .i8 false) = true ∧
      checkValV2 (.scalar s1) (.int .i8 false) = true ∧
      checkValV2 (.scalar s2) (.int .i16 true) = true ∧
      checkValV2 (.scalar s3) i32T = true := by
  change (match layoutOfTyV2 insnT with
    | none => Except.error FaultKind.unsupported
    | some lay =>
      if !Nat.beq bs.length lay.size then Except.error FaultKind.unsupported
      else
        match decodeStructFieldsV2 profileV2TargetEndian bs [6, 7, 4, 0]
            [.int .i8 false, .int .i8 false, .int .i16 true, i32T] with
        | .error k => Except.error k
        | .ok none => Except.ok none
        | .ok (some vs) => Except.ok (some (Val.tuple vs))) = Except.ok (some v) at h
  rw [layoutOfTyV2_insn] at h; dsimp only at h
  cases hL : Nat.beq bs.length 8 with
  | false => rw [hL] at h; cases h
  | true =>
    rw [ib_false (!Nat.beq bs.length 8) (by rw [hL]; rfl)] at h
    cases hFs : decodeStructFieldsV2 profileV2TargetEndian bs [6, 7, 4, 0]
        [.int .i8 false, .int .i8 false, .int .i16 true, i32T] with
    | error _ => rw [hFs] at h; cases h
    | ok ovs =>
      rw [hFs] at h
      cases ovs with
      | none => cases h
      | some vs =>
        cases h
        let ⟨v0, r0, hr0, hd0, hf0⟩ := decodeStructFieldsV2_cons_ok layoutOfTyV2_u8 hFs
        let ⟨v1, r1, hr1, hd1, hf1⟩ := decodeStructFieldsV2_cons_ok layoutOfTyV2_u8 hf0
        let ⟨v2, r2, hr2, hd2, hf2⟩ := decodeStructFieldsV2_cons_ok layoutOfTyV2_i16 hf1
        let ⟨v3, r3, hr3, hd3, hf3⟩ := decodeStructFieldsV2_cons_ok layoutOfTyV2_i32 hf2
        change Except.ok (some []) = Except.ok (some r3) at hf3; cases hf3
        let ⟨s0, hs0, hc0⟩ := decodeValV2_scalar_ok hd0
        let ⟨s1, hs1, hc1⟩ := decodeValV2_scalar_ok hd1
        let ⟨s2, hs2, hc2⟩ := decodeValV2_scalar_ok hd2
        let ⟨s3, hs3, hc3⟩ := decodeValV2_scalar_ok hd3
        subst hr0 hr1 hr2 hr3 hs0 hs1 hs2 hs3
        exact ⟨s0, s1, s2, s3, rfl, hc0, hc1, hc2, hc3⟩

private theorem validateSliceElemsV2_nth {elem : MirTy}
    {bs : List AllocByte} {sz : Nat} :
    ∀ {count off i : Nat},
      i < count →
      validateSliceElemsV2 elem bs sz off count = .ok () →
      ∃ v, decodeValV2 profileV2TargetEndian elem
        ((bs.drop (off + i * sz)).take sz) = .ok (some v) := by
  intro count
  induction count with
  | zero => intro _ _ hi _; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro off i hi hVal
    change (match decodeValV2 profileV2TargetEndian elem ((bs.drop off).take sz) with
      | .ok (some _) => validateSliceElemsV2 elem bs sz (off + sz) n
      | .ok none => Except.error FaultKind.undefined
      | .error k => Except.error k) = Except.ok () at hVal
    cases hDec : decodeValV2 profileV2TargetEndian elem
        ((bs.drop off).take sz) with
    | error _ => rw [hDec] at hVal; cases hVal
    | ok ov =>
      rw [hDec] at hVal
      cases ov with
      | none => cases hVal
      | some v0 =>
        cases i with
        | zero =>
          refine ⟨v0, ?_⟩
          rw [Nat.zero_mul, Nat.add_zero]
          exact hDec
        | succ j =>
          have hj : j < n := Nat.lt_of_succ_lt_succ hi
          let ⟨v, hv⟩ := ih (off := off + sz) hj hVal
          refine ⟨v, ?_⟩
          have hOff : off + (j + 1) * sz = off + sz + j * sz := by
            rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm (j * sz) sz, ← Nat.add_assoc]
          rw [hOff]
          exact hv

private theorem isInBounds_elem {a : Allocation} {off idx len : Nat}
    (hIn : isInBounds a off (len * 8) = true) (hLt : idx < len) :
    isInBounds a (off + idx * 8) 8 = true := by
  unfold isInBounds at hIn ⊢
  have h1 : off + len * 8 ≤ a.bytes.length := Nat.le_of_ble_eq_true hIn
  have h2 : idx + 1 ≤ len := hLt
  have h3 : (idx + 1) * 8 ≤ len * 8 := Nat.mul_le_mul_right 8 h2
  have h4 : off + idx * 8 + 8 ≤ off + len * 8 := by
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left h3 off
  exact Nat.ble_eq_true_of_le (Nat.le_trans h4 h1)

private theorem isAligned_add_mul8 {a : Allocation} {off idx : Nat}
    (hAl : isAligned a off 2 = true) :
    isAligned a (off + idx * 8) 2 = true := by
  unfold isAligned at hAl ⊢
  simp only [Bool.and_eq_true] at hAl ⊢
  refine ⟨hAl.1, ?_⟩
  have hMod : off % 4 = 0 := Nat.eq_of_beq_eq_true hAl.2
  have hMod2 : (off + idx * 8) % 4 = 0 := by
    rw [Nat.add_mod, hMod, Nat.zero_add]
    have h8 : idx * 8 = (idx * 2) * 4 := by rw [Nat.mul_assoc]
    rw [h8, Nat.mul_mod_left]
  exact nat_beq_eq_true_of_eq hMod2

private theorem slice_ref_elem_facts {m : MemoryState} {p : PtrVal}
    {len : UInt64} {idx : Nat}
    (hRef : refValidInMem m .shared (.slice insnT) (.slicePtr p len) = .ok ())
    (hLt : idx < len.toNat) :
    ∃ (aid : AllocId) (a : Allocation) (s0 s1 s2 s3 : ScalarVal),
      p.allocId = some aid ∧
      findAllocation aid m.allocations = some a ∧
      a.live = true ∧
      isInBounds a (p.offsetBytes.toNat + idx * 8) 8 = true ∧
      isAligned a (p.offsetBytes.toNat + idx * 8) 2 = true ∧
      sliceElemAddrV2 m insnT p len.toNat [.constantIndex idx (idx + 1) false] =
        .ok (insnT, aid, p.offsetBytes.toNat + idx * 8) ∧
      loadIndirectV2 m insnT ⟨aid, p.offsetBytes.toNat + idx * 8⟩ =
        .ok (some (.tuple [.scalar s0, .scalar s1, .scalar s2, .scalar s3])) ∧
      checkValV2 (.tuple [.scalar s0, .scalar s1, .scalar s2, .scalar s3]) insnT = true ∧
      checkValV2 (.scalar s3) i32T = true := by
  have hLenPos : 0 < len.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hLt
  have hLenNe0 : Nat.beq len.toNat 0 = false :=
    nat_beq_eq_false_of_ne (Nat.ne_of_gt hLenPos)
  have hTotPos : 0 < len.toNat * 8 :=
    Nat.mul_pos hLenPos (by decide)
  have hTotBlt : Nat.blt 0 (len.toNat * 8) = true :=
    nat_blt_eq_true_of_lt hTotPos
  unfold refValidInMem at hRef; dsimp only at hRef
  rw [ib_false (!isSizedNoRefV2Ty insnT && !isOwnedDataTyV2 insnT) rfl,
    layoutOfTyV2_insn] at hRef
  dsimp only [Mutability.beq] at hRef
  have hInhab : isInhabitedV2Ty insnT = true := rfl
  rw [ib_false (Nat.blt 0 len.toNat && !isInhabitedV2Ty insnT)
    (by rw [hInhab]; simp only [Bool.not_true, Bool.and_false])] at hRef
  cases hRaw : sliceRefRawCheck m false 8 2 p len with
  | error _ => rw [hRaw] at hRef; cases hRef
  | ok optAlloc =>
    rw [hRaw] at hRef; dsimp only at hRef
    rw [ib_false (Nat.beq len.toNat 0 || Nat.beq 8 0) (by rw [hLenNe0]; rfl)] at hRef
    cases optAlloc with
    | none => cases hRef
    | some a =>
      dsimp only at hRef
      cases hVal : validateSliceElemsV2 insnT a.bytes 8 p.offsetBytes.toNat len.toNat with
      | error _ => rw [hVal] at hRef; cases hRef
      | ok _ =>
        unfold sliceRefRawCheck at hRaw
        dsimp only at hRaw
        cases hMax : Nat.blt (len.toNat * 8) isizeMaxBytes with
        | false => rw [hMax] at hRaw; cases hRaw
        | true =>
          rw [ib_false (!Nat.blt (len.toNat * 8) isizeMaxBytes) (by rw [hMax]; rfl)] at hRaw
          cases hAid : p.allocId with
          | none =>
            rw [hAid] at hRaw
            rw [ib_true (Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 (len.toNat * 8))
              (by rw [hTotBlt, Bool.or_true])] at hRaw
            cases hRaw
          | some aid =>
            rw [hAid] at hRaw; dsimp only at hRaw
            cases hFind : findAllocation aid m.allocations with
            | none => rw [hFind] at hRaw; cases hRaw
            | some a' =>
              rw [hFind] at hRaw; dsimp only at hRaw
              cases hBad : (!a'.live ||
                  !isInBounds a' p.offsetBytes.toNat (len.toNat * 8) ||
                  !isAligned a' p.offsetBytes.toNat 2) with
              | true => rw [hBad] at hRaw; cases hRaw
              | false =>
                rw [ib_false _ hBad] at hRaw
                cases hRaw
                simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hBad
                have hLive : a.live = true := hBad.1.1
                have hInAll : isInBounds a p.offsetBytes.toNat (len.toNat * 8) = true := hBad.1.2
                have hAlBase : isAligned a p.offsetBytes.toNat 2 = true := hBad.2
                have hInEl := isInBounds_elem hInAll hLt
                have hAlEl := isAligned_add_mul8 (idx := idx) hAlBase
                let ⟨v, hDec⟩ := validateSliceElemsV2_nth hLt hVal
                let ⟨s0, s1, s2, s3, hvEq, hc0, hc1, hc2, hc3⟩ := decodeValV2_insn_inv hDec
                have hConstIdx : constantIndexOffset len.toNat idx (idx + 1) false = .ok idx := by
                  unfold constantIndexOffset
                  rw [ib_false (!Nat.ble (idx + 1) len.toNat)
                    (by rw [Nat.ble_eq_true_of_le hLt]; rfl)]
                  rw [ib_false false rfl]
                  rw [ib_false (!Nat.blt idx len.toNat)
                    (by rw [nat_blt_eq_true_of_lt hLt]; rfl)]
                have hSliceAddr :
                    sliceElemAddrV2 m insnT p len.toNat
                      [.constantIndex idx (idx + 1) false] =
                    .ok (insnT, aid, p.offsetBytes.toNat + idx * 8) := by
                  unfold sliceElemAddrV2
                  rw [layoutOfTyV2_insn]; dsimp only
                  rw [hConstIdx]; dsimp only [projectMemoryLayoutV2]
                  rw [hAid]; dsimp only; rw [hFind]; dsimp only
                  rw [ib_false (!a.live ||
                      !isInBounds a (p.offsetBytes.toNat + idx * 8) 8 ||
                      !isAligned a (p.offsetBytes.toNat + idx * 8) 2)
                    (by rw [hLive, hInEl, hAlEl]; rfl)]
                  simp only [Nat.add_zero]
                have hLoad :
                    loadIndirectV2 m insnT ⟨aid, p.offsetBytes.toNat + idx * 8⟩ =
                    .ok (some (.tuple [.scalar s0, .scalar s1, .scalar s2, .scalar s3])) := by
                  unfold loadIndirectV2 readBytes
                  rw [layoutOfTyV2_insn]; dsimp only
                  rw [hFind]; dsimp only
                  rw [ib_false (Nat.beq 8 0) rfl]
                  rw [ib_false (!a.live ||
                      !isInBounds a (p.offsetBytes.toNat + idx * 8) 8 ||
                      !isAligned a (p.offsetBytes.toNat + idx * 8) 2)
                    (by rw [hLive, hInEl, hAlEl]; rfl)]
                  rw [hvEq] at hDec
                  exact hDec
                exact ⟨aid, a, s0, s1, s2, s3, rfl, hFind, hLive, hInEl, hAlEl,
                  hSliceAddr, hLoad, checkValV2_insn hc0 hc1 hc2 hc3, hc3⟩

/-! ## Body 0: `load_imm` -/

private theorem body0_static :
    BodyStaticAdmittedV2 (entryProgForBody Captured.program 0)
      Captured.body_0 = true := by
  unfold BodyStaticAdmittedV2; decide

private theorem checkValV2_usize_trunc (n : Nat) :
    checkValV2 (.scalar ⟨.isize, false,
      truncateBits .isize (BitVec.ofNat 128 n)⟩) usizeT = true := by
  unfold checkValV2 checkVal Val.ty?; dsimp only
  rw [scalarWf_truncateBits]; rfl

private theorem execCoreCall_sliceLen {m : MemoryState} {p : PtrVal}
    {len : UInt64}
    (hRef : refValidInMem m .shared (.slice insnT) (.slicePtr p len) = .ok ()) :
    execCoreCallOpWithMemOutcome m .sliceLen [(sliceRefT, .slicePtr p len)]
        usizeT =
      .ok (.scalar
        ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩)
        m := by
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execAllocCoreCallInfallible; dsimp only
  unfold execCoreCallWithMemOutcome; dsimp only
  unfold execCoreCallOp; dsimp only
  rw [ib_false (!MirTy.beq usizeT usizeT) rfl]
  rw [hRef]

private theorem truncateBits_isize_toNat {n : Nat} (h : n < 2 ^ 64) :
    (truncateBits .isize (BitVec.ofNat 128 n)).toNat = n := by
  rw [toNat_truncateBits]
  simp only [BitVec.toNat_ofNat, intWidthModulus]
  change (n % 2 ^ 128) % 2 ^ 64 = n
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h (by decide)), Nat.mod_eq_of_lt h]

private theorem evalBinOp_lt_usize (a b : ScalarVal)
    (haW : a.width = .isize) (haS : a.signed = false) (haWf : a.wf = true)
    (hbW : b.width = .isize) (hbS : b.signed = false) (hbWf : b.wf = true) :
    evalBinOp .lt (.scalar a) (.scalar b) =
      .ok (.bool (Nat.blt a.bits.toNat b.bits.toNat)) := by
  cases a with | mk wa sa ba =>
  cases b with | mk wb sb bb =>
  dsimp only at haW haS haWf hbW hbS hbWf
  subst haW haS hbW hbS
  unfold ScalarVal.wf at haWf hbWf
  have hTrA : truncateBits .isize ba = ba := eq_of_beq haWf
  have hTrB : truncateBits .isize bb = bb := eq_of_beq hbWf
  unfold evalBinOp decodeScalar; dsimp only
  rw [ib_false BinOp.lt.isShift rfl,
    ib_false (!(IntWidth.beq .isize .isize && (false == false))) rfl]
  rw [hTrA, hTrB, ib_false false rfl, ib_false false rfl, decide_int_ofNat_lt]

private theorem body0_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    match q.args with
    | [.slicePtr ptr len, .scalar idx] =>
      if idx.bits.toNat < len.toNat then
        ∃ (aid : AllocId) (c r o imm : Val),
          ptr.allocId = some aid ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) insnT
            ⟨aid, ptr.offsetBytes.toNat + idx.bits.toNat * 8⟩ =
            .ok (some (.tuple [c, r, o, imm])) ∧
          WellFormedV2 (entryProgForBody Captured.program 0) q ∧
          BehaviorV2 (entryProgForBody Captured.program 0) q
            (TerminalOut.returned ⟨imm, q.callerMem⟩)
      else
        WellFormedV2 (entryProgForBody Captured.program 0) q ∧
        BehaviorV2 (entryProgForBody Captured.program 0) q
          (TerminalOut.returned
            ⟨.scalar ⟨.i32, true, BitVec.ofNat 128 0⟩, q.callerMem⟩)
    | _ => False := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hArgsMatch := hValid.2.1
  have hRefsAll := hValid.2.2.1
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  let p0 : Program := entryProgForBody Captured.program 0
  -- Destructure `q.args = [.slicePtr ptr len, .scalar idx]`.
  cases hQ : q.args with
  | nil => rw [hQ] at hArgsMatch; change checkArgsMatchV2 [] [sliceRefT, usizeT] = true at hArgsMatch; cases hArgsMatch
  | cons a0 rest =>
    cases rest with
    | nil =>
      rw [hQ] at hArgsMatch
      change checkArgsMatchV2 [a0] [sliceRefT, usizeT] = true at hArgsMatch
      simp only [checkArgsMatchV2, Bool.and_false] at hArgsMatch
      cases hArgsMatch
    | cons a1 rest2 =>
      cases rest2 with
      | cons a2 rest3 =>
        rw [hQ] at hArgsMatch
        change checkArgsMatchV2 (a0 :: a1 :: a2 :: rest3) [sliceRefT, usizeT] = true at hArgsMatch
        simp only [checkArgsMatchV2, Bool.and_false] at hArgsMatch
        cases hArgsMatch
      | nil =>
        rw [hQ] at hArgsMatch hRefsAll
        change checkArgsMatchV2 [a0, a1] [sliceRefT, usizeT] = true at hArgsMatch
        simp only [checkArgsMatchV2, Bool.and_true, Bool.and_eq_true] at hArgsMatch
        have hChk0 : checkValV2 a0 sliceRefT = true := hArgsMatch.1
        have hChk1 : checkValV2 a1 usizeT = true := hArgsMatch.2
        have hA0 : ∃ ptr len, a0 = .slicePtr ptr len := by
          cases a0 with
          | slicePtr ptr len => exact ⟨ptr, len, rfl⟩
          | boxPtr _ ol => cases ol <;> cases hChk0
          | optionVal ov => cases ov <;> cases hChk0
          | _ => cases hChk0
        let ⟨ptr, len, hA0Eq⟩ := hA0
        subst hA0Eq
        have hA1 : ∃ idx, a1 = .scalar idx := by
          cases a1 with
          | scalar idx => exact ⟨idx, rfl⟩
          | boxPtr _ ol => cases ol <;> cases hChk1
          | optionVal ov => cases ov <;> cases hChk1
          | _ => cases hChk1
        let ⟨idx, hA1Eq⟩ := hA1
        subst hA1Eq
        have hIdx : idx.width = .isize ∧ idx.signed = false ∧ idx.wf = true := by
          cases idx with
          | mk w s b =>
            unfold checkValV2 checkVal Val.ty? at hChk1
            dsimp only at hChk1
            cases hWf : ScalarVal.wf ⟨w, s, b⟩ with
            | false => rw [hWf] at hChk1; cases hChk1
            | true =>
              rw [hWf] at hChk1
              cases w <;> cases s <;> first | exact ⟨rfl, rfl, rfl⟩ | cases hChk1
        have hIdxW : idx.width = .isize := hIdx.1
        have hIdxS : idx.signed = false := hIdx.2.1
        have hIdxWf : idx.wf = true := hIdx.2.2
        have hRefSlice : refValidInMem m0 .shared (.slice insnT)
            (.slicePtr ptr len) = .ok () := by
          change refsValidInMemList m0 [sliceRefT, usizeT]
            [.slicePtr ptr len, .scalar idx] = true at hRefsAll
          unfold refsValidInMemList refsValidInMem at hRefsAll
          cases hR : refValidInMem m0 .shared (.slice insnT) (.slicePtr ptr len) with
          | ok _ => rfl
          | error _ => rw [hR] at hRefsAll; cases hRefsAll
        have hInit := initStateV2_ok_of (p := p0) (body := Captured.body_0)
          rfl body0_static hValid
        rw [hQ] at hInit
        have hInitLocs :
            initLocalsLoop Captured.body_0 [.slicePtr ptr len, .scalar idx]
              0 Captured.body_0.locals =
            [.immediate none, .immediate (some (.slicePtr ptr len)),
             .immediate (some (.scalar idx)),
             .dead, .dead, .dead, .dead, .dead, .dead,
             .immediate none, .immediate none] := rfl
        rw [hInitLocs] at hInit
        let slS : LocalSlot := .immediate (some (.slicePtr ptr len))
        let ixS : LocalSlot := .immediate (some (.scalar idx))
        let lenSv : ScalarVal :=
          ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩
        let lenS : LocalSlot := .immediate (some (.scalar lenSv))
        let n : LocalSlot := .immediate none
        let d : LocalSlot := .dead
        let ltB : Bool := Nat.blt idx.bits.toNat len.toNat
        have hLenToNat : lenSv.bits.toNat = len.toNat :=
          truncateBits_isize_toNat len.toBitVec.isLt
        have hLenWf : lenSv.wf = true := scalarWf_truncateBits _ _ _
        have hLtEq :
            Nat.blt idx.bits.toNat lenSv.bits.toNat = ltB := by
          rw [hLenToNat]
        -- bb0: StorageLive(3,4), _4 = copy _2, StorageLive(5,6), _6 = &(*_1),
        -- coreCall sliceLen(move _6) -> _5, bb1.
        let L0 : List LocalSlot := [n, slS, ixS, d, d, d, d, d, d, n, n]
        let L0_2 : List LocalSlot := [n, slS, ixS, n, n, d, d, d, d, n, n]
        let L0_3 : List LocalSlot := [n, slS, ixS, n, ixS, d, d, d, d, n, n]
        let L0_5 : List LocalSlot := [n, slS, ixS, n, ixS, n, n, d, d, n, n]
        let L0_6 : List LocalSlot := [n, slS, ixS, n, ixS, n, slS, d, d, n, n]
        let L1_0 : List LocalSlot := [n, slS, ixS, n, ixS, lenS, n, d, d, n, n]
        let L1_1 : List LocalSlot := [n, slS, ixS, n, ixS, lenS, d, d, d, n, n]
        let L1_2 : List LocalSlot :=
          [n, slS, ixS, .immediate (some (.bool ltB)), n, n, d, d, d, n, n]
        let L1_sw : List LocalSlot := [n, slS, ixS, n, n, n, d, d, d, n, n]
        have h0_3 : evalStepV2 p0
            ⟨[⟨0, 0, 2, L0_2, none, none, none⟩], q.callerMem, m0⟩ =
            .step ⟨[⟨0, 0, 3, L0_3, none, none, none⟩], q.callerMem, m0⟩ :=
          evalStepV2_assign_local rfl rfl rfl rfl (by rfl) hChk1 rfl rfl
        have h5_6 : evalStepV2 p0
            ⟨[⟨0, 0, 5, L0_5, none, none, none⟩], q.callerMem, m0⟩ =
            .step ⟨[⟨0, 0, 6, L0_6, none, none, none⟩], q.callerMem, m0⟩ := by
          apply evalStepV2_assign_local rfl rfl rfl rfl _ hChk0 rfl rfl
          unfold evalRvalueV2 evalRefRvalueV2 refValidInMemWithVTables; dsimp only [L0_5, slS]
          rw [show Trusted.MirSemantics.getElem? Captured.body_0.locals 1 = some sliceRefT from rfl]
          rw [show Trusted.MirSemantics.getElem? [n, .immediate (some (.slicePtr ptr len)), ixS, n, ixS, n, n, d, d, n, n] 1 = some (.immediate (some (.slicePtr ptr len))) from rfl]
          dsimp only
          rw [ib_false (Mutability.beq .shared .shared && Mutability.beq .shared .mut) rfl]
          rw [ib_false (!MirTy.beq sliceRefT sliceRefT) rfl]
          rw [hRefSlice]
        have h6_1 : evalStepV2 p0
            ⟨[⟨0, 0, 6, L0_6, none, none, none⟩], q.callerMem, m0⟩ =
            .step ⟨[⟨0, 1, 0, L1_0, none, none, none⟩], q.callerMem, m0⟩ := by
          rw [evalStepV2_term rfl rfl rfl rfl rfl]
          unfold evalTerminatorV2; dsimp only
          rw [show Trusted.MirSemantics.getElem? Captured.body_0.locals 5 = some usizeT from rfl]
          dsimp only
          rw [show evalArgOperandsV2 Captured.body_0.locals L0_6 m0 [.move ⟨6, []⟩] =
            .ok ([(sliceRefT, .slicePtr ptr len)],
              [n, slS, ixS, n, ixS, n, n, d, d, n, n], m0) from rfl]
          dsimp only
          rw [execCoreCall_sliceLen hRefSlice]; dsimp only
          rw [writePlaceV2_imm_ok (checkValV2_usize_trunc len.toNat) rfl rfl]
          rfl
        have h1_1 : evalStepV2 p0
            ⟨[⟨0, 1, 0, L1_0, none, none, none⟩], q.callerMem, m0⟩ =
            .step ⟨[⟨0, 1, 1, L1_1, none, none, none⟩], q.callerMem, m0⟩ := rfl
        have h1_2 : evalStepV2 p0
            ⟨[⟨0, 1, 1, L1_1, none, none, none⟩], q.callerMem, m0⟩ =
            .step ⟨[⟨0, 1, 2, L1_2, none, none, none⟩], q.callerMem, m0⟩ := by
          rw [evalStepV2_stmt rfl rfl rfl]
          unfold evalStatementV2; dsimp only
          rw [show placeStaticTyV2 Captured.body_0.locals ⟨3, []⟩ = some .bool from rfl]
          dsimp only [resolvePlaceDestV2]
          have hEvLt : evalRvalueV2 Captured.body_0.locals L1_1 m0 .bool
              (.binaryOp .lt (.move ⟨4, []⟩) (.move ⟨5, []⟩))
              Captured.body_0.vtables =
              .ok (.bool ltB, [n, slS, ixS, n, n, n, d, d, d, n, n], m0) := by
            unfold evalRvalueV2; dsimp only
            rw [show evalPrimitiveOperandV2 Captured.body_0.locals L1_1 m0 (.move ⟨4, []⟩) =
              .ok (.scalar idx, [n, slS, ixS, n, n, lenS, d, d, d, n, n], m0) from rfl]
            dsimp only
            rw [show evalPrimitiveOperandV2 Captured.body_0.locals
                [n, slS, ixS, n, n, lenS, d, d, d, n, n] m0 (.move ⟨5, []⟩) =
              .ok (.scalar lenSv, [n, slS, ixS, n, n, n, d, d, d, n, n], m0) from rfl]
            dsimp only
            rw [evalBinOp_lt_usize idx lenSv hIdxW hIdxS hIdxWf rfl rfl hLenWf, hLtEq]
          rw [hEvLt]; dsimp only
          rw [writePlaceDestV2_imm_ok rfl rfl rfl]; rfl
        have c_to_sw : ChainTo p0
            ⟨[⟨0, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
            ⟨[⟨0, 1, 2, L1_2, none, none, none⟩], q.callerMem, m0⟩ :=
          ChainTo.step rfl (ChainTo.step rfl
            (ChainTo.step h0_3
              (ChainTo.step rfl (ChainTo.step rfl
                (ChainTo.step h5_6
                  (ChainTo.step h6_1
                    (ChainTo.step h1_1
                      (ChainTo.step h1_2 (ChainTo.refl _)))))))))
        -- Branch on `idx.bits.toNat < len.toNat`.
        by_cases hLt : idx.bits.toNat < len.toNat
        · have hLtT : ltB = true := nat_blt_eq_true_of_lt hLt
          let ⟨aid, a, s0, s1, s2, s3, hAid, hFind, hLive, hInEl, hAlEl,
            hSliceAddr, hLoad, hChkInsn, hChkImm⟩ :=
            slice_ref_elem_facts hRefSlice hLt
          have hSw2 : evalStepV2 p0
              ⟨[⟨0, 1, 2, L1_2, none, none, none⟩], q.callerMem, m0⟩ =
              .step ⟨[⟨0, 2, 0, L1_sw, none, none, none⟩], q.callerMem, m0⟩ := by
            rw [evalStepV2_term rfl rfl rfl rfl rfl]
            unfold evalTerminatorV2; dsimp only
            rw [show evalPrimitiveOperandV2 Captured.body_0.locals L1_2 m0 (.move ⟨3, []⟩) =
              .ok (.bool ltB, L1_sw, m0) from rfl]
            rw [hLtT]; rfl
          -- bb2: StorageDead(5,4), StorageLive(7,8), _8 = copy _2,
          -- _9 = ptrMetadata(copy _1), _10 = lt(copy _8, copy _9),
          -- assert(move _10 == true) -> bb3.
          let L2_4 : List LocalSlot := [n, slS, ixS, n, d, d, d, n, n, n, n]
          let L2_5 : List LocalSlot := [n, slS, ixS, n, d, d, d, n, ixS, n, n]
          let L2_6 : List LocalSlot :=
            [n, slS, ixS, n, d, d, d, n, ixS, lenS, n]
          let L2_7 : List LocalSlot :=
            [n, slS, ixS, n, d, d, d, n, ixS, lenS, .immediate (some (.bool true))]
          let L3_0 : List LocalSlot :=
            [n, slS, ixS, n, d, d, d, n, ixS, lenS, n]
          let insnVal : Val := .tuple [.scalar s0, .scalar s1, .scalar s2, .scalar s3]
          let L3_1 : List LocalSlot :=
            [n, slS, ixS, n, d, d, d, .immediate (some insnVal), ixS, lenS, n]
          let L3_2 : List LocalSlot :=
            [n, slS, ixS, n, d, d, d, .immediate (some insnVal), d, lenS, n]
          let L3_3 : List LocalSlot :=
            [.immediate (some (.scalar s3)), slS, ixS, n, d, d, d,
              .immediate (some insnVal), d, lenS, n]
          let L5_1 : List LocalSlot :=
            [.immediate (some (.scalar s3)), slS, ixS, d, d, d, d, d, d, lenS, n]
          have h2_5 : evalStepV2 p0
              ⟨[⟨0, 2, 4, L2_4, none, none, none⟩], q.callerMem, m0⟩ =
              .step ⟨[⟨0, 2, 5, L2_5, none, none, none⟩], q.callerMem, m0⟩ :=
            evalStepV2_assign_local rfl rfl rfl rfl (by rfl) hChk1 rfl rfl
          have h2_6 : evalStepV2 p0
              ⟨[⟨0, 2, 5, L2_5, none, none, none⟩], q.callerMem, m0⟩ =
              .step ⟨[⟨0, 2, 6, L2_6, none, none, none⟩], q.callerMem, m0⟩ := by
            apply evalStepV2_assign_local rfl rfl rfl rfl _
              (checkValV2_usize_trunc len.toNat) rfl rfl
            unfold evalRvalueV2; dsimp only
            rw [show evalOperandToSlotV2 Captured.body_0.locals L2_5 m0 (.copy ⟨1, []⟩) =
              .ok (sliceRefT, some (.slicePtr ptr len), L2_5, m0) from rfl]
            dsimp only
            rw [ib_false (!MirTy.beq usizeT usizeT) rfl, hRefSlice]
          have h2_7 : evalStepV2 p0
              ⟨[⟨0, 2, 6, L2_6, none, none, none⟩], q.callerMem, m0⟩ =
              .step ⟨[⟨0, 2, 7, L2_7, none, none, none⟩], q.callerMem, m0⟩ := by
            apply evalStepV2_assign_local rfl rfl rfl rfl _ rfl rfl rfl
            unfold evalRvalueV2; dsimp only
            rw [show evalPrimitiveOperandV2 Captured.body_0.locals L2_6 m0 (.copy ⟨8, []⟩) =
              .ok (.scalar idx, L2_6, m0) from rfl]
            dsimp only
            rw [show evalPrimitiveOperandV2 Captured.body_0.locals L2_6 m0 (.copy ⟨9, []⟩) =
              .ok (.scalar lenSv, L2_6, m0) from rfl]
            dsimp only
            rw [evalBinOp_lt_usize idx lenSv hIdxW hIdxS hIdxWf rfl rfl hLenWf, hLtEq, hLtT]
          have h2_3 : evalStepV2 p0
              ⟨[⟨0, 2, 7, L2_7, none, none, none⟩], q.callerMem, m0⟩ =
              .step ⟨[⟨0, 3, 0, L3_0, none, none, none⟩], q.callerMem, m0⟩ := rfl
          -- bb3 stmt 0: `_7 = copy (*_1)[_8]` — exercises `srcPlaceCopySpanV2`
          -- on `.slicePtr` with runtime `.index 8` for `Insn`.
          have hResIdx : resolveIndexProjsV2 Captured.body_0.locals L3_0 m0
              [.index 8] = .ok [.constantIndex idx.bits.toNat (idx.bits.toNat + 1) false] := by
            unfold resolveIndexProjsV2 readIndexLocalV2 consResolvedProjV2
            dsimp only [L3_0, ixS]
            rw [show Trusted.MirSemantics.getElem? Captured.body_0.locals 8 = some usizeT from rfl]
            rw [show Trusted.MirSemantics.getElem? [n, slS, ixS, n, d, d, d, n, .immediate (some (.scalar idx)), lenS, n] 8 = some (.immediate (some (.scalar idx))) from rfl]
            dsimp only
            rw [hIdxW, hIdxS]; rfl
          have h3_1 : evalStepV2 p0
              ⟨[⟨0, 3, 0, L3_0, none, none, none⟩], q.callerMem, m0⟩ =
              .step ⟨[⟨0, 3, 1, L3_1, none, none, none⟩], q.callerMem, m0⟩ := by
            apply evalStepV2_assign_local rfl rfl rfl rfl _ hChkInsn rfl rfl _
            · unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2; dsimp only
              rw [show Trusted.MirSemantics.getElem? Captured.body_0.locals 1 = some sliceRefT from rfl]
              rw [show Trusted.MirSemantics.getElem? L3_0 1 = some slS from rfl]
              dsimp only [slS]
              rw [hResIdx]; dsimp only
              unfold readDerefProjectedV2 readDerefSliceV2
              dsimp only [isUnsizedTy]
              rw [hSliceAddr]; dsimp only
              rw [hLoad]; rfl
            · unfold checkAssignCopyHazardV2; dsimp only
              rw [ib_false (!isMemoryCopyReprTyV2 insnT) rfl]
              unfold destCopySpanV2 srcPlaceCopySpanV2; dsimp only
              rw [show Trusted.MirSemantics.getElem? L3_0 7 = some n from rfl]
              rw [show Trusted.MirSemantics.getElem? Captured.body_0.locals 1 = some sliceRefT from rfl]
              rw [show Trusted.MirSemantics.getElem? L3_0 1 = some slS from rfl]
              dsimp only [n, slS]
              rw [hResIdx]; dsimp only
              rw [hSliceAddr]; dsimp only
              rw [layoutOfTyV2_insn]; rfl
          have h3_3 : evalStepV2 p0
              ⟨[⟨0, 3, 2, L3_2, none, none, none⟩], q.callerMem, m0⟩ =
              .step ⟨[⟨0, 3, 3, L3_3, none, none, none⟩], q.callerMem, m0⟩ :=
            evalStepV2_assign_local rfl rfl rfl rfl (by rfl) hChkImm rfl rfl
          have hRet : evalStepV2 p0
              ⟨[⟨0, 5, 1, L5_1, none, none, none⟩], q.callerMem, m0⟩ =
              .done (.returned ⟨.scalar s3, q.callerMem⟩) := by
            rw [evalStepV2_return_imm (p := p0)
              (frame := ⟨0, 5, 1, L5_1, none, none, none⟩)
              (mem := m0) (cm := q.callerMem)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
            rw [returnMem_entry _ hCM]
          have hChain : ChainStepV2 p0
              ⟨[⟨0, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
              (.done (.returned ⟨.scalar s3, q.callerMem⟩)) :=
            chainTo_chainStepV2 c_to_sw
              (ChainStepV2.step hSw2
                (ChainStepV2.step rfl (ChainStepV2.step rfl
                  (ChainStepV2.step rfl (ChainStepV2.step rfl
                    (ChainStepV2.step h2_5
                      (ChainStepV2.step h2_6
                        (ChainStepV2.step h2_7
                          (ChainStepV2.step h2_3
                            (ChainStepV2.step h3_1
                              (ChainStepV2.step rfl
                                (ChainStepV2.step h3_3
                                  (ChainStepV2.step rfl
                                    (ChainStepV2.step rfl
                                      (ChainStepV2.step rfl
                                        (.base hRet))))))))))))))))
          have hRes := spec_and_behaviorV2_of_chainStep hInit hChain
          refine ⟨hRes.1, ?_⟩
          dsimp only; simp only [hLt, ite_true]
          exact ⟨aid, .scalar s0, .scalar s1, .scalar s2, .scalar s3,
            hAid, hLoad, hRes.1, hRes.2⟩
        · have hLtF : ltB = false :=
            nat_blt_eq_false_of_le (Nat.le_of_not_lt hLt)
          have hSw4 : evalStepV2 p0
              ⟨[⟨0, 1, 2, L1_2, none, none, none⟩], q.callerMem, m0⟩ =
              .step ⟨[⟨0, 4, 0, L1_sw, none, none, none⟩], q.callerMem, m0⟩ := by
            rw [evalStepV2_term rfl rfl rfl rfl rfl]
            unfold evalTerminatorV2; dsimp only
            rw [show evalPrimitiveOperandV2 Captured.body_0.locals L1_2 m0 (.move ⟨3, []⟩) =
              .ok (.bool ltB, L1_sw, m0) from rfl]
            rw [hLtF]; rfl
          let z0 : Val := .scalar ⟨.i32, true, BitVec.ofNat 128 0⟩
          let L5_1 : List LocalSlot :=
            [.immediate (some z0), slS, ixS, d, d, d, d, d, d, n, n]
          have hRet : evalStepV2 p0
              ⟨[⟨0, 5, 1, L5_1, none, none, none⟩], q.callerMem, m0⟩ =
              .done (.returned ⟨z0, q.callerMem⟩) := by
            rw [evalStepV2_return_imm (p := p0)
              (frame := ⟨0, 5, 1, L5_1, none, none, none⟩)
              (mem := m0) (cm := q.callerMem)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
            rw [returnMem_entry _ hCM]
          have hChain : ChainStepV2 p0
              ⟨[⟨0, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
              (.done (.returned ⟨z0, q.callerMem⟩)) :=
            chainTo_chainStepV2 c_to_sw
              (ChainStepV2.step hSw4
                (ChainStepV2.step rfl (ChainStepV2.step rfl
                  (ChainStepV2.step rfl (ChainStepV2.step rfl
                    (ChainStepV2.step rfl (.base hRet)))))))
          have hRes := spec_and_behaviorV2_of_chainStep hInit hChain
          refine ⟨hRes.1, ?_⟩
          dsimp only; simp only [hLt, ite_false]
          exact hRes

/-! ## Body 1: `<Insn as Clone>::clone` -/

private theorem body1_static :
    BodyStaticAdmittedV2 (entryProgForBody Captured.program 1)
      Captured.body_1 = true := by
  unfold BodyStaticAdmittedV2; decide

private theorem ptr_ref_insn_facts {m : MemoryState} {pv : PtrVal}
    (hRef : refValidInMem m .shared insnT (.ptr pv) = .ok ()) :
    ∃ (aid : AllocId) (s0 s1 s2 s3 : ScalarVal),
      pv.allocId = some aid ∧
      loadIndirectV2 m insnT ⟨aid, pv.offsetBytes.toNat⟩ =
        .ok (some (.tuple [.scalar s0, .scalar s1, .scalar s2, .scalar s3])) ∧
      checkValV2 (.tuple [.scalar s0, .scalar s1, .scalar s2, .scalar s3]) insnT = true := by
  unfold refValidInMem at hRef; dsimp only at hRef
  rw [ib_false (!isSupportedV2PointeeTy insnT && !isOwnedDataTyV2 insnT) rfl,
    layoutOfTyV2_insn] at hRef
  dsimp only at hRef
  cases hAid : pv.allocId with
  | none =>
    rw [hAid] at hRef; dsimp only at hRef
    rw [ib_true (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 8)
      (by rw [show Nat.blt 0 8 = true from rfl, Bool.or_true])] at hRef
    cases hRef
  | some aid =>
    rw [hAid] at hRef; dsimp only at hRef
    cases hFind : findAllocation aid m.allocations with
    | none => rw [hFind] at hRef; cases hRef
    | some a =>
      rw [hFind] at hRef; dsimp only at hRef
      cases hBad : (!a.live || !isInBounds a pv.offsetBytes.toNat 8 ||
          !isAligned a pv.offsetBytes.toNat 2) with
      | true => rw [hBad] at hRef; cases hRef
      | false =>
        rw [ib_false _ hBad] at hRef
        rw [ib_false (Mutability.beq .shared .mut && Nat.blt 0 8 && !Mutability.beq a.mutability .mut) rfl] at hRef
        cases hDec : decodeValV2 profileV2TargetEndian insnT
            ((a.bytes.drop pv.offsetBytes.toNat).take 8) with
        | error _ => rw [hDec] at hRef; cases hRef
        | ok ov =>
          rw [hDec] at hRef
          cases ov with
          | none => cases hRef
          | some v =>
            let ⟨s0, s1, s2, s3, hvEq, hc0, hc1, hc2, hc3⟩ := decodeValV2_insn_inv hDec
            subst hvEq
            exact ⟨aid, s0, s1, s2, s3, rfl, by
              unfold loadIndirectV2 readBytes
              rw [layoutOfTyV2_insn]; dsimp only
              rw [hFind]; dsimp only
              rw [ib_false (Nat.beq 8 0) rfl, ib_false _ hBad]
              exact hDec,
              checkValV2_insn hc0 hc1 hc2 hc3⟩

private theorem body1_ok (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    match q.args with
    | [.ptr pv] =>
      ∃ (aid : AllocId) (v : Val),
        pv.allocId = some aid ∧
        loadIndirectV2 (entryMemoryWithCaller q.callerMem) insnT
          ⟨aid, pv.offsetBytes.toNat⟩ = .ok (some v) ∧
        WellFormedV2 (entryProgForBody Captured.program 1) q ∧
        BehaviorV2 (entryProgForBody Captured.program 1) q
          (TerminalOut.returned ⟨v, q.callerMem⟩)
    | _ => False := by
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  have hArgsMatch := hValid.2.1
  have hRefsAll := hValid.2.2.1
  let m0 : MemoryState := entryMemoryWithCaller q.callerMem
  let p1 : Program := entryProgForBody Captured.program 1
  cases hQ : q.args with
  | nil => rw [hQ] at hArgsMatch; change checkArgsMatchV2 [] [insnRefT] = true at hArgsMatch; cases hArgsMatch
  | cons a0 rest =>
    cases rest with
    | cons a1 rest2 =>
      rw [hQ] at hArgsMatch
      change checkArgsMatchV2 (a0 :: a1 :: rest2) [insnRefT] = true at hArgsMatch
      simp only [checkArgsMatchV2, Bool.and_false] at hArgsMatch
      cases hArgsMatch
    | nil =>
      rw [hQ] at hArgsMatch hRefsAll
      change checkArgsMatchV2 [a0] [insnRefT] = true at hArgsMatch
      simp only [checkArgsMatchV2, Bool.and_true] at hArgsMatch
      have hA0 : ∃ pv, a0 = .ptr pv := by
        cases a0 with
        | ptr pv => exact ⟨pv, rfl⟩
        | boxPtr _ ol => cases ol <;> cases hArgsMatch
        | optionVal ov => cases ov <;> cases hArgsMatch
        | _ => cases hArgsMatch
      let ⟨pv, hA0Eq⟩ := hA0
      subst hA0Eq
      have hRefP : refValidInMem m0 .shared insnT (.ptr pv) = .ok () := by
        change refsValidInMemList m0 [insnRefT] [.ptr pv] = true at hRefsAll
        unfold refsValidInMemList refsValidInMem at hRefsAll
        cases hR : refValidInMem m0 .shared insnT (.ptr pv) with
        | ok _ => rfl
        | error _ => rw [hR] at hRefsAll; cases hRefsAll
      let ⟨aid, s0, s1, s2, s3, hAid, hLoad, hChkV⟩ := ptr_ref_insn_facts hRefP
      let v : Val := .tuple [.scalar s0, .scalar s1, .scalar s2, .scalar s3]
      have hInit := initStateV2_ok_of (p := p1) (body := Captured.body_1)
        rfl body1_static hValid
      rw [hQ] at hInit
      have hInitLocs :
          initLocalsLoop Captured.body_1 [.ptr pv] 0 Captured.body_1.locals =
          [.immediate none, .immediate (some (.ptr pv))] := rfl
      rw [hInitLocs] at hInit
      let L0 : List LocalSlot := [.immediate none, .immediate (some (.ptr pv))]
      let L1 : List LocalSlot :=
        [.immediate (some v), .immediate (some (.ptr pv))]
      have h0_1 : evalStepV2 p1
          ⟨[⟨1, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩ =
          .step ⟨[⟨1, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ := by
        apply evalStepV2_assign_local rfl rfl rfl rfl _ hChkV rfl rfl _
        · unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2; dsimp only
          rw [show Trusted.MirSemantics.getElem? Captured.body_1.locals 1 = some insnRefT from rfl]
          rw [show Trusted.MirSemantics.getElem? L0 1 = some (.immediate (some (.ptr pv))) from rfl]
          dsimp only [isUnsizedTy]
          rw [layoutOfTyV2_insn]; dsimp only
          rw [hAid]; dsimp only; rw [hLoad]; rfl
        · unfold checkAssignCopyHazardV2; dsimp only
          rw [ib_false (!isMemoryCopyReprTyV2 insnT) rfl]
          unfold destCopySpanV2 srcPlaceCopySpanV2; dsimp only
          rw [show Trusted.MirSemantics.getElem? L0 0 = some (.immediate none) from rfl]
          rw [show Trusted.MirSemantics.getElem? Captured.body_1.locals 1 = some insnRefT from rfl]
          rw [show Trusted.MirSemantics.getElem? L0 1 = some (.immediate (some (.ptr pv))) from rfl]
          dsimp only
          rw [hAid]; dsimp only
          rw [layoutOfTyV2_insn]; rfl
      have hRet : evalStepV2 p1
          ⟨[⟨1, 0, 1, L1, none, none, none⟩], q.callerMem, m0⟩ =
          .done (.returned ⟨v, q.callerMem⟩) := by
        rw [evalStepV2_return_imm (p := p1)
          (frame := ⟨1, 0, 1, L1, none, none, none⟩)
          (mem := m0) (cm := q.callerMem)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
        rw [returnMem_entry _ hCM]
      have hChain : ChainStepV2 p1
          ⟨[⟨1, 0, 0, L0, none, none, none⟩], q.callerMem, m0⟩
          (.done (.returned ⟨v, q.callerMem⟩)) :=
        ChainStepV2.step h0_1 (.base hRet)
      have hRes := spec_and_behaviorV2_of_chainStep hInit hChain
      refine ⟨hRes.1, ?_⟩
      dsimp only
      exact ⟨aid, v, hAid, hLoad, hRes.1, hRes.2⟩

/-! ## Top-Level Crate Verification Theorem -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      exact ⟨rfl, body0_static, fun q hValid _ => (body0_ok q hValid).1⟩
    | succ d1 =>
      cases d1 with
      | zero =>
        cases hBody
        exact ⟨rfl, body1_static, fun q hValid _ => (body1_ok q hValid).1⟩
      | succ _ => cases hBody
  · exact ⟨fun q h => (body0_ok q h).2, fun q h => (body1_ok q h).2⟩

end Proof
