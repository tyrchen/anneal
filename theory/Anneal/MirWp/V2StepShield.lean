-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.V2Memory

public section

/-!
# Arity-stable Profile v2 stepping API

Proofs about Profile v2 bodies (`zerocopy/proofs/`, `tests/` fixtures, and
downstream crates) step a single-frame `State` one `evalStepV2` transition at a
time. Written directly against `Trusted.MirSemantics`, such a proof depends on
two things that change whenever the semantics grow:

* the exact field list of `FrameState` and `State`, through anonymous
  constructors such as `⟨[⟨d, b, i, locals, none, none, none⟩], cm, m⟩`; and
* the internal structure of `evalStepV2` and `evalStatementV2`, through
  `dsimp only [evalStepV2, evalStatementV2, resolvePlaceDestV2, ...]`.

This module states the common steps once, in terms that do not mention either:

* `frameV2` and `stateV2` build frames and single-frame states with structure
  instance syntax, so a new `FrameState` or `State` field with a default value
  leaves every use unchanged;
* `evalStepV2_stmt` and `evalStepV2_term` reduce one step to the statement or
  terminator being executed, given the body, block, and statement lookups;
  `evalStepV2_assign_local`, `evalStepV2_storageLive`,
  `evalStepV2_storageDead`, `evalStepV2_nop`, `evalStepV2_goto`, and
  `evalStepV2_return_ok` go on to compute the resulting state, and
  `evalRvalueV2_ref_deref_ok` evaluates a reborrow without unfolding
  `evalRvalueV2`; and
* `RunsV2` hides the execution fuel, so that elaboration never unfolds
  `execOutcomeStateV2` on a concrete fuel literal.

When `evalStepV2` changes, only the proofs in this file need to follow; proofs
that use these lemmas keep their text. `BodyCtx.initStateV2_ok_frameV2` and
`evalStepV2_return_ok` take only facts about the body and the values involved,
and `evalStepV2_assign_local` factors through `evalRvalueV2` and
`writePlaceDestV2` without naming `evalStatementV2`; `evalStepV2_stmt` and
`evalStepV2_term` name `evalStatementV2` and `evalTerminatorV2` in their
conclusions and so change whenever those functions gain parameters.
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

/-! ## Frames and states -/

/-- The frame executing statement `stmtIdx` of block `blockIdx` of body
`defId` with locals `locals`. Every other `FrameState` field takes its default
value. -/
abbrev frameV2 (defId : DefId) (blockIdx : BasicBlockId)
    (stmtIdx : Nat) (locals : List LocalSlot) : FrameState :=
  { defId := defId, blockIdx := blockIdx, stmtIdx := stmtIdx, locals := locals }

/-- A callee frame built via structure update on `frameV2`, recording its
caller return destination and resumption block without depending on
`FrameState`'s full field list. -/
abbrev callFrameV2 (defId : DefId) (blockIdx : BasicBlockId)
    (stmtIdx : Nat) (locals : List LocalSlot)
    (retDst? : Option Place) (retTarget? : Option BasicBlockId) : FrameState :=
  { frameV2 defId blockIdx stmtIdx locals with
    retDst? := retDst?, retTarget? := retTarget? }

/-- The state whose frame stack is `frames`. -/
abbrev stackStateV2 (frames : List FrameState) (callerMem : CallerMemory)
    (mem : MemoryState) : State :=
  { frames := frames, callerMem := callerMem, mem := mem }

/-- The state whose only frame is `frame`. -/
abbrev stateV2 (frame : FrameState) (callerMem : CallerMemory)
    (mem : MemoryState) : State :=
  { frames := [frame], callerMem := callerMem, mem := mem }

/-- `BodyCtx.initStateV2_ok_of`, with the entry state written with `stateV2`
and `frameV2` for any body (including raw-pointer parameters). -/
theorem BodyCtx.initStateV2_ok_frameV2_forArgs (ctx : BodyCtx)
    (h_body : ctx.HasBody) {q : Query}
    (hAdm : BodyStaticAdmittedV2 ctx.program ctx.body = true)
    (hValid : ValidEntryArgsV2 ctx.body q) :
    initStateV2 ctx.entryProg q = .ok (stateV2
      (frameV2 ctx.defId 0 0 (initLocalsLoop ctx.body q.args 0 ctx.body.locals))
      q.callerMem
      (entryMemoryForArgsV2 q.callerMem
        ((ctx.body.locals.drop 1).take ctx.body.argumentCount) q.args)) :=
  ctx.initStateV2_ok_of h_body hAdm hValid

/-- `BodyCtx.initStateV2_ok_of`, with the entry state written with `stateV2`
and `frameV2` for bodies whose parameters contain no raw pointers. -/
theorem BodyCtx.initStateV2_ok_frameV2 (ctx : BodyCtx) (h_body : ctx.HasBody)
    {q : Query}
    (hAdm : BodyStaticAdmittedV2 ctx.program ctx.body = true)
    (hValid : ValidEntryArgsV2 ctx.body q)
    (hNoRaw : tyListHasRawPtrV2
      ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = false :=
        by rfl) :
    initStateV2 ctx.entryProg q = .ok (stateV2
      (frameV2 ctx.defId 0 0 (initLocalsLoop ctx.body q.args 0 ctx.body.locals))
      q.callerMem (entryMemoryWithCaller q.callerMem)) := by
  have h := ctx.initStateV2_ok_of h_body hAdm hValid
  unfold entryMemoryForArgsV2 at h
  rw [hNoRaw] at h
  exact h

/-! ## One step -/

/-- A single-frame state positioned at a statement steps by that statement. -/
theorem evalStepV2_stmt {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {locals : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {stmt : StatementKind}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = some stmt) :
    evalStepV2 p (stateV2 (frameV2 defId b i locals) cm m) =
      evalStatementV2 body (frameV2 defId b i locals) m cm stmt := by
  unfold evalStepV2
  dsimp only [activeFrameBody]
  rw [hBody]
  dsimp only
  rw [hBB]
  dsimp only
  rw [hStmt]
  rfl

/-- Whether `t` is an intra-crate call (`.call`, `.callNe`, or `.callVia`),
which `evalStepV2` executes by pushing a callee frame (`evalCallV2` or
`evalCallViaV2`) rather than through `evalTerminatorV2`. -/
@[expose] def isCallTerminatorV2 : TerminatorKind → Bool
  | .call _ _ _ _ _ | .callNe _ _ _ _ _ | .callVia _ _ _ _ _ _
  | .vtableCall _ _ _ _ _ _ => true
  | _ => false

/-- A single-frame state positioned just past the last statement of a block
whose terminator is not a call steps by the block's terminator. -/
theorem evalStepV2_term {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {locals : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hNotCall : isCallTerminatorV2 bb.terminator = false := by rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i locals) cm m) =
      evalTerminatorV2 body bb (frameV2 defId b i locals) m cm p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks := by
  unfold evalStepV2
  dsimp only [activeFrameBody]
  rw [hBody]
  dsimp only
  rw [hBB]
  dsimp only
  rw [hStmt]
  dsimp only
  rw [hEnd]
  revert hNotCall
  cases bb.terminator with
  | call _ _ _ _ _ => intro hNotCall; cases hNotCall
  | callNe _ _ _ _ _ => intro hNotCall; cases hNotCall
  | callVia _ _ _ _ _ _ => intro hNotCall; cases hNotCall
  | vtableCall _ _ _ _ _ _ => intro hNotCall; cases hNotCall
  | _ => intro _; rfl

/-- An `assign` to an unprojected local in an arbitrary frame `f`, split into
rvalue evaluation, destination store, and the copy-overlap hazard check. -/
theorem evalStatementV2_assign_local_frame {body : Body} {f : FrameState}
    {l1 l2 : List LocalSlot} {cm : CallerMemory} {m m1 m2 : MemoryState}
    {lid : LocalId} {rv : Rvalue} {ty : MirTy} {v : Val}
    (hTy : placeStaticTyV2 body.locals ⟨lid, []⟩ = some ty)
    (hRv : evalRvalueV2 body.locals f.locals m ty rv body.vtables = .ok (v, l1, m1))
    (hW : writePlaceDestV2 l1 m1 (.local lid) ty v = .ok (l2, m2))
    (hHaz : checkAssignCopyHazardV2 body.locals f.locals m (.local lid) ty rv =
      .ok () := by rfl) :
    evalStatementV2 body f m cm (.assign ⟨lid, []⟩ rv) =
      .step (stateV2 { f with stmtIdx := f.stmtIdx + 1, locals := l2 } cm m2) := by
  unfold evalStatementV2
  dsimp only
  rw [hTy]
  dsimp only
  rw [show resolvePlaceDestV2 body.locals f.locals m ⟨lid, []⟩ ty =
    .ok (.local lid) from rfl]
  dsimp only
  rw [hRv]
  dsimp only
  rw [hW]
  dsimp only
  rw [hHaz]

/-- An `assign` to an unprojected local, split into the evaluation of its
rvalue, the store of the result, and the copy-overlap hazard check. -/
theorem evalStatementV2_assign_local {body : Body} {defId : DefId} {b i : Nat}
    {l l1 l2 : List LocalSlot} {cm : CallerMemory} {m m1 m2 : MemoryState}
    {lid : LocalId} {rv : Rvalue} {ty : MirTy} {v : Val}
    (hTy : placeStaticTyV2 body.locals ⟨lid, []⟩ = some ty)
    (hRv : evalRvalueV2 body.locals l m ty rv body.vtables = .ok (v, l1, m1))
    (hW : writePlaceDestV2 l1 m1 (.local lid) ty v = .ok (l2, m2))
    (hHaz : checkAssignCopyHazardV2 body.locals l m (.local lid) ty rv =
      .ok () := by rfl) :
    evalStatementV2 body (frameV2 defId b i l) m cm (.assign ⟨lid, []⟩ rv) =
      .step (stateV2 (frameV2 defId b (i + 1) l2) cm m2) :=
  evalStatementV2_assign_local_frame (f := frameV2 defId b i l) hTy hRv hW hHaz

/-- A reborrow `&(*_lid)` (or `&mut (*_lid)`) of a valid reference held in an
immediate local evaluates to that reference. -/
theorem evalRvalueV2_ref_deref_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {srcMut reqMut : Mutability} {pt : MirTy} {v : Val}
    {vtables : List VTableDesc}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some (.ref srcMut pt))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hMut : (Mutability.beq srcMut .shared &&
      Mutability.beq reqMut .mut) = false)
    (hRef : refValidInMem mem reqMut pt v = .ok ())
    (hNoDyn : tyHasDynV2 pt = false := by rfl) :
    evalRvalueV2 bodyLocals locals mem (.ref reqMut pt)
      (.ref reqMut ⟨lid, [.deref]⟩) vtables = .ok (v, locals, mem) :=
  evalRefRvalueV2_deref_ok hTy hSlot hMut hRef hNoDyn

/-- One `assign` step to an unprojected local. -/
theorem evalStepV2_assign_local {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 l2 : List LocalSlot}
    {cm : CallerMemory} {m m1 m2 : MemoryState} {lid : LocalId} {rv : Rvalue}
    {ty : MirTy} {v : Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.assign ⟨lid, []⟩ rv))
    (hTy : placeStaticTyV2 body.locals ⟨lid, []⟩ = some ty)
    (hRv : evalRvalueV2 body.locals l m ty rv body.vtables = .ok (v, l1, m1))
    (hW : writePlaceDestV2 l1 m1 (.local lid) ty v = .ok (l2, m2))
    (hHaz : checkAssignCopyHazardV2 body.locals l m (.local lid) ty rv =
      .ok () := by rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId b (i + 1) l2) cm m2) :=
  (evalStepV2_stmt hBody hBB hStmt).trans
    (evalStatementV2_assign_local hTy hRv hW hHaz)

/-- `StorageLive` of a local whose old slot deallocates successfully. -/
theorem evalStatementV2_storageLive {body : Body} {defId : DefId} {b i : Nat}
    {l l1 : List LocalSlot} {cm : CallerMemory} {m m1 : MemoryState}
    {lid : LocalId} {ty : MirTy} {old : LocalSlot}
    (hTy : Trusted.MirSemantics.getElem? body.locals lid = some ty)
    (hOld : Trusted.MirSemantics.getElem? l lid = some old)
    (hSet : setElem? l lid (liveUninitSlot ty) = some l1)
    (hFree : deallocateLocal m old = .ok m1) :
    evalStatementV2 body (frameV2 defId b i l) m cm (.storageLive lid) =
      .step (stateV2 (frameV2 defId b (i + 1) l1) cm m1) := by
  unfold evalStatementV2
  dsimp only
  rw [hTy, hOld]
  dsimp only
  rw [hSet]
  dsimp only
  rw [hFree]

/-- `StorageDead` of a non-return local whose old slot deallocates
successfully. -/
theorem evalStatementV2_storageDead {body : Body} {defId : DefId} {b i : Nat}
    {l l1 : List LocalSlot} {cm : CallerMemory} {m m1 : MemoryState}
    {lid : LocalId} {old : LocalSlot}
    (hNotRet : Nat.beq lid 0 = false)
    (hOld : Trusted.MirSemantics.getElem? l lid = some old)
    (hSet : setElem? l lid .dead = some l1)
    (hFree : deallocateLocal m old = .ok m1) :
    evalStatementV2 body (frameV2 defId b i l) m cm (.storageDead lid) =
      .step (stateV2 (frameV2 defId b (i + 1) l1) cm m1) := by
  unfold evalStatementV2
  dsimp only
  rw [ite_bool_false hNotRet, hOld]
  dsimp only
  rw [hSet]
  dsimp only
  rw [hFree]

/-- `Nop` advances to the next statement. -/
theorem evalStatementV2_nop {body : Body} {defId : DefId} {b i : Nat}
    {l : List LocalSlot} {cm : CallerMemory} {m : MemoryState} :
    evalStatementV2 body (frameV2 defId b i l) m cm .nop =
      .step (stateV2 (frameV2 defId b (i + 1) l) cm m) := rfl

/-- `Goto` jumps to the first statement of its target block. -/
theorem evalTerminatorV2_goto {body : Body} {bb : BasicBlock} {defId : DefId}
    {b i : Nat} {l : List LocalSlot} {cm : CallerMemory} {m : MemoryState}
    {ps : PanicStrategy} {hLocal oc : Bool} {target : BasicBlockId}
    (hTerm : bb.terminator = .goto target) :
    evalTerminatorV2 body bb (frameV2 defId b i l) m cm ps hLocal oc =
      .step (stateV2 (frameV2 defId target 0 l) cm m) := by
  unfold evalTerminatorV2
  rw [hTerm]
  rfl

/-- One `StorageLive` step. -/
theorem evalStepV2_storageLive {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {lid : LocalId} {ty : MirTy}
    {old : LocalSlot}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.storageLive lid))
    (hTy : Trusted.MirSemantics.getElem? body.locals lid = some ty)
    (hOld : Trusted.MirSemantics.getElem? l lid = some old)
    (hSet : setElem? l lid (liveUninitSlot ty) = some l1)
    (hFree : deallocateLocal m old = .ok m1) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId b (i + 1) l1) cm m1) :=
  (evalStepV2_stmt hBody hBB hStmt).trans
    (evalStatementV2_storageLive hTy hOld hSet hFree)

/-- One `StorageDead` step. -/
theorem evalStepV2_storageDead {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {lid : LocalId}
    {old : LocalSlot}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.storageDead lid))
    (hNotRet : Nat.beq lid 0 = false)
    (hOld : Trusted.MirSemantics.getElem? l lid = some old)
    (hSet : setElem? l lid .dead = some l1)
    (hFree : deallocateLocal m old = .ok m1) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId b (i + 1) l1) cm m1) :=
  (evalStepV2_stmt hBody hBB hStmt).trans
    (evalStatementV2_storageDead hNotRet hOld hSet hFree)

/-- One `Nop` step. -/
theorem evalStepV2_nop {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = some .nop) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId b (i + 1) l) cm m) :=
  (evalStepV2_stmt hBody hBB hStmt).trans evalStatementV2_nop

/-- One `Goto` step. -/
theorem evalStepV2_goto {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {target : BasicBlockId}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .goto target) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId target 0 l) cm m) :=
  (evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)).trans
    (evalTerminatorV2_goto hTerm)

/-- One single-frame Profile v2 `.sysrootCall` binary arithmetic step in the
active frame. Encapsulates `evalTerminatorV2` and `sysrootNumBody` so callers
need not reference either symbol directly. -/
theorem evalStepV2_sysrootNum_ok {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 l2 : List LocalSlot}
    {cm : CallerMemory} {m m1 m2 : MemoryState} {op : SysrootNumOp}
    {args : List Operand} {dst : Place} {target : BasicBlockId}
    {uw : UnwindAction} {t1 t2 : MirTy} {v1 v2 resVal : Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .sysrootCall op args dst (some target) uw)
    (hArgs : evalArgOperandsV2 body.locals l m args =
      .ok ([(t1, v1), (t2, v2)], l1, m1))
    (hBin : evalBinOp (sysrootNumBinOp op.kind) v1 v2 = .ok resVal)
    (hWr : writePlaceV2 body.locals l1 m1 dst (.int op.width op.signed)
      resVal = .ok (l2, m2))
    (hClean : bb.cleanup = false := by rfl)
    (hUw : (fun
      | .cleanup _ => false
      | .continue_ => true
      | .unreachable => true
      | .terminate => true) uw = true := by rfl)
    (hTgt : Nat.blt target body.basicBlocks.length = true := by rfl)
    (hEmp : dst.projection.isEmpty = true := by rfl)
    (hMv : moveDefinitelyDisjoint args dst = true := by rfl)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some (.int op.width op.signed) := by rfl)
    (hMatch : callArgsMatchBody body.locals args
      [.int op.width op.signed, .int op.width op.signed] = true := by rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId target 0 l2) cm m2) := by
  have hArgLen : Nat.beq args.length 2 = true := by
    have hTail : ∀ {a b : Bool}, (a && b) = true → b = true := fun {a _} hab => by
      cases a with
      | false => cases hab
      | true => exact hab
    cases args with
    | nil => cases hMatch
    | cons a1 rest1 =>
      have hM1 : callArgsMatchBody body.locals rest1
          [.int op.width op.signed] = true := by
        cases a1 <;> exact hTail hMatch
      cases rest1 with
      | nil => cases hM1
      | cons a2 rest2 =>
        have hM2 : callArgsMatchBody body.locals rest2 [] = true := by
          cases a2 <;> exact hTail hM1
        cases rest2 with
        | nil => rfl
        | cons _ _ => cases hM2
  have hTyRefl :
      MirTy.beq (.int op.width op.signed) (.int op.width op.signed) = true :=
    mirTy_beq_refl _
  have hAdm : callTargetAdmitted body bb (sysrootNumBody op) args dst
      (some target) uw = true := by
    unfold callTargetAdmitted
    rw [hClean]
    cases uw with
    | cleanup _ => cases hUw
    | continue_ | unreachable | terminate =>
      dsimp only
      rw [hTgt, hEmp, hMv, show (sysrootNumBody op).argumentCount = 2 from rfl,
        hArgLen]
      dsimp only [sysrootNumBody, List.length, Trusted.MirSemantics.getElem?]
      rw [hDstTy]
      dsimp only [isSupportedScalarOrUnitTy]
      rw [hTyRefl, show List.take 2 (List.drop 1
        [MirTy.int op.width op.signed,
         MirTy.int op.width op.signed,
         MirTy.int op.width op.signed]) =
        [.int op.width op.signed, .int op.width op.signed] from rfl]
      exact hMatch
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [ite_bool_false (by rw [hAdm]; rfl), hArgs]
  dsimp only
  rw [hBin]
  dsimp only
  rw [hWr]
  rfl

/-! ## Return memory -/

private theorem natNotElem_false_of_mem {x : Nat} {xs : List Nat}
    (h : x ∈ xs) : natNotElem x xs = false := by
  induction h with
  | head _ =>
    unfold natNotElem
    rw [Nat.beq_refl]
    rfl
  | tail _ _ ih =>
    unfold natNotElem
    rw [ih, Bool.and_false]

private theorem mem_allocIdsOf {a : Allocation} {l : List Allocation}
    (h : a ∈ l) : a.allocId ∈ allocIdsOf l := by
  induction h with
  | head _ => unfold allocIdsOf; exact .head _
  | tail _ _ ih => unfold allocIdsOf; exact .tail _ ih

private theorem calleeLive_nil_of_sub {ids f : List AllocId} :
    ∀ {l : List Allocation}, (∀ a, a ∈ l → a.allocId ∈ ids) →
      calleeLiveAllocations ids f l = []
  | [], _ => rfl
  | a :: _, h => by
    unfold calleeLiveAllocations
    rw [natNotElem_false_of_mem (h a (.head _)), Bool.and_false,
      Bool.false_and]
    exact calleeLive_nil_of_sub (fun b hb => h b (.tail _ hb))

private theorem extractReturnMemoryV2_of_sub {cm : CallerMemory}
    {mem : MemoryState} (locals : List LocalSlot)
    (h : ∀ a, a ∈ mem.allocations → a.allocId ∈ allocIdsOf cm.allocations) :
    extractReturnMemoryV2 cm mem locals = extractCallerMemory cm mem := by
  unfold extractReturnMemoryV2
  rw [calleeLive_nil_of_sub h, List.append_nil]

/-- A Profile v2 return from a state whose memory is still the entry memory
(so the call created no heap buffer) exposes exactly the caller's memory. -/
theorem extractReturnMemoryV2_entryMemory (cm : CallerMemory)
    (locals : List LocalSlot) :
    extractReturnMemoryV2 cm (entryMemoryWithCaller cm) locals =
      extractCallerMemory cm (entryMemoryWithCaller cm) :=
  extractReturnMemoryV2_of_sub locals (fun _ ha => mem_allocIdsOf ha)

/-- A `return` step that returns a value whose references stay in caller
memory, in a body whose return type has no raw pointers. The caller sees its
own memory followed by the heap buffers the call created and did not free
(`extractReturnMemoryV2`); `extractReturnMemoryV2_entryMemory` reduces this to
`extractCallerMemory` when the memory is still the entry memory. -/
theorem evalStepV2_return_ok {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {retTy : MirTy} {retVal : Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? l 0 =
      some (.immediate (some retVal)))
    (hStay : refsStayInCallerMem cm retTy retVal = true)
    (hValid : refsValidInMem m retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m retTy retVal) = true)
    (hNoRaw : tyHasRawPtrV2 retTy = false := by rfl)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .done (.returned ⟨retVal, extractReturnMemoryV2 cm m l⟩) :=
  (evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)).trans
    (evalTerminatorV2_return_ok hTerm hCleanup hRetTy hRetSlot hStay hValid
      hDisj hNoRaw hNoDyn)

/-- A single-frame `return` from `entryMemoryWithCaller cm` returns `cm`
unchanged for any valid caller memory. -/
theorem evalStepV2_return_entry_ok {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l : List LocalSlot}
    {cm : CallerMemory} {retTy : MirTy} {retVal : Val}
    (hCM : validCallerMemory cm = true)
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? l 0 =
      some (.immediate (some retVal)))
    (hStay : refsStayInCallerMem cm retTy retVal = true)
    (hValid : refsValidInMem (entryMemoryWithCaller cm) retTy retVal = true)
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) retTy retVal) = true)
    (hNoRaw : tyHasRawPtrV2 retTy = false := by rfl)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalStepV2 p
        (stateV2 (frameV2 defId b i l) cm (entryMemoryWithCaller cm)) =
      .done (.returned ⟨retVal, cm⟩) := by
  rw [evalStepV2_return_ok hBody hBB hStmt hEnd hTerm hCleanup hRetTy hRetSlot
    hStay hValid hDisj hNoRaw hNoDyn,
    extractReturnMemoryV2_entryMemory, extractCallerMemory_entry cm hCM]

/-- A `return` step whose return value passes an explicit non-escaping
`.rodata` check (`hasEscapingRodataPtr`), usable for raw-pointer return types
without unfolding `evalStepV2` or `evalTerminatorV2`. -/
theorem evalStepV2_return_ok_of_noRodata {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId} {b i : Nat} {l : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {retTy : MirTy} {retVal : Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? l 0 =
      some (.immediate (some retVal)))
    (hNoRodata : hasEscapingRodataPtr cm m retTy retVal = false)
    (hStay : refsStayInCallerMem cm retTy retVal = true)
    (hValid : refsValidInMem m retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m retTy retVal) = true)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .done (.returned ⟨retVal, extractReturnMemoryV2 cm m l⟩) :=
  (evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)).trans
    (evalTerminatorV2_return_ok_of_noRodata hTerm hCleanup hRetTy hRetSlot
      hNoRodata hStay hValid hDisj hNoDyn)

/-- Evaluate `TerminatorKind.return_` with an explicit return-memory equality
`hRet : extractReturnMemoryV2 callerMem mem frame.locals = cm'`. -/
theorem evalTerminatorV2_return_ok_of_retMem {body : Body} {bb : BasicBlock}
    {frame : FrameState} {mem : MemoryState} {callerMem cm' : CallerMemory}
    {retTy : MirTy} {retVal : Val} {ps : PanicStrategy} {hLocal oc : Bool}
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hNoRodata : hasEscapingRodataPtr callerMem mem retTy retVal = false)
    (hStay : refsStayInCallerMem callerMem retTy retVal = true)
    (hValid : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hRet : extractReturnMemoryV2 callerMem mem frame.locals = cm')
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalTerminatorV2 body bb frame mem callerMem ps hLocal oc =
      .done (.returned ⟨retVal, cm'⟩) := by
  rw [evalTerminatorV2_return_ok_of_noRodata hTerm hCleanup hRetTy hRetSlot
    hNoRodata hStay hValid hDisj hNoDyn, hRet]

/-- Evaluate `TerminatorKind.return_` when every allocation id in `mem` already
belongs to `callerMem.allocations`. -/
theorem evalTerminatorV2_return_ok_of_sub {body : Body} {bb : BasicBlock}
    {frame : FrameState} {mem : MemoryState} {callerMem : CallerMemory}
    {retTy : MirTy} {retVal : Val} {ps : PanicStrategy} {hLocal oc : Bool}
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hNoRodata : hasEscapingRodataPtr callerMem mem retTy retVal = false)
    (hStay : refsStayInCallerMem callerMem retTy retVal = true)
    (hValid : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hIds : ∀ a, a ∈ mem.allocations →
      a.allocId ∈ allocIdsOf callerMem.allocations)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalTerminatorV2 body bb frame mem callerMem ps hLocal oc =
      .done (.returned ⟨retVal, extractCallerMemory callerMem mem⟩) :=
  evalTerminatorV2_return_ok_of_retMem hTerm hCleanup hRetTy hRetSlot hNoRodata
    hStay hValid hDisj (extractReturnMemoryV2_of_sub _ hIds) hNoDyn

/-- `getElem? xs xs.length = none` for any list `xs`. -/
theorem getElem?_length_none {α : Type} :
    ∀ xs : List α, Trusted.MirSemantics.getElem? xs xs.length = none
  | [] => rfl
  | _ :: rest => getElem?_length_none rest

/-- Single-frame statement step parameterized by an explicit `State`. -/
theorem evalStepV2_stmt_single {p : Program} {s : State} {frame : FrameState}
    {body : Body} {bb : BasicBlock} {stmt : StatementKind}
    (hF : s.frames = [frame])
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hSt :
      Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = some stmt) :
    evalStepV2 p s = evalStatementV2 body frame s.mem s.callerMem stmt := by
  unfold evalStepV2; rw [hF]; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hSt]; rfl

/-- Single-frame non-call terminator step parameterized by an explicit
`State`. -/
theorem evalStepV2_term_single {p : Program} {s : State} {frame : FrameState}
    {body : Body} {bb : BasicBlock}
    (hF : s.frames = [frame])
    (hB : activeFrameBody p frame = some body)
    (hBB :
      Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hEnd : frame.stmtIdx = bb.statements.length)
    (hNotCall : isCallTerminatorV2 bb.terminator = false := by rfl) :
    evalStepV2 p s =
      evalTerminatorV2 body bb frame s.mem s.callerMem p.panicStrategy
        p.hasLocalPanicHandler p.overflowChecks := by
  unfold evalStepV2; rw [hF]; dsimp only; rw [hB]; dsimp only
  rw [hBB]; dsimp only; rw [hEnd, getElem?_length_none, Nat.beq_refl]
  revert hNotCall
  cases bb.terminator with
  | call _ _ _ _ _ => intro h; cases h
  | callNe _ _ _ _ _ => intro h; cases h
  | callVia _ _ _ _ _ _ => intro h; cases h
  | vtableCall _ _ _ _ _ _ => intro h; cases h
  | _ => intro _; rfl

/-! ## Multi-Frame Steps, Calls, and Returns -/

/-- A statement in the active frame steps above arbitrary caller frames. -/
theorem evalStepV2_stmt_callers {p : Program} {f f' : FrameState}
    {callers : List FrameState} {cm cm' : CallerMemory} {m m' : MemoryState}
    {body : Body} {bb : BasicBlock} {stmt : StatementKind}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = some stmt)
    (hEval : evalStatementV2 body f m cm stmt = .step (stateV2 f' cm' m')) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2 (f' :: callers) cm' m') := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [hEval]
  cases callers with
  | nil => rfl
  | cons _ _ => rfl

/-- One `assign` step to an unprojected local in the active frame above
arbitrary caller frames, shielded from `evalStatementV2`. -/
theorem evalStepV2_assign_local_callers {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {callers : List FrameState}
    {l1 l2 : List LocalSlot} {cm : CallerMemory} {m m1 m2 : MemoryState}
    {lid : LocalId} {rv : Rvalue} {ty : MirTy} {v : Val}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx =
      some (.assign ⟨lid, []⟩ rv))
    (hTy : placeStaticTyV2 body.locals ⟨lid, []⟩ = some ty)
    (hRv : evalRvalueV2 body.locals f.locals m ty rv body.vtables = .ok (v, l1, m1))
    (hW : writePlaceDestV2 l1 m1 (.local lid) ty v = .ok (l2, m2))
    (hHaz : checkAssignCopyHazardV2 body.locals f.locals m (.local lid) ty rv =
      .ok () := by rfl) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2
        ({ f with stmtIdx := f.stmtIdx + 1, locals := l2 } :: callers)
        cm m2) :=
  evalStepV2_stmt_callers hBody hBB hStmt
    (evalStatementV2_assign_local_frame hTy hRv hW hHaz)

/-- A `.goto` or `.switchInt` terminator in the active frame steps above
arbitrary caller frames. -/
theorem evalStepV2_term_callers {p : Program} {f f' : FrameState}
    {callers : List FrameState} {cm cm' : CallerMemory} {m m' : MemoryState}
    {body : Body} {bb : BasicBlock}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : (∃ t, bb.terminator = .goto t) ∨
      (∃ o ts, bb.terminator = .switchInt o ts))
    (hEval : evalTerminatorV2 body bb f m cm p.panicStrategy
      p.hasLocalPanicHandler p.overflowChecks = .step (stateV2 f' cm' m')) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2 (f' :: callers) cm' m') := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen]
  cases hT with
  | inl hG =>
    let ⟨_, hEq⟩ := hG
    rw [hEq]; dsimp only; rw [hEval]
    cases callers with
    | nil => rfl
    | cons _ _ => rfl
  | inr hS =>
    let ⟨_, _, hEq⟩ := hS
    rw [hEq]; dsimp only; rw [hEval]
    cases callers with
    | nil => rfl
    | cons _ _ => rfl

/-- A `.return_` terminator in the outermost frame delegates to
`evalTerminatorV2`. -/
theorem evalStepV2_return_top {p : Program} {f : FrameState}
    {cm : CallerMemory} {m : MemoryState} {body : Body} {bb : BasicBlock}
    {out : TerminalOut}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .return_)
    (hEval : evalTerminatorV2 body bb f m cm p.panicStrategy
      p.hasLocalPanicHandler p.overflowChecks = .done out) :
    evalStepV2 p (stateV2 f cm m) = .done out := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen, hT]
  exact hEval

/-- A `.return_` terminator with a caller frame delegates to
`evalReturnToCallerV2`. -/
theorem evalStepV2_return_caller {p : Program} {f c : FrameState}
    {rest : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {body : Body} {bb : BasicBlock} {res : StepResult State TerminalOut}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .return_)
    (hEval : evalReturnToCallerV2 p body bb f c rest m cm = res) :
    evalStepV2 p (stackStateV2 (f :: c :: rest) cm m) = res := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen, hT]
  exact hEval

/-- A `.call` or `.callNe` terminator in the active frame delegates to
`evalCallV2`. -/
theorem evalStepV2_call_callers {p : Program} {f : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {body : Body} {bb : BasicBlock} {callee : DefId} {args : List Operand}
    {dst : Place} {t : Option BasicBlockId} {u : UnwindAction}
    {res : StepResult State TerminalOut}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .call callee args dst t u ∨
      bb.terminator = .callNe callee args dst t u)
    (hEval : evalCallV2 p body f callers m cm callee args dst t u = res) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) = res := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen]
  cases hT with
  | inl hC => rw [hC]; exact hEval
  | inr hCn => rw [hCn]; exact hEval

/-- Successful `evalCallV2` into an immediate destination local, pushing the
callee entry frame above the updated caller frame. -/
theorem evalCallV2_ok_imm {p : Program} {body calleeBody : Body}
    {frame : FrameState} {callers : List FrameState} {mem mem1 : MemoryState}
    {cm : CallerMemory} {callee : DefId} {args : List Operand} {dst : Place}
    {t : BasicBlockId} {dstTy retTy : MirTy}
    {typedArgs : List (MirTy × Val)} {vals : List Val}
    {locals1 calleeLocals : List LocalSlot}
    (hDst : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hBeq : MirTy.beq retTy dstTy = true)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok (typedArgs, locals1, mem1))
    (hVals : argValues typedArgs = vals)
    (hTyped : typedArgsMatchV2 typedArgs
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hChk : checkArgsMatchV2 vals
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hRefs : refsValidInMemList mem1
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) vals = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpansList mem1
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) vals) = true)
    (hLocs : initLocalsLoop calleeBody vals 0 calleeBody.locals = calleeLocals)
    {u : UnwindAction} {v : Option Val}
    (hU : (match u with
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) = true)
    (hMv : moveDefinitelyDisjoint args dst = true)
    (hInPlace : callInPlaceArgsV2 frame.locals args = false)
    (hDstMem : localIsIndirectV2 frame.locals dst.localId = false)
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId =
      some (.immediate v))
    (hNoDyn : tyListHasDynV2
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = false :=
        by rfl)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true := by rfl) :
    evalCallV2 p body frame callers mem cm callee args dst (some t) u =
      .step {
        frames := { defId := callee, blockIdx := 0, stmtIdx := 0,
                    locals := calleeLocals,
                    retDst? := some dst, retTarget? := some t } ::
          { frame with locals := locals1 } :: callers
        callerMem := cm
        mem := mem1 } := by
  unfold evalCallV2
  cases u with
  | cleanup _ => cases hU
  | continue_ | unreachable | terminate =>
    dsimp only
    rw [ite_bool_false (by rw [hMv]; rfl), ite_bool_false hInPlace,
      ite_bool_false hDstMem]
    rw [hDst, hCallee]
    dsimp only
    rw [ite_bool_false (by
      unfold bodyCallAdmittedWithProgramV2; rw [hAdm, hVt]; rfl), hRet]
    dsimp only
    rw [ite_bool_false (by rw [hBeq]; rfl), hEval]
    dsimp only
    rw [hLive]
    dsimp only
    rw [hVals, ite_bool_false (by rw [hTyped, hChk]; rfl),
      ite_bool_false (by
        rw [hNoDyn, ite_bool_true (rfl : (!false) = true),
          ite_bool_true (rfl : (!false) = true), hRefs, hDisj]; rfl), hLocs]

private theorem evalCorePanicAbort_ok {ps : PanicStrategy} {uw : UnwindAction}
    {cm : CallerMemory} {hLocal : Bool}
    (hL : hLocal = false) (hPs : ps = .abort)
    (hUw : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) uw = true) :
    evalCorePanicAbort ps uw cm hLocal = .done (.aborted cm) := by
  unfold evalCorePanicAbort
  rw [ite_bool_false hL]
  subst hPs
  cases uw with
  | cleanup _ => cases hUw
  | continue_ | unreachable | terminate => rfl

/-- Execute a `.coreCall` terminator to `some target` when argument
evaluation, `execCoreCallOpWithMemOutcome`, and writing the result succeed. -/
theorem evalTerminatorV2_coreCall_ok {body : Body} {bb : BasicBlock}
    {f : FrameState} {cm : CallerMemory} {m m1 m2 m3 : MemoryState}
    {ps : PanicStrategy} {hLocal oc : Bool} {op : CoreCallOp}
    {args : List Operand} {dst : Place} {target : BasicBlockId}
    {uw : UnwindAction} {dstTy : MirTy}
    {typedArgs : List (MirTy × Val)} {resVal : Val}
    {locals1 locals2 : List LocalSlot}
    (hTerm : bb.terminator = .coreCall op args dst (some target) uw)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some dstTy)
    (hArgs : evalArgOperandsV2 body.locals f.locals m args =
      .ok (typedArgs, locals1, m1))
    (hCall : execCoreCallOpWithMemOutcome m1 op typedArgs dstTy =
      .ok resVal m2)
    (hWr : writePlaceV2 body.locals locals1 m2 dst dstTy resVal =
      .ok (locals2, m3))
    (hAdm : coreCallOperandsAdmittedV2 f.locals op args dst = true :=
      by rfl)
    (hVTab : execCoreCallOpWithVTablesOutcome body.vtables m1 op typedArgs dstTy =
      execCoreCallOpWithMemOutcome m1 op typedArgs dstTy := by rfl) :
    evalTerminatorV2 body bb f m cm ps hLocal oc =
      .step (stateV2 { f with
        blockIdx := target
        stmtIdx := 0
        locals := locals2 } cm m3) := by
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [ite_bool_false (by rw [hEmp, hAdm]; rfl)]
  rw [hDstTy]
  dsimp only
  rw [hArgs]
  dsimp only
  let ⟨slot, hSlot, hNeDead⟩ := writePlaceV2_local_live hEmp hWr
  rw [hSlot]
  have hBody : ∀ (out : CoreCallOutcome),
      out = .ok resVal m2 →
      (match out with
       | .fault k => StepResult.fault k
       | .panicked =>
         evalCorePanicAbort ps uw (extractCallerMemory cm m1) hLocal
       | .ok resVal mem2 =>
         match writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
         | .error k => .fault k
         | .ok (locals2, mem3) =>
           jumpToBlock { f with locals := locals2 } mem3 cm target) =
      .step (stateV2 { f with
        blockIdx := target
        stmtIdx := 0
        locals := locals2 } cm m3) := by
    intro out hOut
    rw [hOut]
    dsimp only
    rw [hWr]
    rfl
  cases slot with
  | dead => exact False.elim (hNeDead rfl)
  | immediate _ =>
    dsimp only; apply hBody
    cases op <;> first | exact hCall | exact hVTab.trans hCall
  | indirect _ =>
    dsimp only; apply hBody
    cases op <;> first | exact hCall | exact hVTab.trans hCall
  | partialTuple _ =>
    dsimp only; apply hBody
    cases op <;> first | exact hCall | exact hVTab.trans hCall
  | movedEnumDiscr _ =>
    dsimp only; apply hBody
    cases op <;> first | exact hCall | exact hVTab.trans hCall

/-- One `.coreCall` step in the active frame above arbitrary callers. -/
theorem evalStepV2_coreCall_ok {p : Program} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m m1 m2 m3 : MemoryState} {op : CoreCallOp} {args : List Operand}
    {dst : Place} {target : BasicBlockId} {uw : UnwindAction} {dstTy : MirTy}
    {typedArgs : List (MirTy × Val)} {resVal : Val}
    {locals1 locals2 : List LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall op args dst (some target) uw)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some dstTy)
    (hArgs : evalArgOperandsV2 body.locals f.locals m args =
      .ok (typedArgs, locals1, m1))
    (hCall : execCoreCallOpWithMemOutcome m1 op typedArgs dstTy =
      .ok resVal m2)
    (hWr : writePlaceV2 body.locals locals1 m2 dst dstTy resVal =
      .ok (locals2, m3))
    (hAdm : coreCallOperandsAdmittedV2 f.locals op args dst = true :=
      by rfl)
    (hVTab : execCoreCallOpWithVTablesOutcome body.vtables m1 op typedArgs dstTy =
      execCoreCallOpWithMemOutcome m1 op typedArgs dstTy := by rfl) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2 ({ f with
        blockIdx := target
        stmtIdx := 0
        locals := locals2 } :: callers) cm m3) := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen, hTerm]
  dsimp only
  rw [evalTerminatorV2_coreCall_ok hTerm hEmp hDstTy hArgs hCall hWr hAdm hVTab]
  cases callers with
  | nil => rfl
  | cons _ _ => rfl

/-- One non-allocating `.coreCall` step in the active frame above arbitrary
callers (for `execCoreCallWithMemOutcome` when `execAllocCoreCallOutcome`
returns `none`). -/
theorem evalStepV2_coreCall_contract_ok {p : Program} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m m1 m2 m3 : MemoryState} {op : CoreCallOp} {args : List Operand}
    {dst : Place} {target : BasicBlockId} {uw : UnwindAction} {dstTy : MirTy}
    {typedArgs : List (MirTy × Val)} {resVal : Val}
    {locals1 locals2 : List LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall op args dst (some target) uw)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some dstTy)
    (hArgs : evalArgOperandsV2 body.locals f.locals m args =
      .ok (typedArgs, locals1, m1))
    (hCall : execCoreCallWithMemOutcome m1 op typedArgs dstTy =
      .ok resVal m2)
    (hWr : writePlaceV2 body.locals locals1 m2 dst dstTy resVal =
      .ok (locals2, m3))
    (hAllocNone : execAllocCoreCallOutcome m1 op typedArgs dstTy = none :=
      by rfl)
    (hAdm : coreCallOperandsAdmittedV2 f.locals op args dst = true :=
      by rfl)
    (hVTab : execCoreCallOpWithVTablesOutcome body.vtables m1 op typedArgs dstTy =
      execCoreCallOpWithMemOutcome m1 op typedArgs dstTy := by rfl) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .step (stackStateV2 ({ f with
        blockIdx := target
        stmtIdx := 0
        locals := locals2 } :: callers) cm m3) :=
  evalStepV2_coreCall_ok hBody hBB hStmt hLen hTerm hEmp hDstTy hArgs
    (by unfold execCoreCallOpWithMemOutcome; rw [hAllocNone]; exact hCall)
    hWr hAdm hVTab

/-- A `.coreCall` step whose outcome is `.panicked` aborts cleanly with
caller memory when `panicStrategy = .abort` and no local panic handler exists.
-/
theorem evalStepV2_coreCall_panicked {p : Program} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {cm : CallerMemory}
    {m m1 : MemoryState} {op : CoreCallOp} {args : List Operand}
    {dst : Place} {target : BasicBlockId} {uw : UnwindAction} {dstTy : MirTy}
    {typedArgs : List (MirTy × Val)} {locals1 : List LocalSlot}
    {slot : LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall op args dst (some target) uw)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some dstTy)
    (hArgs : evalArgOperandsV2 body.locals f.locals m args =
      .ok (typedArgs, locals1, m1))
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId = some slot)
    (hNeDead : slot ≠ .dead)
    (hPan : execCoreCallOpWithMemOutcome m1 op typedArgs dstTy = .panicked)
    (hLocal : p.hasLocalPanicHandler = false)
    (hPs : p.panicStrategy = .abort)
    (hUw : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) uw = true)
    (hAdm : coreCallOperandsAdmittedV2 f.locals op args dst = true :=
      by rfl)
    (hVTab : execCoreCallOpWithVTablesOutcome body.vtables m1 op typedArgs dstTy =
      execCoreCallOpWithMemOutcome m1 op typedArgs dstTy := by rfl) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .done (.aborted (extractCallerMemory cm m1)) := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen]
  unfold evalTerminatorV2
  rw [hTerm]; dsimp only
  rw [ite_bool_false (by rw [hEmp, hAdm]; rfl), hDstTy]
  dsimp only
  rw [hArgs]
  dsimp only
  rw [hLive]
  have hBody : ∀ (out : CoreCallOutcome),
      out = .panicked →
      (match out with
       | .fault k => StepResult.fault k
       | .panicked =>
         evalCorePanicAbort p.panicStrategy uw
           (extractCallerMemory cm m1) p.hasLocalPanicHandler
       | .ok resVal mem2 =>
         match writePlaceV2 body.locals locals1 mem2 dst dstTy resVal with
         | .error k => .fault k
         | .ok (locals2, mem3) =>
           jumpToBlock { f with locals := locals2 } mem3 cm target) =
      .done (.aborted (extractCallerMemory cm m1)) := by
    intro out hOut
    rw [hOut]
    dsimp only
    exact evalCorePanicAbort_ok hLocal hPs hUw
  cases slot with
  | dead => exact False.elim (hNeDead rfl)
  | immediate _ =>
    dsimp only
    refine Eq.trans (congrArg (attachCallers callers) (hBody _ ?_)) ?_
    · cases op <;> first | exact hPan | exact hVTab.trans hPan
    · cases callers with | nil => rfl | cons _ _ => rfl
  | indirect _ =>
    dsimp only
    refine Eq.trans (congrArg (attachCallers callers) (hBody _ ?_)) ?_
    · cases op <;> first | exact hPan | exact hVTab.trans hPan
    · cases callers with | nil => rfl | cons _ _ => rfl
  | partialTuple _ =>
    dsimp only
    refine Eq.trans (congrArg (attachCallers callers) (hBody _ ?_)) ?_
    · cases op <;> first | exact hPan | exact hVTab.trans hPan
    · cases callers with | nil => rfl | cons _ _ => rfl
  | movedEnumDiscr _ =>
    dsimp only
    refine Eq.trans (congrArg (attachCallers callers) (hBody _ ?_)) ?_
    · cases op <;> first | exact hPan | exact hVTab.trans hPan
    · cases callers with | nil => rfl | cons _ _ => rfl

/-- A diverging `.coreCall .panicAbort` step with valid `&str` message aborts
cleanly under `--panic abort`. -/
theorem evalStepV2_coreCall_panicAbort_ok {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {callers : List FrameState}
    {cm : CallerMemory} {m m1 : MemoryState} {args : List Operand}
    {dst : Place} {uw : UnwindAction}
    {typedArgs : List (MirTy × Val)} {locals1 : List LocalSlot}
    {slot : LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall .panicAbort args dst none uw)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some .never)
    (hSlot : Trusted.MirSemantics.getElem? f.locals dst.localId = some slot)
    (hNotDead : (match slot with
      | .immediate _ | .indirect _ => true
      | .dead | .partialTuple _ | .movedEnumDiscr _ => false) = true)
    (hArgs : evalArgOperandsV2 body.locals f.locals m args =
      .ok (typedArgs, locals1, m1))
    (hVal : validatePanicAbortArgs m1 typedArgs = .ok ())
    (hLocal : p.hasLocalPanicHandler = false)
    (hPs : p.panicStrategy = .abort)
    (hUw : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) uw = true) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) =
      .done (.aborted (extractCallerMemory cm m1)) := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen]
  unfold evalTerminatorV2
  rw [hTerm]; dsimp only
  rw [ite_bool_false (by rw [hEmp]; rfl), hDstTy, hSlot]
  cases slot with
  | dead => cases hNotDead
  | partialTuple _ | movedEnumDiscr _ => cases hNotDead
  | immediate _ | indirect _ =>
    dsimp only
    rw [hArgs]
    dsimp only
    rw [hVal]
    dsimp only
    rw [evalCorePanicAbort_ok hLocal hPs hUw]
    cases callers with
    | nil => rfl
    | cons _ _ => rfl

/-- A diverging `.coreCall .panicAbort` step with a constant `&'static str`
`.rodataRef` message executed from `entryMemoryWithCaller cm` aborts cleanly
with caller memory `cm` unchanged under `--panic abort`. -/
theorem evalStepV2_coreCall_panicAbort_rodata_entry_ok {p : Program} {body : Body}
    {bb : BasicBlock} {f : FrameState} {callers : List FrameState}
    {cm : CallerMemory} {bytes : List RodataByte} {align off len : Nat}
    {dst : Place} {uw : UnwindAction} {slot : LocalSlot}
    (hCM : validCallerMemory cm = true)
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall .panicAbort
      [.constant ⟨.ref .shared .str, .rodataRef bytes align off (some len)⟩]
      dst none uw)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some .never)
    (hSlot : Trusted.MirSemantics.getElem? f.locals dst.localId = some slot)
    (hNotDead : (match slot with
      | .immediate _ | .indirect _ => true
      | .dead | .partialTuple _ | .movedEnumDiscr _ => false) = true)
    (hLocal : p.hasLocalPanicHandler = false)
    (hPs : p.panicStrategy = .abort)
    (hUw : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) uw = true)
    (hHdr : (!Nat.blt bytes.length isizeMaxBytes || !Nat.ble align 29 ||
      !Nat.blt off (Nat.pow 2 64)) = false := by rfl)
    (hLenLt : Nat.blt len (Nat.pow 2 64) = true := by rfl)
    (hTot : Nat.blt ((UInt64.ofNat len).toNat * 1) isizeMaxBytes = true :=
      by rfl)
    (hInB : Nat.ble ((UInt64.ofNat off).toNat + (UInt64.ofNat len).toNat * 1)
      (bytes.map rodataByteToAllocByte).length = true := by rfl)
    (hInit : isSliceAllInit (((bytes.map rodataByteToAllocByte).drop
      (UInt64.ofNat off).toNat).take ((UInt64.ofNat len).toNat * 1)) = true :=
      by rfl)
    (hUtf8 : (if Nat.beq (UInt64.ofNat len).toNat 0 then true else
      let sl := ((bytes.map rodataByteToAllocByte).drop
        (UInt64.ofNat off).toNat).take (UInt64.ofNat len).toNat
      if !Nat.beq sl.length (UInt64.ofNat len).toNat then false
      else match initBytes? sl with
        | none => false
        | some raw => validUtf8Bytes raw) = true := by rfl) :
    evalStepV2 p (stackStateV2 (f :: callers) cm (entryMemoryWithCaller cm)) =
      .done (.aborted cm) := by
  let nid := (entryMemoryWithCaller cm).nextAllocId
  let allocBytes := bytes.map rodataByteToAllocByte
  let roAlloc : Allocation := {
    allocId := nid, bytes := allocBytes, alignLog2 := align,
    mutability := .shared, live := true }
  let m1 : MemoryState := {
    nextAllocId := nid + 1, allocations := roAlloc :: cm.allocations }
  let ptr : PtrVal := ⟨some nid, UInt64.ofNat off, .isize⟩
  let len64 : UInt64 := UInt64.ofNat len
  have hFindRo : findAllocation nid m1.allocations = some roAlloc := by
    change (if Nat.beq nid nid = true then some roAlloc
      else findAllocation nid cm.allocations) = some roAlloc
    rw [Nat.beq_refl]; rfl
  have hAlign0 : isAligned roAlloc (UInt64.ofNat off).toNat 0 = true := by
    unfold isAligned
    have hMod : Nat.mod (UInt64.ofNat off).toNat (Nat.pow 2 0) = 0 :=
      Nat.mod_one _
    rw [hMod]; rfl
  have hRefOk : refValidInMem m1 .shared .str (.slicePtr ptr len64) = .ok () := by
    unfold refValidInMem sliceFromRawPartsCheck sliceRefRawCheck
    dsimp only [ptr, len64]
    rw [ite_bool_false (by rw [hTot]; rfl), hFindRo]
    dsimp only
    have hInB' : isInBounds roAlloc (UInt64.ofNat off).toNat
        (len64.toNat * 1) = true := hInB
    rw [ite_bool_false (by rw [hInB', hAlign0]; rfl)]
    rw [ite_bool_false (b := Mutability.beq .shared .mut && Nat.blt 0 (len64.toNat * 1) &&
      !Mutability.beq roAlloc.mutability .mut) rfl]
    dsimp only
    rw [ite_bool_false (by rw [hInit]; rfl)]
  have hUtf8Ok : strSliceUtf8InMem m1 ptr len64 = true := by
    unfold strSliceUtf8InMem
    dsimp only [ptr, len64]
    cases hZ : Nat.beq (UInt64.ofNat len).toNat 0 with
    | true => rfl
    | false =>
      rw [ite_bool_false rfl, hFindRo]
      rw [hZ, ite_bool_false rfl] at hUtf8
      exact hUtf8
  have hOp : evalOperandToSlotV2 body.locals f.locals (entryMemoryWithCaller cm)
      (.constant ⟨.ref .shared .str, .rodataRef bytes align off (some len)⟩) =
      .ok (.ref .shared .str, some (.slicePtr ptr len64), f.locals, m1) := by
    unfold evalOperandToSlotV2 evalRodataRefConstV2
    dsimp only
    rw [ite_bool_false hHdr]
    dsimp only [allocRodataMemory, MemoryState.reserveAllocId]
    rw [ite_bool_false (by rw [hLenLt]; rfl)]
    change (match refValidInMem m1 .shared .str (.slicePtr ptr len64) with
      | .error k => Except.error k
      | .ok () =>
        if !strSliceUtf8InMem m1 ptr len64 then
          Except.error FaultKind.unsupported
        else
          Except.ok (MirTy.ref Mutability.shared MirTy.str,
            some (Val.slicePtr ptr len64), f.locals, m1)) = _
    rw [hRefOk]
    dsimp only
    rw [ite_bool_false (by rw [hUtf8Ok]; rfl)]
  have hArgs : evalArgOperandsV2 body.locals f.locals (entryMemoryWithCaller cm)
      [.constant ⟨.ref .shared .str, .rodataRef bytes align off (some len)⟩] =
      .ok ([(.ref .shared .str, .slicePtr ptr len64)], f.locals, m1) := by
    unfold evalArgOperandsV2
    rw [hOp]
    rfl
  have hVal : validatePanicAbortArgs m1
      [(.ref .shared .str, .slicePtr ptr len64)] = .ok () := by
    unfold validatePanicAbortArgs
    dsimp only
    rw [ite_bool_false (b := !IntWidth.beq ptr.width .isize) rfl, hRefOk]
    dsimp only
    rw [ite_bool_false (by rw [hUtf8Ok]; rfl)]
  have hStep :
      evalStepV2 p (stackStateV2 (f :: callers) cm (entryMemoryWithCaller cm)) =
        .done (.aborted (extractCallerMemory cm m1)) :=
    evalStepV2_coreCall_panicAbort_ok hBody hBB hStmt hLen hTerm hEmp
      hDstTy hSlot hNotDead hArgs hVal hLocal hPs hUw
  have hMaxL : ∀ a b : Nat, a ≤ Nat.max a b := fun a b => by
    change a ≤ if a ≤ b then b else a
    cases Nat.lt_or_ge b a with
    | inl hLt => rw [ite_prop_false (Nat.not_le_of_gt hLt)]; exact Nat.le_refl a
    | inr hGe => rw [ite_prop_true hGe]; exact hGe
  have hMaxR : ∀ a b : Nat, b ≤ Nat.max a b := fun a b => by
    change b ≤ if a ≤ b then b else a
    cases Nat.lt_or_ge b a with
    | inl hLt => rw [ite_prop_false (Nat.not_le_of_gt hLt)]; exact Nat.le_of_lt hLt
    | inr hGe => rw [ite_prop_true hGe]; exact Nat.le_refl b
  have hIdLe : ∀ (allocs : List Allocation) (a : Allocation),
      a ∈ allocs → a.allocId ≤ maxAllocId allocs := by
    intro allocs
    induction allocs with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      intro a h
      cases h with
      | head _ =>
        change x.allocId ≤ Nat.max x.allocId (maxAllocId xs)
        exact hMaxL _ _
      | tail _ hIn =>
        change a.allocId ≤ Nat.max x.allocId (maxAllocId xs)
        exact Nat.le_trans (ih a hIn) (hMaxR _ _)
  have hGt : ∀ a, a ∈ cm.allocations → a.allocId < nid := by
    intro a ha
    have h1 : a.allocId + 1 ≤ maxAllocAndProvId cm.allocations + 1 :=
      Nat.succ_le_succ (Nat.le_trans (hIdLe cm.allocations a ha)
        (hMaxL (maxAllocId cm.allocations) (maxAllocBytesProvId cm.allocations)))
    exact Nat.le_trans h1
      (hMaxR entryMemory.nextAllocId (maxAllocAndProvId cm.allocations + 1))
  have hExtEq : extractCallerMemory cm m1 = cm := by
    have hEq : extractCallerMemory cm m1 =
        extractCallerMemory cm (entryMemoryWithCaller cm) := by
      unfold extractCallerMemory
      apply congrArg CallerMemory.mk
      have hLoop : ∀ suff : List Allocation,
          (∀ a, a ∈ suff → a.allocId < nid) →
          extractCallerAllocations m1 suff =
            extractCallerAllocations (entryMemoryWithCaller cm) suff := by
        intro suff hB
        induction suff with
        | nil => rfl
        | cons a rest ih =>
          have hNe : nid ≠ a.allocId := Nat.ne_of_gt (hB a (.head _))
          have hFindNe : findAllocation a.allocId (roAlloc :: cm.allocations) =
              findAllocation a.allocId cm.allocations := by
            change (if Nat.beq nid a.allocId = true then some roAlloc
              else findAllocation a.allocId cm.allocations) =
              findAllocation a.allocId cm.allocations
            cases hEqB : Nat.beq nid a.allocId with
            | false => rfl
            | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hEqB))
          change (findAllocation a.allocId (roAlloc :: cm.allocations)).getD a ::
              extractCallerAllocations m1 rest =
            (findAllocation a.allocId cm.allocations).getD a ::
              extractCallerAllocations (entryMemoryWithCaller cm) rest
          rw [hFindNe, ih (fun b hb => hB b (.tail _ hb))]
      exact hLoop cm.allocations hGt
    rw [hEq, extractCallerMemory_entry cm hCM]
  rw [hExtEq] at hStep
  exact hStep

/-- A `.callNe` terminator in the active frame delegates to `evalCallV2`. -/
theorem evalStepV2_callNe_callers {p : Program} {f : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {body : Body} {bb : BasicBlock} {callee : DefId} {args : List Operand}
    {dst : Place} {t : Option BasicBlockId} {u : UnwindAction}
    {res : StepResult State TerminalOut}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .callNe callee args dst t u)
    (hEval : evalCallV2 p body f callers m cm callee args dst t u = res) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) = res :=
  evalStepV2_call_callers hBody hBB hStmt hLen (.inr hT) hEval

/-- Execute a single-step `.call` to an immediate destination local above
arbitrary callers. -/
theorem evalStepV2_call_ok_imm {p : Program} {body calleeBody : Body}
    {bb : BasicBlock} {frame : FrameState} {callers : List FrameState}
    {mem mem1 : MemoryState} {cm : CallerMemory} {callee : DefId}
    {args : List Operand} {dst : Place} {t : BasicBlockId}
    {dstTy retTy : MirTy} {typedArgs : List (MirTy × Val)} {vals : List Val}
    {locals1 calleeLocals : List LocalSlot} {u : UnwindAction}
    {v : Option Val}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = none)
    (hLen : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .call callee args dst (some t) u)
    (hDst : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hBeq : MirTy.beq retTy dstTy = true)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok (typedArgs, locals1, mem1))
    (hVals : argValues typedArgs = vals)
    (hTyped : typedArgsMatchV2 typedArgs
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hChk : checkArgsMatchV2 vals
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hRefs : refsValidInMemList mem1
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) vals = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpansList mem1
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) vals) = true)
    (hLocs : initLocalsLoop calleeBody vals 0 calleeBody.locals = calleeLocals)
    (hU : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) u = true)
    (hMv : moveDefinitelyDisjoint args dst = true)
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId =
      some (.immediate v))
    (hInPlace : callInPlaceArgsV2 frame.locals args = false := by rfl)
    (hDstMem : localIsIndirectV2 frame.locals dst.localId = false := by rfl)
    (hNoDyn : tyListHasDynV2
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = false :=
        by rfl)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true := by rfl) :
    evalStepV2 p (stackStateV2 (frame :: callers) cm mem) =
      .step (stackStateV2 ({
        defId := callee, blockIdx := 0, stmtIdx := 0, locals := calleeLocals,
        retDst? := some dst, retTarget? := some t
      } :: { frame with locals := locals1 } :: callers) cm mem1) :=
  evalStepV2_call_callers hBody hBB hStmt hLen (.inl hT)
    (evalCallV2_ok_imm hDst hCallee hAdm hRet hBeq hEval hVals hTyped hChk
      hRefs hDisj hLocs (by cases u with | cleanup _ => cases hU | _ => rfl)
      hMv hInPlace hDstMem hLive hNoDyn hVt)

/-- Execute a single-step `.callNe` into an immediate destination local above
arbitrary callers. -/
theorem evalStepV2_callNe_ok_imm {p : Program} {body calleeBody : Body}
    {bb : BasicBlock} {frame : FrameState} {callers : List FrameState}
    {mem mem1 : MemoryState} {cm : CallerMemory} {callee : DefId}
    {args : List Operand} {dst : Place} {t : BasicBlockId}
    {dstTy retTy : MirTy} {typedArgs : List (MirTy × Val)} {vals : List Val}
    {locals1 calleeLocals : List LocalSlot} {u : UnwindAction}
    {v : Option Val}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = none)
    (hLen : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .callNe callee args dst (some t) u)
    (hDst : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hBeq : MirTy.beq retTy dstTy = true)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok (typedArgs, locals1, mem1))
    (hVals : argValues typedArgs = vals)
    (hTyped : typedArgsMatchV2 typedArgs
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hChk : checkArgsMatchV2 vals
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hRefs : refsValidInMemList mem1
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) vals = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpansList mem1
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) vals) = true)
    (hLocs : initLocalsLoop calleeBody vals 0 calleeBody.locals = calleeLocals)
    (hU : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) u = true)
    (hMv : moveDefinitelyDisjoint args dst = true)
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId =
      some (.immediate v))
    (hInPlace : callInPlaceArgsV2 frame.locals args = false := by rfl)
    (hDstMem : localIsIndirectV2 frame.locals dst.localId = false := by rfl)
    (hNoDyn : tyListHasDynV2
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = false :=
        by rfl)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true := by rfl) :
    evalStepV2 p (stackStateV2 (frame :: callers) cm mem) =
      .step (stackStateV2 ({
        defId := callee, blockIdx := 0, stmtIdx := 0, locals := calleeLocals,
        retDst? := some dst, retTarget? := some t
      } :: { frame with locals := locals1 } :: callers) cm mem1) :=
  evalStepV2_callNe_callers hBody hBB hStmt hLen hT
    (evalCallV2_ok_imm hDst hCallee hAdm hRet hBeq hEval hVals hTyped hChk
      hRefs hDisj hLocs (by cases u with | cleanup _ => cases hU | _ => rfl)
      hMv hInPlace hDstMem hLive hNoDyn hVt)

/-- A `.callVia` terminator in the active frame delegates to `evalCallViaV2`. -/
theorem evalStepV2_callVia_callers {p : Program} {f : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {body : Body} {bb : BasicBlock} {via : CallVia} {callee : DefId}
    {args : List Operand} {dst : Place} {t : Option BasicBlockId}
    {u : UnwindAction} {res : StepResult State TerminalOut}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .callVia via callee args dst t u)
    (hEval : evalCallViaV2 p body f callers m cm via callee args dst t u = res) :
    evalStepV2 p (stackStateV2 (f :: callers) cm m) = res := by
  unfold evalStepV2
  dsimp only
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen, hT]
  exact hEval

/-- Execute `evalCallViaV2` for `.refPartialEq neg`. -/
theorem evalCallViaV2_refPartialEq_ok {p : Program} {body calleeBody : Body}
    {frame : FrameState} {callers : List FrameState} {mem mem1 : MemoryState}
    {cm : CallerMemory} {callee : DefId} {args : List Operand} {dst : Place}
    {t : BasicBlockId} {neg : Bool} {outerArgs typedArgs : List (MirTy × Val)}
    {locals1 calleeLocals : List LocalSlot} {u : UnwindAction}
    {v : Option Val}
    (hDst : Trusted.MirSemantics.getElem? body.locals dst.localId = some .bool)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some .bool)
    (hArity : Nat.beq args.length 2 = true)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok (outerArgs, locals1, mem1))
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId =
      some (.immediate v))
    (hORefs : refsValidInMemList mem1 (argTypes outerArgs)
      (argValues outerArgs) = true)
    (hODisj : spansPairwiseDisjoint
      (refAccessSpansList (argTypes outerArgs) (argValues outerArgs)) = true)
    (hDeref : derefSharedRefArgsV2 mem1 outerArgs = .ok typedArgs)
    (hTyped : typedArgsMatchV2 typedArgs
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hChk : checkArgsMatchV2 (argValues typedArgs)
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hRefs : refsValidInMemList mem1
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      (argValues typedArgs) = true)
    (hDisj : spansPairwiseDisjoint (refAccessSpansList
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      (argValues typedArgs)) = true)
    (hLocs : initLocalsLoop calleeBody (argValues typedArgs) 0 calleeBody.locals =
      calleeLocals)
    (hU : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) u = true)
    (hMv : moveDefinitelyDisjoint args dst = true)
    (hInPlace : callInPlaceArgsV2 frame.locals args = false := by rfl)
    (hIndDst : localIsIndirectV2 frame.locals dst.localId = false := by rfl)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true := by rfl) :
    evalCallViaV2 p body frame callers mem cm (.refPartialEq neg) callee args dst
        (some t) u =
      .step (stackStateV2 ({
        defId := callee, blockIdx := 0, stmtIdx := 0, locals := calleeLocals,
        retDst? := some dst, retTarget? := some t
      } :: { frame with locals := locals1 } :: callers) cm mem1) := by
  unfold evalCallViaV2
  cases u with
  | cleanup _ => cases hU
  | continue_ | unreachable | terminate =>
    dsimp only
    rw [ite_bool_false (by rw [hMv]; rfl), ite_bool_false hInPlace,
      ite_bool_false hIndDst]
    rw [hDst, hCallee]
    dsimp only
    rw [ite_bool_false (by
      unfold bodyCallAdmittedWithProgramV2; rw [hAdm, hVt]; rfl), hRet]
    dsimp only
    rw [ite_bool_false (by rw [hArity]; rfl), hEval]
    dsimp only
    rw [hLive]
    dsimp only
    rw [ite_bool_false (by rw [hORefs, hODisj]; rfl), hDeref]
    dsimp only
    unfold enterCalleeV2
    dsimp only
    rw [ite_bool_false (by rw [hTyped, hChk]; rfl),
      ite_bool_false (by rw [hRefs, hDisj]; rfl), hLocs]

/-- One `.callVia (.refPartialEq neg)` step in the active frame above
arbitrary callers. -/
theorem evalStepV2_callVia_refPartialEq_ok {p : Program} {body calleeBody : Body}
    {bb : BasicBlock} {frame : FrameState} {callers : List FrameState}
    {mem mem1 : MemoryState} {cm : CallerMemory} {callee : DefId}
    {args : List Operand} {dst : Place} {t : BasicBlockId} {neg : Bool}
    {outerArgs typedArgs : List (MirTy × Val)}
    {locals1 calleeLocals : List LocalSlot} {u : UnwindAction}
    {v : Option Val}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = none)
    (hLen : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .callVia (.refPartialEq neg) callee args dst (some t) u)
    (hDst : Trusted.MirSemantics.getElem? body.locals dst.localId = some .bool)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some .bool)
    (hArity : Nat.beq args.length 2 = true)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok (outerArgs, locals1, mem1))
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId =
      some (.immediate v))
    (hORefs : refsValidInMemList mem1 (argTypes outerArgs)
      (argValues outerArgs) = true)
    (hODisj : spansPairwiseDisjoint
      (refAccessSpansList (argTypes outerArgs) (argValues outerArgs)) = true)
    (hDeref : derefSharedRefArgsV2 mem1 outerArgs = .ok typedArgs)
    (hTyped : typedArgsMatchV2 typedArgs
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hChk : checkArgsMatchV2 (argValues typedArgs)
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hRefs : refsValidInMemList mem1
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      (argValues typedArgs) = true)
    (hDisj : spansPairwiseDisjoint (refAccessSpansList
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      (argValues typedArgs)) = true)
    (hLocs : initLocalsLoop calleeBody (argValues typedArgs) 0 calleeBody.locals =
      calleeLocals)
    (hU : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) u = true)
    (hMv : moveDefinitelyDisjoint args dst = true)
    (hInPlace : callInPlaceArgsV2 frame.locals args = false := by rfl)
    (hIndDst : localIsIndirectV2 frame.locals dst.localId = false := by rfl)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true := by rfl) :
    evalStepV2 p (stackStateV2 (frame :: callers) cm mem) =
      .step (stackStateV2 ({
        defId := callee, blockIdx := 0, stmtIdx := 0, locals := calleeLocals,
        retDst? := some dst, retTarget? := some t
      } :: { frame with locals := locals1 } :: callers) cm mem1) :=
  evalStepV2_callVia_callers hBody hBB hStmt hLen hT
    (evalCallViaV2_refPartialEq_ok hDst hCallee hAdm hRet hArity hEval hLive
      hORefs hODisj hDeref hTyped hChk hRefs hDisj hLocs hU hMv hInPlace hIndDst
      hVt)

private theorem evalCallViaV2_boxClone_core {p : Program}
    {body calleeBody : Body} {frame : FrameState} {callers : List FrameState}
    {mem mem1 mem2 mem3 : MemoryState} {cm : CallerMemory} {callee : DefId}
    {args : List Operand} {dst : Place} {t : BasicBlockId} {u : UnwindAction}
    {pointee pt dstTy retTy : MirTy} {lay : LayoutData}
    {selfPtr newPtr : PtrVal} {b : BoxModel}
    {locals1 locals2 calleeLocals : List LocalSlot} {slot : LocalSlot}
    (hU : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) u = true)
    (hMv : moveDefinitelyDisjoint args dst = true)
    (hDst : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hTys : (!MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
        isUnsizedTy pointee || !isOwnedDataTyV2 pointee) = false)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok ([(.ref .shared (.box pt), .ptr selfPtr)], locals1, mem1))
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId = some slot)
    (hNeDead : slot ≠ .dead)
    (hRefs : refsValidInMemList mem1 [.ref .shared (.box pt)]
      [.ptr selfPtr] = true)
    (hDisj : spansPairwiseDisjoint (refAccessSpansList
      [.ref .shared (.box pt)] [.ptr selfPtr]) = true)
    (hBeqP : MirTy.beq pt pointee = true)
    (hRead : readBoxFromRef mem1 false pointee selfPtr = .ok b)
    (hLen : b.len = none)
    (hAlloc : (if Nat.beq lay.size 0 then (mem1, danglingAligned lay.alignLog2)
      else allocHeapBuffer mem1 lay.size lay.alignLog2) = (mem2, newPtr))
    (hWp : writePlaceV2 body.locals locals1 mem2 dst (.box pointee)
      (.boxPtr newPtr none) = .ok (locals2, mem3))
    (hTyped : typedArgsMatchV2 [(.ref .shared pointee, .ptr b.ptr)]
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hChk : checkArgsMatchV2 [.ptr b.ptr]
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hRefs2 : refsValidInMemList mem3
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      [.ptr b.ptr] = true)
    (hDisj2 : spansPairwiseDisjoint (refAccessSpansList
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      [.ptr b.ptr]) = true)
    (hLocs : initLocalsLoop calleeBody [.ptr b.ptr] 0 calleeBody.locals =
      calleeLocals)
    (hInPlace : callInPlaceArgsV2 frame.locals args = false)
    (hIndDst : localIsIndirectV2 frame.locals dst.localId = false)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true := by rfl) :
    evalCallViaV2 p body frame callers mem cm (.boxClone pointee) callee args
        dst (some t) u =
      .step (stackStateV2 ({
        defId := callee, blockIdx := 0, stmtIdx := 0, locals := calleeLocals,
        retDst? := some dst, retTarget? := some t
      } :: { frame with locals := locals2 } :: callers) cm mem3) := by
  unfold evalCallViaV2
  cases u with
  | cleanup _ => cases hU
  | continue_ | unreachable | terminate =>
    dsimp only
    rw [ite_bool_false (by rw [hMv]; rfl), ite_bool_false hInPlace,
      ite_bool_false hIndDst]
    rw [hDst, hCallee]
    dsimp only
    rw [ite_bool_false (by
      unfold bodyCallAdmittedWithProgramV2; rw [hAdm, hVt]; rfl), hRet]
    dsimp only
    rw [ite_bool_false hTys, hLay, hEval]
    dsimp only
    rw [hLive]
    cases slot with
    | dead => exact False.elim (hNeDead rfl)
    | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
      dsimp only
      rw [ite_bool_false (by
        change (!refsValidInMemList mem1 [.ref .shared (.box pt)] [.ptr selfPtr] ||
          !spansPairwiseDisjoint (refAccessSpansList
            [.ref .shared (.box pt)] [.ptr selfPtr])) = false
        rw [hRefs, hDisj]; rfl)]
      rw [ite_bool_false (by rw [hBeqP]; rfl), hRead]
      dsimp only
      rw [hLen]
      dsimp only
      rw [hAlloc]
      dsimp only
      rw [hWp]
      dsimp only
      unfold enterCalleeV2
      dsimp only [argValues, List.map]
      rw [ite_bool_false (by
        change (!typedArgsMatchV2 [(.ref .shared pointee, .ptr b.ptr)]
            ((calleeBody.locals.drop 1).take calleeBody.argumentCount) ||
          !checkArgsMatchV2 [.ptr b.ptr]
            ((calleeBody.locals.drop 1).take calleeBody.argumentCount)) = false
        rw [hTyped, hChk]; rfl)]
      rw [ite_bool_false (by
        change (!refsValidInMemList mem3
            ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
            [.ptr b.ptr] ||
          !spansPairwiseDisjoint (refAccessSpansList
            ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
            [.ptr b.ptr])) = false
        rw [hRefs2, hDisj2]; rfl)]
      rw [hLocs]

/-- Execute `evalCallViaV2` for a sized non-ZST `.boxClone pointee` call. -/
theorem evalCallViaV2_boxClone_ok {p : Program} {body calleeBody : Body}
    {frame : FrameState} {callers : List FrameState}
    {mem mem1 mem2 mem3 : MemoryState} {cm : CallerMemory} {callee : DefId}
    {args : List Operand} {dst : Place} {t : BasicBlockId} {u : UnwindAction}
    {pointee pt dstTy retTy : MirTy} {lay : LayoutData}
    {selfPtr newPtr : PtrVal} {b : BoxModel}
    {locals1 locals2 calleeLocals : List LocalSlot} {slot : LocalSlot}
    (hU : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) u = true)
    (hMv : moveDefinitelyDisjoint args dst = true)
    (hDst : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hTys : (!MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
        isUnsizedTy pointee || !isOwnedDataTyV2 pointee) = false)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok ([(.ref .shared (.box pt), .ptr selfPtr)], locals1, mem1))
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId = some slot)
    (hNeDead : slot ≠ .dead)
    (hRefs : refsValidInMemList mem1 [.ref .shared (.box pt)]
      [.ptr selfPtr] = true)
    (hDisj : spansPairwiseDisjoint (refAccessSpansList
      [.ref .shared (.box pt)] [.ptr selfPtr]) = true)
    (hBeqP : MirTy.beq pt pointee = true)
    (hRead : readBoxFromRef mem1 false pointee selfPtr = .ok b)
    (hLen : b.len = none)
    (hSz : Nat.beq lay.size 0 = false)
    (hAlloc : allocHeapBuffer mem1 lay.size lay.alignLog2 = (mem2, newPtr))
    (hWp : writePlaceV2 body.locals locals1 mem2 dst (.box pointee)
      (.boxPtr newPtr none) = .ok (locals2, mem3))
    (hTyped : typedArgsMatchV2 [(.ref .shared pointee, .ptr b.ptr)]
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hChk : checkArgsMatchV2 [.ptr b.ptr]
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hRefs2 : refsValidInMemList mem3
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      [.ptr b.ptr] = true)
    (hDisj2 : spansPairwiseDisjoint (refAccessSpansList
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      [.ptr b.ptr]) = true)
    (hLocs : initLocalsLoop calleeBody [.ptr b.ptr] 0 calleeBody.locals =
      calleeLocals)
    (hInPlace : callInPlaceArgsV2 frame.locals args = false := by rfl)
    (hIndDst : localIsIndirectV2 frame.locals dst.localId = false := by rfl)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true := by rfl) :
    evalCallViaV2 p body frame callers mem cm (.boxClone pointee) callee args
        dst (some t) u =
      .step (stackStateV2 ({
        defId := callee, blockIdx := 0, stmtIdx := 0, locals := calleeLocals,
        retDst? := some dst, retTarget? := some t
      } :: { frame with locals := locals2 } :: callers) cm mem3) :=
  evalCallViaV2_boxClone_core hU hMv hDst hCallee hAdm hRet hTys hLay hEval hLive
    hNeDead hRefs hDisj hBeqP hRead hLen (by rw [ite_bool_false hSz]; exact hAlloc)
    hWp hTyped hChk hRefs2 hDisj2 hLocs hInPlace hIndDst hVt

/-- Execute `evalCallViaV2` for a zero-sized `.boxClone pointee` call. -/
theorem evalCallViaV2_boxClone_zst_ok {p : Program} {body calleeBody : Body}
    {frame : FrameState} {callers : List FrameState}
    {mem mem1 mem3 : MemoryState} {cm : CallerMemory} {callee : DefId}
    {args : List Operand} {dst : Place} {t : BasicBlockId} {u : UnwindAction}
    {pointee pt dstTy retTy : MirTy} {lay : LayoutData} {selfPtr : PtrVal}
    {b : BoxModel} {locals1 locals2 calleeLocals : List LocalSlot}
    {slot : LocalSlot}
    (hU : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) u = true)
    (hMv : moveDefinitelyDisjoint args dst = true)
    (hDst : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hTys : (!MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
        isUnsizedTy pointee || !isOwnedDataTyV2 pointee) = false)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok ([(.ref .shared (.box pt), .ptr selfPtr)], locals1, mem1))
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId = some slot)
    (hNeDead : slot ≠ .dead)
    (hRefs : refsValidInMemList mem1 [.ref .shared (.box pt)]
      [.ptr selfPtr] = true)
    (hDisj : spansPairwiseDisjoint (refAccessSpansList
      [.ref .shared (.box pt)] [.ptr selfPtr]) = true)
    (hBeqP : MirTy.beq pt pointee = true)
    (hRead : readBoxFromRef mem1 false pointee selfPtr = .ok b)
    (hLen : b.len = none)
    (hSz : Nat.beq lay.size 0 = true)
    (hWp : writePlaceV2 body.locals locals1 mem1 dst (.box pointee)
      (.boxPtr (danglingAligned lay.alignLog2) none) = .ok (locals2, mem3))
    (hTyped : typedArgsMatchV2 [(.ref .shared pointee, .ptr b.ptr)]
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hChk : checkArgsMatchV2 [.ptr b.ptr]
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hRefs2 : refsValidInMemList mem3
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      [.ptr b.ptr] = true)
    (hDisj2 : spansPairwiseDisjoint (refAccessSpansList
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      [.ptr b.ptr]) = true)
    (hLocs : initLocalsLoop calleeBody [.ptr b.ptr] 0 calleeBody.locals =
      calleeLocals)
    (hInPlace : callInPlaceArgsV2 frame.locals args = false := by rfl)
    (hIndDst : localIsIndirectV2 frame.locals dst.localId = false := by rfl)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true := by rfl) :
    evalCallViaV2 p body frame callers mem cm (.boxClone pointee) callee args
        dst (some t) u =
      .step (stackStateV2 ({
        defId := callee, blockIdx := 0, stmtIdx := 0, locals := calleeLocals,
        retDst? := some dst, retTarget? := some t
      } :: { frame with locals := locals2 } :: callers) cm mem3) :=
  evalCallViaV2_boxClone_core hU hMv hDst hCallee hAdm hRet hTys hLay hEval hLive
    hNeDead hRefs hDisj hBeqP hRead hLen (by rw [ite_bool_true hSz]) hWp hTyped
    hChk hRefs2 hDisj2 hLocs hInPlace hIndDst hVt

/-- One sized non-ZST `.callVia (.boxClone pointee)` step in the active frame
above arbitrary callers. -/
theorem evalStepV2_callVia_boxClone_ok {p : Program} {body calleeBody : Body}
    {bb : BasicBlock} {frame : FrameState} {callers : List FrameState}
    {mem mem1 mem2 mem3 : MemoryState} {cm : CallerMemory} {callee : DefId}
    {args : List Operand} {dst : Place} {t : BasicBlockId} {u : UnwindAction}
    {pointee pt dstTy retTy : MirTy} {lay : LayoutData}
    {selfPtr newPtr : PtrVal} {b : BoxModel}
    {locals1 locals2 calleeLocals : List LocalSlot} {slot : LocalSlot}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = none)
    (hLenStmt : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .callVia (.boxClone pointee) callee args dst (some t) u)
    (hU : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) u = true)
    (hMv : moveDefinitelyDisjoint args dst = true)
    (hDst : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hTys : (!MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
        isUnsizedTy pointee || !isOwnedDataTyV2 pointee) = false)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok ([(.ref .shared (.box pt), .ptr selfPtr)], locals1, mem1))
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId = some slot)
    (hNeDead : slot ≠ .dead)
    (hRefs : refsValidInMemList mem1 [.ref .shared (.box pt)]
      [.ptr selfPtr] = true)
    (hDisj : spansPairwiseDisjoint (refAccessSpansList
      [.ref .shared (.box pt)] [.ptr selfPtr]) = true)
    (hBeqP : MirTy.beq pt pointee = true)
    (hRead : readBoxFromRef mem1 false pointee selfPtr = .ok b)
    (hLen : b.len = none)
    (hSz : Nat.beq lay.size 0 = false)
    (hAlloc : allocHeapBuffer mem1 lay.size lay.alignLog2 = (mem2, newPtr))
    (hWp : writePlaceV2 body.locals locals1 mem2 dst (.box pointee)
      (.boxPtr newPtr none) = .ok (locals2, mem3))
    (hTyped : typedArgsMatchV2 [(.ref .shared pointee, .ptr b.ptr)]
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hChk : checkArgsMatchV2 [.ptr b.ptr]
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hRefs2 : refsValidInMemList mem3
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      [.ptr b.ptr] = true)
    (hDisj2 : spansPairwiseDisjoint (refAccessSpansList
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      [.ptr b.ptr]) = true)
    (hLocs : initLocalsLoop calleeBody [.ptr b.ptr] 0 calleeBody.locals =
      calleeLocals)
    (hInPlace : callInPlaceArgsV2 frame.locals args = false := by rfl)
    (hIndDst : localIsIndirectV2 frame.locals dst.localId = false := by rfl)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true := by rfl) :
    evalStepV2 p (stackStateV2 (frame :: callers) cm mem) =
      .step (stackStateV2 ({
        defId := callee, blockIdx := 0, stmtIdx := 0, locals := calleeLocals,
        retDst? := some dst, retTarget? := some t
      } :: { frame with locals := locals2 } :: callers) cm mem3) :=
  evalStepV2_callVia_callers hBody hBB hStmt hLenStmt hT
    (evalCallViaV2_boxClone_ok hU hMv hDst hCallee hAdm hRet hTys hLay hEval
      hLive hNeDead hRefs hDisj hBeqP hRead hLen hSz hAlloc hWp hTyped hChk
      hRefs2 hDisj2 hLocs hInPlace hIndDst hVt)

/-- One zero-sized `.callVia (.boxClone pointee)` step in the active frame
above arbitrary callers. -/
theorem evalStepV2_callVia_boxClone_zst_ok {p : Program}
    {body calleeBody : Body} {bb : BasicBlock} {frame : FrameState}
    {callers : List FrameState} {mem mem1 mem3 : MemoryState}
    {cm : CallerMemory} {callee : DefId} {args : List Operand} {dst : Place}
    {t : BasicBlockId} {u : UnwindAction} {pointee pt dstTy retTy : MirTy}
    {lay : LayoutData} {selfPtr : PtrVal} {b : BoxModel}
    {locals1 locals2 calleeLocals : List LocalSlot} {slot : LocalSlot}
    (hBody : activeFrameBody p frame = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = none)
    (hLenStmt : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .callVia (.boxClone pointee) callee args dst (some t) u)
    (hU : (fun
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) u = true)
    (hMv : moveDefinitelyDisjoint args dst = true)
    (hDst : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some retTy)
    (hTys : (!MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
        isUnsizedTy pointee || !isOwnedDataTyV2 pointee) = false)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok ([(.ref .shared (.box pt), .ptr selfPtr)], locals1, mem1))
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId = some slot)
    (hNeDead : slot ≠ .dead)
    (hRefs : refsValidInMemList mem1 [.ref .shared (.box pt)]
      [.ptr selfPtr] = true)
    (hDisj : spansPairwiseDisjoint (refAccessSpansList
      [.ref .shared (.box pt)] [.ptr selfPtr]) = true)
    (hBeqP : MirTy.beq pt pointee = true)
    (hRead : readBoxFromRef mem1 false pointee selfPtr = .ok b)
    (hLen : b.len = none)
    (hSz : Nat.beq lay.size 0 = true)
    (hWp : writePlaceV2 body.locals locals1 mem1 dst (.box pointee)
      (.boxPtr (danglingAligned lay.alignLog2) none) = .ok (locals2, mem3))
    (hTyped : typedArgsMatchV2 [(.ref .shared pointee, .ptr b.ptr)]
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hChk : checkArgsMatchV2 [.ptr b.ptr]
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount) = true)
    (hRefs2 : refsValidInMemList mem3
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      [.ptr b.ptr] = true)
    (hDisj2 : spansPairwiseDisjoint (refAccessSpansList
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)
      [.ptr b.ptr]) = true)
    (hLocs : initLocalsLoop calleeBody [.ptr b.ptr] 0 calleeBody.locals =
      calleeLocals)
    (hInPlace : callInPlaceArgsV2 frame.locals args = false := by rfl)
    (hIndDst : localIsIndirectV2 frame.locals dst.localId = false := by rfl)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true := by rfl) :
    evalStepV2 p (stackStateV2 (frame :: callers) cm mem) =
      .step (stackStateV2 ({
        defId := callee, blockIdx := 0, stmtIdx := 0, locals := calleeLocals,
        retDst? := some dst, retTarget? := some t
      } :: { frame with locals := locals2 } :: callers) cm mem3) :=
  evalStepV2_callVia_callers hBody hBB hStmt hLenStmt hT
    (evalCallViaV2_boxClone_zst_ok hU hMv hDst hCallee hAdm hRet hTys hLay hEval
      hLive hNeDead hRefs hDisj hBeqP hRead hLen hSz hWp hTyped hChk hRefs2 hDisj2
      hLocs hInPlace hIndDst hVt)

private theorem evalReturnToCallerV2_write_base {p : Program}
    {body callerBody : Body} {bb callerBb : BasicBlock}
    {f caller : FrameState} {rest : List FrameState}
    {m m1 m2 : MemoryState} {cm : CallerMemory} {retTy dstTy : MirTy}
    {retVal resVal : Val} {dst : Place} {t : BasicBlockId}
    {locals2 : List LocalSlot}
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? f.locals 0 =
      some (.immediate (some retVal)))
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1)
    (hRefs : refsValidInMem m1 retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m1 retTy retVal) = true)
    (hRetDst : f.retDst? = some dst)
    (hRetTgt : f.retTarget? = some t)
    (hCB : activeFrameBody p caller = some callerBody)
    (hCBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hSpec :
      (∃ c as d tt uu, callerBb.terminator = .call c as d tt uu ∧
        resVal = retVal) ∨
      (∃ c as d tt uu b, callerBb.terminator = .callNe c as d tt uu ∧
        retVal = .bool b ∧ resVal = .bool !b) ∨
      (∃ neg c as d tt uu b,
        callerBb.terminator = .callVia (.refPartialEq neg) c as d tt uu ∧
        retVal = .bool b ∧ resVal = .bool (if neg then !b else b)))
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerLen : Nat.beq caller.stmtIdx callerBb.statements.length = true)
    (hDstEmp : dst.projection.isEmpty = true)
    (hWr : writePlaceV2 callerBody.locals caller.locals m1 dst dstTy resVal =
      .ok (locals2, m2))
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalReturnToCallerV2 p body bb f caller rest m cm =
      .step (stackStateV2 ({
        caller with blockIdx := t, stmtIdx := 0, locals := locals2
      } :: rest) cm m2) := by
  unfold evalReturnToCallerV2
  rw [ite_bool_false hClean, hRetTy]
  dsimp only
  rw [hRetSlot]
  dsimp only
  rw [hDealloc]
  dsimp only
  rw [ite_bool_false (by
    rw [hNoDyn, ite_bool_true (rfl : (!false) = true),
      ite_bool_true (rfl : (!false) = true), hRefs, hDisj]; rfl), hRetDst, hRetTgt]
  dsimp only
  rw [hCB]
  dsimp only
  rw [hCBB]
  dsimp only
  cases hSpec with
  | inl hCall =>
    let ⟨c, as, d, tt, uu, hTerm, hEq⟩ := hCall
    subst hEq
    rw [hTerm]; dsimp only; rw [hDstTy]; dsimp only
    rw [ite_bool_false (by rw [hCallerLen, hDstEmp]; rfl), hWr]
  | inr hOther =>
    cases hOther with
    | inl hCallNe =>
      let ⟨c, as, d, tt, uu, b, hTerm, hRetEq, hEq⟩ := hCallNe
      subst hRetEq; subst hEq
      rw [hTerm]; dsimp only; rw [hDstTy]; dsimp only
      rw [ite_bool_false (by rw [hCallerLen, hDstEmp]; rfl), hWr]
    | inr hRefEq =>
      let ⟨neg, c, as, d, tt, uu, b, hTerm, hRetEq, hEq⟩ := hRefEq
      subst hRetEq; subst hEq
      rw [hTerm]; dsimp only; rw [hDstTy]; dsimp only
      rw [ite_bool_false (by rw [hCallerLen, hDstEmp]; rfl), hWr]

private theorem evalReturnToCallerV2_boxClone_step {p : Program}
    {body callerBody : Body} {bb callerBb : BasicBlock}
    {f caller : FrameState} {rest : List FrameState}
    {m m1 : MemoryState} {cm : CallerMemory} {retTy pointee : MirTy}
    {retVal : Val} {dst : Place} {t : BasicBlockId} {c : DefId}
    {as : List Operand} {d : Place} {tt : Option BasicBlockId}
    {uu : UnwindAction}
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? f.locals 0 =
      some (.immediate (some retVal)))
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1)
    (hRefs : refsValidInMem m1 retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m1 retTy retVal) = true)
    (hRetDst : f.retDst? = some dst)
    (hRetTgt : f.retTarget? = some t)
    (hCB : activeFrameBody p caller = some callerBody)
    (hCBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hTerm : callerBb.terminator = .callVia (.boxClone pointee) c as d tt uu)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalReturnToCallerV2 p body bb f caller rest m cm =
      storeBoxCloneResultV2 callerBb caller rest m1 cm dst t pointee retVal := by
  unfold evalReturnToCallerV2
  rw [ite_bool_false hClean, hRetTy]
  dsimp only
  rw [hRetSlot]
  dsimp only
  rw [hDealloc]
  dsimp only
  rw [ite_bool_false (by
    rw [hNoDyn, ite_bool_true (rfl : (!false) = true),
      ite_bool_true (rfl : (!false) = true), hRefs, hDisj]; rfl), hRetDst, hRetTgt]
  dsimp only
  rw [hCB]
  dsimp only
  rw [hCBB]
  dsimp only
  rw [hTerm]

/-- Return from a direct `.call` callee frame into its caller. -/
theorem evalReturnToCallerV2_call_ok {p : Program} {body callerBody : Body}
    {bb callerBb : BasicBlock} {f caller : FrameState}
    {rest : List FrameState} {m m1 m2 : MemoryState} {cm : CallerMemory}
    {retTy dstTy : MirTy} {retVal : Val} {dst : Place} {t : BasicBlockId}
    {locals2 : List LocalSlot} {c : DefId} {as : List Operand} {d : Place}
    {tt : Option BasicBlockId} {uu : UnwindAction}
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? f.locals 0 =
      some (.immediate (some retVal)))
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1)
    (hRefs : refsValidInMem m1 retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m1 retTy retVal) = true)
    (hRetDst : f.retDst? = some dst)
    (hRetTgt : f.retTarget? = some t)
    (hCB : activeFrameBody p caller = some callerBody)
    (hCBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hTerm : callerBb.terminator = .call c as d tt uu)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerLen : Nat.beq caller.stmtIdx callerBb.statements.length = true)
    (hDstEmp : dst.projection.isEmpty = true)
    (hWr : writePlaceV2 callerBody.locals caller.locals m1 dst dstTy retVal =
      .ok (locals2, m2))
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalReturnToCallerV2 p body bb f caller rest m cm =
      .step (stackStateV2 ({
        caller with blockIdx := t, stmtIdx := 0, locals := locals2
      } :: rest) cm m2) :=
  evalReturnToCallerV2_write_base hClean hRetTy hRetSlot hDealloc hRefs hDisj
    hRetDst hRetTgt hCB hCBB (.inl ⟨c, as, d, tt, uu, hTerm, rfl⟩)
    hDstTy hCallerLen hDstEmp hWr hNoDyn

/-- Single small step returning from a direct `.call` callee frame into its
caller. -/
theorem evalStepV2_return_call_ok {p : Program} {body callerBody : Body}
    {bb callerBb : BasicBlock} {f caller : FrameState}
    {rest : List FrameState} {m m1 m2 : MemoryState} {cm : CallerMemory}
    {retTy dstTy : MirTy} {retVal : Val} {dst : Place} {t : BasicBlockId}
    {locals2 : List LocalSlot} {c : DefId} {as : List Operand} {d : Place}
    {tt : Option BasicBlockId} {uu : UnwindAction}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hEnd : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .return_)
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? f.locals 0 =
      some (.immediate (some retVal)))
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1)
    (hRefs : refsValidInMem m1 retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m1 retTy retVal) = true)
    (hRetDst : f.retDst? = some dst)
    (hRetTgt : f.retTarget? = some t)
    (hCB : activeFrameBody p caller = some callerBody)
    (hCBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hTerm : callerBb.terminator = .call c as d tt uu)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerLen : Nat.beq caller.stmtIdx callerBb.statements.length = true)
    (hDstEmp : dst.projection.isEmpty = true)
    (hWr : writePlaceV2 callerBody.locals caller.locals m1 dst dstTy retVal =
      .ok (locals2, m2))
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalStepV2 p (stackStateV2 (f :: caller :: rest) cm m) =
      .step (stackStateV2 ({
        caller with blockIdx := t, stmtIdx := 0, locals := locals2
      } :: rest) cm m2) :=
  evalStepV2_return_caller hBody hBB hStmt hEnd hT
    (evalReturnToCallerV2_call_ok hClean hRetTy hRetSlot hDealloc hRefs hDisj
      hRetDst hRetTgt hCB hCBB hTerm hDstTy hCallerLen hDstEmp hWr hNoDyn)

/-- Return from a `.callNe` callee frame into its caller, negating the boolean
return value `!b`. -/
theorem evalReturnToCallerV2_callNe_ok {p : Program} {body callerBody : Body}
    {bb callerBb : BasicBlock} {f caller : FrameState}
    {rest : List FrameState} {m m1 m2 : MemoryState} {cm : CallerMemory}
    {retTy dstTy : MirTy} {b : Bool} {dst : Place} {t : BasicBlockId}
    {locals2 : List LocalSlot} {c : DefId} {as : List Operand} {d : Place}
    {tt : Option BasicBlockId} {uu : UnwindAction}
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? f.locals 0 =
      some (.immediate (some (.bool b))))
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1)
    (hRefs : refsValidInMem m1 retTy (.bool b) = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m1 retTy (.bool b)) = true)
    (hRetDst : f.retDst? = some dst)
    (hRetTgt : f.retTarget? = some t)
    (hCB : activeFrameBody p caller = some callerBody)
    (hCBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hTerm : callerBb.terminator = .callNe c as d tt uu)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerLen : Nat.beq caller.stmtIdx callerBb.statements.length = true)
    (hDstEmp : dst.projection.isEmpty = true)
    (hWr : writePlaceV2 callerBody.locals caller.locals m1 dst dstTy (.bool !b) =
      .ok (locals2, m2))
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalReturnToCallerV2 p body bb f caller rest m cm =
      .step (stackStateV2 ({
        caller with blockIdx := t, stmtIdx := 0, locals := locals2
      } :: rest) cm m2) :=
  evalReturnToCallerV2_write_base hClean hRetTy hRetSlot hDealloc hRefs hDisj
    hRetDst hRetTgt hCB hCBB (.inr (.inl ⟨c, as, d, tt, uu, b, hTerm, rfl, rfl⟩))
    hDstTy hCallerLen hDstEmp hWr hNoDyn

/-- Single small step returning from a `.callNe` callee frame into its caller,
negating the boolean return value `!b`. -/
theorem evalStepV2_return_callNe_ok {p : Program} {body callerBody : Body}
    {bb callerBb : BasicBlock} {f caller : FrameState}
    {rest : List FrameState} {m m1 m2 : MemoryState} {cm : CallerMemory}
    {retTy dstTy : MirTy} {b : Bool} {dst : Place} {t : BasicBlockId}
    {locals2 : List LocalSlot} {c : DefId} {as : List Operand} {d : Place}
    {tt : Option BasicBlockId} {uu : UnwindAction}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hEnd : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .return_)
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? f.locals 0 =
      some (.immediate (some (.bool b))))
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1)
    (hRefs : refsValidInMem m1 retTy (.bool b) = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m1 retTy (.bool b)) = true)
    (hRetDst : f.retDst? = some dst)
    (hRetTgt : f.retTarget? = some t)
    (hCB : activeFrameBody p caller = some callerBody)
    (hCBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hTerm : callerBb.terminator = .callNe c as d tt uu)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerLen : Nat.beq caller.stmtIdx callerBb.statements.length = true)
    (hDstEmp : dst.projection.isEmpty = true)
    (hWr : writePlaceV2 callerBody.locals caller.locals m1 dst dstTy (.bool !b) =
      .ok (locals2, m2))
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalStepV2 p (stackStateV2 (f :: caller :: rest) cm m) =
      .step (stackStateV2 ({
        caller with blockIdx := t, stmtIdx := 0, locals := locals2
      } :: rest) cm m2) :=
  evalStepV2_return_caller hBody hBB hStmt hEnd hT
    (evalReturnToCallerV2_callNe_ok hClean hRetTy hRetSlot hDealloc hRefs hDisj
      hRetDst hRetTgt hCB hCBB hTerm hDstTy hCallerLen hDstEmp hWr hNoDyn)

/-- Return from a `.callVia (.refPartialEq neg)` callee frame into its caller.
-/
theorem evalReturnToCallerV2_callVia_refPartialEq_ok {p : Program}
    {body callerBody : Body} {bb callerBb : BasicBlock}
    {f caller : FrameState} {rest : List FrameState}
    {m m1 m2 : MemoryState} {cm : CallerMemory} {retTy dstTy : MirTy}
    {b neg : Bool} {dst : Place} {t : BasicBlockId} {locals2 : List LocalSlot}
    {c : DefId} {as : List Operand} {d : Place} {tt : Option BasicBlockId}
    {uu : UnwindAction}
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? f.locals 0 =
      some (.immediate (some (.bool b))))
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1)
    (hRefs : refsValidInMem m1 retTy (.bool b) = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m1 retTy (.bool b)) = true)
    (hRetDst : f.retDst? = some dst)
    (hRetTgt : f.retTarget? = some t)
    (hCB : activeFrameBody p caller = some callerBody)
    (hCBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hTerm : callerBb.terminator = .callVia (.refPartialEq neg) c as d tt uu)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerLen : Nat.beq caller.stmtIdx callerBb.statements.length = true)
    (hDstEmp : dst.projection.isEmpty = true)
    (hWr : writePlaceV2 callerBody.locals caller.locals m1 dst dstTy
      (.bool (if neg then !b else b)) = .ok (locals2, m2))
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalReturnToCallerV2 p body bb f caller rest m cm =
      .step (stackStateV2 ({
        caller with blockIdx := t, stmtIdx := 0, locals := locals2
      } :: rest) cm m2) :=
  evalReturnToCallerV2_write_base hClean hRetTy hRetSlot hDealloc hRefs hDisj
    hRetDst hRetTgt hCB hCBB
    (.inr (.inr ⟨neg, c, as, d, tt, uu, b, hTerm, rfl, rfl⟩))
    hDstTy hCallerLen hDstEmp hWr hNoDyn

/-- Single small step returning from a `.callVia (.refPartialEq neg)` callee
frame into its caller. -/
theorem evalStepV2_return_callVia_refPartialEq_ok {p : Program}
    {body callerBody : Body} {bb callerBb : BasicBlock}
    {f caller : FrameState} {rest : List FrameState}
    {m m1 m2 : MemoryState} {cm : CallerMemory} {retTy dstTy : MirTy}
    {b neg : Bool} {dst : Place} {t : BasicBlockId} {locals2 : List LocalSlot}
    {c : DefId} {as : List Operand} {d : Place} {tt : Option BasicBlockId}
    {uu : UnwindAction}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hEnd : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .return_)
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? f.locals 0 =
      some (.immediate (some (.bool b))))
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1)
    (hRefs : refsValidInMem m1 retTy (.bool b) = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m1 retTy (.bool b)) = true)
    (hRetDst : f.retDst? = some dst)
    (hRetTgt : f.retTarget? = some t)
    (hCB : activeFrameBody p caller = some callerBody)
    (hCBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hTerm : callerBb.terminator = .callVia (.refPartialEq neg) c as d tt uu)
    (hDstTy : Trusted.MirSemantics.getElem? callerBody.locals dst.localId =
      some dstTy)
    (hCallerLen : Nat.beq caller.stmtIdx callerBb.statements.length = true)
    (hDstEmp : dst.projection.isEmpty = true)
    (hWr : writePlaceV2 callerBody.locals caller.locals m1 dst dstTy
      (.bool (if neg then !b else b)) = .ok (locals2, m2))
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalStepV2 p (stackStateV2 (f :: caller :: rest) cm m) =
      .step (stackStateV2 ({
        caller with blockIdx := t, stmtIdx := 0, locals := locals2
      } :: rest) cm m2) :=
  evalStepV2_return_caller hBody hBB hStmt hEnd hT
    (evalReturnToCallerV2_callVia_refPartialEq_ok hClean hRetTy hRetSlot hDealloc
      hRefs hDisj hRetDst hRetTgt hCB hCBB hTerm hDstTy hCallerLen hDstEmp hWr hNoDyn)

/-- Return from a non-ZST `.callVia (.boxClone pointee)` callee frame into its
caller, encoding and storing `retVal` into the box allocated in `dst`. -/
theorem evalReturnToCallerV2_callVia_boxClone_ok {p : Program}
    {body callerBody : Body} {bb callerBb : BasicBlock}
    {f caller : FrameState} {rest : List FrameState}
    {m m1 m2 : MemoryState} {cm : CallerMemory} {retTy pointee : MirTy}
    {retVal : Val} {dst : Place} {t : BasicBlockId} {lay : LayoutData}
    {pB : PtrVal} {aid : AllocId} {bytes : List AllocByte} {c : DefId}
    {as : List Operand} {d : Place} {tt : Option BasicBlockId}
    {uu : UnwindAction}
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? f.locals 0 =
      some (.immediate (some retVal)))
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1)
    (hRefs : refsValidInMem m1 retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m1 retTy retVal) = true)
    (hRetDst : f.retDst? = some dst)
    (hRetTgt : f.retTarget? = some t)
    (hCB : activeFrameBody p caller = some callerBody)
    (hCBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hTerm : callerBb.terminator = .callVia (.boxClone pointee) c as d tt uu)
    (hIdx : (!Nat.beq caller.stmtIdx callerBb.statements.length ||
      !dst.projection.isEmpty || !checkValV2 retVal pointee) = false)
    (hSlot : Trusted.MirSemantics.getElem? caller.locals dst.localId =
      some (.immediate (some (.boxPtr pB none))))
    (hLay : layoutOfTyV2 pointee = some lay)
    (hSz : Nat.beq lay.size 0 = false)
    (hAid : pB.allocId = some aid)
    (hEnc : encodeValV2 profileV2TargetEndian pointee retVal = .ok bytes)
    (hWr : writeBytes m1 ⟨aid, pB.offsetBytes.toNat⟩ lay.alignLog2 bytes =
      .ok m2)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalReturnToCallerV2 p body bb f caller rest m cm =
      .step (stackStateV2 ({ caller with blockIdx := t, stmtIdx := 0 } :: rest)
        cm m2) := by
  rw [evalReturnToCallerV2_boxClone_step hClean hRetTy hRetSlot hDealloc hRefs
    hDisj hRetDst hRetTgt hCB hCBB hTerm hNoDyn]
  unfold storeBoxCloneResultV2
  rw [ite_bool_false hIdx]
  dsimp only
  rw [hSlot]
  dsimp only
  rw [hLay]
  dsimp only
  rw [ite_bool_false hSz, hAid, hEnc]
  dsimp only
  rw [hWr]

/-- Return from a ZST `.callVia (.boxClone pointee)` callee frame into its
caller. -/
theorem evalReturnToCallerV2_callVia_boxClone_zst_ok {p : Program}
    {body callerBody : Body} {bb callerBb : BasicBlock}
    {f caller : FrameState} {rest : List FrameState} {m m1 : MemoryState}
    {cm : CallerMemory} {retTy pointee : MirTy} {retVal : Val} {dst : Place}
    {t : BasicBlockId} {lay : LayoutData} {pB : PtrVal} {c : DefId}
    {as : List Operand} {d : Place} {tt : Option BasicBlockId}
    {uu : UnwindAction}
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? f.locals 0 =
      some (.immediate (some retVal)))
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1)
    (hRefs : refsValidInMem m1 retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m1 retTy retVal) = true)
    (hRetDst : f.retDst? = some dst)
    (hRetTgt : f.retTarget? = some t)
    (hCB : activeFrameBody p caller = some callerBody)
    (hCBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hTerm : callerBb.terminator = .callVia (.boxClone pointee) c as d tt uu)
    (hIdx : (!Nat.beq caller.stmtIdx callerBb.statements.length ||
      !dst.projection.isEmpty || !checkValV2 retVal pointee) = false)
    (hSlot : Trusted.MirSemantics.getElem? caller.locals dst.localId =
      some (.immediate (some (.boxPtr pB none))))
    (hLay : layoutOfTyV2 pointee = some lay)
    (hSz : Nat.beq lay.size 0 = true)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalReturnToCallerV2 p body bb f caller rest m cm =
      .step (stackStateV2 ({ caller with blockIdx := t, stmtIdx := 0 } :: rest)
        cm m1) := by
  rw [evalReturnToCallerV2_boxClone_step hClean hRetTy hRetSlot hDealloc hRefs
    hDisj hRetDst hRetTgt hCB hCBB hTerm hNoDyn]
  unfold storeBoxCloneResultV2
  rw [ite_bool_false hIdx]
  dsimp only
  rw [hSlot]
  dsimp only
  rw [hLay]
  dsimp only
  rw [ite_bool_true hSz]

/-- Single small step returning from a non-ZST `.callVia (.boxClone pointee)`
callee frame into its caller. -/
theorem evalStepV2_return_callVia_boxClone_ok {p : Program}
    {body callerBody : Body} {bb callerBb : BasicBlock}
    {f caller : FrameState} {rest : List FrameState}
    {m m1 m2 : MemoryState} {cm : CallerMemory} {retTy pointee : MirTy}
    {retVal : Val} {dst : Place} {t : BasicBlockId} {lay : LayoutData}
    {pB : PtrVal} {aid : AllocId} {bytes : List AllocByte} {c : DefId}
    {as : List Operand} {d : Place} {tt : Option BasicBlockId}
    {uu : UnwindAction}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hEnd : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .return_)
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? f.locals 0 =
      some (.immediate (some retVal)))
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1)
    (hRefs : refsValidInMem m1 retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m1 retTy retVal) = true)
    (hRetDst : f.retDst? = some dst)
    (hRetTgt : f.retTarget? = some t)
    (hCB : activeFrameBody p caller = some callerBody)
    (hCBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hTerm : callerBb.terminator = .callVia (.boxClone pointee) c as d tt uu)
    (hIdx : (!Nat.beq caller.stmtIdx callerBb.statements.length ||
      !dst.projection.isEmpty || !checkValV2 retVal pointee) = false)
    (hSlot : Trusted.MirSemantics.getElem? caller.locals dst.localId =
      some (.immediate (some (.boxPtr pB none))))
    (hLay : layoutOfTyV2 pointee = some lay)
    (hSz : Nat.beq lay.size 0 = false)
    (hAid : pB.allocId = some aid)
    (hEnc : encodeValV2 profileV2TargetEndian pointee retVal = .ok bytes)
    (hWr : writeBytes m1 ⟨aid, pB.offsetBytes.toNat⟩ lay.alignLog2 bytes =
      .ok m2)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalStepV2 p (stackStateV2 (f :: caller :: rest) cm m) =
      .step (stackStateV2 ({ caller with blockIdx := t, stmtIdx := 0 } :: rest)
        cm m2) :=
  evalStepV2_return_caller hBody hBB hStmt hEnd hT
    (evalReturnToCallerV2_callVia_boxClone_ok hClean hRetTy hRetSlot hDealloc
      hRefs hDisj hRetDst hRetTgt hCB hCBB hTerm hIdx hSlot hLay hSz hAid hEnc
      hWr hNoDyn)

/-- Single small step returning from a ZST `.callVia (.boxClone pointee)`
callee frame into its caller. -/
theorem evalStepV2_return_callVia_boxClone_zst_ok {p : Program}
    {body callerBody : Body} {bb callerBb : BasicBlock}
    {f caller : FrameState} {rest : List FrameState} {m m1 : MemoryState}
    {cm : CallerMemory} {retTy pointee : MirTy} {retVal : Val} {dst : Place}
    {t : BasicBlockId} {lay : LayoutData} {pB : PtrVal} {c : DefId}
    {as : List Operand} {d : Place} {tt : Option BasicBlockId}
    {uu : UnwindAction}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hEnd : Nat.beq f.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .return_)
    (hClean : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? f.locals 0 =
      some (.immediate (some retVal)))
    (hDealloc : deallocateFrameLocalsV2 m f.locals = .ok m1)
    (hRefs : refsValidInMem m1 retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m1 retTy retVal) = true)
    (hRetDst : f.retDst? = some dst)
    (hRetTgt : f.retTarget? = some t)
    (hCB : activeFrameBody p caller = some callerBody)
    (hCBB : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.blockIdx = some callerBb)
    (hTerm : callerBb.terminator = .callVia (.boxClone pointee) c as d tt uu)
    (hIdx : (!Nat.beq caller.stmtIdx callerBb.statements.length ||
      !dst.projection.isEmpty || !checkValV2 retVal pointee) = false)
    (hSlot : Trusted.MirSemantics.getElem? caller.locals dst.localId =
      some (.immediate (some (.boxPtr pB none))))
    (hLay : layoutOfTyV2 pointee = some lay)
    (hSz : Nat.beq lay.size 0 = true)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalStepV2 p (stackStateV2 (f :: caller :: rest) cm m) =
      .step (stackStateV2 ({ caller with blockIdx := t, stmtIdx := 0 } :: rest)
        cm m1) :=
  evalStepV2_return_caller hBody hBB hStmt hEnd hT
    (evalReturnToCallerV2_callVia_boxClone_zst_ok hClean hRetTy hRetSlot hDealloc
      hRefs hDisj hRetDst hRetTgt hCB hCBB hTerm hIdx hSlot hLay hSz hNoDyn)

/-! ## Runs -/

/-- `post` holds on the outcome reached from `s` after finitely many steps,
none of which faults. -/
abbrev RunsV2 (p : Program) (post : TerminalOut → Prop)
    (s : State) : Prop :=
  ∃ fuel, execOutcomeStateV2 p post (fun _ => False) fuel s

theorem runsV2_step {p : Program} {s s' : State} {post : TerminalOut → Prop}
    (hStep : evalStepV2 p s = .step s') (hRest : RunsV2 p post s') :
    RunsV2 p post s :=
  let ⟨fuel, h⟩ := hRest
  ⟨fuel + 1, execOutcomeStateV2_step hStep h⟩

theorem runsV2_done {p : Program} {s : State} {out : TerminalOut}
    {post : TerminalOut → Prop}
    (hDone : evalStepV2 p s = .done out) (hPost : post out) :
    RunsV2 p post s :=
  ⟨1, execOutcomeStateV2_done hDone hPost⟩

/-- Package a run from the entry state as an `execProgV2` statement. -/
theorem execProgV2_of_runsV2 {p : Program} {q : Query} {s₀ : State}
    {post : TerminalOut → Prop} (hInit : initStateV2 p q = .ok s₀)
    (hRuns : RunsV2 p post s₀) : ∃ fuel, execProgV2 p fuel q post :=
  let ⟨fuel, h⟩ := hRuns
  ⟨fuel, by unfold execProgV2; rw [hInit]; exact h⟩

/-- Zero or more deterministic `evalStepV2` transitions from `s` to `s'`. -/
inductive RunsToV2 (p : Program) : State → State → Prop where
  | refl (s : State) : RunsToV2 p s s
  | step {s s' s'' : State}
      (hStep : evalStepV2 p s = .step s')
      (hRest : RunsToV2 p s' s'') : RunsToV2 p s s''

theorem runsToV2_trans {p : Program} {s1 s2 s3 : State}
    (h1 : RunsToV2 p s1 s2) (h2 : RunsToV2 p s2 s3) :
    RunsToV2 p s1 s3 := by
  induction h1 with
  | refl _ => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem runsToV2_runsV2 {p : Program} {s1 s2 : State}
    {post : TerminalOut → Prop} (h1 : RunsToV2 p s1 s2)
    (h2 : RunsV2 p post s2) : RunsV2 p post s1 := by
  induction h1 with
  | refl _ => exact h2
  | step h _ ih => exact runsV2_step h (ih h2)

/-- Derive `WellFormedV2` from an entry state and any `RunsV2` derivation. -/
theorem wellFormedV2_of_runsV2 {p : Program} {q : Query} {s₀ : State}
    {post : TerminalOut → Prop} (hInit : initStateV2 p q = .ok s₀)
    (hRuns : RunsV2 p post s₀) : WellFormedV2 p q := by
  let ⟨_, hExec⟩ := hRuns
  refine ⟨⟨s₀, hInit, fun s _ => ⟨0, validChoiceV2_zero p s⟩⟩, fun k hFault => ?_⟩
  unfold ReachesResultV2 at hFault
  rw [hInit] at hFault
  let ⟨s, hReach, hSt⟩ := hFault
  let ⟨fuel', hE⟩ := execOutcomeStateV2_of_reaches hExec hReach (fun h => h)
  cases fuel' with
  | zero => exact False.elim hE
  | succ f' =>
    change (match evalStepV2 p s with
      | .step st' => execOutcomeStateV2 p post (fun _ => False) f' st'
      | .done out => post out
      | .fault _ => False) at hE
    have hNe : evalStepV2 p s ≠ .fault .unsupported := by
      intro hU; rw [hU] at hE; exact hE
    have hEval' : evalStepV2 p s = .fault k :=
      (stepV2_eq_of_evalStepV2_ne_unsupported hNe hSt).symm
    rw [hEval'] at hE
    exact hE

/-- Derive both `WellFormedV2` and exact `BehaviorV2` directly from an entry
state and a `RunsV2` derivation. -/
theorem wellFormed_and_behaviorV2_of_runsV2 {p : Program} {q : Query}
    {s₀ : State} {out : TerminalOut} (hInit : initStateV2 p q = .ok s₀)
    (hRuns : RunsV2 p (fun o => o = out) s₀) :
    WellFormedV2 p q ∧ BehaviorV2 p q out := by
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, _⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hBeh⟩

/-- A program whose entry state runs deterministically to `out` has no other
terminal behavior. -/
theorem behaviorV2_eq_of_runsV2 {p : Program} {q : Query} {s₀ : State}
    {out o : TerminalOut} (hInit : initStateV2 p q = .ok s₀)
    (hRuns : RunsV2 p (fun o' => o' = out) s₀)
    (hBeh : BehaviorV2 p q o) : o = out := by
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨_, _, _, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact (hPost (fun o' => o' = out) rfl).2 o hBeh

end Anneal.MirWp

end
