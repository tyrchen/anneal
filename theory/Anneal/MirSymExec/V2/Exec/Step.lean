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
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp
public import Anneal.MirWp.V2Memory
public import Anneal.MirSymExec.V2.BinTreeLocals
public import Anneal.MirSymExec.V2.MemLaws
public import Anneal.MirSymExec.V2.Values
public import Anneal.MirSymExec.V2.Exec.AstHelpers
public import Anneal.MirSymExec.V2.Exec.OpsAndCoreCalls
public import Anneal.MirSymExec.V2.Exec.Eval
public import Anneal.MirSymExec.V2.Exec.CopyHazard

public section

/-!
# Stage A Step & Symbolic Tree Builder (`Anneal.MirSymExec.V2.Exec.Step`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `AST_REC`,
`{propext}`-only) statement stepper (`symStepStmtWithTreesV2`), terminator
stepper (`symStepTermWithTreesV2`), and recursive symbolic execution tree
builders (`symExecTreeV2WithTrees`, `symExecTreeV2`, `symExecFromCutStepV2`).
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp Anneal.SccSharding

/-- Step a single Profile v2 statement symbolically using pre-built `BinTree`
body types (`0` `._unsafe_rec`, `0` `_sparseCasesOn`). -/
@[expose] noncomputable def symStepStmtWithTreesV2 (localsT : BinTree MirTy)
    (f : SymFrameV2) (stmt : StatementKind) :
    Except SymErrV2 (SymFrameV2 × List SymObligationV2) :=
  match stmt with
  | .nop => .ok ({ f with stmtIdx := f.stmtIdx + 1 }, [])
  | .storageLive lid =>
    match binTreeGet? localsT lid with
    | none => .error (.invalidLocal lid)
    | some ty =>
      match binTreeGet? f.locals lid with
      | none => .error (.invalidLocal lid)
      | some _ =>
        match binTreeSet? f.locals lid (.uninit ty) with
        | some locals1 =>
          .ok ({ f with stmtIdx := f.stmtIdx + 1, locals := locals1 }, [])
        | none => .error (.invalidLocal lid)
  | .storageDead lid =>
    if Nat.beq lid 0 then
      .error (.invalidLocal lid)
    else
      match binTreeGet? f.locals lid with
      | some _ =>
        match binTreeSet? f.locals lid .dead with
        | some locals1 =>
          .ok ({ f with stmtIdx := f.stmtIdx + 1, locals := locals1 }, [])
        | none => .error (.invalidLocal lid)
      | none => .error (.invalidLocal lid)
  | .assign dst rv =>
    match dst.projection with
    | [] =>
      let lid := dst.localId
      match binTreeGet? f.locals lid with
      | none => .error (.invalidLocal lid)
      | some dstSlot =>
        match binTreeGet? localsT lid with
        | none => .error (.invalidLocal lid)
        | some dstTy =>
          if !isImmediateSlot dstSlot ||
              !symAssignHazardSafe localsT f.locals lid dstTy rv then
            .error (.unsupportedStmt stmt)
          else
            match symEvalRvalueWithTreesV2 localsT f.locals f.mem dstTy rv with
            | none => .error (.unsupportedStmt stmt)
            | some (sv, locals1, rvObs) =>
              match binTreeGet? locals1 lid with
              | some slot =>
                if isImmediateSlot slot then
                  match binTreeSet? locals1 lid (.val sv) with
                  | some locals2 =>
                    .ok ({ f with stmtIdx := f.stmtIdx + 1, locals := locals2 },
                      appendObs rvObs [SymObligationV2.checkVal sv dstTy])
                  | none => .error (.invalidLocal lid)
                else .error (.invalidLocal lid)
              | none => .error (.invalidLocal lid)
    | hd :: _ =>
      match hd with
      | .deref =>
        match binTreeGet? localsT dst.localId with
        | none => .error (.unsupportedStmt stmt)
        | some baseTy =>
          match binTreeGet? f.locals dst.localId with
          | some (.val _) =>
            match asPtrOrRefTy? baseTy with
            | none => .error (.unsupportedStmt stmt)
            | some (_, ptrMut, _) =>
              if !Mutability.beq ptrMut .mut then
                .error (.unsupportedStmt stmt)
              else
                match symResolveDerefPlaceV2 localsT f.locals f.mem dst with
                | none => .error (.unsupportedStmt stmt)
                | some (ptrSv, dstPtTy, isSliceElem, ptrObs) =>
                  if isSliceElem then
                    match layoutOfTyV2 dstPtTy with
                    | none => .error (.unsupportedStmt stmt)
                    | some elemLay =>
                      if Nat.beq elemLay.size 0 then
                        .error (.unsupportedStmt stmt)
                      else
                        match symDerefAssignHazardObs localsT f.locals f.mem
                            ptrSv dstPtTy rv with
                        | none => .error (.unsupportedStmt stmt)
                        | some hazObs =>
                          match symEvalRvalueWithTreesV2 localsT f.locals f.mem
                              dstPtTy rv with
                          | none => .error (.unsupportedStmt stmt)
                          | some (sv, locals1, rvObs) =>
                            let nextMem := SymMemV2.store f.mem ptrSv dstPtTy sv
                            let writeOb := SymObligationV2.writable f.mem ptrSv dstPtTy sv
                            .ok ({ f with
                                stmtIdx := f.stmtIdx + 1
                                locals := locals1
                                mem := nextMem },
                              appendObs ptrObs (appendObs hazObs
                                (appendObs rvObs [writeOb])))
                  else
                    match symDerefAssignHazardObs localsT f.locals f.mem
                        ptrSv dstPtTy rv with
                    | none => .error (.unsupportedStmt stmt)
                    | some hazObs =>
                      match symEvalRvalueWithTreesV2 localsT f.locals f.mem
                          dstPtTy rv with
                      | none => .error (.unsupportedStmt stmt)
                      | some (sv, locals1, rvObs) =>
                        let nextMem := SymMemV2.store f.mem ptrSv dstPtTy sv
                        let writeOb := SymObligationV2.writable f.mem ptrSv dstPtTy sv
                        .ok ({ f with
                            stmtIdx := f.stmtIdx + 1
                            locals := locals1
                            mem := nextMem },
                          appendObs ptrObs (appendObs hazObs
                            (appendObs rvObs [writeOb])))
          | none | some .dead | some (.uninit _) | some (.partialTuple _) =>
            .error (.unsupportedStmt stmt)
      | .field _ _ => .error (.unsupportedStmt stmt)
      | .constantIndex _ _ _ => .error (.unsupportedStmt stmt)
      | .subslice _ _ _ => .error (.unsupportedStmt stmt)
      | .downcast _ => .error (.unsupportedStmt stmt)
      | .index _ => .error (.unsupportedStmt stmt)
      | .unsupported => .error (.unsupportedStmt stmt)
  | .placeMention _ => .error (.unsupportedStmt stmt)
  | .intrinsicAssume _ => .error (.unsupportedStmt stmt)
  | .intrinsicCopyNonoverlapping _ _ _ _ => .error (.unsupportedStmt stmt)
  | .unsupported => .error (.unsupportedStmt stmt)

/-- Validate statically that every branch case constant in an integer
`SwitchTargets` fits cleanly inside `IntWidth` `w`. -/
@[expose] noncomputable def switchCaseBitsValid (w : IntWidth) :
    List (BitVec 128 × BasicBlockId) → Bool
  | [] => true
  | (caseBits, _) :: rest =>
    (truncateBits w caseBits == caseBits) && switchCaseBitsValid w rest

/-- Execute a list of switch branch targets symbolically at fuel `fuel`,
producing a `SymSwitchBranchesV2` AST node. -/
@[expose] noncomputable def symExecSwitchBranchesV2
    (execRec : SymFrameV2 → List SymObligationV2 → Except SymErrV2 SymTreeV2)
    (f : SymFrameV2) (slots1 : BinTree SymSlotV2) (otherwise : BasicBlockId) :
    List (BitVec 128 × BasicBlockId) → Except SymErrV2 SymSwitchBranchesV2
  | [] =>
    match execRec ⟨f.defId, otherwise, 0, slots1, f.mem⟩ [] with
    | .ok tOther => .ok (.nil tOther)
    | .error e => .error e
  | (caseBits, tgt) :: rest =>
    match execRec ⟨f.defId, tgt, 0, slots1, f.mem⟩ [] with
    | .error e => .error e
    | .ok tr =>
      match symExecSwitchBranchesV2 execRec f slots1 otherwise rest with
      | .error e => .error e
      | .ok trRest => .ok (.cons caseBits tr trRest)

/-- Execute a single Profile v2 terminator starting from frame `f` (`bypassCut`
is handled by the caller `symExecTreeV2WithTrees`). -/
@[expose] noncomputable def symStepTermWithTreesV2 (body : Body)
    (localsT : BinTree MirTy) (_blocksT : BinTree BasicBlock)
    (cuts : SymCutConfigV2) (bb : BasicBlock) (f : SymFrameV2)
    (accObs : List SymObligationV2)
    (execNext : SymFrameV2 → List SymObligationV2 → Except SymErrV2 SymTreeV2) :
    Except SymErrV2 SymTreeV2 :=
  match bb.terminator with
  | .goto target =>
    execNext { f with blockIdx := target, stmtIdx := 0 } accObs
  | .return_ =>
    if bb.cleanup then
      .error .cleanupReturn
    else
      match binTreeGet? localsT 0 with
      | none => .error (.invalidLocal 0)
      | some retTy =>
        if !refsTrackedByValidV2 retTy || tyHasDynV2 retTy then
          .error (.invalidLocal 0)
        else
          match binTreeGet? f.locals 0 with
          | none => .error (.invalidLocal 0)
          | some sl =>
            match sl with
            | .val retSv => .ok (.ret retTy retSv accObs f.mem)
            | .dead => .error (.invalidLocal 0)
            | .uninit _ => .error (.invalidLocal 0)
            | .partialTuple _ => .error (.invalidLocal 0)
  | .switchInt discr targets =>
    match symEvalOperandWithTreesV2 localsT f.locals f.mem discr with
    | none => .error (.unsupportedTerm bb.terminator)
    | some (dTy, discrSv, slots1, opObs) =>
      if isBoolTy dTy then
        match evalBoolSwitchBranches false targets.otherwise targets.branches with
        | .error _ => .error (.unsupportedTerm bb.terminator)
        | .ok tgtF =>
          match evalBoolSwitchBranches true targets.otherwise targets.branches with
          | .error _ => .error (.unsupportedTerm bb.terminator)
          | .ok tgtT =>
            let fF : SymFrameV2 := ⟨f.defId, tgtF, 0, slots1, f.mem⟩
            let fT : SymFrameV2 := ⟨f.defId, tgtT, 0, slots1, f.mem⟩
            match execNext fF [] with
            | .error e => .error e
            | .ok tF =>
              match execNext fT [] with
              | .error e => .error e
              | .ok tT =>
                .ok (.splitBool discrSv (appendObs accObs opObs) tF tT)
      else
        match asIntTy? dTy with
        | none => .error (.unsupportedTerm bb.terminator)
        | some (w, s) =>
          if !switchCaseBitsValid w targets.branches then
            .error (.unsupportedTerm bb.terminator)
          else
            match symExecSwitchBranchesV2 execNext f slots1 targets.otherwise
                targets.branches with
            | .error e => .error e
            | .ok branchesTree =>
              -- No `.checkVal discrSv (.int w s)` obligation:
              -- `SymTreeHoldsV2` at `.splitInt` already requires `discrSv` to
              -- evaluate to a well-formed scalar of width `w` and signedness
              -- `s`.
              .ok (.splitInt w s discrSv (appendObs accObs opObs)
                branchesTree)
  | .assert cond expected _ target _ =>
    match symEvalOperandWithTreesV2 localsT f.locals f.mem cond with
    | none => .error (.unsupportedTerm bb.terminator)
    | some (cTy, condSv, slots1, opObs) =>
      if isBoolTy cTy then
        let fNext : SymFrameV2 := ⟨f.defId, target, 0, slots1, f.mem⟩
        match execNext fNext [] with
        | .ok tNext =>
          .ok (.assertGuard condSv expected (appendObs accObs opObs) tNext)
        | .error e => .error e
      else .error (.unsupportedTerm bb.terminator)
  | .call callee args dst optTgt _ =>
    match dst.projection with
    | _ :: _ => .error (.unsupportedTerm bb.terminator)
    | [] =>
      match optTgt with
      | none => .error (.unsupportedTerm bb.terminator)
      | some target =>
        if natElem callee cuts.cutCalls then
          match symEvalOperandsWithTreesV2 localsT f.mem f.locals args with
          | some (typedArgs, _, argsObs) =>
            .ok (.cutCall callee (typedArgs.map Prod.snd)
              dst.localId target f (appendObs accObs argsObs))
          | none => .error (.unsupportedTerm bb.terminator)
        else .error (.unsupportedTerm bb.terminator)
  | .coreCall op args dst optTgt uw =>
    match dst.projection with
    | _ :: _ => .error (.unsupportedTerm (.coreCall op args dst optTgt uw))
    | [] =>
      match optTgt with
      | none => .error (.unsupportedTerm (.coreCall op args dst optTgt uw))
      | some target =>
        match binTreeGet? localsT dst.localId with
        | none => .error (.invalidLocal dst.localId)
        | some dstTy =>
          match symEvalOperandsWithTreesV2 localsT f.mem f.locals args with
          | none => .error (.unsupportedTerm (.coreCall op args dst optTgt uw))
          | some (typedArgs, slots1, argsObs) =>
            match binTreeGet? slots1 dst.localId with
            | none => .error (.invalidLocal dst.localId)
            | some dstSl =>
              if !isImmediateSlot dstSl then
                .error (.invalidLocal dst.localId)
              else
                match symEvalCoreCallV2 f.mem op typedArgs dstTy with
                | none => .error (.unsupportedTerm (.coreCall op args dst optTgt uw))
                | some (resSv, callObs) =>
                  match binTreeSet? slots1 dst.localId (.val resSv) with
                  | none => .error (.invalidLocal dst.localId)
                  | some slots2 =>
                    execNext ⟨f.defId, target, 0, slots2, f.mem⟩
                      (appendObs accObs
                        (appendObs argsObs
                          (appendObs callObs [.checkVal resSv dstTy])))
  | .sysrootCall op args dst optTgt uw =>
    match dst.projection with
    | _ :: _ => .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
    | [] =>
      match optTgt with
      | none => .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
      | some target =>
        if !callTargetAdmitted body bb (sysrootNumBody op) args dst
            (some target) uw then
          .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
        else
          let expectedTy : MirTy := .int op.width op.signed
          match binTreeGet? localsT dst.localId with
          | none => .error (.invalidLocal dst.localId)
          | some dstTy =>
            if !symMirTyEq dstTy expectedTy then
              .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
            else
              match symEvalOperandsWithTreesV2 localsT f.mem f.locals args with
              | none =>
                .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
              | some (typedArgs, slots1, argsObs) =>
                match typedArgs with
                | [] =>
                  .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
                | p1 :: tail1 =>
                  match tail1 with
                  | [] =>
                    .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
                  | p2 :: tail2 =>
                    match tail2 with
                    | _ :: _ =>
                      .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
                    | [] =>
                      let (t1, sv1) := p1
                      let (t2, sv2) := p2
                      if !symMirTyEq t1 expectedTy || !symMirTyEq t2 expectedTy then
                        .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
                      else
                        match binTreeGet? slots1 dst.localId with
                        | none => .error (.invalidLocal dst.localId)
                        | some dstSl =>
                          if !isImmediateSlot dstSl then
                            .error (.invalidLocal dst.localId)
                          else
                            let resSv : SymValV2 :=
                              .binOp (sysrootNumBinOp op.kind) sv1 sv2
                            match binTreeSet? slots1 dst.localId (.val resSv) with
                            | none => .error (.invalidLocal dst.localId)
                            | some slots2 =>
                              execNext ⟨f.defId, target, 0, slots2, f.mem⟩
                                (appendObs accObs
                                  (appendObs argsObs [.checkVal resSv expectedTy]))
  | .unreachable => .error (.unsupportedTerm .unreachable)
  | .unwindResume => .error (.unsupportedTerm .unwindResume)
  | .callNe eqC args dst tgt uw =>
    .error (.unsupportedTerm (.callNe eqC args dst tgt uw))
  | .callVia via c args dst tgt uw =>
    .error (.unsupportedTerm (.callVia via c args dst tgt uw))
  | .vtableCall tid slot args dst tgt uw =>
    .error (.unsupportedTerm (.vtableCall tid slot args dst tgt uw))
  | .drop p tgt uw => .error (.unsupportedTerm (.drop p tgt uw))
  | .unsupported => .error (.unsupportedTerm .unsupported)

/-- Core recursive `SymTreeV2` executor with pre-indexed `BinTree` locals &
basic blocks and an optional `bypassCut` flag for stepping out of cutpoints. -/
@[expose] noncomputable def symExecTreeV2WithTrees (body : Body)
    (localsT : BinTree MirTy) (blocksT : BinTree BasicBlock)
    (cuts : SymCutConfigV2) :
    Bool → Nat → SymFrameV2 → List SymObligationV2 →
      Except SymErrV2 SymTreeV2
  | _, 0, _, _ => .error .outOfFuel
  | bypassCut, fuel + 1, f, accObs =>
    if !bypassCut && isCutSiteV2 cuts f.blockIdx f.stmtIdx then
      .ok (.cutBlock f.blockIdx f accObs)
    else
      match binTreeGet? blocksT f.blockIdx with
      | none => .error (.missingBlock f.blockIdx)
      | some bb =>
        match symGetElem? bb.statements f.stmtIdx with
        | some stmt =>
          match symStepStmtWithTreesV2 localsT f stmt with
          | .error e => .error e
          | .ok (f', stepObs) =>
            symExecTreeV2WithTrees body localsT blocksT cuts false fuel f'
              (appendObs accObs stepObs)
        | none =>
          if !Nat.beq f.stmtIdx bb.statements.length then
            .error (.missingBlock f.blockIdx)
          else
            symStepTermWithTreesV2 body localsT blocksT cuts bb f accObs
              (symExecTreeV2WithTrees body localsT blocksT cuts false fuel)

/-- Execute a Profile v2 body symbolically from frame `f` up to `fuel` steps,
building a first-order `SymTreeV2` with modular cutpoints (`0` `._unsafe_rec`).
-/
@[expose] noncomputable def symExecTreeV2 (body : Body) (cuts : SymCutConfigV2)
    (fuel : Nat) (f : SymFrameV2) (accObs : List SymObligationV2) :
    Except SymErrV2 SymTreeV2 :=
  symExecTreeV2WithTrees body (binTreeOfList body.locals)
    (binTreeOfList body.basicBlocks) cuts false fuel f accObs

/-- Step out of a modular cutpoint `f` (`bypassCut = true` on step 0) and then
run `symExecTreeV2` up to `fuel` additional steps until reaching the next
cutpoint or return. Designed for per-iteration `Anneal.LoopInvV2` proofs. -/
@[expose] noncomputable def symExecFromCutStepV2 (body : Body)
    (cuts : SymCutConfigV2) (fuel : Nat) (f : SymFrameV2)
    (accObs : List SymObligationV2) : Except SymErrV2 SymTreeV2 :=
  symExecTreeV2WithTrees body (binTreeOfList body.locals)
    (binTreeOfList body.basicBlocks) cuts true (fuel + 1) f accObs

end Anneal.MirSymExec.V2

end
