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
public import Init.Data.BitVec.BasicAux
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp
public import Anneal.MirWp.V2ReturnMem
public import Anneal.MirWp.V2StepShield
public import Anneal.MirWp.ProofErgonomics

public section

namespace Anneal.Stdlib

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

/-!
# Zero-TCB Verified Stdlib MIR Models (`Anneal.Stdlib.Common`)

Shared Pass-1 proof infrastructure for Tier-1 hand-written Profile v2 MIR
models of pure-Rust `core` helpers, executed directly under Anneal's Profile v2
MIR interpreter without adding trusted `CoreCallOp` axioms.

Note: these modules prove operational contracts for hand-written, by-value MIR
models (`anneal::stdlib_model::*`). Connecting these lemmas automatically to
captured sysroot `core` MIR (`&self` ABIs and concrete `rustc` lowering) is not
yet implemented; `tests/cargo-anneal/tests/suite/stdlib_core_canary.rs`
separately exercises end-to-end `--stdlib-crate core` capture and verification
on verbatim sysroot `core::str::validations::utf8_is_cont_byte`.
-/

/-- Canonical single-body Profile v2 `Program` wrapping a stdlib helper body
`b` with explicit panic configuration `(ps, hlph)`. -/
@[expose] noncomputable def stdlibProgWith (b : Body) (ps : PanicStrategy)
    (hlph : Bool) : Program :=
  { pointerWidthBits := 64
    mirProfileVersion := 2
    scope := .crate
    bodies := [b]
    entryDefId := 0
    panicStrategy := ps
    hasLocalPanicHandler := hlph }

/-- Canonical single-body Profile v2 `Program` wrapping a pure stdlib helper
body `b`. -/
@[expose] noncomputable def stdlibProg (b : Body) : Program :=
  stdlibProgWith b .unwind true

/-- Canonical single-body Profile v2 `Program` wrapping a stdlib helper body
`b` under `--panic abort` (`panicStrategy := .abort`,
`hasLocalPanicHandler := false`). -/
@[expose] noncomputable def stdlibAbortProg (b : Body) : Program :=
  stdlibProgWith b .abort false

/-- Canonical single-frame Profile v2 state for `stdlibProgWith b ps hlph` at
block `blk`, statement `stmt`, with locals `locs` and unchanged caller memory
`cm`. -/
@[expose] noncomputable def stdlibState (cm : CallerMemory) (blk stmt : Nat)
    (locs : List LocalSlot) : State :=
  { frames := [{ defId := 0, blockIdx := blk, stmtIdx := stmt, locals := locs }]
    callerMem := cm
    mem := entryMemoryWithCaller cm }

/-- Full operational contract bundle for a memory-preserving stdlib helper
under panic configuration `(ps, hlph)`. -/
@[expose] def StdlibResultWithV2 (b : Body) (ps : PanicStrategy)
    (hlph : Bool) (q : Query) (retVal : Val) : Prop :=
  WellFormedV2 (stdlibProgWith b ps hlph) q ∧
    BehaviorV2 (stdlibProgWith b ps hlph) q (.returned ⟨retVal, q.callerMem⟩) ∧
    ¬ DivergesV2 (stdlibProgWith b ps hlph) q

/-- Full operational contract bundle for a memory-preserving stdlib helper:
`WellFormedV2`, `BehaviorV2` returning `(retVal, q.callerMem)`, and
termination (`¬ DivergesV2`). -/
@[expose] def PureStdlibResultV2 (b : Body) (q : Query) (retVal : Val) : Prop :=
  WellFormedV2 (stdlibProg b) q ∧
    BehaviorV2 (stdlibProg b) q (.returned ⟨retVal, q.callerMem⟩) ∧
    ¬ DivergesV2 (stdlibProg b) q

/-- Full operational contract bundle for a memory-preserving stdlib helper
returning cleanly under `--panic abort` (`stdlibAbortProg`). -/
@[expose] def PureStdlibAbortResultV2 (b : Body) (q : Query)
    (retVal : Val) : Prop :=
  WellFormedV2 (stdlibAbortProg b) q ∧
    BehaviorV2 (stdlibAbortProg b) q (.returned ⟨retVal, q.callerMem⟩) ∧
    ¬ DivergesV2 (stdlibAbortProg b) q

/-- Full operational contract bundle for a panicking stdlib helper under
`--panic abort`: `WellFormedV2`, `BehaviorV2` aborting with unchanged
`q.callerMem`, and termination (`¬ DivergesV2`). -/
@[expose] def PureStdlibAbortV2 (b : Body) (q : Query) : Prop :=
  WellFormedV2 (stdlibAbortProg b) q ∧
    BehaviorV2 (stdlibAbortProg b) q (.aborted q.callerMem) ∧
    ¬ DivergesV2 (stdlibAbortProg b) q

/-- Integer widths supported across our unsigned scalar stdlib models
(`u32`, `u64`, `usize`). -/
@[expose] def isStdlibUintWidth : IntWidth → Bool
  | .i8 => false
  | .i16 => false
  | .i32 => true
  | .i64 => true
  | .i128 => false
  | .isize => true

/-- Exact modulus `2^(w.bitWidth)` for integer width `w`, reusing
`Anneal.MirWp.intWidthModulus`. -/
abbrev uintMod : IntWidth → Nat := intWidthModulus

/-- `uintMod w ≤ 2^128` for every `IntWidth`. -/
abbrev uintMod_le_pow128 : ∀ w : IntWidth, uintMod w ≤ Nat.pow 2 128 :=
  intWidthModulus_le_pow_128

/-- `0 < uintMod w` for every `IntWidth`. -/
abbrev uintMod_pos : ∀ w : IntWidth, 0 < uintMod w :=
  intWidth_modulus_pos

/-- Maximum unsigned value `2^(w.bitWidth) - 1` for integer width `w`. -/
@[expose] noncomputable def uintMax (w : IntWidth) : Nat :=
  uintMod w - 1

/-- Construct a canonical unsigned `ScalarVal` at width `w` from `n : Nat`. -/
@[expose] noncomputable def mkUint (w : IntWidth) (n : Nat) : ScalarVal :=
  ⟨w, false, truncateBits w (BitVec.ofNat 128 n)⟩

/-- Unsigned `ScalarVal` decoded as a `Nat` (`(truncateBits w sv.bits).toNat`).
-/
@[expose] noncomputable def uintVal (sv : ScalarVal) : Nat :=
  (truncateBits sv.width sv.bits).toNat

private theorem stdlib_bv_ofNat_toNat {w : Nat} (a : BitVec w) :
    BitVec.ofNat w a.toNat = a := by
  apply bitVec_eq_of_toNat_eq
  exact Nat.mod_eq_of_lt (bv_toNat_lt a)

/-- For any `w : IntWidth` and `n : Nat`,
`(truncateBits w (BitVec.ofNat 128 n)).toNat = Nat.mod n (uintMod w)`. -/
theorem truncateBits_ofNat_toNat (w : IntWidth) (n : Nat) :
    (truncateBits w (BitVec.ofNat 128 n)).toNat = Nat.mod n (uintMod w) := by
  rw [toNat_truncateBits]
  exact nat_mod_mod_of_dvd (intWidthModulus_dvd_pow_128 w)

/-- Unsigned `ScalarVal` has `uintVal sv < uintMod sv.width`. -/
theorem uintVal_lt_uintMod (sv : ScalarVal) : uintVal sv < uintMod sv.width := by
  unfold uintVal
  rw [toNat_truncateBits]
  exact nat_mod_lt _ (uintMod_pos sv.width)

/-- `uintVal (mkUint w n) = Nat.mod n (uintMod w)`. -/
theorem uintVal_mkUint (w : IntWidth) (n : Nat) :
    uintVal (mkUint w n) = Nat.mod n (uintMod w) := by
  unfold uintVal mkUint
  dsimp only
  rw [truncateBits_idem, truncateBits_ofNat_toNat]

/-- `decodeScalar` of an unsigned `ScalarVal` is `Int.ofNat (uintVal sv)`. -/
theorem stdlib_decodeScalar_eq_uintVal {sv : ScalarVal}
    (hU : sv.signed = false) :
    decodeScalar sv = Int.ofNat (uintVal sv) := by
  unfold decodeScalar uintVal
  rw [hU]
  rfl

/-- `mkUint w (uintVal sv) = sv` when `sv` is a well-formed unsigned scalar
of width `w`. -/
theorem mkUint_uintVal_eq {w : IntWidth} {sv : ScalarVal}
    (hW : sv.width = w) (hS : sv.signed = false) (hWf : sv.wf = true) :
    mkUint w (uintVal sv) = sv := by
  cases sv with
  | mk sw ss sb =>
    dsimp only at hW hS hWf
    subst hW
    subst hS
    unfold ScalarVal.wf at hWf
    have hTrunc : truncateBits sw sb = sb := eq_of_beq hWf
    unfold mkUint uintVal
    dsimp only
    rw [hTrunc, stdlib_bv_ofNat_toNat, hTrunc]

/-- `ScalarVal` with `checkVal (.scalar sv) (.int w false) = true` has
`sv.width = w`, `sv.signed = false`, and `sv.wf = true`. -/
theorem checkVal_uint_elim {sv : ScalarVal} {w : IntWidth}
    (h : checkVal (.scalar sv) (.int w false) = true) :
    sv.width = w ∧ sv.signed = false ∧ sv.wf = true := by
  let ⟨bits, hEq, hTrunc⟩ := checkVal_int_iff.mp h
  injection hEq with hSv
  subst hSv
  refine ⟨rfl, rfl, ?_⟩
  unfold ScalarVal.wf
  dsimp only
  rw [hTrunc]
  exact beq_self_eq_true _

/-- `IntWidth.beq` is reflexive. -/
theorem stdlib_intWidth_beq_refl (w : IntWidth) : IntWidth.beq w w = true := by
  cases w <;> rfl

/-- `MirTy.beq` on `.int w s` is reflexive. -/
theorem mirTy_int_beq_refl (w : IntWidth) (s : Bool) :
    MirTy.beq (.int w s) (.int w s) = true := by
  unfold MirTy.beq
  rw [stdlib_intWidth_beq_refl w]
  cases s <;> rfl

/-- `truncateBits` on `BitVec.ofNat 128 n` when `n < uintMod w` equals
`BitVec.ofNat 128 n`. -/
theorem stdlib_truncateBits_ofNat_of_lt {w : IntWidth} {n : Nat}
    (h : n < uintMod w) :
    truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  apply truncateBits_of_toNat_lt
  have h128 : n < Nat.pow 2 128 := Nat.lt_of_lt_of_le h (uintMod_le_pow128 w)
  change Nat.mod n (Nat.pow 2 128) < intWidthModulus w
  rw [nat_mod_eq_of_lt h128]
  exact h

/-- `checkValV2` on an unsigned integer type equals `checkVal`. -/
theorem checkValV2_int_is_scalar {v : Val} {w : IntWidth}
    (h : checkValV2 v (.int w false) = true) :
    ∃ sv : ScalarVal,
      v = .scalar sv ∧ checkVal (.scalar sv) (.int w false) = true := by
  cases v with
  | scalar sv => exact ⟨sv, rfl, h⟩
  | boxPtr _ o =>
    cases o <;> (unfold checkValV2 at h; cases h)
  | optionVal o =>
    cases o <;> (unfold checkValV2 at h; cases h)
  | ptr _ | slicePtr _ _ | vec _ _ _
  | rangeTo _ | rangeFrom _ | range _ _
  | bool _ | char _ | ordering _ | unit | enumVal _ _
  | adtVal _ _ | tuple _ | array _ | bytes _ | dynPtr _ _ | dynMeta _ =>
    unfold checkValV2 at h
    cases h

/-- `mkUint w n` always satisfies
`checkValV2 (.scalar (mkUint w n)) (.int w false) = true`. -/
theorem checkValV2_mkUint (w : IntWidth) (n : Nat) :
    checkValV2 (.scalar (mkUint w n)) (.int w false) = true := by
  change checkVal (.scalar (mkUint w n)) (.int w false) = true
  exact checkVal_int_iff.mpr
    ⟨truncateBits w (BitVec.ofNat 128 n), rfl, truncateBits_idem w _⟩

/-- `1 : isize` (the `Option::Some` / `Result::Err` discriminant) satisfies
`checkValV2` without triggering unary `whnf` on `2^64`. -/
theorem checkValV2_isize_one :
    checkValV2 (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)
      (.int .isize true) = true := by
  change checkVal (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)
    (.int .isize true) = true
  have h1Lt : (1 : Nat) < uintMod .isize := by
    change 1 < Nat.pow 2 64
    exact Nat.le_of_ble_eq_true rfl
  exact checkVal_int_iff.mpr
    ⟨BitVec.ofNat 128 1, rfl, stdlib_truncateBits_ofNat_of_lt h1Lt⟩

/-- `evalSwitchBranches` on `1 : isize` matching branch `(1, t)` reduces
without triggering unary `whnf` on `2^64`. -/
theorem evalSwitchBranches_isize_one (t otherwise : BasicBlockId) :
    evalSwitchBranches .isize (BitVec.ofNat 128 1) otherwise [(1, t)] = .ok t := by
  unfold evalSwitchBranches
  have h1Lt : (1 : Nat) < uintMod .isize := by
    change 1 < Nat.pow 2 64
    exact Nat.le_of_ble_eq_true rfl
  have hTr : truncateBits .isize (BitVec.ofNat 128 1) = BitVec.ofNat 128 1 :=
    stdlib_truncateBits_ofNat_of_lt h1Lt
  change (if (truncateBits .isize (BitVec.ofNat 128 1) ==
      truncateBits .isize (BitVec.ofNat 128 1)) = true then Except.ok t
    else Except.ok otherwise) = Except.ok t
  rw [hTr, beq_self_eq_true]
  rfl

/-- `evalSwitchBranches` on `1 : isize` missing branch `(0, t)` takes
`otherwise` without triggering unary `whnf` on `2^64` or `2^128`. -/
theorem evalSwitchBranches_isize_one_ne_zero (t otherwise : BasicBlockId) :
    evalSwitchBranches .isize (BitVec.ofNat 128 1) otherwise [(0, t)] =
      .ok otherwise := by
  unfold evalSwitchBranches
  have h1Lt : (1 : Nat) < uintMod .isize := by
    change 1 < Nat.pow 2 64
    exact Nat.le_of_ble_eq_true rfl
  have h0Lt : (0 : Nat) < uintMod .isize := by
    change 0 < Nat.pow 2 64
    exact Nat.le_of_ble_eq_true rfl
  have hTr1 : truncateBits .isize (BitVec.ofNat 128 1) = BitVec.ofNat 128 1 :=
    stdlib_truncateBits_ofNat_of_lt h1Lt
  have hTr0 : truncateBits .isize (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 :=
    stdlib_truncateBits_ofNat_of_lt h0Lt
  have hNe : (BitVec.ofNat 128 1 == BitVec.ofNat 128 0) = false := by
    cases h : (BitVec.ofNat 128 1 == BitVec.ofNat 128 0) with
    | false => rfl
    | true =>
      have hEq : BitVec.ofNat 128 1 = BitVec.ofNat 128 0 := eq_of_beq h
      have hNat : (BitVec.ofNat 128 1).toNat = (BitVec.ofNat 128 0).toNat :=
        congrArg BitVec.toNat hEq
      have h1_128 : (1 : Nat) < Nat.pow 2 128 := Nat.le_of_ble_eq_true rfl
      have h0_128 : (0 : Nat) < Nat.pow 2 128 := Nat.le_of_ble_eq_true rfl
      change Nat.mod 1 (Nat.pow 2 128) = Nat.mod 0 (Nat.pow 2 128) at hNat
      rw [nat_mod_eq_of_lt h1_128, nat_mod_eq_of_lt h0_128] at hNat
      cases hNat
  change (if (truncateBits .isize (BitVec.ofNat 128 1) ==
      truncateBits .isize (BitVec.ofNat 128 0)) = true then Except.ok t
    else Except.ok otherwise) = Except.ok otherwise
  rw [hTr1, hTr0, hNe]
  rfl

/-- Lift `initStateV2` + `RunsV2` into `StdlibResultWithV2` without exposing
concrete execution fuel literals during elaboration. -/
theorem stdlibResultWithV2_of_runs {b : Body} {ps : PanicStrategy}
    {hlph : Bool} {q : Query} {ret : Val} {s₀ : State}
    (hInit : initStateV2 (stdlibProgWith b ps hlph) q = .ok s₀)
    (hRuns : RunsV2 (stdlibProgWith b ps hlph)
      (fun o => o = .returned ⟨ret, q.callerMem⟩) s₀) :
    StdlibResultWithV2 b ps hlph q ret :=
  let ⟨fuel, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨post, term, _out, beh, eq⟩ :=
    wellFormed_and_spec_of_execV2 (stdlibProgWith b ps hlph) q fuel
      (fun o => o = .returned ⟨ret, q.callerMem⟩) hExec
  ⟨post.1, eq ▸ beh, term⟩

/-- Lift `initStateV2` + `RunsV2` into `PureStdlibResultV2` without exposing
concrete execution fuel literals during elaboration. -/
theorem pureStdlibResultV2_of_runs {b : Body} {q : Query} {ret : Val}
    {s₀ : State}
    (hInit : initStateV2 (stdlibProg b) q = .ok s₀)
    (hRuns : RunsV2 (stdlibProg b)
      (fun o => o = .returned ⟨ret, q.callerMem⟩) s₀) :
    PureStdlibResultV2 b q ret :=
  stdlibResultWithV2_of_runs hInit hRuns

/-- Lift `initStateV2` + `RunsV2` into `PureStdlibAbortV2` without exposing
concrete execution fuel literals during elaboration. -/
theorem pureStdlibAbortV2_of_runs {b : Body} {q : Query} {s₀ : State}
    (hInit : initStateV2 (stdlibAbortProg b) q = .ok s₀)
    (hRuns : RunsV2 (stdlibAbortProg b)
      (fun o => o = .aborted q.callerMem) s₀) :
    PureStdlibAbortV2 b q :=
  let ⟨fuel, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨post, term, _out, beh, eq⟩ :=
    wellFormed_and_spec_of_execV2 (stdlibAbortProg b) q fuel
      (fun o => o = .aborted q.callerMem) hExec
  ⟨post.1, eq ▸ beh, term⟩

/-- Shielded `initStateV2` lemma for single-body stdlib helpers under any panic
configuration `(ps, hlph)` without raw-pointer parameters. -/
theorem stdlib_init_ok {body : Body} {ps : PanicStrategy} {hlph : Bool}
    {args : List Val} {cm : CallerMemory} {locs : List LocalSlot}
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
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false)
    (hNotExt : body.isExternal = false)
    (hInitLocs : initLocalsLoop body args 0 body.locals = locs)
    (hNoDyn : tyListHasDynV2 ((body.locals.drop 1).take body.argumentCount) =
      false := by rfl)
    (hVt : ((stdlibProgWith body ps hlph).vtables.isEmpty &&
      body.vtables.isEmpty) ||
      vtableDescListBeq body.vtables (stdlibProgWith body ps hlph).vtables =
      true := by rfl) :
    initStateV2 (stdlibProgWith body ps hlph)
        { args := args, callerMem := cm } =
      .ok (stdlibState cm 0 0 locs) := by
  have h := initStateV2_ok_of (p := stdlibProgWith body ps hlph)
    (q := { args := args, callerMem := cm }) (body := body)
    rfl rfl hCM rfl hNonEmpty hArgLt hSto hDiscr hCast hAct hLocs
    hArgs hRefs hDisj hNotExt hNoDyn hVt
  unfold entryMemoryForArgsV2 at h
  rw [hNoRaw, hInitLocs] at h
  exact h

/-- Shielded `return` transition for `stdlibProgWith body ps hlph` on unchanged
caller memory `cm`. -/
theorem stdlib_return_ok {body : Body} {ps : PanicStrategy} {hlph : Bool}
    {bb : BasicBlock} {b i : Nat} {l : List LocalSlot}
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
    (hValid : refsValidInMem (entryMemoryWithCaller cm) retTy retVal = true)
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) retTy retVal) = true)
    (hNoRaw : tyHasRawPtrV2 retTy = false)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalStepV2 (stdlibProgWith body ps hlph) (stdlibState cm b i l) =
      .done (.returned ⟨retVal, cm⟩) :=
  evalStepV2_return_entry_ok hCM (p := stdlibProgWith body ps hlph)
    (body := body) rfl hBB hStmt hEnd hTerm hCleanup hRetTy hRetSlot
    hStay hValid hDisj hNoRaw hNoDyn

/-- Shielded local assignment transition for `stdlibProgWith body ps hlph` on
unchanged caller memory `cm`. -/
theorem stdlib_assign_local_ok {body : Body} {ps : PanicStrategy} {hlph : Bool}
    {bb : BasicBlock} {b i : Nat} {l l1 l2 : List LocalSlot}
    {cm : CallerMemory} {lid : LocalId} {rv : Rvalue} {ty : MirTy} {v : Val}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.assign ⟨lid, []⟩ rv))
    (hTy : placeStaticTyV2 body.locals ⟨lid, []⟩ = some ty)
    (hRv : evalRvalueV2 body.locals l (entryMemoryWithCaller cm) ty rv =
      .ok (v, l1, entryMemoryWithCaller cm))
    (hW : writePlaceDestV2 l1 (entryMemoryWithCaller cm) (.local lid) ty v =
      .ok (l2, entryMemoryWithCaller cm))
    (hHaz : checkAssignCopyHazardV2 body.locals l (entryMemoryWithCaller cm)
      (.local lid) ty rv = .ok ())
    (hVt : body.vtables = [] := by rfl) :
    evalStepV2 (stdlibProgWith body ps hlph) (stdlibState cm b i l) =
      .step (stdlibState cm b (i + 1) l2) :=
  evalStepV2_assign_local (p := stdlibProgWith body ps hlph) (body := body) rfl
    hBB hStmt hTy (hVt ▸ hRv) hW hHaz

/-- Shielded boolean `.switchInt` transition for `stdlibProgWith body ps hlph`
on unchanged caller memory `cm`. -/
theorem stdlib_switchInt_bool_ok {body : Body} {ps : PanicStrategy}
    {hlph : Bool} {bb : BasicBlock} {bIdx i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {discr : Operand} {targets : SwitchTargets} {b : Bool}
    {target : BasicBlockId}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks bIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr targets)
    (hDiscr : evalPrimitiveOperandV2 body.locals l (entryMemoryWithCaller cm)
      discr = .ok (.bool b, l1, entryMemoryWithCaller cm))
    (hBranch : evalBoolSwitchBranches b targets.otherwise targets.branches =
      .ok target) :
    evalStepV2 (stdlibProgWith body ps hlph) (stdlibState cm bIdx i l) =
      .step (stdlibState cm target 0 l1) :=
  evalStepV2_switchInt_bool (p := stdlibProgWith body ps hlph) (body := body) rfl
    hBB hStmt hLen hTerm hDiscr hBranch

/-- Shielded scalar `.switchInt` transition for `stdlibProgWith body ps hlph`
on unchanged caller memory `cm`. -/
theorem stdlib_switchInt_scalar_ok {body : Body} {ps : PanicStrategy}
    {hlph : Bool} {bb : BasicBlock} {bIdx i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {discr : Operand} {targets : SwitchTargets}
    {sv : ScalarVal} {target : BasicBlockId}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks bIdx = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr targets)
    (hDiscr : evalPrimitiveOperandV2 body.locals l (entryMemoryWithCaller cm)
      discr = .ok (.scalar sv, l1, entryMemoryWithCaller cm))
    (hBranch : evalSwitchBranches sv.width sv.bits targets.otherwise
      targets.branches = .ok target) :
    evalStepV2 (stdlibProgWith body ps hlph) (stdlibState cm bIdx i l) =
      .step (stdlibState cm target 0 l1) :=
  evalStepV2_switchInt_scalar (p := stdlibProgWith body ps hlph) (body := body)
    rfl hBB hStmt hLen hTerm hDiscr hBranch

/-- Shielded diverging `.coreCall .panicAbort` transition with a valid UTF-8
`&'static str` `.rodataRef` message under `stdlibAbortProg body`. -/
theorem stdlibAbort_panicAbort_rodata_ok {body : Body} {bb : BasicBlock}
    {b i : Nat} {l : List LocalSlot} {cm : CallerMemory}
    {bytes : List RodataByte} {align off len : Nat}
    {dst : Place} {uw : UnwindAction} {slot : LocalSlot}
    (hCM : validCallerMemory cm = true)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall .panicAbort
      [.constant ⟨.ref .shared .str, .rodataRef bytes align off (some len)⟩]
      dst none uw)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some .never)
    (hSlot : Trusted.MirSemantics.getElem? l dst.localId = some slot)
    (hNotDead : (match slot with
      | .immediate _ | .indirect _ => true
      | .dead | .partialTuple _ | .movedEnumDiscr _ => false) = true)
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
    evalStepV2 (stdlibAbortProg body) (stdlibState cm b i l) =
      .done (.aborted cm) :=
  evalStepV2_coreCall_panicAbort_rodata_entry_ok
    (p := stdlibAbortProg body) (body := body) (callers := []) hCM rfl
    hBB hStmt hLen hTerm hEmp hDstTy hSlot
    (by cases slot <;> exact hNotDead) rfl rfl
    (by cases uw <;> exact hUw)
    hHdr hLenLt hTot hInB hInit hUtf8

private theorem stdlib_evalOperandToSlotV2_copy_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {lid : Nat} {ty : MirTy} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSupp : isSupportedV2LocalTy ty = true) :
    evalOperandToSlotV2 bodyLocals locals mem (.copy ⟨lid, []⟩) =
      .ok (ty, some v, locals, mem) := by
  unfold evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  have hNotSupp : (!isSupportedV2LocalTy ty) = false := by rw [hSupp]; rfl
  rw [hNotSupp]
  rfl

/-- Primitive operand evaluation of `Operand.copy ⟨lid, []⟩` on an immediate
initialized local slot. -/
theorem stdlib_evalPrimitiveOperandV2_copy_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {lid : Nat} {ty : MirTy} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSupp : isSupportedV2LocalTy ty = true)
    (hPrim : isPrimitiveReadableTy ty = true) :
    evalPrimitiveOperandV2 bodyLocals locals mem (.copy ⟨lid, []⟩) =
      .ok (v, locals, mem) := by
  unfold evalPrimitiveOperandV2
  rw [stdlib_evalOperandToSlotV2_copy_local hTy hSlot hSupp]
  dsimp only
  have hNotPrim : (!isPrimitiveReadableTy ty) = false := by rw [hPrim]; rfl
  rw [hNotPrim]
  rfl

/-- Stage-1 evaluation of `Operand.copy ⟨lid, [.field idx fTy]⟩` on an
immediate initialized local slot. -/
theorem stdlib_evalOperandToSlotV2_copy_field {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {lid idx : Nat} {baseTy fTy : MirTy} {baseVal fv : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some baseTy)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some baseVal)))
    (hProj : projectValFieldV2 baseTy baseVal [.field idx fTy] =
      .ok (fTy, fv)) :
    evalOperandToSlotV2 bodyLocals locals mem
        (.copy ⟨lid, [.field idx fTy]⟩) =
      .ok (fTy, some fv, locals, mem) := by
  unfold evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only [resolveIndexProjsV2, consResolvedProjV2]
  rw [hProj]
  rfl

/-- Primitive operand evaluation of `Operand.copy ⟨lid, [.field idx fTy]⟩` on
an immediate initialized local slot. -/
theorem stdlib_evalPrimitiveOperandV2_copy_field {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {lid idx : Nat} {baseTy fTy : MirTy} {baseVal fv : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some baseTy)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some baseVal)))
    (hProj : projectValFieldV2 baseTy baseVal [.field idx fTy] =
      .ok (fTy, fv))
    (hPrim : isPrimitiveReadableTy fTy = true) :
    evalPrimitiveOperandV2 bodyLocals locals mem
        (.copy ⟨lid, [.field idx fTy]⟩) =
      .ok (fv, locals, mem) := by
  unfold evalPrimitiveOperandV2
  rw [stdlib_evalOperandToSlotV2_copy_field hTy hSlot hProj]
  dsimp only
  have hNotPrim : (!isPrimitiveReadableTy fTy) = false := by rw [hPrim]; rfl
  rw [hNotPrim]
  rfl

/-- First-field projection on a 2-element tuple value. -/
theorem stdlib_projectValFieldV2_tuple2_fst {t0 t1 : MirTy} {v0 v1 : Val}
    (hEq : MirTy.beq t0 t0 = true) :
    projectValFieldV2 (.tuple [t0, t1]) (.tuple [v0, v1]) [.field 0 t0] =
      .ok (t0, v0) := by
  have hOne : projectOneElemV2 (.tuple [t0, t1]) (.tuple [v0, v1]) (.field 0 t0) =
      (if (!MirTy.beq t0 t0) = true then Except.error FaultKind.unsupported
       else Except.ok (t0, v0)) := rfl
  have hNot : (!MirTy.beq t0 t0) = false := by rw [hEq]; rfl
  unfold projectValFieldV2
  rw [hOne, hNot, ite_false_of (fun hc => by cases hc)]
  rfl

/-- Tuple-2 validity check decomposition for `checkValV2`. -/
theorem checkValV2_tuple2 {v1 v2 : Val} {t1 t2 : MirTy}
    (h1 : checkValV2 v1 t1 = true) (h2 : checkValV2 v2 t2 = true) :
    checkValV2 (.tuple [v1, v2]) (.tuple [t1, t2]) = true := by
  change checkValV2 v1 t1 && (checkValV2 v2 t2 && true) = true
  rw [h1, h2]
  rfl

/-- `Option::Some` validity check decomposition for `checkValV2`. -/
theorem checkValV2_option_some {v : Val} {t : MirTy}
    (h : checkValV2 v t = true) :
    checkValV2 (.optionVal (some v)) (.option t) = true := by
  change checkValV2 v t = true
  exact h

/-- Shielded local write transition (`writePlaceDestV2`) for an immediate
slot. -/
theorem stdlib_writePlaceDestV2_local_imm {l l1 : List LocalSlot}
    {mem : MemoryState} {lid : Nat} {dstTy : MirTy} {val : Val}
    {old : Option Val}
    (hChk : checkValV2 val dstTy = true)
    (hGet : Trusted.MirSemantics.getElem? l lid = some (.immediate old))
    (hSet : setElem? l lid (.immediate (some val)) = some l1) :
    writePlaceDestV2 l mem (.local lid) dstTy val = .ok (l1, mem) := by
  unfold writePlaceDestV2
  have hNotChk : (!checkValV2 val dstTy) = false := by rw [hChk]; rfl
  rw [hNotChk, ite_false_of (fun hc => by cases hc)]
  dsimp only
  rw [hGet]
  dsimp only
  rw [hSet]

/-- Evaluate `Rvalue.use opnd` given an initialized operand and matching
types. -/
theorem stdlib_evalRvalueV2_use_ok {bodyLocals : List MirTy}
    {locals locals1 : List LocalSlot} {mem mem1 : MemoryState}
    {dstTy srcTy : MirTy} {opnd : Operand} {v : Val}
    (hOp : evalOperandToSlotV2 bodyLocals locals mem opnd =
      .ok (srcTy, some v, locals1, mem1))
    (hTyEq : MirTy.beq srcTy dstTy = true) :
    evalRvalueV2 bodyLocals locals mem dstTy (.use opnd) =
      .ok (v, locals1, mem1) := by
  unfold evalRvalueV2
  dsimp only
  rw [hOp]
  dsimp only
  have hNot : (!MirTy.beq srcTy dstTy) = false := by rw [hTyEq]; rfl
  rw [hNot]
  rfl

/-- Evaluate `Rvalue.aggregateOption 1 innerTy (some opnd)`. -/
theorem stdlib_evalRvalueV2_aggregateOption_some_ok
    {bodyLocals : List MirTy} {locals locals1 : List LocalSlot}
    {mem mem1 : MemoryState} {dstTy innerTy pTy : MirTy}
    {opnd : Operand} {v : Val}
    (hDst : MirTy.beq dstTy (.option innerTy) = true)
    (hOp : evalOperandToSlotV2 bodyLocals locals mem opnd =
      .ok (pTy, some v, locals1, mem1))
    (hPTy : MirTy.beq pTy innerTy = true)
    (hChk : checkValV2 v innerTy = true) :
    evalRvalueV2 bodyLocals locals mem dstTy
        (.aggregateOption 1 innerTy (some opnd)) =
      .ok (.optionVal (some v), locals1, mem1) := by
  have hAgg : evalRvalueV2 bodyLocals locals mem dstTy
      (.aggregateOption 1 innerTy (some opnd)) =
      (if (!MirTy.beq dstTy (.option innerTy)) = true then
        Except.error FaultKind.unsupported
       else match evalOperandToSlotV2 bodyLocals locals mem opnd with
         | Except.error k => Except.error k
         | Except.ok (pTy, some pVal, locals1, mem1) =>
           if (!MirTy.beq pTy innerTy || !checkValV2 pVal innerTy) = true then
             Except.error FaultKind.unsupported
           else Except.ok (Val.optionVal (some pVal), locals1, mem1)
         | Except.ok (_, none, _, _) => Except.error FaultKind.undefined) := rfl
  have hNotDst : (!MirTy.beq dstTy (.option innerTy)) = false := by
    rw [hDst]; rfl
  have hBad : (!MirTy.beq pTy innerTy || !checkValV2 v innerTy) = false := by
    rw [hPTy, hChk]; rfl
  rw [hAgg, hNotDst, ite_false_of (fun hc => by cases hc), hOp]
  dsimp only
  rw [hBad]
  rfl

/-- Evaluate `Rvalue.aggregateOption 0 innerTy none`. -/
theorem stdlib_evalRvalueV2_aggregateOption_none_ok
    {bodyLocals : List MirTy} {locals : List LocalSlot}
    {mem : MemoryState} {dstTy innerTy : MirTy}
    (hDst : MirTy.beq dstTy (.option innerTy) = true) :
    evalRvalueV2 bodyLocals locals mem dstTy
        (.aggregateOption 0 innerTy none) =
      .ok (.optionVal none, locals, mem) := by
  unfold evalRvalueV2
  dsimp only
  have hNotDst : (!MirTy.beq dstTy (.option innerTy)) = false := by
    rw [hDst]; rfl
  rw [hNotDst]
  rfl

/-- Evaluate `Rvalue.binaryOp op lhs rhs` (`op ≠ .offset`) via evaluated
primitive operands and `evalBinOp`. -/
theorem stdlib_evalRvalueV2_binaryOp_ok {bodyLocals : List MirTy}
    {locals locals1 locals2 : List LocalSlot} {mem mem1 mem2 : MemoryState}
    {dstTy : MirTy} {op : BinOp} {lhs rhs : Operand} {lv rv res : Val}
    (hNotOffset : op ≠ .offset)
    (hL : evalPrimitiveOperandV2 bodyLocals locals mem lhs =
      .ok (lv, locals1, mem1))
    (hR : evalPrimitiveOperandV2 bodyLocals locals1 mem1 rhs =
      .ok (rv, locals2, mem2))
    (hOp : evalBinOp op lv rv = .ok res) :
    evalRvalueV2 bodyLocals locals mem dstTy (.binaryOp op lhs rhs) =
      .ok (res, locals2, mem2) := by
  cases op <;> (first
    | exact False.elim (hNotOffset rfl)
    | (unfold evalRvalueV2; dsimp only; rw [hL]; dsimp only; rw [hR];
       dsimp only; rw [hOp]))

theorem tyHasDynV2_false_of_isSizedNoRefV2Ty :
    ∀ (ty : MirTy), isSizedNoRefV2Ty ty = true → tyHasDynV2 ty = false
  | .option inner, h => by
    unfold isSizedNoRefV2Ty at h
    have hIn : isSizedNoRefV2Ty inner = true := by
      cases h1 : isSizedNoRefV2Ty inner with
      | true => rfl
      | false => rw [h1] at h; cases h
    exact tyHasDynV2_false_of_isSizedNoRefV2Ty inner hIn
  | .bool, _ | .int _ _, _ | .nonZero _ _, _ | .float _, _ | .simd _ _ _, _ | .char, _
  | .ordering, _ | .unit, _ | .never, _ | .enum _, _ => rfl
  | .tuple _, h | .array _ _, h | .vec _, h | .box _, h | .ref _ _, h
  | .rawPtr _ _, h | .slice _, h | .unsupported, h | .str, h
  | .rangeTo _, h | .rangeFrom _, h | .range _, h | .struct_ _ _, h
  | .recAdt _ _, h | .recSelf _, h | .adtEnum _ _, h
  | .dynTrait _, h | .dynMetadata _, h | .fmtFormatter, h => by cases h

end Anneal.Stdlib

end
