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
import Trusted.MirSemantics
import Captured
import Spec
import Expected
import Anneal.MirWp
import Anneal.MirWp.V2Memory

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Profile v2 Return Memory -/

/-- `Rvalue.ref` of a shared borrow passes the `&mut`-through-downcast
refusal of `evalRefRvalueV2`. -/
private theorem ite_shared_mut_guard {α : Sort _} (P : Bool) (a b : α) :
    (if (Mutability.beq .shared .mut && P) = true then a else b) = b :=
  rfl

private theorem rm2_natNotElem_false_of_mem {x : Nat} {xs : List Nat}
    (h : x ∈ xs) : natNotElem x xs = false := by
  induction h with
  | head _ =>
    unfold natNotElem
    rw [Nat.beq_refl]
    rfl
  | tail _ _ ih =>
    unfold natNotElem
    rw [ih, Bool.and_false]

private theorem rm2_mem_allocIdsOf {a : Allocation} {l : List Allocation}
    (h : a ∈ l) : a.allocId ∈ allocIdsOf l := by
  induction h with
  | head _ => unfold allocIdsOf; exact .head _
  | tail _ _ ih => unfold allocIdsOf; exact .tail _ ih

private theorem rm2_calleeLive_nil_of_sub {ids f : List AllocId} :
    ∀ {l : List Allocation}, (∀ a, a ∈ l → a.allocId ∈ ids) →
      calleeLiveAllocations ids f l = []
  | [], _ => rfl
  | a :: _, h => by
    unfold calleeLiveAllocations
    rw [rm2_natNotElem_false_of_mem (h a (.head _)), Bool.and_false,
      Bool.false_and]
    exact rm2_calleeLive_nil_of_sub (fun b hb => h b (.tail _ hb))

/-- If the call created no allocation outside the caller's ids, the Profile v2
return memory is exactly the updated caller memory. -/
private theorem rm2_extractReturnMemoryV2_eq {cm : CallerMemory}
    {mem : MemoryState} (locals : List LocalSlot)
    (h : ∀ a, a ∈ mem.allocations → a.allocId ∈ allocIdsOf cm.allocations) :
    extractReturnMemoryV2 cm mem locals = extractCallerMemory cm mem := by
  unfold extractReturnMemoryV2
  rw [rm2_calleeLive_nil_of_sub h, List.append_nil]

private theorem rm2_extractReturnMemoryV2_entry (cm : CallerMemory)
    (locals : List LocalSlot) :
    extractReturnMemoryV2 cm (entryMemoryWithCaller cm) locals =
      extractCallerMemory cm (entryMemoryWithCaller cm) :=
  rm2_extractReturnMemoryV2_eq locals (fun _ ha => rm2_mem_allocIdsOf ha)

/-! ## Profile v2 Decoder Unfolding -/

private theorem dv2_int (e : TargetEndian) (w : IntWidth) (s : Bool)
    (bs : List AllocByte) :
    decodeValV2 e (.int w s) bs = decodeVal e (.int w s) bs := rfl

private theorem dv2_array (e : TargetEndian) (elem : MirTy) (len : Nat)
    (bs : List AllocByte) :
    decodeValV2 e (.array elem len) bs =
      (match layoutOfTyV2 elem with
       | none => .error .unsupported
       | some elemLay =>
         if !Nat.beq bs.length (len * elemLay.size) then
           .error .unsupported
         else
           match decodeFixedChunks elemLay.size (decodeValV2 e elem) len bs with
           | .error k => .error k
           | .ok none => .ok none
           | .ok (some vs) => .ok (some (.array vs))) := rfl

private theorem dv2_struct (e : TargetEndian) (l : StructLayout) (fs : List MirTy)
    (bs : List AllocByte) :
    decodeValV2 e (.struct_ l fs) bs =
      (match layoutOfTyV2 (.struct_ l fs) with
       | none => .error .unsupported
       | some lay =>
         if !Nat.beq bs.length lay.size then
           .error .unsupported
         else
           match decodeStructFieldsV2 e bs l.fieldOffsets fs with
           | .error k => .error k
           | .ok none => .ok none
           | .ok (some vs) => .ok (some (.tuple vs))) := rfl

private theorem dsf_nil (e : TargetEndian) (bs : List AllocByte) :
    decodeStructFieldsV2 e bs [] [] = .ok (some []) := rfl

private theorem dsf_cons (e : TargetEndian) (bs : List AllocByte) (off : Nat)
    (offs : List Nat) (ty : MirTy) (tys : List MirTy) :
    decodeStructFieldsV2 e bs (off :: offs) (ty :: tys) =
      (match layoutOfTyV2 ty with
       | none => .error .unsupported
       | some fl =>
         match decodeValV2 e ty ((bs.drop off).take fl.size),
             decodeStructFieldsV2 e bs offs tys with
         | .error k, _ => .error k
         | _, .error k => .error k
         | .ok none, _ => .ok none
         | _, .ok none => .ok none
         | .ok (some v), .ok (some vs) => .ok (some (v :: vs))) := rfl

/-! ## Profile v2 Layout Unfolding -/

private theorem lv2_int (w : IntWidth) (s : Bool) :
    layoutOfTyV2 (.int w s) = some (intLayout w) := rfl

private theorem lv2_struct (l : StructLayout) (fs : List MirTy) :
    layoutOfTyV2 (.struct_ l fs) = layoutOfArrayV2 (.struct_ l fs) := rfl

private theorem lv2_array (e : MirTy) (n : Nat) :
    layoutOfTyV2 (.array e n) =
      (match layoutOfArrayV2 e with
       | none => none
       | some elemLay => some ⟨n * elemLay.size, elemLay.alignLog2⟩) := rfl

/-! ## Arithmetic, BitVec, and CallerMemory Helpers -/

theorem lt_of_blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

theorem le_of_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

theorem execOutcomeStateV2_step {p : Program} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop} {fuel : Nat} {s s' : State}
    (hStep : evalStepV2 p s = .step s')
    (hNext : execOutcomeStateV2 p onDone onFault fuel s') :
    execOutcomeStateV2 p onDone onFault (fuel + 1) s := by
  change (match evalStepV2 p s with
    | .step st' => execOutcomeStateV2 p onDone onFault fuel st'
    | .done out => onDone out
    | .fault k => onFault k)
  rw [hStep]
  exact hNext

theorem execOutcomeStateV2_done {p : Program} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop} {fuel : Nat} {s : State} {out : TerminalOut}
    (hStep : evalStepV2 p s = .done out)
    (hDone : onDone out) :
    execOutcomeStateV2 p onDone onFault (fuel + 1) s := by
  change (match evalStepV2 p s with
    | .step st' => execOutcomeStateV2 p onDone onFault fuel st'
    | .done out => onDone out
    | .fault k => onFault k)
  rw [hStep]
  exact hDone

theorem natNotElem_cons_ne {x y : Nat} {ys : List Nat} :
    natNotElem x (y :: ys) = true → x ≠ y ∧ natNotElem x ys = true := by
  intro h
  unfold natNotElem at h
  cases hEq : Nat.beq x y with
  | true =>
    rw [hEq] at h
    cases h
  | false =>
    rw [hEq] at h
    exact ⟨(fun hxy => by subst hxy; rw [Nat.beq_refl] at hEq; cases hEq), h⟩

theorem findAllocation_append_of_not_in_prefix
    (pref : List Allocation) (a : Allocation) (suff : List Allocation)
    (hDisj : natNotElem a.allocId (pref.map Allocation.allocId) = true) :
    findAllocation a.allocId (pref ++ a :: suff) = some a := by
  induction pref with
  | nil =>
    change (if Nat.beq a.allocId a.allocId then some a else findAllocation a.allocId suff) = some a
    rw [Nat.beq_refl]
    rfl
  | cons x xs ih =>
    have hCons : natNotElem a.allocId (x.allocId :: xs.map Allocation.allocId) = true := hDisj
    let ⟨hNe, hRest⟩ := natNotElem_cons_ne hCons
    change (if Nat.beq x.allocId a.allocId then some x
      else findAllocation a.allocId (xs ++ a :: suff)) = some a
    have hFlip : Nat.beq x.allocId a.allocId = false := by
      cases hB : Nat.beq x.allocId a.allocId with
      | false => rfl
      | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hB).symm)
    rw [hFlip]
    exact ih hRest

theorem natNotElem_iff_not_mem (x : Nat) :
    ∀ xs : List Nat, natNotElem x xs = true ↔ ∀ y, y ∈ xs → x ≠ y
  | [] => ⟨(fun _ _ hy => by cases hy), (fun _ => rfl)⟩
  | y :: ys =>
    ⟨(fun h z hz => by
      let ⟨hNe, hRest⟩ := natNotElem_cons_ne h
      cases hz with
      | head _ => exact hNe
      | tail _ hIn => exact (natNotElem_iff_not_mem x ys).mp hRest z hIn),
     (fun h => by
      have hNe : x ≠ y := h y (.head _)
      have hRest : natNotElem x ys = true :=
        (natNotElem_iff_not_mem x ys).mpr (fun z hz => h z (.tail _ hz))
      unfold natNotElem
      have hFalse : Nat.beq x y = false := by
        cases hB : Nat.beq x y with
        | false => rfl
        | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hB))
      rw [hFalse]
      exact hRest)⟩

theorem extractCallerAllocations_suffix (m : MemoryState) :
    ∀ (pref suff : List Allocation),
      m.allocations = pref ++ suff →
      (∀ a, a ∈ suff → findAllocation a.allocId m.allocations = some a) →
      extractCallerAllocations m suff = suff
  | _, [], _, _ => rfl
  | pref, a :: rest, hEq, hFind => by
    have hFoundA : findAllocation a.allocId m.allocations = some a := hFind a (.head _)
    have hTail : extractCallerAllocations m rest = rest :=
      extractCallerAllocations_suffix m (pref ++ [a]) rest
        (by rw [hEq, List.append_assoc]; rfl)
        (fun b hb => hFind b (.tail _ hb))
    change (findAllocation a.allocId m.allocations).getD a ::
      extractCallerAllocations m rest = a :: rest
    rw [hFoundA, hTail]
    rfl

theorem natNotElem_of_forall_ne {x : Nat} :
    ∀ {xs : List Nat}, (∀ y, y ∈ xs → x ≠ y) → natNotElem x xs = true :=
  fun h => (natNotElem_iff_not_mem x _).mpr h

theorem mem_map_reverse_append {x : Allocation} {pref : List Allocation} {y : AllocId}
    (h : y ∈ (pref ++ [x]).map Allocation.allocId) :
    y = x.allocId ∨ y ∈ pref.map Allocation.allocId := by
  induction pref with
  | nil =>
    cases h with
    | head _ => exact .inl rfl
    | tail _ hEmpty => cases hEmpty
  | cons p ps ih =>
    cases h with
    | head _ => exact .inr (.head _)
    | tail _ hTail =>
      cases ih hTail with
      | inl hEq => exact .inl hEq
      | inr hIn => exact .inr (.tail _ hIn)

theorem mem_map_self_append (pref : List Allocation) (x : Allocation) :
    x.allocId ∈ (pref ++ [x]).map Allocation.allocId := by
  induction pref with
  | nil => exact .head _
  | cons _ _ ih => exact .tail _ ih

theorem mem_map_append_left {pref : List Allocation} {x : Allocation} {w : AllocId}
    (h : w ∈ pref.map Allocation.allocId) :
    w ∈ (pref ++ [x]).map Allocation.allocId := by
  induction pref with
  | nil => cases h
  | cons _ _ ih =>
    cases h with
    | head _ => exact .head _
    | tail _ h' => exact .tail _ (ih h')

theorem findAllocation_in_allocIdsValid (pref : List Allocation) :
    ∀ (suff : List Allocation) (seen : List AllocId),
      (∀ z, z ∈ seen → natNotElem z (pref.map Allocation.allocId) = true → False) →
      (∀ z, z ∈ pref.map Allocation.allocId → z ∈ seen) →
      allocIdsValid seen suff = true →
      ∀ a, a ∈ suff → findAllocation a.allocId (pref ++ suff) = some a
  | [], _, _, _, _, _, ha => by cases ha
  | x :: xs, seen, hSeenSub, hPrefSub, hValid, a, ha => by
    unfold allocIdsValid at hValid
    cases hNz : !Nat.beq x.allocId 0 with
    | false => rw [hNz] at hValid; cases hValid
    | true =>
      rw [hNz] at hValid
      cases hNotElem : natNotElem x.allocId seen with
      | false => rw [hNotElem] at hValid; cases hValid
      | true =>
        rw [hNotElem] at hValid
        cases hLen : Nat.blt x.bytes.length isizeMaxBytes with
        | false => rw [hLen] at hValid; cases hValid
        | true =>
          rw [hLen] at hValid
          cases hAl : Nat.ble x.alignLog2 29 with
          | false => rw [hAl] at hValid; cases hValid
          | true =>
            rw [hAl] at hValid
            cases ha with
            | head _ =>
              have hForall := (natNotElem_iff_not_mem x.allocId seen).mp hNotElem
              have hNotPref : natNotElem x.allocId (pref.map Allocation.allocId) = true :=
                natNotElem_of_forall_ne (fun y hy => hForall y (hPrefSub y hy))
              exact findAllocation_append_of_not_in_prefix pref x xs hNotPref
            | tail _ hIn =>
              have hEq : pref ++ x :: xs = (pref ++ [x]) ++ xs := by
                rw [List.append_assoc]; rfl
              rw [hEq]
              exact findAllocation_in_allocIdsValid (pref ++ [x]) xs (x.allocId :: seen)
                (fun z hz hNot => by
                  cases hz with
                  | head _ =>
                    exact (natNotElem_iff_not_mem x.allocId _).mp hNot x.allocId
                      (mem_map_self_append pref x) rfl
                  | tail _ hZ =>
                    exact hSeenSub z hZ (natNotElem_of_forall_ne (fun w hw =>
                      (natNotElem_iff_not_mem z _).mp hNot w (mem_map_append_left hw))))
                (fun z hz => by
                  cases mem_map_reverse_append hz with
                  | inl hEqZ => subst hEqZ; exact .head _
                  | inr hInP => exact .tail _ (hPrefSub z hInP))
                hValid a hIn

theorem extractCallerMemory_entry (cm : CallerMemory)
    (hValid : validCallerMemory cm = true) :
    extractCallerMemory cm (entryMemoryWithCaller cm) = cm := by
  cases cm with
  | mk allocs =>
    unfold extractCallerMemory
    have hEq := extractCallerAllocations_suffix (entryMemoryWithCaller ⟨allocs⟩) [] allocs rfl
      (findAllocation_in_allocIdsValid [] allocs []
        (fun _ hz => by cases hz) (fun _ hz => by cases hz) hValid)
    rw [hEq]

theorem findAllocation_mem {aid : AllocId} :
    ∀ {allocs : List Allocation} {a : Allocation},
      findAllocation aid allocs = some a → a ∈ allocs
  | [], _, h => by cases h
  | x :: xs, a, h => by
    change (if Nat.beq x.allocId aid then some x else findAllocation aid xs) = some a at h
    cases hEq : Nat.beq x.allocId aid with
    | true => rw [hEq] at h; cases h; exact .head _
    | false => rw [hEq] at h; exact .tail _ (findAllocation_mem h)

theorem allocIdsValid_bytes_lt :
    ∀ (seen : List AllocId) (allocs : List Allocation),
      allocIdsValid seen allocs = true →
      ∀ a, a ∈ allocs → a.bytes.length < isizeMaxBytes
  | _, [], _, _, ha => by cases ha
  | seen, x :: xs, hValid, a, ha => by
    unfold allocIdsValid at hValid
    cases hNz : !Nat.beq x.allocId 0 with
    | false => rw [hNz] at hValid; cases hValid
    | true =>
      rw [hNz] at hValid
      cases hNotElem : natNotElem x.allocId seen with
      | false => rw [hNotElem] at hValid; cases hValid
      | true =>
        rw [hNotElem] at hValid
        cases hLen : Nat.blt x.bytes.length isizeMaxBytes with
        | false => rw [hLen] at hValid; cases hValid
        | true =>
          rw [hLen] at hValid
          cases hAl : Nat.ble x.alignLog2 29 with
          | false => rw [hAl] at hValid; cases hValid
          | true =>
            rw [hAl] at hValid
            cases ha with
            | head _ => exact lt_of_blt_true hLen
            | tail _ hIn => exact allocIdsValid_bytes_lt (x.allocId :: seen) xs hValid a hIn

/-- A pointer offset inside an entry allocation, plus at most the
allocation's own size, stays below `2^64`. -/
theorem entry_offset_blt_pow64 {cm : CallerMemory} {aid : AllocId} {a : Allocation}
    {n : Nat} (hValid : validCallerMemory cm = true)
    (hFind : findAllocation aid (entryMemoryWithCaller cm).allocations = some a)
    (hLe : n ≤ a.bytes.length) : Nat.blt n (Nat.pow 2 64) = true := by
  have hLt : a.bytes.length < isizeMaxBytes :=
    allocIdsValid_bytes_lt [] cm.allocations hValid a (findAllocation_mem hFind)
  exact Nat.blt_eq.mpr (Nat.lt_trans (Nat.lt_of_le_of_lt hLe hLt) (by decide))

theorem findAllocation_allocId_eq {aid : AllocId} :
    ∀ {allocs : List Allocation} {a : Allocation},
      findAllocation aid allocs = some a → a.allocId = aid
  | [], _, h => by cases h
  | x :: xs, a, h => by
    change (if Nat.beq x.allocId aid then some x else findAllocation aid xs) = some a at h
    cases hEq : Nat.beq x.allocId aid with
    | true =>
      rw [hEq] at h; cases h
      exact Nat.eq_of_beq_eq_true hEq
    | false =>
      rw [hEq] at h
      exact findAllocation_allocId_eq h

theorem allocId_le_maxAllocId {allocs : List Allocation} {a : Allocation} (h : a ∈ allocs) :
    a.allocId ≤ maxAllocId allocs := by
  induction allocs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head _ =>
      change a.allocId ≤ Nat.max a.allocId (maxAllocId xs)
      exact Nat.le_max_left _ _
    | tail _ hIn =>
      change a.allocId ≤ Nat.max x.allocId (maxAllocId xs)
      exact Nat.le_trans (ih hIn) (Nat.le_max_right _ _)

theorem findAllocation_cons_ne {aid : AllocId} {x : Allocation} {xs : List Allocation}
    (hNe : x.allocId ≠ aid) :
    findAllocation aid (x :: xs) = findAllocation aid xs := by
  change (if Nat.beq x.allocId aid then some x else findAllocation aid xs) = findAllocation aid xs
  cases hEq : Nat.beq x.allocId aid with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hEq) hNe

theorem findAllocation_append_left_of_lt {aid : AllocId} {xs ys : List Allocation}
    (hFound : ∃ a, findAllocation aid xs = some a) :
    findAllocation aid (xs ++ ys) = findAllocation aid xs := by
  induction xs with
  | nil =>
    rcases hFound with ⟨_, h⟩
    cases h
  | cons x xs ih =>
    change (if Nat.beq x.allocId aid then some x else findAllocation aid (xs ++ ys)) =
      (if Nat.beq x.allocId aid then some x else findAllocation aid xs)
    cases hEq : Nat.beq x.allocId aid with
    | true => rfl
    | false =>
      apply ih
      rcases hFound with ⟨a, h⟩
      change (if Nat.beq x.allocId aid then some x else findAllocation aid xs) = some a at h
      rw [hEq] at h
      exact ⟨a, h⟩

theorem findAllocation_append_single_fresh {xs : List Allocation} {x : Allocation}
    (hFresh : ∀ a, a ∈ xs → a.allocId ≠ x.allocId) :
    findAllocation x.allocId (xs ++ [x]) = some x := by
  induction xs with
  | nil =>
    change (if Nat.beq x.allocId x.allocId then some x else none) = some x
    rw [Nat.beq_refl]
    rfl
  | cons hd tl ih =>
    have hNe : hd.allocId ≠ x.allocId := hFresh hd (.head _)
    have hBeq : Nat.beq hd.allocId x.allocId = false := by
      cases hEq : Nat.beq hd.allocId x.allocId with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hEq) hNe
    change (if Nat.beq hd.allocId x.allocId then some hd
      else findAllocation x.allocId (tl ++ [x])) = some x
    rw [hBeq]
    exact ih (fun a ha => hFresh a (.tail _ ha))

theorem extractCallerAllocations_of_found (m : MemoryState) :
    ∀ (suff : List Allocation),
      (∀ a, a ∈ suff → findAllocation a.allocId m.allocations = some a) →
      extractCallerAllocations m suff = suff
  | [], _ => rfl
  | a :: rest, hFind => by
    change (findAllocation a.allocId m.allocations).getD a ::
      extractCallerAllocations m rest = a :: rest
    rw [hFind a (.head _),
      extractCallerAllocations_of_found m rest (fun b hb => hFind b (.tail _ hb))]
    rfl

theorem extractCallerMemory_append_single {cm : CallerMemory} {x : Allocation}
    (hValid : validCallerMemory cm = true) :
    extractCallerMemory cm {
      nextAllocId := (entryMemoryWithCaller cm).nextAllocId + 1
      allocations := cm.allocations ++ [x]
    } = cm := by
  cases cm with
  | mk allocs =>
    unfold extractCallerMemory
    have hSelf : ∀ a, a ∈ allocs → findAllocation a.allocId allocs = some a :=
      findAllocation_in_allocIdsValid [] allocs [] (fun _ h => by cases h)
        (fun _ h => by cases h) hValid
    have hApp : ∀ a, a ∈ allocs → findAllocation a.allocId (allocs ++ [x]) = some a := by
      intro a ha
      rw [findAllocation_append_left_of_lt ⟨a, hSelf a ha⟩]
      exact hSelf a ha
    rw [extractCallerAllocations_of_found _ allocs hApp]

theorem extractCallerMemory_cons_fresh {cm : CallerMemory} {x : Allocation}
    (hGt : maxAllocId cm.allocations < x.allocId) :
    ∀ {next : AllocId},
      extractCallerMemory cm { nextAllocId := next, allocations := x :: cm.allocations } =
        extractCallerMemory cm (entryMemoryWithCaller cm) := by
  intro next
  cases cm with
  | mk allocs =>
    unfold extractCallerMemory
    apply congrArg CallerMemory.mk
    have hEq : ∀ suff : List Allocation,
        (∀ a, a ∈ suff → a.allocId ≤ maxAllocId allocs) →
        extractCallerAllocations { nextAllocId := next, allocations := x :: allocs } suff =
          extractCallerAllocations (entryMemoryWithCaller ⟨allocs⟩) suff := by
      intro suff hBound
      induction suff with
      | nil => rfl
      | cons a rest ih =>
        unfold extractCallerAllocations
        have hLe : a.allocId ≤ maxAllocId allocs := hBound a (.head _)
        have hNe : x.allocId ≠ a.allocId :=
          Nat.ne_of_gt (Nat.lt_of_le_of_lt hLe hGt)
        rw [findAllocation_cons_ne hNe]
        change (findAllocation a.allocId allocs).getD a :: _ = _
        rw [ih (fun b hb => hBound b (.tail _ hb))]
        rfl
    exact hEq allocs (fun a ha => allocId_le_maxAllocId ha)

theorem initStateV2_ok_of {p : Program} {q : Query} {body : Body}
    (hPW : Nat.beq p.pointerWidthBits 64 = true)
    (hPV : Nat.beq p.mirProfileVersion 2 = true)
    (hCM : validCallerMemory q.callerMem = true)
    (hEntry : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hNonEmpty : body.basicBlocks.isEmpty = false)
    (hArgLt : Nat.blt body.argumentCount body.locals.length = true)
    (hSto : storageAnnotationsInBounds body = true)
    (hDiscr : discriminantTypesValidV2 body = true)
    (hCast : castTypesValid body = true)
    (hAssert : assertConditionTypesValid body = true := by rfl)
    (hLocs : body.locals.all isSupportedV2LocalTy = true)
    (hArgs : checkArgsMatchV2 q.args ((body.locals.drop 1).take body.argumentCount) = true)
    (hRefs : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      ((body.locals.drop 1).take body.argumentCount) q.args = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller q.callerMem)
      ((body.locals.drop 1).take body.argumentCount) q.args) = true)
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false := by rfl)
    (hNotExt : body.isExternal = false := by rfl)
    (hNoDyn : tyListHasDynV2
      ((body.locals.drop 1).take body.argumentCount) = false := by rfl)
    (hVt : ((p.vtables.isEmpty && body.vtables.isEmpty) ||
      vtableDescListBeq body.vtables p.vtables) = true := by rfl) :
    initStateV2 p q = .ok ⟨[⟨p.entryDefId, 0, 0, initLocalsLoop body q.args 0 body.locals,
      none, none, none⟩],
      q.callerMem, entryMemoryWithCaller q.callerMem⟩ := by
  have h := Anneal.MirWp.initStateV2_ok_of hPW hPV hCM hEntry hNonEmpty hArgLt
    hSto hDiscr hCast hAssert hLocs hArgs hRefs hDisj hNotExt hNoDyn hVt
  unfold entryMemoryForArgsV2 at h
  rw [hNoRaw] at h
  exact h

theorem writePlaceDestV2_immediate_ok {locals locals' : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {val : Val} {oldOpt : Option Val}
    (hCheck : checkValV2 val ty = true)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid (.immediate (some val)) = some locals') :
    writePlaceDestV2 locals mem (.local lid) ty val = .ok (locals', mem) := by
  unfold writePlaceDestV2
  rw [ite_bool_false (by rw [hCheck]; rfl)]
  dsimp only
  rw [hSlot]
  dsimp only
  rw [hSet]

theorem writePlaceV2_immediate_ok {bodyLocals : List MirTy} {locals locals' : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {val : Val} {oldOpt : Option Val}
    (hCheck : checkValV2 val ty = true)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid (.immediate (some val)) = some locals') :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ ty val = .ok (locals', mem) := by
  unfold writePlaceV2 resolvePlaceDestV2
  dsimp only
  exact writePlaceDestV2_immediate_ok hCheck hSlot hSet

theorem readPlaceV2_copy_local {bodyLocals : List MirTy} {locals : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {optVal : Option Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate optVal))
    (hSup : isSupportedV2LocalTy ty = true) :
    readPlaceV2 bodyLocals locals mem false ⟨lid, []⟩ = .ok (ty, optVal, locals, mem) := by
  unfold readPlaceV2
  rw [hTy, hSlot]
  dsimp only
  rw [hSup]
  change (if false = true then Except.error FaultKind.unsupported else _) = _
  rw [ite_bool_false rfl]
  rfl

theorem readPlaceV2_move_local {bodyLocals : List MirTy} {locals locals' : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {optVal : Option Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate optVal))
    (hSup : isSupportedV2LocalTy ty = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid (liveUninitSlot ty) = some locals') :
    readPlaceV2 bodyLocals locals mem true ⟨lid, []⟩ = .ok (ty, optVal, locals', mem) := by
  unfold readPlaceV2
  rw [hTy, hSlot]
  dsimp only
  rw [hSup]
  change (if false = true then Except.error FaultKind.unsupported else _) = _
  rw [ite_bool_false rfl]
  change (if true = true then
    match Trusted.MirSemantics.setElem? locals lid (liveUninitSlot ty) with
    | some locals1 => Except.ok (ty, optVal, locals1, mem)
    | none => Except.error FaultKind.unsupported else _) = _
  rw [hSet]
  rfl

theorem evalTerminatorV2_return_ok {body : Body} {bb : BasicBlock} {frame : FrameState}
    {mem : MemoryState} {callerMem : CallerMemory} {retTy : MirTy} {retVal : Val}
    {ps : PanicStrategy} {hLocal oc : Bool}
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 = some (.immediate (some retVal)))
    (hNoRodata : hasEscapingRodataPtr callerMem mem retTy retVal = false)
    (hStay : refsStayInCallerMem callerMem retTy retVal = true)
    (hValid : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hIds : ∀ a, a ∈ mem.allocations →
      a.allocId ∈ allocIdsOf callerMem.allocations := by
      exact fun _ ha => rm2_mem_allocIdsOf ha)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalTerminatorV2 body bb frame mem callerMem ps hLocal oc =
      .done (.returned ⟨retVal, extractCallerMemory callerMem mem⟩) := by
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [ite_bool_false hCleanup, hRetTy, hRetSlot]
  dsimp only
  rw [ite_bool_false hNoRodata, ite_bool_false (by
    rw [hNoDyn]
    change (!refsStayInCallerMem callerMem retTy retVal ||
        !refsValidInMem mem retTy retVal ||
        !spansPairwiseDisjoint (valueAccessSpans mem retTy retVal)) = false
    rw [hStay, hValid, hDisj]; rfl)]
  rw [rm2_extractReturnMemoryV2_eq _ hIds]

/-! ## Appended-Allocation and Pointer Roundtrip Helpers

(adapted from `profile_v2_core_a11a/Proof.lean`) -/

private theorem re_findAllocation_append_of_lt {id : AllocId}
    {pref ext : List Allocation}
    (hLt : ∀ a ∈ pref, a.allocId < id) :
    findAllocation id (pref ++ ext) = findAllocation id ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    change (if Nat.beq x.allocId id then some x
      else findAllocation id (xs ++ ext)) = findAllocation id ext
    have hNe : Nat.beq x.allocId id = false := by
      cases hEq : Nat.beq x.allocId id with
      | false => rfl
      | true =>
        exact absurd (Nat.eq_of_beq_eq_true hEq) (Nat.ne_of_lt (hLt x (.head xs)))
    rw [hNe]
    exact ih (fun a ha => hLt a (.tail x ha))

private theorem re_replaceAllocation_append_of_lt {a' : Allocation}
    {pref ext : List Allocation}
    (hLt : ∀ a ∈ pref, a.allocId < a'.allocId) :
    replaceAllocation a' (pref ++ ext) = pref ++ replaceAllocation a' ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    change (if Nat.beq x.allocId a'.allocId then a' :: (xs ++ ext)
        else x :: replaceAllocation a' (xs ++ ext)) =
      x :: (xs ++ replaceAllocation a' ext)
    have hNe : Nat.beq x.allocId a'.allocId = false := by
      cases hEq : Nat.beq x.allocId a'.allocId with
      | false => rfl
      | true =>
        exact absurd (Nat.eq_of_beq_eq_true hEq) (Nat.ne_of_lt (hLt x (.head xs)))
    rw [hNe]
    exact congrArg (x :: ·) (ih (fun a ha => hLt a (.tail x ha)))

private theorem re_findAllocation_append_of_some {id : AllocId}
    {pref ext : List Allocation} {a : Allocation}
    (h : findAllocation id pref = some a) :
    findAllocation id (pref ++ ext) = some a := by
  induction pref with
  | nil => cases h
  | cons x xs ih =>
    change (if Nat.beq x.allocId id then some x
      else findAllocation id xs) = some a at h
    change (if Nat.beq x.allocId id then some x
      else findAllocation id (xs ++ ext)) = some a
    cases hEq : Nat.beq x.allocId id with
    | true => rw [hEq] at h; exact h
    | false => rw [hEq] at h; exact ih h

private theorem re_maxAllocId_ge (a : Allocation) :
    ∀ allocs : List Allocation, a ∈ allocs → a.allocId ≤ maxAllocId allocs
  | [], h => by cases h
  | x :: xs, h => by
    cases h with
    | head _ => dsimp only [maxAllocId]; exact Nat.le_max_left _ _
    | tail _ hIn =>
      dsimp only [maxAllocId]
      exact Nat.le_trans (re_maxAllocId_ge a xs hIn) (Nat.le_max_right _ _)

private theorem re_mem_lt_entryNextAllocId (cm : CallerMemory) (k : Nat) :
    ∀ a ∈ cm.allocations,
      a.allocId < (entryMemoryWithCaller cm).nextAllocId + k := by
  intro a ha
  have h1 : a.allocId < maxAllocId cm.allocations + 1 :=
    Nat.lt_succ_of_le (re_maxAllocId_ge a cm.allocations ha)
  have h2 : maxAllocId cm.allocations + 1 ≤
      (entryMemoryWithCaller cm).nextAllocId := by
    dsimp only [entryMemoryWithCaller, maxAllocAndProvId]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) (Nat.le_add_right _ k)

private theorem re_mem_lt_entryNextAllocId0 (cm : CallerMemory) :
    ∀ a ∈ cm.allocations,
      a.allocId < (entryMemoryWithCaller cm).nextAllocId := by
  intro a ha
  have h := re_mem_lt_entryNextAllocId cm 0 a ha
  rw [Nat.add_zero] at h
  exact h

private theorem re_natNotElem_forall_ne {x : AllocId} :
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
      | tail _ hIn => exact re_natNotElem_forall_ne hn s hIn

private theorem re_findAllocation_in_valid_prefix {ext : List Allocation} :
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
                        exact re_natNotElem_forall_ne hzn x.allocId hInSL hXY.symm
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
                  exact absurd (Nat.eq_of_beq_eq_true hEq) (hValidNotTail a hInXs)
              change (if Nat.beq x.allocId a.allocId then some x
                else findAllocation a.allocId (xs ++ ext)) = some a
              rw [hXNeA]
              exact ih (x.allocId :: seen)
                (fun s hs y hy => by
                  cases hs with
                  | head _ => exact hValidNotTail y hy
                  | tail _ hInS => exact hSeen s hInS y (.tail x hy))
                hVal hInXs

private theorem re_extractCallerMemory_append_eq {cm : CallerMemory}
    {nid' : Nat} {ext : List Allocation}
    (hCM : validCallerMemory cm = true) :
    extractCallerMemory cm ⟨nid', cm.allocations ++ ext, []⟩ = cm := by
  cases cm with
  | mk allocs =>
    have hFind := re_findAllocation_in_valid_prefix (ext := ext) [] allocs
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

private theorem re_natNotElem_false_of_mem {x : AllocId} :
    ∀ {l : List AllocId}, x ∈ l → natNotElem x l = false
  | [], h => by cases h
  | l0 :: ls, h => by
    dsimp only [natNotElem]
    cases hEq : Nat.beq x l0 with
    | true => rfl
    | false =>
      cases h with
      | head _ => rw [Nat.beq_refl] at hEq; cases hEq
      | tail _ hIn => exact re_natNotElem_false_of_mem hIn

private theorem re_allocId_mem_allocIdsOf {a : Allocation} :
    ∀ {l : List Allocation}, a ∈ l → a.allocId ∈ allocIdsOf l
  | [], h => by cases h
  | b :: rest, h => by
    cases h with
    | head _ => exact .head _
    | tail _ hIn => exact .tail _ (re_allocId_mem_allocIdsOf hIn)

private theorem re_calleeLive_append (cIds fIds : List AllocId) :
    ∀ l1 l2 : List Allocation,
      calleeLiveAllocations cIds fIds (l1 ++ l2) =
        calleeLiveAllocations cIds fIds l1 ++
          calleeLiveAllocations cIds fIds l2
  | [], _ => rfl
  | a :: rest, l2 => by
    change (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds && natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations cIds fIds (rest ++ l2)
      else calleeLiveAllocations cIds fIds (rest ++ l2)) =
      (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds && natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations cIds fIds rest
      else calleeLiveAllocations cIds fIds rest) ++
        calleeLiveAllocations cIds fIds l2
    cases (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds && natNotElem a.allocId fIds) with
    | true => exact congrArg (a :: ·) (re_calleeLive_append cIds fIds rest l2)
    | false => exact re_calleeLive_append cIds fIds rest l2

private theorem re_calleeLive_caller (fIds : List AllocId)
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
    rw [re_natNotElem_false_of_mem (re_allocId_mem_allocIdsOf (h a (.head rest)))]
    rw [Bool.and_false, Bool.false_and]
    exact re_calleeLive_caller fIds cm rest (fun b hb => h b (.tail a hb))

private theorem re_calleeLive_cons_frame {cIds fIds : List AllocId}
    {a : Allocation} {rest : List Allocation}
    (hF : natNotElem a.allocId fIds = false) :
    calleeLiveAllocations cIds fIds (a :: rest) =
      calleeLiveAllocations cIds fIds rest := by
  change (if (a.live && Mutability.beq a.mutability .mut &&
      natNotElem a.allocId cIds && natNotElem a.allocId fIds) = true then
      a :: calleeLiveAllocations cIds fIds rest
    else calleeLiveAllocations cIds fIds rest) = _
  rw [hF, Bool.and_false]; rfl

private theorem re_extractReturnMemoryV2_append_frame2 {cm : CallerMemory}
    {nid' : Nat} {a1 a2 : Allocation} {locals : List LocalSlot}
    (hCM : validCallerMemory cm = true)
    (hF1 : natNotElem a1.allocId (frameLocalAllocIds locals) = false)
    (hF2 : natNotElem a2.allocId (frameLocalAllocIds locals) = false) :
    extractReturnMemoryV2 cm ⟨nid', cm.allocations ++ [a1, a2], []⟩ locals = cm := by
  unfold extractReturnMemoryV2
  rw [re_extractCallerMemory_append_eq hCM]
  rw [re_calleeLive_append, re_calleeLive_caller _ cm.allocations cm.allocations
    (fun _ h => h)]
  rw [re_calleeLive_cons_frame hF1, re_calleeLive_cons_frame hF2]
  cases cm with
  | mk allocs =>
    change CallerMemory.mk (allocs ++ []) = CallerMemory.mk allocs
    rw [List.append_nil]

private theorem re_natOfLe_leBytes :
    ∀ (n v : Nat), v < 256 ^ n → natOfLeBytes (leBytesOfNat n v) = v
  | 0, v, h => by
    have hv : v = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le v)
    rw [hv]; rfl
  | n + 1, v, h => by
    have hDiv : v / 256 < 256 ^ n :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    change (BitVec.ofNat 8 (v % 256)).toNat +
      256 * natOfLeBytes (leBytesOfNat n (v / 256)) = v
    rw [BitVec.toNat_ofNat, re_natOfLe_leBytes n (v / 256) hDiv]
    rw [Nat.mod_eq_of_lt (Nat.mod_lt v (by decide) : v % 256 < 2 ^ 8)]
    exact Nat.mod_add_div v 256

private theorem re_uint64_ofNat_toNat (c : UInt64) : UInt64.ofNat c.toNat = c := by
  cases c with
  | ofBitVec bv =>
    exact congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq
      (by
        change (BitVec.ofNat 64 bv.toNat).toNat = bv.toNat
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bv.isLt))

private theorem re_uint64_toNat_lt (c : UInt64) : c.toNat < 256 ^ 8 := by
  cases c with
  | ofBitVec bv => exact bv.isLt

private theorem re_decode_le8 (c : UInt64) :
    UInt64.ofNat (decodeUInt profileV2TargetEndian
      (encodeUInt .little 8 c.toNat)) = c := by
  change UInt64.ofNat (natOfLeBytes (leBytesOfNat 8 c.toNat)) = c
  rw [re_natOfLe_leBytes 8 c.toNat (re_uint64_toNat_lt c), re_uint64_ofNat_toNat]

private theorem re_initBytes_map_init (bs : List UInt8) (prov : Option AllocId) :
    initBytes? (bs.map (fun b => AllocByte.init b prov)) = some bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    dsimp only [List.map, initBytes?]
    rw [ih]

private theorem re_provMatch_all_eq (prov : Option AllocId) :
    ∀ (bs : List UInt8),
      provMatch prov (bs.map (fun b => AllocByte.init b prov)) = some prov
  | [] => rfl
  | b :: rest => by
    dsimp only [List.map, provMatch]
    cases prov with
    | none => exact re_provMatch_all_eq none rest
    | some id =>
      dsimp only
      rw [Nat.beq_refl]
      exact re_provMatch_all_eq (some id) rest

private theorem re_readPtrProv_all_eq (prov : Option AllocId) :
    ∀ (bs : List UInt8),
      bs ≠ [] →
      readPtrProv? (bs.map (fun b => AllocByte.init b prov)) = some prov
  | [], h => absurd rfl h
  | b :: rest, _ => by
    dsimp only [List.map, readPtrProv?]
    exact re_provMatch_all_eq prov rest

/-! ## Body 1: the derived `<Digest as PartialEq>::eq` -/

/-! ## Array and Reference Helpers

(adapted from `profile_v2_arrays/Proof.lean`) -/

private theorem pb_checkValV2_ref_ptr_inv {reqMut : Mutability} {pt : MirTy}
    {hNonSlice : ∀ elem, pt ≠ .slice elem} {v : Val}
    (h : checkValV2 v (.ref reqMut pt) = true)
    (hNonStr : pt ≠ .str := by intro h; cases h)
    (hNonDyn : ∀ tid, pt ≠ .dynTrait tid := by intro _ h; cases h) :
    ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize := by
  cases pt with
  | slice elem => exact absurd rfl (hNonSlice elem)
  | str => exact absurd rfl hNonStr
  | dynTrait tid => exact absurd rfl (hNonDyn tid)
  | _ =>
    cases v with
    | ptr p =>
      cases p with
      | mk aid off pw =>
        unfold checkValV2 at h
        dsimp only at h
        cases hW : IntWidth.beq pw .isize with
        | false =>
          rw [hW, Bool.and_false] at h
          cases h
        | true =>
          have hEqW : pw = .isize := by cases pw <;> first | rfl | cases hW
          exact ⟨⟨aid, off, pw⟩, rfl, hEqW⟩
    | bool _ | scalar _ | unit | char _ | ordering _ | tuple _ | enumVal _ _
    | vec _ _ _ | range _ _ | slicePtr _ _ | array _ | rangeTo _ | rangeFrom _ | bytes _
    | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | optionVal o => cases o <;> cases h
    | boxPtr _ o => cases o <;> cases h

private theorem pb_decodeValV2_u8_uninit :
    decodeValV2 profileV2TargetEndian (.int .i8 false) [.uninit] = .ok none := by
  rw [dv2_int]
  unfold decodeVal layoutOfTy
  dsimp only [intLayout]
  rw [ite_bool_false]; rotate_left; rfl
  rw [ite_bool_false]; rotate_left; rfl
  rfl

private theorem pb_decodeValV2_u8_init (b : UInt8) (prov : Option AllocId) :
    decodeValV2 profileV2TargetEndian (.int .i8 false) [.init b prov] =
      .ok (some (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)) := by
  have hBLt : b.toNat < 256 := b.toBitVec.isLt
  have hTrunc : truncateBits .i8 (BitVec.ofNat 128 b.toNat) = BitVec.ofNat 128 b.toNat := by
    apply bitVec_eq_of_toNat_eq
    rw [toNat_truncateBits, BitVec.toNat_ofNat]
    change (b.toNat % Nat.pow 2 128) % 256 = b.toNat % Nat.pow 2 128
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hBLt (by decide)), Nat.mod_eq_of_lt hBLt]
  rw [dv2_int]
  unfold decodeVal layoutOfTy
  dsimp only [intLayout, initBytes?, decodeUInt]
  rw [ite_bool_false]; rotate_left; rfl
  rw [ite_bool_false]; rotate_left; rfl
  have hDecB : natOfLeBytes [b] = b.toNat := by
    dsimp only [natOfLeBytes]; rw [Nat.mul_zero, Nat.add_zero]
  change (match evalConstLit (.int .i8 false) (.scalar (BitVec.ofNat 128 (natOfLeBytes [b]))) with
    | Except.ok v => Except.ok (some v)
    | Except.error k => Except.error k) = _
  rw [hDecB]
  dsimp only [evalConstLit]
  rw [hTrunc]
  rw [ite_bool_false (bne_self_eq_false _)]

private theorem pb_decodeValV2_u8x4_init (b0 b1 b2 b3 : UInt8)
    (p0 p1 p2 p3 : Option AllocId) :
    decodeValV2 profileV2TargetEndian (.array (.int .i8 false) 4)
      [.init b0 p0, .init b1 p1, .init b2 p2, .init b3 p3] =
      .ok (some (.array [
        .scalar ⟨.i8, false, BitVec.ofNat 128 b0.toNat⟩,
        .scalar ⟨.i8, false, BitVec.ofNat 128 b1.toNat⟩,
        .scalar ⟨.i8, false, BitVec.ofNat 128 b2.toNat⟩,
        .scalar ⟨.i8, false, BitVec.ofNat 128 b3.toNat⟩])) := by
  rw [dv2_array]
  dsimp only [lv2_int, lv2_array, lv2_struct, layoutOfArrayV2, layoutOfTy, intLayout]
  rw [ite_bool_false]; rotate_left; rfl
  dsimp only [decodeFixedChunks, List.take, List.drop]
  rw [pb_decodeValV2_u8_init b0 p0, pb_decodeValV2_u8_init b1 p1,
      pb_decodeValV2_u8_init b2 p2, pb_decodeValV2_u8_init b3 p3]
  rfl
private theorem pb_drop_take_four_of_getElem {off : Nat} {bs : List AllocByte}
    {x0 x1 x2 x3 : AllocByte}
    (h0 : Trusted.MirSemantics.getElem? bs off = some x0)
    (h1 : Trusted.MirSemantics.getElem? bs (off + 1) = some x1)
    (h2 : Trusted.MirSemantics.getElem? bs (off + 2) = some x2)
    (h3 : Trusted.MirSemantics.getElem? bs (off + 3) = some x3) :
    (bs.drop off).take 4 = [x0, x1, x2, x3] := by
  induction off generalizing bs with
  | zero =>
    cases bs with
    | nil => cases h0
    | cons a0 r0 =>
      cases h0
      cases r0 with
      | nil => cases h1
      | cons a1 r1 =>
        cases h1
        cases r1 with
        | nil => cases h2
        | cons a2 r2 =>
          cases h2
          cases r2 with
          | nil => cases h3
          | cons a3 _ => cases h3; rfl
  | succ k ih =>
    cases bs with
    | nil => cases h0
    | cons _ tl =>
      exact ih h0 h1 h2 h3

private theorem pb_getElem_four_of_drop_take_four {off : Nat} {bs : List AllocByte}
    {x0 x1 x2 x3 : AllocByte} (hLen : off + 4 ≤ bs.length)
    (hSlice : (bs.drop off).take 4 = [x0, x1, x2, x3]) :
    Trusted.MirSemantics.getElem? bs off = some x0 ∧
    Trusted.MirSemantics.getElem? bs (off + 1) = some x1 ∧
    Trusted.MirSemantics.getElem? bs (off + 2) = some x2 ∧
    Trusted.MirSemantics.getElem? bs (off + 3) = some x3 := by
  induction off generalizing bs with
  | zero =>
    cases bs with
    | nil => cases hLen
    | cons a0 r0 =>
      cases r0 with
      | nil =>
        dsimp only [List.length] at hLen
        exact absurd hLen (by decide)
      | cons a1 r1 =>
        cases r1 with
        | nil =>
          dsimp only [List.length] at hLen
          exact absurd hLen (by decide)
        | cons a2 r2 =>
          cases r2 with
          | nil =>
            dsimp only [List.length] at hLen
            exact absurd hLen (by decide)
          | cons a3 _ =>
            cases hSlice
            exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    cases bs with
    | nil => cases hLen
    | cons _ tl =>
      have hLen' : k + 4 ≤ tl.length :=
        Nat.le_of_succ_le_succ (by rw [Nat.succ_add] at hLen; exact hLen)
      exact ih hLen' hSlice

private theorem pb_decodeValV2_u8x4_init_inv {x0 x1 x2 x3 : AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian (.array (.int .i8 false) 4) [x0, x1, x2, x3] =
      .ok (some v)) :
    ∃ b0 b1 b2 b3 p0 p1 p2 p3,
      x0 = .init b0 p0 ∧ x1 = .init b1 p1 ∧ x2 = .init b2 p2 ∧ x3 = .init b3 p3 := by
  rw [dv2_array] at h
  dsimp only [lv2_int, lv2_array, lv2_struct, layoutOfArrayV2, layoutOfTy, intLayout] at h
  rw [ite_bool_false] at h; rotate_left; rfl
  dsimp only [decodeFixedChunks, List.take, List.drop] at h
  rw [ite_bool_true] at h; rotate_left; rfl
  cases x0 with
  | uninit =>
    cases x1 <;> cases x2 <;> cases x3 <;>
      simp only [pb_decodeValV2_u8_uninit, pb_decodeValV2_u8_init] at h <;> cases h
  | init b0 p0 =>
    cases x1 with
    | uninit =>
      cases x2 <;> cases x3 <;>
        simp only [pb_decodeValV2_u8_uninit, pb_decodeValV2_u8_init] at h <;> cases h
    | init b1 p1 =>
      cases x2 with
      | uninit =>
        cases x3 <;>
          simp only [pb_decodeValV2_u8_uninit, pb_decodeValV2_u8_init] at h <;> cases h
      | init b2 p2 =>
        cases x3 with
        | uninit =>
          simp only [pb_decodeValV2_u8_uninit, pb_decodeValV2_u8_init] at h; cases h
        | init b3 p3 => exact ⟨b0, b1, b2, b3, p0, p1, p2, p3, rfl, rfl, rfl, rfl⟩

private theorem pb_refValidInMem_u8x4_inv {m : MemoryState} {p : PtrVal}
    (hRef : refValidInMem m .shared (.array (.int .i8 false) 4) (.ptr p) = .ok ()) :
    ∃ (aid : AllocId) (a : Allocation) (b0 b1 b2 b3 : UInt8)
      (p0 p1 p2 p3 : Option AllocId),
      p.allocId = some aid ∧
      findAllocation aid m.allocations = some a ∧
      a.live = true ∧
      isInBounds a p.offsetBytes.toNat 4 = true ∧
      Trusted.MirSemantics.getElem? a.bytes p.offsetBytes.toNat = some (.init b0 p0) ∧
      Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + 1) = some (.init b1 p1) ∧
      Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + 2) = some (.init b2 p2) ∧
      Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + 3) = some (.init b3 p3) := by
  unfold refValidInMem at hRef
  dsimp only at hRef
  rw [ite_bool_false (b := !isSupportedV2PointeeTy (.array (.int .i8 false) 4) &&
      !isOwnedDataTyV2 (.array (.int .i8 false) 4))
    (by decide), (show layoutOfTyV2 (.array (.int .i8 false) 4) = some ⟨4, 0⟩
      from rfl)] at hRef
  dsimp only at hRef
  cases hAid : p.allocId with
  | none =>
    rw [hAid] at hRef
    dsimp only at hRef
    split at hRef
    · cases hRef
    · split at hRef
      · cases hRef
      · cases hRef
  | some aid =>
    rw [hAid] at hRef
    dsimp only at hRef
    cases hFind : findAllocation aid m.allocations with
    | none => rw [hFind] at hRef; cases hRef
    | some a =>
      rw [hFind] at hRef
      dsimp only at hRef
      cases hBad : (!a.live || !isInBounds a p.offsetBytes.toNat 4 ||
          !isAligned a p.offsetBytes.toNat 0) with
      | true => rw [hBad] at hRef; cases hRef
      | false =>
        rw [hBad] at hRef
        rw [ite_bool_false] at hRef; rotate_left; rfl
        have hLive : a.live = true := by
          cases hL : a.live with
          | true => rfl
          | false => rw [hL] at hBad; cases hBad
        have hInB : isInBounds a p.offsetBytes.toNat 4 = true := by
          cases hI : isInBounds a p.offsetBytes.toNat 4 with
          | true => rfl
          | false => rw [hI] at hBad; cases hL : a.live <;> rw [hL] at hBad <;> cases hBad
        have hLe : p.offsetBytes.toNat + 4 ≤ a.bytes.length := le_of_ble_true hInB
        have hDropLen : ((a.bytes.drop p.offsetBytes.toNat).take 4).length = 4 := by
          have : ∀ (off : Nat) (bs : List AllocByte), off + 4 ≤ bs.length →
              ((bs.drop off).take 4).length = 4 := by
            intro off bs h
            induction off generalizing bs with
            | zero =>
              cases bs with | nil => cases h | cons _ r0 =>
              cases r0 with
              | nil => dsimp only [List.length] at h; exact absurd h (by decide)
              | cons _ r1 =>
                cases r1 with
                | nil => dsimp only [List.length] at h; exact absurd h (by decide)
                | cons _ r2 =>
                  cases r2 with
                  | nil => dsimp only [List.length] at h; exact absurd h (by decide)
                  | cons _ _ => rfl
            | succ k ih =>
              cases bs with | nil => cases h | cons _ tl =>
              exact ih tl (Nat.le_of_succ_le_succ (by rw [Nat.succ_add] at h; exact h))
          exact this p.offsetBytes.toNat a.bytes hLe
        cases hS : (a.bytes.drop p.offsetBytes.toNat).take 4 with
        | nil => rw [hS] at hDropLen; cases hDropLen
        | cons x0 r0 => cases r0 with | nil => rw [hS] at hDropLen; cases hDropLen | cons x1 r1 =>
          cases r1 with | nil => rw [hS] at hDropLen; cases hDropLen | cons x2 r2 =>
          cases r2 with | nil => rw [hS] at hDropLen; cases hDropLen | cons x3 r3 =>
          cases r3 with
          | cons _ _ => rw [hS] at hDropLen; cases hDropLen
          | nil =>
            rw [hS] at hRef
            rcases pb_getElem_four_of_drop_take_four hLe hS with ⟨hg0, hg1, hg2, hg3⟩
            rw [ite_bool_false] at hRef; rotate_left; rfl
            cases hD : decodeValV2 profileV2TargetEndian (.array (.int .i8 false) 4)
                [x0, x1, x2, x3] with
            | error k => rw [hD] at hRef; cases hRef
            | ok ov =>
              cases ov with
              | none => rw [hD] at hRef; cases hRef
              | some v =>
                rcases pb_decodeValV2_u8x4_init_inv hD with
                  ⟨b0, b1, b2, b3, p0, p1, p2, p3, rfl, rfl, rfl, rfl⟩
                exact ⟨aid, a, b0, b1, b2, b3, p0, p1, p2, p3,
                  rfl, hFind, hLive, hInB, hg0, hg1, hg2, hg3⟩

private theorem pb_arrayValEq_u8_byte (x y : UInt8) :
    arrayValEqV2 (.int .i8 false)
      (.scalar ⟨.i8, false, BitVec.ofNat 128 x.toNat⟩)
      (.scalar ⟨.i8, false, BitVec.ofNat 128 y.toNat⟩) = .ok (Nat.beq x.toNat y.toNat) := by
  have hxLt : x.toNat < 256 := x.toBitVec.isLt
  have hyLt : y.toNat < 256 := y.toBitVec.isLt
  have h1 : (truncateBits .i8 (BitVec.ofNat 128 x.toNat)).toNat = x.toNat := by
    rw [toNat_truncateBits, BitVec.toNat_ofNat]
    change (x.toNat % Nat.pow 2 128) % 256 = x.toNat
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hxLt (by decide)), Nat.mod_eq_of_lt hxLt]
  have h2 : (truncateBits .i8 (BitVec.ofNat 128 y.toNat)).toNat = y.toNat := by
    rw [toNat_truncateBits, BitVec.toNat_ofNat]
    change (y.toNat % Nat.pow 2 128) % 256 = y.toNat
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hyLt (by decide)), Nat.mod_eq_of_lt hyLt]
  unfold arrayValEqV2 evalBinOp
  dsimp only [decodeScalar]
  rw [ite_bool_false]; rotate_left; decide
  rw [ite_bool_false]; rotate_left; decide
  rw [ite_bool_false]; rotate_left; rfl
  rw [ite_bool_false]; rotate_left; rfl
  rw [h1, h2]
  have hBool : (Int.ofNat x.toNat == Int.ofNat y.toNat) = Nat.beq x.toNat y.toNat := by
    change (@decide (Int.ofNat x.toNat = Int.ofNat y.toNat) (Int.decEq _ _)) =
      Nat.beq x.toNat y.toNat
    cases h : Int.decEq (Int.ofNat x.toNat) (Int.ofNat y.toNat) with
    | isTrue hEq =>
      have hNat : x.toNat = y.toNat := Int.ofNat.inj hEq
      change true = Nat.beq x.toNat y.toNat
      rw [hNat, Nat.beq_refl]
    | isFalse hNe =>
      cases h2 : Nat.beq x.toNat y.toNat with
      | false => rfl
      | true => exact False.elim (hNe (congrArg Int.ofNat (Nat.eq_of_beq_eq_true h2)))
  rw [hBool]

/-! ## `Digest` Helpers -/

private abbrev pb_digestTy : MirTy :=
  .struct_ (StructLayout.mk 1530084049 4 0 [0]) [.array (.int .i8 false) 4]

private theorem pb_layoutOfTyV2_digest : layoutOfTyV2 pb_digestTy = some ⟨4, 0⟩ := by rfl

private theorem pb_bodyCallAdmitted_1 : bodyCallAdmittedV2 Captured.body_1 = true := by decide

private theorem pb_decodeValV2_digest (x0 x1 x2 x3 : AllocByte) :
    decodeValV2 profileV2TargetEndian pb_digestTy [x0, x1, x2, x3] =
      (match decodeValV2 profileV2TargetEndian (.array (.int .i8 false) 4) [x0, x1, x2, x3] with
       | .ok (some v) => .ok (some (.tuple [v]))
       | .ok none => .ok none
       | .error k => .error k) := by
  generalize hD : decodeValV2 profileV2TargetEndian (.array (.int .i8 false) 4) [x0, x1, x2, x3] = d
  rw [dv2_struct]
  rw [pb_layoutOfTyV2_digest]
  dsimp only
  rw [ite_bool_false]; rotate_left; rfl
  dsimp only [dsf_cons, dsf_nil, List.drop]
  rw [show layoutOfTyV2 (.array (.int .i8 false) 4) = some ⟨4, 0⟩ from rfl]
  dsimp only [List.take]
  rw [hD]
  cases d with
  | error k => rfl
  | ok o => cases o <;> rfl

private theorem pb_refValidInMem_digest_inv {m : MemoryState} {p : PtrVal}
    (hRef : refValidInMem m .shared pb_digestTy (.ptr p) = .ok ()) :
    ∃ (aid : AllocId) (a : Allocation) (b0 b1 b2 b3 : UInt8)
      (p0 p1 p2 p3 : Option AllocId),
      p.allocId = some aid ∧
      findAllocation aid m.allocations = some a ∧
      a.live = true ∧
      isInBounds a p.offsetBytes.toNat 4 = true ∧
      Trusted.MirSemantics.getElem? a.bytes p.offsetBytes.toNat = some (.init b0 p0) ∧
      Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + 1) = some (.init b1 p1) ∧
      Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + 2) = some (.init b2 p2) ∧
      Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + 3) = some (.init b3 p3) := by
  unfold refValidInMem at hRef
  dsimp only at hRef
  rw [ite_bool_false (b := !isSupportedV2PointeeTy pb_digestTy &&
      !isOwnedDataTyV2 pb_digestTy) (by decide)] at hRef
  rw [pb_layoutOfTyV2_digest] at hRef
  dsimp only at hRef
  cases hAid : p.allocId with
  | none =>
    rw [hAid] at hRef
    dsimp only at hRef
    split at hRef
    · cases hRef
    · split at hRef
      · cases hRef
      · cases hRef
  | some aid =>
    rw [hAid] at hRef
    dsimp only at hRef
    cases hFind : findAllocation aid m.allocations with
    | none => rw [hFind] at hRef; cases hRef
    | some a =>
      rw [hFind] at hRef
      dsimp only at hRef
      cases hBad : (!a.live || !isInBounds a p.offsetBytes.toNat 4 ||
          !isAligned a p.offsetBytes.toNat 0) with
      | true => rw [hBad] at hRef; cases hRef
      | false =>
        rw [hBad] at hRef
        rw [ite_bool_false] at hRef; rotate_left; rfl
        have hLive : a.live = true := by
          cases hL : a.live with
          | true => rfl
          | false => rw [hL] at hBad; cases hBad
        have hInB : isInBounds a p.offsetBytes.toNat 4 = true := by
          cases hI : isInBounds a p.offsetBytes.toNat 4 with
          | true => rfl
          | false => rw [hI] at hBad; cases hL : a.live <;> rw [hL] at hBad <;> cases hBad
        have hLe : p.offsetBytes.toNat + 4 ≤ a.bytes.length := le_of_ble_true hInB
        have hDropLen : ((a.bytes.drop p.offsetBytes.toNat).take 4).length = 4 := by
          have : ∀ (off : Nat) (bs : List AllocByte), off + 4 ≤ bs.length →
              ((bs.drop off).take 4).length = 4 := by
            intro off bs h
            induction off generalizing bs with
            | zero =>
              cases bs with | nil => cases h | cons _ r0 =>
              cases r0 with
              | nil => dsimp only [List.length] at h; exact absurd h (by decide)
              | cons _ r1 =>
                cases r1 with
                | nil => dsimp only [List.length] at h; exact absurd h (by decide)
                | cons _ r2 =>
                  cases r2 with
                  | nil => dsimp only [List.length] at h; exact absurd h (by decide)
                  | cons _ _ => rfl
            | succ k ih =>
              cases bs with | nil => cases h | cons _ tl =>
              exact ih tl (Nat.le_of_succ_le_succ (by rw [Nat.succ_add] at h; exact h))
          exact this p.offsetBytes.toNat a.bytes hLe
        cases hS : (a.bytes.drop p.offsetBytes.toNat).take 4 with
        | nil => rw [hS] at hDropLen; cases hDropLen
        | cons x0 r0 => cases r0 with | nil => rw [hS] at hDropLen; cases hDropLen | cons x1 r1 =>
          cases r1 with | nil => rw [hS] at hDropLen; cases hDropLen | cons x2 r2 =>
          cases r2 with | nil => rw [hS] at hDropLen; cases hDropLen | cons x3 r3 =>
          cases r3 with
          | cons _ _ => rw [hS] at hDropLen; cases hDropLen
          | nil =>
            rw [hS] at hRef
            rcases pb_getElem_four_of_drop_take_four hLe hS with ⟨hg0, hg1, hg2, hg3⟩
            rw [ite_bool_false] at hRef; rotate_left; rfl
            rw [pb_decodeValV2_digest] at hRef
            cases hD : decodeValV2 profileV2TargetEndian (.array (.int .i8 false) 4)
                [x0, x1, x2, x3] with
            | error k => rw [hD] at hRef; cases hRef
            | ok ov =>
              cases ov with
              | none => rw [hD] at hRef; cases hRef
              | some v =>
                rcases pb_decodeValV2_u8x4_init_inv hD with
                  ⟨b0, b1, b2, b3, p0, p1, p2, p3, rfl, rfl, rfl, rfl⟩
                exact ⟨aid, a, b0, b1, b2, b3, p0, p1, p2, p3,
                  rfl, hFind, hLive, hInB, hg0, hg1, hg2, hg3⟩

private abbrev pb_arr (b0 b1 b2 b3 : UInt8) : List Val :=
  [.scalar ⟨.i8, false, BitVec.ofNat 128 b0.toNat⟩,
   .scalar ⟨.i8, false, BitVec.ofNat 128 b1.toNat⟩,
   .scalar ⟨.i8, false, BitVec.ofNat 128 b2.toNat⟩,
   .scalar ⟨.i8, false, BitVec.ofNat 128 b3.toNat⟩]

private theorem pb_isAligned_zero (a : Allocation) (off : Nat) : isAligned a off 0 = true := by
  unfold isAligned
  change (Nat.ble 0 a.alignLog2 && Nat.beq (off % 1) 0) = true
  rw [Nat.mod_one, Nat.beq_refl, Nat.ble_eq.mpr (Nat.zero_le _)]
  rfl

private theorem pb_refValid_arr_of {m : MemoryState} {p : PtrVal} {aid : AllocId}
    {a : Allocation} {off : Nat} {b0 b1 b2 b3 : UInt8} {p0 p1 p2 p3 : Option AllocId}
    (hId : p.allocId = some aid) (hOff : p.offsetBytes.toNat = off)
    (hFind : findAllocation aid m.allocations = some a) (hLive : a.live = true)
    (hInB : isInBounds a off 4 = true)
    (hg0 : Trusted.MirSemantics.getElem? a.bytes off = some (.init b0 p0))
    (hg1 : Trusted.MirSemantics.getElem? a.bytes (off + 1) = some (.init b1 p1))
    (hg2 : Trusted.MirSemantics.getElem? a.bytes (off + 2) = some (.init b2 p2))
    (hg3 : Trusted.MirSemantics.getElem? a.bytes (off + 3) = some (.init b3 p3)) :
    refValidInMem m .shared (.array (.int .i8 false) 4) (.ptr p) = .ok () := by
  unfold refValidInMem
  dsimp only
  rw [ite_bool_false (b := !isSupportedV2PointeeTy (.array (.int .i8 false) 4) &&
      !isOwnedDataTyV2 (.array (.int .i8 false) 4))
    (by decide), (show layoutOfTyV2 (.array (.int .i8 false) 4) = some ⟨4, 0⟩
      from rfl)]
  dsimp only
  rw [hId]; dsimp only
  rw [hFind]; dsimp only
  rw [hOff]
  rw [ite_bool_false]; rotate_left; (rw [hLive, hInB, pb_isAligned_zero]; rfl)
  rw [ite_bool_false]; rotate_left; rfl
  rw [pb_drop_take_four_of_getElem hg0 hg1 hg2 hg3]
  rw [pb_decodeValV2_u8x4_init b0 b1 b2 b3 p0 p1 p2 p3]
  rfl

private theorem pb_loadIndirect_arr_of {m : MemoryState} {aid : AllocId}
    {a : Allocation} {off : Nat} {b0 b1 b2 b3 : UInt8} {p0 p1 p2 p3 : Option AllocId}
    (hFind : findAllocation aid m.allocations = some a) (hLive : a.live = true)
    (hInB : isInBounds a off 4 = true)
    (hg0 : Trusted.MirSemantics.getElem? a.bytes off = some (.init b0 p0))
    (hg1 : Trusted.MirSemantics.getElem? a.bytes (off + 1) = some (.init b1 p1))
    (hg2 : Trusted.MirSemantics.getElem? a.bytes (off + 2) = some (.init b2 p2))
    (hg3 : Trusted.MirSemantics.getElem? a.bytes (off + 3) = some (.init b3 p3)) :
    loadIndirectV2 m (.array (.int .i8 false) 4) ⟨aid, off⟩ =
      .ok (some (.array (pb_arr b0 b1 b2 b3))) := by
  unfold loadIndirectV2
  dsimp only [lv2_int, lv2_array, lv2_struct, layoutOfArrayV2, layoutOfTy, intLayout]
  unfold readBytes
  rw [hFind]; dsimp only
  rw [ite_bool_false]; rotate_left; rfl
  rw [ite_bool_false]; rotate_left; (rw [hLive, hInB, pb_isAligned_zero]; rfl)
  rw [pb_drop_take_four_of_getElem hg0 hg1 hg2 hg3]
  exact pb_decodeValV2_u8x4_init b0 b1 b2 b3 p0 p1 p2 p3

private theorem pb_valEq_ok (b0 b1 b2 b3 c0 c1 c2 c3 : UInt8) :
    ∃ r : Bool, valEqListWith (arrayValEqV2 (.int .i8 false))
      (pb_arr b0 b1 b2 b3) (pb_arr c0 c1 c2 c3) = .ok r := by
  dsimp only [pb_arr, valEqListWith]
  rw [pb_arrayValEq_u8_byte b0 c0, pb_arrayValEq_u8_byte b1 c1,
    pb_arrayValEq_u8_byte b2 c2, pb_arrayValEq_u8_byte b3 c3]
  cases Nat.beq b0.toNat c0.toNat <;> cases Nat.beq b1.toNat c1.toNat <;>
    cases Nat.beq b2.toNat c2.toNat <;> cases Nat.beq b3.toNat c3.toNat <;> exact ⟨_, rfl⟩

private theorem pb_ofNat_toNat_add_zero (o : UInt64) :
    (UInt64.ofNat (o.toNat + 0)).toNat = o.toNat := by
  rw [Nat.add_zero]
  cases o with
  | ofBitVec bv =>
    change (BitVec.ofNat 64 bv.toNat).toNat = bv.toNat
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt bv.isLt

private abbrev pb_refDigestTy : MirTy := .ref .shared pb_digestTy

private theorem pb_digest_args_inv {body : Body} {q : Query}
    (hParams : (body.locals.drop 1).take body.argumentCount = [pb_refDigestTy, pb_refDigestTy])
    (hValid : ValidEntryArgsV2 body q) :
    ∃ (pa pb : PtrVal) (aa ab : AllocId) (allocA allocB : Allocation)
      (b0 b1 b2 b3 c0 c1 c2 c3 : UInt8) (p0 p1 p2 p3 r0 r1 r2 r3 : Option AllocId),
      q.args = [.ptr pa, .ptr pb] ∧
      checkValV2 (.ptr pa) pb_refDigestTy = true ∧
      checkValV2 (.ptr pb) pb_refDigestTy = true ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared pb_digestTy (.ptr pa) = .ok () ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared pb_digestTy (.ptr pb) = .ok () ∧
      pa.allocId = some aa ∧
      findAllocation aa (entryMemoryWithCaller q.callerMem).allocations = some allocA ∧
      allocA.live = true ∧
      isInBounds allocA pa.offsetBytes.toNat 4 = true ∧
      Trusted.MirSemantics.getElem? allocA.bytes pa.offsetBytes.toNat = some (.init b0 p0) ∧
      Trusted.MirSemantics.getElem? allocA.bytes (pa.offsetBytes.toNat + 1) = some (.init b1 p1) ∧
      Trusted.MirSemantics.getElem? allocA.bytes (pa.offsetBytes.toNat + 2) = some (.init b2 p2) ∧
      Trusted.MirSemantics.getElem? allocA.bytes (pa.offsetBytes.toNat + 3) = some (.init b3 p3) ∧
      pb.allocId = some ab ∧
      findAllocation ab (entryMemoryWithCaller q.callerMem).allocations = some allocB ∧
      allocB.live = true ∧
      isInBounds allocB pb.offsetBytes.toNat 4 = true ∧
      Trusted.MirSemantics.getElem? allocB.bytes pb.offsetBytes.toNat = some (.init c0 r0) ∧
      Trusted.MirSemantics.getElem? allocB.bytes (pb.offsetBytes.toNat + 1) = some (.init c1 r1) ∧
      Trusted.MirSemantics.getElem? allocB.bytes (pb.offsetBytes.toNat + 2) = some (.init c2 r2) ∧
      Trusted.MirSemantics.getElem? allocB.bytes (pb.offsetBytes.toNat + 3) =
        some (.init c3 r3) := by
  let ⟨_, hArgs, hRefs, _, _⟩ := hValid
  change checkArgsMatchV2 q.args ((body.locals.drop 1).take body.argumentCount) = true at hArgs
  change refsValidInMemList (entryMemoryWithCaller q.callerMem)
    ((body.locals.drop 1).take body.argumentCount) q.args = true at hRefs
  rw [hParams] at hArgs hRefs
  cases hList : q.args with
  | nil => rw [hList] at hArgs; cases hArgs
  | cons v0 rest =>
    cases rest with
    | nil =>
      rw [hList] at hArgs
      dsimp only [checkArgsMatchV2] at hArgs
      cases hV0 : checkValV2 v0 pb_refDigestTy <;> rw [hV0] at hArgs <;> cases hArgs
    | cons v1 rest2 =>
      cases rest2 with
      | cons _ _ =>
        rw [hList] at hArgs
        dsimp only [checkArgsMatchV2] at hArgs
        cases hV0 : checkValV2 v0 pb_refDigestTy <;> rw [hV0] at hArgs
        · cases hArgs
        · cases hV1 : checkValV2 v1 pb_refDigestTy <;> rw [hV1] at hArgs <;> cases hArgs
      | nil =>
        rw [hList] at hArgs hRefs
        dsimp only [checkArgsMatchV2] at hArgs
        cases hV0 : checkValV2 v0 pb_refDigestTy with
        | false => rw [hV0] at hArgs; cases hArgs
        | true =>
          rw [hV0] at hArgs
          cases hV1 : checkValV2 v1 pb_refDigestTy with
          | false => rw [hV1] at hArgs; cases hArgs
          | true =>
            let ⟨pa, hva, _⟩ := pb_checkValV2_ref_ptr_inv (hNonSlice := fun _ h => by cases h) hV0
            let ⟨pb, hvb, _⟩ := pb_checkValV2_ref_ptr_inv (hNonSlice := fun _ h => by cases h) hV1
            subst hva; subst hvb
            dsimp only [refsValidInMemList, refsValidInMem] at hRefs
            cases hRA : refValidInMem (entryMemoryWithCaller q.callerMem) .shared pb_digestTy
                (.ptr pa) with
            | error _ => rw [hRA] at hRefs; cases hRefs
            | ok _ =>
              rw [hRA] at hRefs
              cases hRB : refValidInMem (entryMemoryWithCaller q.callerMem) .shared
                  pb_digestTy (.ptr pb) with
              | error _ => rw [hRB] at hRefs; cases hRefs
              | ok _ =>
                rcases pb_refValidInMem_digest_inv hRA with
                  ⟨aa, allocA, b0, b1, b2, b3, p0, p1, p2, p3, hPaId, hFindA, hLiveA, hInBA,
                    hga0, hga1, hga2, hga3⟩
                rcases pb_refValidInMem_digest_inv hRB with
                  ⟨ab, allocB, c0, c1, c2, c3, r0, r1, r2, r3, hPbId, hFindB, hLiveB, hInBB,
                    hgb0, hgb1, hgb2, hgb3⟩
                exact ⟨pa, pb, aa, ab, allocA, allocB, b0, b1, b2, b3, c0, c1, c2, c3,
                  p0, p1, p2, p3, r0, r1, r2, r3, rfl, hV0, hV1, hRA, hRB,
                  hPaId, hFindA, hLiveA, hInBA, hga0, hga1, hga2, hga3,
                  hPbId, hFindB, hLiveB, hInBB, hgb0, hgb1, hgb2, hgb3⟩

/-! ## Body 1: `<Digest as PartialEq>::eq` -/

private theorem digest_eq_correct (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    match q.args with
    | [.ptr pa, .ptr pb] =>
      match pa.allocId, pb.allocId with
      | some aa, some ab =>
        ∃ a b : List Val,
          loadIndirectV2 (entryMemoryWithCaller q.callerMem)
            (.array (.int .i8 false) 4) ⟨aa, pa.offsetBytes.toNat⟩ =
              .ok (some (.array a)) ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem)
            (.array (.int .i8 false) 4) ⟨ab, pb.offsetBytes.toNat⟩ =
              .ok (some (.array b)) ∧
          BehaviorV2 (entryProgForBody Captured.program 1) q
            (TerminalOut.returned ⟨.bool (Spec.arrayBytesEq a b), q.callerMem⟩)
      | _, _ => False
    | _ => False := by
  rcases pb_digest_args_inv (body := Captured.body_1) rfl hValid with
    ⟨pa, pb, aa, ab, allocA, allocB, b0, b1, b2, b3, c0, c1, c2, c3,
      p0, p1, p2, p3, r0, r1, r2, r3, hList, hV0, hV1, hRA, hRB,
      hPaId, hFindA, hLiveA, hInBA, hga0, hga1, hga2, hga3,
      hPbId, hFindB, hLiveB, hInBB, hgb0, hgb1, hgb2, hgb3⟩
  let ⟨hCM, hArgs, hRefs, hDisj, _⟩ := hValid
  have hLoadA := pb_loadIndirect_arr_of hFindA hLiveA hInBA hga0 hga1 hga2 hga3
  have hLoadB := pb_loadIndirect_arr_of hFindB hLiveB hInBB hgb0 hgb1 hgb2 hgb3
  rcases pb_valEq_ok b0 b1 b2 b3 c0 c1 c2 c3 with ⟨res, hRes⟩
  have hEqSpec : Spec.arrayBytesEq (pb_arr b0 b1 b2 b3) (pb_arr c0 c1 c2 c3) = res := by
    unfold Spec.arrayBytesEq
    rw [hRes]
  let expectedOut : TerminalOut := .returned ⟨.bool res, q.callerMem⟩
  have hInit : initStateV2 (entryProgForBody Captured.program 1) q =
      .ok ⟨[⟨1, 0, 0, initLocalsLoop Captured.body_1 q.args 0 Captured.body_1.locals,
        none, none, none⟩],
        q.callerMem, entryMemoryWithCaller q.callerMem⟩ := by
    apply initStateV2_ok_of (p := entryProgForBody Captured.program 1) (q := q)
      (body := Captured.body_1) (by rfl) (by rfl) hCM (by rfl) (by rfl) (by rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hArgs
    · exact hRefs
    · exact hDisj
  have hLocs : initLocalsLoop Captured.body_1 q.args 0 Captured.body_1.locals =
      [.immediate none, .immediate (some (.ptr pa)), .immediate (some (.ptr pb)),
        .dead, .dead] := by
    rw [hList]; rfl
  have hExec : execProgV2 (entryProgForBody Captured.program 1) 20 q
      (fun o => o = expectedOut) := by
    unfold execProgV2
    rw [hInit, hLocs]
    -- bb0 stmt 0: storageLive 3
    apply execOutcomeStateV2_step (by rfl)
    -- bb0 stmt 1
    apply execOutcomeStateV2_step (by
      -- Visit instance arguments too, so that the `Decidable` instance of the
      -- `&mut`-through-downcast refusal stays in step with its condition.
      dsimp (config := { instances := true }) only [evalStepV2, activeFrameBody,
          attachCallers, List.cons_append, List.nil_append, entryProgForBody,
          Captured.program, Captured.body_1, List.append,
          Trusted.MirSemantics.getElem?, evalStatementV2, resolvePlaceDestV2,
          resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2, evalRvalueV2,
          evalRefRvalueV2, placeAddrV2]
      -- A non-packed, non-subslice shared borrow passes the alignment,
      -- subslice, and `&mut`-through-downcast guards of `evalRefRvalueV2`.
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_shared_mut_guard]
      rw [ite_bool_false]; rotate_left; rfl
      rw [pb_layoutOfTyV2_digest]
      rw [show projectMemoryLayoutV2 pb_digestTy [.field 0 (.array (.int .i8 false) 4)] =
        .ok (.array (.int .i8 false) 4, 0) from rfl]
      dsimp only
      rw [hPaId]; dsimp only
      rw [hFindA]; dsimp only
      rw [ite_bool_false]; rotate_left; (rw [hLiveA, hInBA, pb_isAligned_zero]; rfl)
      dsimp only
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_bool_false]; rotate_left; decide
      rw [pb_refValid_arr_of
        (p := { allocId := some aa, offsetBytes := UInt64.ofNat (pa.offsetBytes.toNat + 0) })
        rfl (pb_ofNat_toNat_add_zero _) hFindA hLiveA hInBA hga0 hga1 hga2 hga3]
      dsimp only
      rw [writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)]; rfl)
    -- bb0 stmt 2: storageLive 4
    apply execOutcomeStateV2_step (by rfl)
    -- bb0 stmt 3
    apply execOutcomeStateV2_step (by
      -- Visit instance arguments too, so that the `Decidable` instance of the
      -- `&mut`-through-downcast refusal stays in step with its condition.
      dsimp (config := { instances := true }) only [evalStepV2, activeFrameBody,
          attachCallers, List.cons_append, List.nil_append, entryProgForBody,
          Captured.program, Captured.body_1, List.append,
          Trusted.MirSemantics.getElem?, evalStatementV2, resolvePlaceDestV2,
          resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2, evalRvalueV2,
          evalRefRvalueV2, placeAddrV2]
      -- A non-packed, non-subslice shared borrow passes the alignment,
      -- subslice, and `&mut`-through-downcast guards of `evalRefRvalueV2`.
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_shared_mut_guard]
      rw [ite_bool_false]; rotate_left; rfl
      rw [pb_layoutOfTyV2_digest]
      rw [show projectMemoryLayoutV2 pb_digestTy [.field 0 (.array (.int .i8 false) 4)] =
        .ok (.array (.int .i8 false) 4, 0) from rfl]
      dsimp only
      rw [hPbId]; dsimp only
      rw [hFindB]; dsimp only
      rw [ite_bool_false]; rotate_left; (rw [hLiveB, hInBB, pb_isAligned_zero]; rfl)
      dsimp only
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_bool_false]; rotate_left; decide
      rw [pb_refValid_arr_of
        (p := { allocId := some ab, offsetBytes := UInt64.ofNat (pb.offsetBytes.toNat + 0) })
        rfl (pb_ofNat_toNat_add_zero _) hFindB hLiveB hInBB hgb0 hgb1 hgb2 hgb3]
      dsimp only
      rw [writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)]; rfl)
    -- bb0 terminator: coreCall arrayEq
    apply execOutcomeStateV2_step (by
      dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
          List.nil_append, entryProgForBody, Captured.program, Captured.body_1,
        List.append, Trusted.MirSemantics.getElem?]
      rw [ite_bool_true]; rotate_left; decide
      dsimp only [evalTerminatorV2, Trusted.MirSemantics.getElem?]
      rw [ite_bool_false]; rotate_left; rfl
      dsimp only [evalArgOperandsV2, evalOperandToSlotV2]
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by decide) (by rfl)]
      dsimp only [evalArgOperandsV2, evalOperandToSlotV2]
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by decide) (by rfl)]
      dsimp only [argValues, Trusted.MirSemantics.getElem?, execCoreCallOpWithVTablesOutcome, execCoreCallOpWithMemOutcome,
        execAllocCoreCallOutcome, execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
        execCoreCallOp]
      rw [ite_bool_false]; rotate_left; decide
      rw [pb_refValid_arr_of
        (p := { allocId := some aa, offsetBytes := UInt64.ofNat (pa.offsetBytes.toNat + 0) })
        rfl (pb_ofNat_toNat_add_zero _) hFindA hLiveA hInBA hga0 hga1 hga2 hga3]
      rw [pb_refValid_arr_of
        (p := { allocId := some ab, offsetBytes := UInt64.ofNat (pb.offsetBytes.toNat + 0) })
        rfl (pb_ofNat_toNat_add_zero _) hFindB hLiveB hInBB hgb0 hgb1 hgb2 hgb3]
      dsimp only
      rw [pb_ofNat_toNat_add_zero, pb_ofNat_toNat_add_zero, hLoadA, hLoadB]
      dsimp only
      rw [hRes]
      dsimp only
      rw [writePlaceV2_immediate_ok (by rfl) (by rfl) (by rfl)]
      rfl)
    -- bb1: storageDead 4, storageDead 3
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    -- bb1: return
    apply execOutcomeStateV2_done (by
      dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
          List.nil_append, entryProgForBody, Captured.program, Captured.body_1,
        List.append, Trusted.MirSemantics.getElem?]
      rw [evalTerminatorV2_return_ok (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl) (by rfl)]
      rw [extractCallerMemory_entry q.callerMem hCM]
      rw [ite_bool_true]; rotate_left; rfl)
    rfl
  have hRes1 := spec_and_behaviorV2_of_exec_eq hExec
  refine ⟨hRes1.1, ?_⟩
  rw [hList]
  dsimp only
  rw [hPaId, hPbId]
  dsimp only
  refine ⟨pb_arr b0 b1 b2 b3, pb_arr c0 c1 c2 c3, hLoadA, hLoadB, ?_⟩
  rw [hEqSpec]
  exact hRes1.2.1

/-! ## Body 0: `digests_same` (`a == b` on `&Digest`)

`_3 = &_1` and `_4 = &_2` move the `&Digest` arguments into fresh stack
allocations (`promoteLocalToMemory`). The `.callVia (.refPartialEq false)`
terminator then checks the two `&&Digest` arguments, loads the `&Digest`
values back out of those slots, and calls body 1 with them. The callee reads
the caller's digests in the memory with the two slots appended, and the final
return drops them again (`extractReturnMemoryV2`). -/

/-- `evalCallViaV2` of a `.refPartialEq` call whose argument checks pass. -/
private theorem pb_evalCallViaV2_ok {p : Program} {body calleeBody : Body}
    {frame : FrameState} {callers : List FrameState} {mem mem1 : MemoryState}
    {cm : CallerMemory} {callee : DefId} {args : List Operand} {dst : Place}
    {t : BasicBlockId} {neg : Bool} {outerArgs typedArgs : List (MirTy × Val)}
    {locals1 calleeLocals : List LocalSlot}
    (hDst : Trusted.MirSemantics.getElem? body.locals dst.localId = some .bool)
    (hCallee : Trusted.MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hAdm : bodyCallAdmittedV2 calleeBody = true)
    (hRet : Trusted.MirSemantics.getElem? calleeBody.locals 0 = some .bool)
    (hEval : evalArgOperandsV2 body.locals frame.locals mem args =
      .ok (outerArgs, locals1, mem1))
    (hORefs : refsValidInMemList mem1 (argTypes outerArgs) (argValues outerArgs) = true)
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
    {u : UnwindAction} {v : Option Val}
    (hU : (match u with | .cleanup _ => false | _ => true) = true)
    (hMv : moveDefinitelyDisjoint args dst = true)
    (hArity : args.length = 2)
    (hLive : Trusted.MirSemantics.getElem? locals1 dst.localId = some (.immediate v))
    (hInPlace : callInPlaceArgsV2 frame.locals args = false := by rfl)
    (hIndDst : localIsIndirectV2 frame.locals dst.localId = false := by rfl)
    (hVt : ((p.vtables.isEmpty && calleeBody.vtables.isEmpty) ||
      vtableDescListBeq calleeBody.vtables p.vtables) = true := by rfl) :
    evalCallViaV2 p body frame callers mem cm (.refPartialEq neg) callee args dst
        (some t) u =
      .step {
        frames := { defId := callee, blockIdx := 0, stmtIdx := 0, locals := calleeLocals,
                    retDst? := some dst, retTarget? := some t } ::
          { frame with locals := locals1 } :: callers
        callerMem := cm
        mem := mem1 } := by
  unfold evalCallViaV2
  cases u
  case cleanup b => exact absurd hU Bool.false_ne_true
  all_goals
    dsimp only
    rw [ite_bool_false (by rw [hMv]; rfl)]
    rw [ite_bool_false hInPlace, ite_bool_false hIndDst]
    rw [hDst, hCallee]
    dsimp only
    rw [ite_bool_false (by unfold bodyCallAdmittedWithProgramV2; rw [hAdm, hVt]; rfl), hRet]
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

private noncomputable def ptrBytes (p : PtrVal) : List AllocByte :=
  (encodeUInt .little 8 p.offsetBytes.toNat).map
    (fun b => AllocByte.init b p.allocId)

private theorem ptrBytes_length (p : PtrVal) : (ptrBytes p).length = 8 := rfl

private theorem encodeValV2_refDigest (p : PtrVal) (hW : p.width = .isize) :
    encodeValV2 profileV2TargetEndian pb_refDigestTy (.ptr p) = .ok (ptrBytes p) := by
  cases p with
  | mk prov off w =>
    cases hW; rfl

private theorem decodeValV2_ptrBytes_refDigest (p : PtrVal) (hW : p.width = .isize) :
    decodeValV2 profileV2TargetEndian pb_refDigestTy (ptrBytes p) =
      .ok (some (.ptr p)) := by
  cases p with
  | mk prov off w =>
    cases hW
    have hNe : encodeUInt .little 8 off.toNat ≠ [] := by
      intro h; cases h
    dsimp only [ptrBytes, decodeValV2, decodePtrLikeV2, isUnsizedTy, pb_refDigestTy,
      pb_digestTy]
    rw [ite_bool_false (by rfl), re_initBytes_map_init,
      re_readPtrProv_all_eq prov _ hNe]
    dsimp only
    rw [re_decode_le8]; rfl

/-- A `&Digest` whose four bytes are initialized in `m` is valid in `m`. -/
private theorem pb_refValid_digest_of {m : MemoryState} {p : PtrVal} {aid : AllocId}
    {a : Allocation} {b0 b1 b2 b3 : UInt8} {p0 p1 p2 p3 : Option AllocId}
    (hId : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a) (hLive : a.live = true)
    (hInB : isInBounds a p.offsetBytes.toNat 4 = true)
    (hg0 : Trusted.MirSemantics.getElem? a.bytes p.offsetBytes.toNat = some (.init b0 p0))
    (hg1 : Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + 1) =
      some (.init b1 p1))
    (hg2 : Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + 2) =
      some (.init b2 p2))
    (hg3 : Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + 3) =
      some (.init b3 p3)) :
    refValidInMem m .shared pb_digestTy (.ptr p) = .ok () := by
  unfold refValidInMem
  dsimp only
  rw [ite_bool_false (b := !isSupportedV2PointeeTy pb_digestTy &&
      !isOwnedDataTyV2 pb_digestTy) (by decide)]
  rw [pb_layoutOfTyV2_digest]
  dsimp only
  rw [hId]; dsimp only
  rw [hFind]; dsimp only
  rw [ite_bool_false]; rotate_left; (rw [hLive, hInB, pb_isAligned_zero]; rfl)
  rw [ite_bool_false]; rotate_left; rfl
  rw [pb_drop_take_four_of_getElem hg0 hg1 hg2 hg3, pb_decodeValV2_digest,
    pb_decodeValV2_u8x4_init b0 b1 b2 b3 p0 p1 p2 p3]
  rfl

/-- The inner-reference check of an `&&Digest` (`ptrValidInMemFromV2`). -/
private theorem pb_sharedPtrValid_digest_of {m : MemoryState}
    {outerVis : List AllocId} {p : PtrVal}
    {aid : AllocId} {a : Allocation} {b0 b1 b2 b3 : UInt8}
    {p0 p1 p2 p3 : Option AllocId}
    (hId : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a) (hLive : a.live = true)
    (hInB : isInBounds a p.offsetBytes.toNat 4 = true)
    (hg0 : Trusted.MirSemantics.getElem? a.bytes p.offsetBytes.toNat = some (.init b0 p0))
    (hg1 : Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + 1) =
      some (.init b1 p1))
    (hg2 : Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + 2) =
      some (.init b2 p2))
    (hg3 : Trusted.MirSemantics.getElem? a.bytes (p.offsetBytes.toNat + 3) =
      some (.init b3 p3)) :
    ptrValidInMemFromV2 m false outerVis pb_digestTy p = .ok () := by
  unfold ptrValidInMemFromV2
  rw [ite_bool_false (b := !isSupportedV2PointeeTy pb_digestTy &&
      !isOwnedDataTyV2 pb_digestTy) (by decide)]
  rw [pb_layoutOfTyV2_digest]
  dsimp only
  rw [hId]; dsimp only
  rw [hFind]; dsimp only
  rw [ite_bool_false]; rotate_left; (rw [hLive, hInB, pb_isAligned_zero]; rfl)
  rw [ite_bool_false]; rotate_left; rfl
  rw [pb_drop_take_four_of_getElem hg0 hg1 hg2 hg3, pb_decodeValV2_digest,
    pb_decodeValV2_u8x4_init b0 b1 b2 b3 p0 p1 p2 p3]
  rfl

/-- An `&&Digest` pointing at a slot that holds a valid `&Digest` is valid. -/
private theorem outerRefValid_of {m : MemoryState} {p : PtrVal} {aid : AllocId}
    {a : Allocation} {pIn : PtrVal}
    (hId : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a)
    (hOk : (!a.live || !isInBounds a p.offsetBytes.toNat 8 ||
      !isAligned a p.offsetBytes.toNat 3) = false)
    (hSlice : (a.bytes.drop p.offsetBytes.toNat).take 8 = ptrBytes pIn)
    (hW : pIn.width = .isize)
    (hIn : ptrValidInMemFromV2 m false [aid] pb_digestTy pIn = .ok ()) :
    refValidInMem m .shared pb_refDigestTy (.ptr p) = .ok () := by
  unfold refValidInMem
  dsimp only
  rw [ite_bool_false]; rotate_left; rfl
  rw [hId]; dsimp only
  rw [hFind]; dsimp only
  rw [ite_bool_false]; rotate_left; exact hOk
  rw [hSlice, decodeValV2_ptrBytes_refDigest pIn hW]
  exact hIn

/-- Load the `&Digest` back out of its slot. -/
private theorem loadOuter_of {m : MemoryState} {aid : AllocId} {off : Nat}
    {a : Allocation} {pIn : PtrVal}
    (hFind : findAllocation aid m.allocations = some a)
    (hOk : (!a.live || !isInBounds a off 8 || !isAligned a off 3) = false)
    (hSlice : (a.bytes.drop off).take 8 = ptrBytes pIn)
    (hW : pIn.width = .isize) :
    loadIndirectV2 m pb_refDigestTy ⟨aid, off⟩ = .ok (some (.ptr pIn)) := by
  unfold loadIndirectV2 readBytes
  rw [show layoutOfTyV2 pb_refDigestTy = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [hFind]; dsimp only
  rw [ite_bool_false]; rotate_left; rfl
  rw [ite_bool_false]; rotate_left; exact hOk
  dsimp only
  rw [hSlice]
  exact decodeValV2_ptrBytes_refDigest pIn hW

/-- Store a `&Digest` into a fresh 8-byte slot appended after `pref`. -/
private theorem store_ref_fresh {pref : List Allocation} {nidX : AllocId} {pIn : PtrVal}
    (hLt : ∀ a ∈ pref, a.allocId < nidX) (hW : pIn.width = .isize) :
    storeIndirectV2 ⟨nidX + 1, pref ++ [⟨nidX, 3, .mut, List.replicate 8 .uninit, true⟩], []⟩
      pb_refDigestTy ⟨nidX, 0⟩ (.ptr pIn) =
      .ok ⟨nidX + 1, pref ++ [⟨nidX, 3, .mut, ptrBytes pIn, true⟩], []⟩ := by
  have hLen := ptrBytes_length pIn
  unfold storeIndirectV2
  rw [encodeValV2_refDigest pIn hW]
  unfold writeBytes
  change (match findAllocation nidX
      (pref ++ [⟨nidX, 3, .mut, List.replicate 8 .uninit, true⟩]) with
    | none => Except.error FaultKind.undefined
    | some a => _) = _
  rw [re_findAllocation_append_of_lt hLt]
  dsimp only [findAllocation]; rw [Nat.beq_refl]
  dsimp only [isInBounds, isAligned, Mutability.beq, List.length_replicate]
  have hRep : replaceAllocation
      { allocId := nidX, alignLog2 := 3, mutability := .mut,
        bytes := ptrBytes pIn ++ (List.replicate 8 .uninit).drop (ptrBytes pIn).length,
        live := true }
      (pref ++ [⟨nidX, 3, .mut, List.replicate 8 .uninit, true⟩]) =
      pref ++ [⟨nidX, 3, .mut, ptrBytes pIn, true⟩] := by
    rw [re_replaceAllocation_append_of_lt hLt]
    dsimp only [replaceAllocation]; rw [Nat.beq_refl]
    rw [hLen]; rfl
  change (if false = true then Except.error FaultKind.undefined else
    Except.ok (MemoryState.mk (nidX + 1)
      (replaceAllocation
        ⟨nidX, 3, .mut, ptrBytes pIn ++ (List.replicate 8 .uninit).drop
          (ptrBytes pIn).length, true⟩
        (pref ++ [⟨nidX, 3, .mut, List.replicate 8 .uninit, true⟩])) [])) = _
  rw [hRep]; rfl

/-- `promoteLocalToMemory` of an initialized `&Digest` local. -/
private theorem promote_ref_fresh {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {m m' : MemoryState} {lid : LocalId}
    {nidX : AllocId} {pIn : PtrVal}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some pb_refDigestTy)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some (.ptr pIn))))
    (hNid : m.nextAllocId = nidX)
    (hStore : storeIndirectV2
      ⟨nidX + 1, m.allocations ++ [⟨nidX, 3, .mut, List.replicate 8 .uninit, true⟩], m.exposedAllocs⟩
      pb_refDigestTy ⟨nidX, 0⟩ (.ptr pIn) = .ok m')
    (hSet : Trusted.MirSemantics.setElem? locals lid (.indirect ⟨nidX, 0⟩) =
      some locals') :
    promoteLocalToMemory bodyLocals locals m lid =
      .ok (pb_refDigestTy, ⟨nidX, 0⟩, locals', m') := by
  subst hNid
  unfold promoteLocalToMemory
  rw [hTy, hSlot]
  dsimp only
  rw [show layoutOfTyV2 pb_refDigestTy = some ⟨8, 3⟩ from rfl]
  change (match storeIndirectV2
      ⟨m.nextAllocId + 1,
        m.allocations ++ [⟨m.nextAllocId, 3, .mut, List.replicate 8 .uninit, true⟩], m.exposedAllocs⟩
      pb_refDigestTy ⟨m.nextAllocId, 0⟩ (.ptr pIn) with
    | Except.error k => Except.error k
    | Except.ok mem2 =>
      match Trusted.MirSemantics.setElem? locals lid
          (LocalSlot.indirect ⟨m.nextAllocId, 0⟩) with
      | some locals1 =>
        Except.ok (pb_refDigestTy, MemPlace.mk m.nextAllocId 0, locals1, mem2)
      | none => Except.error FaultKind.unsupported) = _
  rw [hStore]; dsimp only; rw [hSet]

/-- `&local` of an `&Digest` local. -/
private theorem evalRvalue_ref_local {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {m m' : MemoryState} {lid : LocalId}
    {mp : MemPlace}
    (hProm : promoteLocalToMemory bodyLocals locals m lid =
      .ok (pb_refDigestTy, mp, locals', m'))
    (hRef : refValidInMem m' .shared pb_refDigestTy
      (.ptr ⟨some mp.allocId, UInt64.ofNat mp.offset, .isize⟩) = .ok ()) :
    evalRvalueV2 bodyLocals locals m (.ref .shared pb_refDigestTy)
        (.ref .shared ⟨lid, []⟩) =
      .ok (.ptr ⟨some mp.allocId, UInt64.ofNat mp.offset, .isize⟩, locals', m') := by
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  rw [hProm]
  dsimp only
  rw [ite_bool_false]; rotate_left; rfl
  rw [hRef]

/-- `copy (*r)` of an `&&Digest` local `r`. -/
private theorem readPlaceV2_copy_deref {bodyLocals : List MirTy}
    {locals : List LocalSlot} {m : MemoryState} {lid : LocalId}
    {outer inner : PtrVal} {aid : AllocId}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (.ref .shared pb_refDigestTy))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some (.ptr outer))))
    (hId : outer.allocId = some aid)
    (hLoad : loadIndirectV2 m pb_refDigestTy ⟨aid, outer.offsetBytes.toNat⟩ =
      .ok (some (.ptr inner)))
    (hRef : refValidInMem m .shared pb_digestTy (.ptr inner) = .ok ()) :
    readPlaceV2 bodyLocals locals m false ⟨lid, [.deref]⟩ =
      .ok (pb_refDigestTy, some (.ptr inner), locals, m) := by
  have hB : refsValidInMem m pb_refDigestTy (.ptr inner) = true := by
    unfold refsValidInMem
    rw [hRef]
  unfold readPlaceV2
  rw [hTy, hSlot]
  dsimp only
  rw [ite_bool_false]; rotate_left; rfl
  rw [ite_bool_false]; rotate_left; rfl
  rw [ite_bool_false]; rotate_left; rfl
  rw [show layoutOfTyV2 pb_refDigestTy = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [hId]; dsimp only
  rw [hLoad]; dsimp only
  rw [hB]
  rfl

/-- Return from the outermost frame, keeping the frame-local allocations in
the final memory for `extractReturnMemoryV2` to drop. -/
private theorem evalTerminatorV2_return_frame {body : Body} {bb : BasicBlock}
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
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalTerminatorV2 body bb frame mem callerMem ps hLocal oc =
      .done (.returned ⟨retVal, extractReturnMemoryV2 callerMem mem frame.locals⟩) := by
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [ite_bool_false hCleanup, hRetTy, hRetSlot]
  dsimp only
  rw [ite_bool_false hNoRodata, ite_bool_false (by
    rw [hNoDyn]
    change (!refsStayInCallerMem callerMem retTy retVal ||
        !refsValidInMem mem retTy retVal ||
        !spansPairwiseDisjoint (valueAccessSpans mem retTy retVal)) = false
    rw [hStay, hValid, hDisj]; rfl)]

private theorem digests_same_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    match q.args with
    | [.ptr pa, .ptr pb] =>
      match pa.allocId, pb.allocId with
      | some aa, some ab =>
        ∃ a b : List Val,
          loadIndirectV2 (entryMemoryWithCaller q.callerMem)
            (.array (.int .i8 false) 4) ⟨aa, pa.offsetBytes.toNat⟩ =
              .ok (some (.array a)) ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem)
            (.array (.int .i8 false) 4) ⟨ab, pb.offsetBytes.toNat⟩ =
              .ok (some (.array b)) ∧
          BehaviorV2 (entryProgForBody Captured.program 0) q
            (TerminalOut.returned ⟨.bool (Spec.arrayBytesEq a b), q.callerMem⟩)
      | _, _ => False
    | _ => False := by
  rcases pb_digest_args_inv (body := Captured.body_0) rfl hValid with
    ⟨pa, pb, aa, ab, allocA, allocB, b0, b1, b2, b3, c0, c1, c2, c3,
      p0, p1, p2, p3, r0, r1, r2, r3, hList, hV0, hV1, hRA, hRB,
      hPaId, hFindA, hLiveA, hInBA, hga0, hga1, hga2, hga3,
      hPbId, hFindB, hLiveB, hInBB, hgb0, hgb1, hgb2, hgb3⟩
  let ⟨hCM, hArgs, hRefs, hDisj, _⟩ := hValid
  obtain ⟨_, hEqA, hWa⟩ :=
    pb_checkValV2_ref_ptr_inv (hNonSlice := fun _ h => by cases h) hV0
  cases hEqA
  obtain ⟨_, hEqB, hWb⟩ :=
    pb_checkValV2_ref_ptr_inv (hNonSlice := fun _ h => by cases h) hV1
  cases hEqB
  have hLoadA := pb_loadIndirect_arr_of hFindA hLiveA hInBA hga0 hga1 hga2 hga3
  have hLoadB := pb_loadIndirect_arr_of hFindB hLiveB hInBB hgb0 hgb1 hgb2 hgb3
  rcases pb_valEq_ok b0 b1 b2 b3 c0 c1 c2 c3 with ⟨res, hRes⟩
  have hEqSpec : Spec.arrayBytesEq (pb_arr b0 b1 b2 b3) (pb_arr c0 c1 c2 c3) = res := by
    unfold Spec.arrayBytesEq
    rw [hRes]
  -- Memories after `_3 = &_1` (`m1`) and `_4 = &_2` (`m2`).
  let nid := (entryMemoryWithCaller q.callerMem).nextAllocId
  let alloc1 : Allocation := ⟨nid, 3, .mut, ptrBytes pa, true⟩
  let alloc2 : Allocation := ⟨nid + 1, 3, .mut, ptrBytes pb, true⟩
  let m1 : MemoryState := ⟨nid + 1, q.callerMem.allocations ++ [alloc1], []⟩
  let m2 : MemoryState := ⟨nid + 1 + 1, q.callerMem.allocations ++ [alloc1, alloc2], []⟩
  have hLt1 : ∀ a ∈ q.callerMem.allocations ++ [alloc1], a.allocId < nid + 1 := by
    intro a ha
    cases List.mem_append.mp ha with
    | inl h => exact re_mem_lt_entryNextAllocId q.callerMem 1 a h
    | inr h =>
      cases List.mem_singleton.mp h
      exact Nat.lt_succ_self nid
  have hStore1 : storeIndirectV2
      ⟨nid + 1, q.callerMem.allocations ++
        [⟨nid, 3, .mut, List.replicate 8 .uninit, true⟩], []⟩
      pb_refDigestTy ⟨nid, 0⟩ (.ptr pa) = .ok m1 :=
    store_ref_fresh (re_mem_lt_entryNextAllocId0 q.callerMem) hWa
  have hStore2 : storeIndirectV2
      ⟨nid + 1 + 1, m1.allocations ++
        [⟨nid + 1, 3, .mut, List.replicate 8 .uninit, true⟩], m1.exposedAllocs⟩
      pb_refDigestTy ⟨nid + 1, 0⟩ (.ptr pb) = .ok m2 := by
    refine (store_ref_fresh (pref := q.callerMem.allocations ++ [alloc1]) hLt1 hWb).trans ?_
    rw [List.append_assoc]; rfl
  have hFindA_m1 : findAllocation aa m1.allocations = some allocA :=
    re_findAllocation_append_of_some hFindA
  have hFindA_m2 : findAllocation aa m2.allocations = some allocA :=
    re_findAllocation_append_of_some hFindA
  have hFindB_m2 : findAllocation ab m2.allocations = some allocB :=
    re_findAllocation_append_of_some hFindB
  have hFindNid_m1 : findAllocation nid m1.allocations = some alloc1 := by
    change findAllocation nid (q.callerMem.allocations ++ [alloc1]) = some alloc1
    rw [re_findAllocation_append_of_lt (re_mem_lt_entryNextAllocId0 q.callerMem)]
    dsimp only [findAllocation]; rw [Nat.beq_refl]; rfl
  have hFindNid_m2 : findAllocation nid m2.allocations = some alloc1 := by
    change findAllocation nid (q.callerMem.allocations ++ [alloc1, alloc2]) = some alloc1
    rw [re_findAllocation_append_of_lt (re_mem_lt_entryNextAllocId0 q.callerMem)]
    dsimp only [findAllocation]; rw [Nat.beq_refl]; rfl
  have hFindNid1_m2 : findAllocation (nid + 1) m2.allocations = some alloc2 := by
    change findAllocation (nid + 1) (q.callerMem.allocations ++ [alloc1, alloc2]) =
      some alloc2
    rw [re_findAllocation_append_of_lt (re_mem_lt_entryNextAllocId q.callerMem 1)]
    dsimp only [findAllocation]
    have hNe : Nat.beq nid (nid + 1) = false := by
      cases hE : Nat.beq nid (nid + 1) with
      | false => rfl
      | true =>
        exact absurd (Nat.eq_of_beq_eq_true hE) (Nat.ne_of_lt (Nat.lt_succ_self nid))
    rw [hNe, Nat.beq_refl]; rfl
  have hSlice1 : (alloc1.bytes.drop (UInt64.ofNat 0).toNat).take 8 = ptrBytes pa :=
    List.take_of_length_le (Nat.le_of_eq (ptrBytes_length pa))
  have hSlice2 : (alloc2.bytes.drop (UInt64.ofNat 0).toNat).take 8 = ptrBytes pb :=
    List.take_of_length_le (Nat.le_of_eq (ptrBytes_length pb))
  have hRA_m2 : refValidInMem m2 .shared pb_digestTy (.ptr pa) = .ok () :=
    pb_refValid_digest_of hPaId hFindA_m2 hLiveA hInBA hga0 hga1 hga2 hga3
  have hRB_m2 : refValidInMem m2 .shared pb_digestTy (.ptr pb) = .ok () :=
    pb_refValid_digest_of hPbId hFindB_m2 hLiveB hInBB hgb0 hgb1 hgb2 hgb3
  have hOuter1 : refValidInMem m1 .shared pb_refDigestTy
      (.ptr ⟨some nid, UInt64.ofNat 0, .isize⟩) = .ok () :=
    outerRefValid_of rfl hFindNid_m1 rfl hSlice1 hWa
      (pb_sharedPtrValid_digest_of hPaId hFindA_m1 hLiveA hInBA hga0 hga1 hga2 hga3)
  have hOuter1_m2 : refValidInMem m2 .shared pb_refDigestTy
      (.ptr ⟨some nid, UInt64.ofNat 0, .isize⟩) = .ok () :=
    outerRefValid_of rfl hFindNid_m2 rfl hSlice1 hWa
      (pb_sharedPtrValid_digest_of hPaId hFindA_m2 hLiveA hInBA hga0 hga1 hga2 hga3)
  have hOuter2 : refValidInMem m2 .shared pb_refDigestTy
      (.ptr ⟨some (nid + 1), UInt64.ofNat 0, .isize⟩) = .ok () :=
    outerRefValid_of rfl hFindNid1_m2 rfl hSlice2 hWb
      (pb_sharedPtrValid_digest_of hPbId hFindB_m2 hLiveB hInBB hgb0 hgb1 hgb2 hgb3)
  have hLoadO1 : loadIndirectV2 m2 pb_refDigestTy ⟨nid, (UInt64.ofNat 0).toNat⟩ =
      .ok (some (.ptr pa)) :=
    loadOuter_of hFindNid_m2 rfl hSlice1 hWa
  have hLoadO2 : loadIndirectV2 m2 pb_refDigestTy ⟨nid + 1, (UInt64.ofNat 0).toNat⟩ =
      .ok (some (.ptr pb)) :=
    loadOuter_of hFindNid1_m2 rfl hSlice2 hWb
  let expectedOut : TerminalOut := .returned ⟨.bool res, q.callerMem⟩
  have hInit : initStateV2 (entryProgForBody Captured.program 0) q =
      .ok ⟨[⟨0, 0, 0, initLocalsLoop Captured.body_0 q.args 0 Captured.body_0.locals,
        none, none, none⟩], q.callerMem, entryMemoryWithCaller q.callerMem⟩ := by
    apply initStateV2_ok_of (p := entryProgForBody Captured.program 0) (q := q)
      (body := Captured.body_0) (by rfl) (by rfl) hCM (by rfl) (by rfl) (by rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hArgs
    · exact hRefs
    · exact hDisj
  have hLocs : initLocalsLoop Captured.body_0 q.args 0 Captured.body_0.locals =
      [.immediate none, .immediate (some (.ptr pa)), .immediate (some (.ptr pb)),
        .dead, .dead] := by
    rw [hList]; rfl
  have hLocs1 : initLocalsLoop Captured.body_1 [.ptr pa, .ptr pb] 0
      Captured.body_1.locals =
      [.immediate none, .immediate (some (.ptr pa)), .immediate (some (.ptr pb)),
        .dead, .dead] := by
    rfl
  have hChk : checkArgsMatchV2 [.ptr pa, .ptr pb]
      (List.take Captured.body_1.argumentCount (List.drop 1 Captured.body_1.locals)) =
        true := by
    rw [hList] at hArgs; exact hArgs
  have hRefsC : refsValidInMemList m2
      (List.take Captured.body_1.argumentCount (List.drop 1 Captured.body_1.locals))
      [.ptr pa, .ptr pb] = true := by
    change refsValidInMemList m2 [.ref .shared pb_digestTy, .ref .shared pb_digestTy]
      [.ptr pa, .ptr pb] = true
    dsimp only [refsValidInMemList, refsValidInMem]
    rw [hRA_m2, hRB_m2]; rfl
  have hDisjC : spansPairwiseDisjoint (refAccessSpansList
      (List.take Captured.body_1.argumentCount (List.drop 1 Captured.body_1.locals))
      [.ptr pa, .ptr pb]) = true := by
    rw [hList] at hDisj; exact hDisj
  have hTyped : typedArgsMatchV2 [(pb_refDigestTy, .ptr pa), (pb_refDigestTy, .ptr pb)]
      (List.take Captured.body_1.argumentCount (List.drop 1 Captured.body_1.locals)) =
        true := by
    rfl
  -- Caller locals once both borrows are taken, and once the call has moved
  -- `_3` and `_4` out.
  let L2 : List LocalSlot :=
    [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
      .immediate (some (.ptr ⟨some nid, UInt64.ofNat 0, .isize⟩)),
      .immediate (some (.ptr ⟨some (nid + 1), UInt64.ofNat 0, .isize⟩))]
  let L3 : List LocalSlot :=
    [.immediate none, .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
      .immediate none, .immediate none]
  let outerArgs : List (MirTy × Val) :=
    [(.ref .shared pb_refDigestTy, .ptr ⟨some nid, UInt64.ofNat 0, .isize⟩),
      (.ref .shared pb_refDigestTy, .ptr ⟨some (nid + 1), UInt64.ofNat 0, .isize⟩)]
  have hEvalArgs : evalArgOperandsV2 Captured.body_0.locals L2 m2
      [.move ⟨3, []⟩, .move ⟨4, []⟩] = .ok (outerArgs, L3, m2) := by
    dsimp only [evalArgOperandsV2, evalOperandToSlotV2]
    rw [readPlaceV2_move_local (by rfl) (by rfl) (by decide) (by rfl)]
    dsimp only [evalArgOperandsV2, evalOperandToSlotV2]
    rw [readPlaceV2_move_local (by rfl) (by rfl) (by decide) (by rfl)]
    rfl
  have hORefs : refsValidInMemList m2 (argTypes outerArgs) (argValues outerArgs) =
      true := by
    change refsValidInMemList m2 [.ref .shared pb_refDigestTy, .ref .shared pb_refDigestTy]
      [.ptr ⟨some nid, UInt64.ofNat 0, .isize⟩,
        .ptr ⟨some (nid + 1), UInt64.ofNat 0, .isize⟩] = true
    dsimp only [refsValidInMemList, refsValidInMem]
    rw [hOuter1_m2, hOuter2]; rfl
  have hODisj : spansPairwiseDisjoint
      (refAccessSpansList (argTypes outerArgs) (argValues outerArgs)) = true := by
    rfl
  have hDeref : derefSharedRefArgsV2 m2 outerArgs =
      .ok [(pb_refDigestTy, .ptr pa), (pb_refDigestTy, .ptr pb)] := by
    dsimp only [outerArgs, derefSharedRefArgsV2]
    rw [hLoadO1]; dsimp only
    rw [hLoadO2]
  have hExec : execProgV2 (entryProgForBody Captured.program 0) 30 q
      (fun o => o = expectedOut) := by
    unfold execProgV2
    rw [hInit, hLocs]
    -- bb0 stmt 0: storageLive 3
    apply execOutcomeStateV2_step (by rfl)
    -- bb0 stmt 1: `_3 = &_1` moves `_1` into a fresh allocation
    apply execOutcomeStateV2_step (by
      dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
          List.nil_append, entryProgForBody, Captured.program, Captured.body_0,
        List.append, Trusted.MirSemantics.getElem?, evalStatementV2, resolvePlaceDestV2,
        placeStaticTyV2]
      rw [evalRvalue_ref_local
        (promote_ref_fresh (m := entryMemoryWithCaller q.callerMem) (nidX := nid)
          (by rfl) (by rfl) rfl hStore1 (by rfl)) hOuter1]
      dsimp only
      rw [writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)]; rfl)
    -- bb0 stmt 2: storageLive 4
    apply execOutcomeStateV2_step (by rfl)
    -- bb0 stmt 3: `_4 = &_2` moves `_2` into a fresh allocation
    apply execOutcomeStateV2_step (by
      dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
          List.nil_append, entryProgForBody, Captured.program, Captured.body_0,
        List.append, Trusted.MirSemantics.getElem?, evalStatementV2, resolvePlaceDestV2,
        placeStaticTyV2]
      rw [evalRvalue_ref_local
        (promote_ref_fresh (m := m1) (nidX := nid + 1)
          (by rfl) (by rfl) rfl hStore2 (by rfl)) hOuter2]
      dsimp only
      rw [writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)]; rfl)
    -- bb0 terminator: callVia (refPartialEq false) 1 [move _3, move _4] -> _0
    apply execOutcomeStateV2_step (by
      dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
          List.nil_append, entryProgForBody, Captured.program, Captured.body_0,
        List.append, Trusted.MirSemantics.getElem?]
      rw [ite_bool_true]; rotate_left; decide
      rw [pb_evalCallViaV2_ok (calleeBody := Captured.body_1) rfl rfl pb_bodyCallAdmitted_1
        rfl hEvalArgs hORefs hODisj hDeref hTyped hChk hRefsC hDisjC hLocs1 rfl rfl rfl rfl])
    -- callee bb0 stmt 0: storageLive 3
    apply execOutcomeStateV2_step (by rfl)
    -- callee bb0 stmt 1
    apply execOutcomeStateV2_step (by
      -- Visit instance arguments too, so that the `Decidable` instance of the
      -- `&mut`-through-downcast refusal stays in step with its condition.
      dsimp (config := { instances := true }) only [evalStepV2, activeFrameBody,
          attachCallers, List.cons_append, List.nil_append, entryProgForBody,
          Captured.program, Captured.body_1, List.append,
          Trusted.MirSemantics.getElem?, evalStatementV2, resolvePlaceDestV2,
          resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2, evalRvalueV2,
          evalRefRvalueV2, placeAddrV2]
      -- A non-packed, non-subslice shared borrow passes the alignment,
      -- subslice, and `&mut`-through-downcast guards of `evalRefRvalueV2`.
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_shared_mut_guard]
      rw [ite_bool_false]; rotate_left; rfl
      rw [pb_layoutOfTyV2_digest]
      rw [show projectMemoryLayoutV2 pb_digestTy [.field 0 (.array (.int .i8 false) 4)] =
        .ok (.array (.int .i8 false) 4, 0) from rfl]
      dsimp only
      rw [hPaId]; dsimp only
      rw [hFindA_m2]; dsimp only
      rw [ite_bool_false]; rotate_left; (rw [hLiveA, hInBA, pb_isAligned_zero]; rfl)
      dsimp only
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_bool_false]; rotate_left; decide
      rw [pb_refValid_arr_of
        (p := { allocId := some aa, offsetBytes := UInt64.ofNat (pa.offsetBytes.toNat + 0) })
        rfl (pb_ofNat_toNat_add_zero _) hFindA_m2 hLiveA hInBA hga0 hga1 hga2 hga3]
      dsimp only
      rw [writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)]; rfl)
    -- callee bb0 stmt 2: storageLive 4
    apply execOutcomeStateV2_step (by rfl)
    -- callee bb0 stmt 3
    apply execOutcomeStateV2_step (by
      -- Visit instance arguments too, so that the `Decidable` instance of the
      -- `&mut`-through-downcast refusal stays in step with its condition.
      dsimp (config := { instances := true }) only [evalStepV2, activeFrameBody,
          attachCallers, List.cons_append, List.nil_append, entryProgForBody,
          Captured.program, Captured.body_1, List.append,
          Trusted.MirSemantics.getElem?, evalStatementV2, resolvePlaceDestV2,
          resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2, evalRvalueV2,
          evalRefRvalueV2, placeAddrV2]
      -- A non-packed, non-subslice shared borrow passes the alignment,
      -- subslice, and `&mut`-through-downcast guards of `evalRefRvalueV2`.
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_shared_mut_guard]
      rw [ite_bool_false]; rotate_left; rfl
      rw [pb_layoutOfTyV2_digest]
      rw [show projectMemoryLayoutV2 pb_digestTy [.field 0 (.array (.int .i8 false) 4)] =
        .ok (.array (.int .i8 false) 4, 0) from rfl]
      dsimp only
      rw [hPbId]; dsimp only
      rw [hFindB_m2]; dsimp only
      rw [ite_bool_false]; rotate_left; (rw [hLiveB, hInBB, pb_isAligned_zero]; rfl)
      dsimp only
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_bool_false]; rotate_left; decide
      rw [pb_refValid_arr_of
        (p := { allocId := some ab, offsetBytes := UInt64.ofNat (pb.offsetBytes.toNat + 0) })
        rfl (pb_ofNat_toNat_add_zero _) hFindB_m2 hLiveB hInBB hgb0 hgb1 hgb2 hgb3]
      dsimp only
      rw [writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)]; rfl)
    -- callee bb0 terminator: coreCall arrayEq
    apply execOutcomeStateV2_step (by
      dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
          List.nil_append, entryProgForBody, Captured.program, Captured.body_1,
        List.append, Trusted.MirSemantics.getElem?]
      rw [ite_bool_true]; rotate_left; decide
      dsimp only [evalTerminatorV2, Trusted.MirSemantics.getElem?]
      rw [ite_bool_false]; rotate_left; rfl
      dsimp only [evalArgOperandsV2, evalOperandToSlotV2]
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by decide) (by rfl)]
      dsimp only [evalArgOperandsV2, evalOperandToSlotV2]
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by decide) (by rfl)]
      dsimp only [argValues, Trusted.MirSemantics.getElem?, execCoreCallOpWithVTablesOutcome, execCoreCallOpWithMemOutcome,
        execAllocCoreCallOutcome, execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
        execCoreCallOp]
      rw [ite_bool_false]; rotate_left; decide
      rw [pb_refValid_arr_of
        (p := { allocId := some aa, offsetBytes := UInt64.ofNat (pa.offsetBytes.toNat + 0) })
        rfl (pb_ofNat_toNat_add_zero _) hFindA_m2 hLiveA hInBA hga0 hga1 hga2 hga3]
      rw [pb_refValid_arr_of
        (p := { allocId := some ab, offsetBytes := UInt64.ofNat (pb.offsetBytes.toNat + 0) })
        rfl (pb_ofNat_toNat_add_zero _) hFindB_m2 hLiveB hInBB hgb0 hgb1 hgb2 hgb3]
      dsimp only
      rw [pb_ofNat_toNat_add_zero, pb_ofNat_toNat_add_zero,
        pb_loadIndirect_arr_of hFindA_m2 hLiveA hInBA hga0 hga1 hga2 hga3,
        pb_loadIndirect_arr_of hFindB_m2 hLiveB hInBB hgb0 hgb1 hgb2 hgb3]
      dsimp only
      rw [hRes]
      dsimp only
      rw [writePlaceV2_immediate_ok (by rfl) (by rfl) (by rfl)]
      rfl)
    -- callee bb1: storageDead 4, storageDead 3
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    -- callee bb1: return to the caller (writes `res` into the caller's `_0`)
    apply execOutcomeStateV2_step (by
      dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
          List.nil_append, entryProgForBody, Captured.program, Captured.body_1,
        Captured.body_0, List.append, Trusted.MirSemantics.getElem?, evalReturnToCallerV2,
        deallocateFrameLocalsV2, deallocateLocal]
      rfl)
    -- bb1: storageDead 4, storageDead 3
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    -- bb1: return; the two promoted argument slots are dropped
    apply execOutcomeStateV2_done (by
      dsimp only [evalStepV2, activeFrameBody, attachCallers, List.cons_append,
          List.nil_append, entryProgForBody, Captured.program, Captured.body_0,
        List.append, Trusted.MirSemantics.getElem?]
      rw [evalTerminatorV2_return_frame (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl) (by rfl)]
      rw [ite_bool_true]; rotate_left; rfl)
    have hF1 : natNotElem nid (frameLocalAllocIds
        [.immediate (some (.bool res)), .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
          .dead, .dead]) = false := by
      dsimp only [frameLocalAllocIds, natNotElem]; rw [Nat.beq_refl]; rfl
    have hF2 : natNotElem (nid + 1) (frameLocalAllocIds
        [.immediate (some (.bool res)), .indirect ⟨nid, 0⟩, .indirect ⟨nid + 1, 0⟩,
          .dead, .dead]) = false := by
      dsimp only [frameLocalAllocIds, natNotElem]
      rw [Nat.beq_refl]; exact Bool.and_false _
    exact congrArg (fun c => TerminalOut.returned ⟨.bool res, c⟩)
      (re_extractReturnMemoryV2_append_frame2 (nid' := nid + 1 + 1)
        (a1 := alloc1) (a2 := alloc2) hCM hF1 hF2)
  have hRes0 := spec_and_behaviorV2_of_exec_eq hExec
  refine ⟨hRes0.1, ?_⟩
  rw [hList]
  dsimp only
  rw [hPaId, hPbId]
  dsimp only
  refine ⟨pb_arr b0 b1 b2 b3, pb_arr c0 c1 c2 c3, hLoadA, hLoadB, ?_⟩
  rw [hEqSpec]
  exact hRes0.2.1

/-! ## Top-Level Crate Verification Theorem -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      change some Captured.body_0 = some body at hBody
      cases hBody
      refine ⟨rfl, by decide, ?_⟩
      intro q hValid _
      exact (digests_same_correct q hValid).1
    | succ d1 =>
      cases d1 with
      | zero =>
        change some Captured.body_1 = some body at hBody
        cases hBody
        refine ⟨rfl, by decide, ?_⟩
        intro q hValid _
        exact (digest_eq_correct q hValid).1
      | succ _ =>
        change none = some body at hBody
        cases hBody
  · refine ⟨?_, ?_⟩
    · intro q hValid
      exact (digests_same_correct q hValid).2
    · intro q hValid
      exact (digest_eq_correct q hValid).2

end Proof
