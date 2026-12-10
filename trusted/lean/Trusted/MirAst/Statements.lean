-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_ast
module
prelude
public import Init.NotationExtra
public import Trusted.MirAst.Types
public import Trusted.MirAst.Places
public import Trusted.MirAst.Rvalues

@[expose] public section

namespace Trusted.MirAst

/-!
# MIR Statements (`Trusted.MirAst.Statements`)

Basic-block statements for captured `Runtime(PostCleanup)` MIR.
-/

/-- A MIR statement inside a basic block (`rustc_middle::mir::StatementKind` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum StatementKind<'tcx> {
>     Assign(Box<(Place<'tcx>, Rvalue<'tcx>)>),
>     FakeRead(Box<(FakeReadCause, Place<'tcx>)>),
>     SetDiscriminant { place: Box<Place<'tcx>>, variant_index: VariantIdx },
>     StorageLive(Local),
>     StorageDead(Local),
>     PlaceMention(Box<Place<'tcx>>),
>     AscribeUserType(Box<(Place<'tcx>, UserTypeProjection)>, ty::Variance),
>     Coverage(CoverageKind),
>     Intrinsic(Box<NonDivergingIntrinsic<'tcx>>),
>     ConstEvalCounter,
>     Nop,
>     BackwardIncompatibleDropHint { ... },
> }"

Constructor correspondence:
- `.assign dst rvalue` corresponds to `StatementKind::Assign((dst, rvalue))`.
- `.storageLive localId` corresponds to `StatementKind::StorageLive(localId)`.
- `.storageDead localId` corresponds to `StatementKind::StorageDead(localId)`.
- `.nop` corresponds to `StatementKind::Nop`, and to
  `StatementKind::PlaceMention(place)` when `place` is an unprojected,
  in-bounds `Sized` local (enforced during capture by `anneal-rustc-capture`).
  In `rustc_const_eval` (`compiler/rustc_const_eval/src/interpret/step.rs` and
  `place.rs`, `rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`) and
  `vendor/lean-miri/` (`Miri.Interpreter.Step.evalStatement` /
  `localToPlace`):

  > "PlaceMention(place) => {
  >     let _ =
  >         self.eval_place(**place, /* skip_validity_for_simple_deref */ false)?;
  > }"
  > (`compiler/rustc_const_eval/src/interpret/step.rs#L119-L122`)
  >
  > "let layout = self.layout_of_local(frame, local, None)?;
  > let place = if layout.is_sized() {
  >     // We can just always use the `Local` for sized values.
  >     Place::Local { local, offset: None, locals_addr: frame.locals_addr() }
  > } else {
  >     // Other parts of the system rely on `Place::Local` never being unsized.
  >     match frame.locals[local].access()? {
  >         Operand::Immediate(_) => bug!(),
  >         Operand::Indirect(mplace) => Place::Ptr(*mplace),
  >     }
  > };"
  > (`compiler/rustc_const_eval/src/interpret/place.rs#L581-L591`)

  Because `layout_of_local` checks only local bounds and type layout without
  checking liveness or reading memory, an unprojected `PlaceMention` of an
  in-bounds `Sized` local is an exact operational no-op.
- `.placeMention place` corresponds to `StatementKind::PlaceMention(place)`
  when `place` has at least one projection (capture renders an unprojected
  mention as `.nop`). MIR emits one for `let _ = (*p).f;` and for the
  scrutinee of `match (*p).f { .. }`. Its doc
  (`compiler/rustc_middle/src/mir/syntax.rs#L387-L393`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "When executed at runtime, this computes the given place, but then
  > discards it without doing a load."

  Computing a projected place is not a no-op: it reads every dereferenced
  pointer and index local, and a field or index projection must satisfy
  in-bounds pointer arithmetic
  (`src/behavior-considered-undefined.md:31-34`, `rust-lang/reference`
  `ad35aca481751a06afeb23820a672b0f3b11a476`:
  "Performing a place projection that violates the requirements of
  [in-bounds pointer arithmetic]"). `Trusted.MirSemantics.evalStatementV2`
  gives its semantics; Profile v1 faults with `.unsupported`.
- `.intrinsicAssume cond` corresponds to
  `StatementKind::Intrinsic(Box::new(NonDivergingIntrinsic::Assume(cond)))`.
  Evaluates `cond : bool`; if `true`, execution continues with no state change
  other than any move of `cond`, and if `false` (or uninitialized), execution
  faults with `.undefined` (`Trusted.MirSemantics.evalStatementV2`; Profile v1
  faults with `.unsupported`).
- `.intrinsicCopyNonoverlapping elem src dst count` corresponds to
  `StatementKind::Intrinsic(Box::new(NonDivergingIntrinsic::CopyNonOverlapping(CopyNonOverlapping { src, dst, count })))`
  for sized element type `elem` (`src : *const elem`, `dst : *mut elem`,
  `count : usize`). Copies `count * size_of::<elem>()` untyped bytes from
  `src` to `dst`, reusing `Trusted.MirSemantics.execPtrCopyNonoverlapping`
  (`Trusted.MirSemantics.evalStatementV2`; Profile v1 faults with
  `.unsupported`).
- `.unsupported` represents `StatementKind::PlaceMention` on an unsized
  local, and all other `StatementKind` variants (`FakeRead`,
  `SetDiscriminant`, `AscribeUserType`, `Coverage`,
  `ConstEvalCounter`, and `BackwardIncompatibleDropHint`). -/
inductive StatementKind where
  | assign (dst : Place) (rvalue : Rvalue)
  | storageLive (localId : LocalId)
  | storageDead (localId : LocalId)
  | nop
  | placeMention (place : Place)
  | intrinsicAssume (cond : Operand)
  | intrinsicCopyNonoverlapping (elem : MirTy) (src : Operand) (dst : Operand) (count : Operand)
  | unsupported

end Trusted.MirAst

end
