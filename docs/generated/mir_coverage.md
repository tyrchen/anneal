<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

<!-- Generated on demand by `python3 -I -B ci/generate_mir_coverage.py`.
Do not edit by hand. -->

# MIR Coverage Matrix

Programmatic summary of MIR constructs modeled in Lean
([`Trusted.MirAst`](../../trusted/lean/Trusted/MirAst/Body.lean)),
captured by `anneal-rustc-capture`
([`trusted/rustc-capture/src/ir/`](../../trusted/rustc-capture/src/ir/mod.rs)),
and governed by
[`trusted/locks/cartridges.lock.json`](../../trusted/locks/cartridges.lock.json).

> **Regeneration:** Run `python3 -I -B ci/generate_mir_coverage.py` on demand
> (or `--check` in docs-publish workflows). This artifact is intentionally
> decoupled from per-PR CI checks to avoid lockstep merge conflicts across
> parallel MIR PRs.

## Toolchain and Cartridge Stability

- **Reference Lean toolchain:** `v4.35.0`
- **Pinned `rustc` commit:** `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`

| Cartridge | Namespace Prefix | Stability | Semantic Epoch | Stage-L Required | Parents |
| --- | --- | --- | --- | --- | --- |
| `Trusted` | `Trusted` | `vetted` | `1` | yes | *(root)* |
| `Trusted.MirAst` | `Trusted.MirAst` | `candidate:mir_ast` | `1` | yes | `Trusted` |
| `Trusted.MirModel` | `Trusted.MirModel` | `candidate:mir_semantics` | `1` | yes | `Trusted`, `Trusted.MirAst` |
| `Trusted.MirSemantics` | `Trusted.MirSemantics` | `candidate:mir_semantics` | `1` | yes | `Trusted`, `Trusted.MirAst`, `Trusted.MirModel` |
| `Trusted.Correspondence` | `Trusted.Correspondence` | `candidate:mir_semantics` | `1` | yes | `Trusted`, `Trusted.MirAst`, `Trusted.MirModel`, `Trusted.MirSemantics` |
| `Trusted.Framework` | `Trusted.Framework` | `candidate:refinement` | `1` | yes | `Trusted`, `Trusted.MirAst`, `Trusted.MirModel`, `Trusted.MirSemantics` |
| `Trusted.Framework.Bridge` | `Trusted.Framework.Bridge` | `candidate:mir_semantics` | `1` | yes | `Trusted.Framework`, `Trusted.Framework.Instances`, `Trusted.MirSemantics` |
| `Trusted.Framework.Instances` | `Trusted.Framework.Instances` | `candidate:mir_semantics` | `1` | yes | `Trusted.Framework`, `Trusted.MirAst`, `Trusted.MirModel`, `Trusted.MirSemantics` |

## Summary by Category

| Category | Lean `Trusted.MirAst` Type | Rust Capture IR Enum | Lean Constructors | Rust Variants | Matched | Lean-Only | Capture-Only |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| MIR Types | [`MirTy`](../../trusted/lean/Trusted/MirAst/Types.lean) | [`Ty`](../../trusted/rustc-capture/src/ir/types.rs) | 29 | 29 | 28 | 1 | 1 |
| Integer Widths | [`IntWidth`](../../trusted/lean/Trusted/MirAst/Types.lean) | [`IntWidth`](../../trusted/rustc-capture/src/ir/types.rs) | 6 | 6 | 6 | 0 | 0 |
| Float Widths | [`FloatWidth`](../../trusted/lean/Trusted/MirAst/Types.lean) | [`FloatWidth`](../../trusted/rustc-capture/src/ir/types.rs) | 2 | 2 | 2 | 0 | 0 |
| Enum Tag Representations | [`EnumTagRepr`](../../trusted/lean/Trusted/MirAst/Types.lean) | [`EnumTagRepr`](../../trusted/rustc-capture/src/ir/types.rs) | 2 | 2 | 2 | 0 | 0 |
| ADT Tag Encodings | [`AdtTagEncoding`](../../trusted/lean/Trusted/MirAst/Types.lean) | [`AdtTagEncoding`](../../trusted/rustc-capture/src/ir/types.rs) | 4 | 4 | 4 | 0 | 0 |
| Place Projections | [`ProjectionElem`](../../trusted/lean/Trusted/MirAst/Places.lean) | [`PlaceElem`](../../trusted/rustc-capture/src/ir/rvalues.rs) | 7 | 6 | 6 | 1 | 0 |
| Operands | [`Operand`](../../trusted/lean/Trusted/MirAst/Places.lean) | [`Operand`](../../trusted/rustc-capture/src/ir/rvalues.rs) | 3 | 5 | 3 | 0 | 2 |
| Constant Literals | [`ConstLit`](../../trusted/lean/Trusted/MirAst/Places.lean) | [`ConstLit`](../../trusted/rustc-capture/src/ir/types.rs) | 4 | 4 | 4 | 0 | 0 |
| Rvalues | [`Rvalue`](../../trusted/lean/Trusted/MirAst/Rvalues.lean) | [`Rvalue`](../../trusted/rustc-capture/src/ir/rvalues.rs) | 20 | 19 | 19 | 1 | 0 |
| Binary Operators | [`BinOp`](../../trusted/lean/Trusted/MirAst/Rvalues.lean) | [`BinOp`](../../trusted/rustc-capture/src/ir/rvalues.rs) | 26 | 26 | 26 | 0 | 0 |
| Unary Operators | [`UnOp`](../../trusted/lean/Trusted/MirAst/Rvalues.lean) | [`UnOp`](../../trusted/rustc-capture/src/ir/rvalues.rs) | 3 | 3 | 3 | 0 | 0 |
| Cast Kinds | [`CastKind`](../../trusted/lean/Trusted/MirAst/Rvalues.lean) | [`CastKind`](../../trusted/rustc-capture/src/ir/rvalues.rs) | 8 | 8 | 7 | 1 | 1 |
| Statements | [`StatementKind`](../../trusted/lean/Trusted/MirAst/Statements.lean) | [`Statement`](../../trusted/rustc-capture/src/ir/rvalues.rs) | 8 | 9 | 7 | 1 | 2 |
| Terminators | [`TerminatorKind`](../../trusted/lean/Trusted/MirAst/Terminators.lean) | [`Terminator`](../../trusted/rustc-capture/src/ir/terminators.rs) | 14 | 13 | 13 | 1 | 0 |
| Assert Kinds | [`AssertKind`](../../trusted/lean/Trusted/MirAst/Terminators.lean) | [`AssertKind`](../../trusted/rustc-capture/src/ir/terminators.rs) | 8 | 7 | 7 | 1 | 0 |
| Unwind Actions | [`UnwindAction`](../../trusted/lean/Trusted/MirAst/Terminators.lean) | [`UnwindAction`](../../trusted/rustc-capture/src/ir/terminators.rs) | 4 | 3 | 3 | 1 | 0 |
| ABI Kinds | [`AbiKind`](../../trusted/lean/Trusted/MirAst/Body.lean) | [`AbiKind`](../../trusted/rustc-capture/src/ir/terminators.rs) | 3 | 3 | 3 | 0 | 0 |
| Core Call Operations | [`CoreCallOp`](../../trusted/lean/Trusted/MirAst/Terminators.lean) | [`CoreCallOp`](../../trusted/rustc-capture/src/ir/terminators.rs) | 137 | 137 | 137 | 0 | 0 |
| Sysroot Numeric Call Kinds | [`SysrootNumKind`](../../trusted/lean/Trusted/MirAst/Terminators.lean) | [`SysrootNumKind`](../../trusted/rustc-capture/src/ir/terminators.rs) | 6 | 6 | 6 | 0 | 0 |
| Call Dispatch Modes | [`CallVia`](../../trusted/lean/Trusted/MirAst/Terminators.lean) | [`CallVia`](../../trusted/rustc-capture/src/ir/terminators.rs) | 3 | 3 | 3 | 0 | 0 |
| **Total** | | | **297** | **295** | **289** | **8** | **6** |

## Types and Layouts

### MIR Types

- Lean (29):
  [`MirTy`](../../trusted/lean/Trusted/MirAst/Types.lean)
- Rust capture IR (29):
  [`Ty`](../../trusted/rustc-capture/src/ir/types.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `bool` | `Bool` | Captured & Modeled |
| `int` | `Int` | Captured & Modeled |
| `unit` | `Unit` | Captured & Modeled |
| `never` | `Never` | Captured & Modeled |
| `char` | `Char` | Captured & Modeled |
| `ordering` | `Ordering` | Captured & Modeled |
| `enum` | `Enum` | Captured & Modeled |
| `tuple` | `Tuple` | Captured & Modeled |
| `ref` | `Ref` | Captured & Modeled |
| `rawPtr` | `RawPtr` | Captured & Modeled |
| `slice` | `Slice` | Captured & Modeled |
| `str` | `Str` | Captured & Modeled |
| `array` | `Array` | Captured & Modeled |
| `vec` | `Vec` | Captured & Modeled |
| `box` | `Box` | Captured & Modeled |
| `rangeTo` | `RangeTo` | Captured & Modeled |
| `rangeFrom` | `RangeFrom` | Captured & Modeled |
| `range` | `Range` | Captured & Modeled |
| `option` | `Option` | Captured & Modeled |
| `struct_` | `Struct` | Captured & Modeled |
| `recAdt` | `RecAdt` | Captured & Modeled |
| `recSelf` | `RecSelf` | Captured & Modeled |
| `adtEnum` | `AdtEnum` | Captured & Modeled |
| `nonZero` | `NonZero` | Captured & Modeled |
| `float` | `Float` | Captured & Modeled |
| `dynTrait` | `DynTrait` | Captured & Modeled |
| `dynMetadata` | `DynMetadata` | Captured & Modeled |
| `fmtFormatter` | `FmtFormatter` | Captured & Modeled |
| `unsupported` | — | Fail-Closed Sentinel |
| — | `OverflowPair` | Capture-Only / Lowered |

### Integer Widths

- Lean (6):
  [`IntWidth`](../../trusted/lean/Trusted/MirAst/Types.lean)
- Rust capture IR (6):
  [`IntWidth`](../../trusted/rustc-capture/src/ir/types.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `i8` | `I8` | Captured & Modeled |
| `i16` | `I16` | Captured & Modeled |
| `i32` | `I32` | Captured & Modeled |
| `i64` | `I64` | Captured & Modeled |
| `i128` | `I128` | Captured & Modeled |
| `isize` | `Isize` | Captured & Modeled |

### Float Widths

- Lean (2):
  [`FloatWidth`](../../trusted/lean/Trusted/MirAst/Types.lean)
- Rust capture IR (2):
  [`FloatWidth`](../../trusted/rustc-capture/src/ir/types.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `f32` | `F32` | Captured & Modeled |
| `f64` | `F64` | Captured & Modeled |

### Enum Tag Representations

- Lean (2):
  [`EnumTagRepr`](../../trusted/lean/Trusted/MirAst/Types.lean)
- Rust capture IR (2):
  [`EnumTagRepr`](../../trusted/rustc-capture/src/ir/types.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `zeroSized` | `ZeroSized` | Captured & Modeled |
| `scalar` | `Scalar` | Captured & Modeled |

### ADT Tag Encodings

- Lean (4):
  [`AdtTagEncoding`](../../trusted/lean/Trusted/MirAst/Types.lean)
- Rust capture IR (4):
  [`AdtTagEncoding`](../../trusted/rustc-capture/src/ir/types.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `empty` | `Empty` | Captured & Modeled |
| `single` | `Single` | Captured & Modeled |
| `direct` | `Direct` | Captured & Modeled |
| `niche` | `Niche` | Captured & Modeled |

## Places, Operands, and Constants

### Place Projections

- Lean (7):
  [`ProjectionElem`](../../trusted/lean/Trusted/MirAst/Places.lean)
- Rust capture IR (6):
  [`PlaceElem`](../../trusted/rustc-capture/src/ir/rvalues.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `deref` | `Deref` | Captured & Modeled |
| `field` | `Field` | Captured & Modeled |
| `constantIndex` | `ConstantIndex` | Captured & Modeled |
| `subslice` | `Subslice` | Captured & Modeled |
| `downcast` | `Downcast` | Captured & Modeled |
| `index` | `Index` | Captured & Modeled |
| `unsupported` | — | Fail-Closed Sentinel |

### Operands

- Lean (3):
  [`Operand`](../../trusted/lean/Trusted/MirAst/Places.lean)
- Rust capture IR (5):
  [`Operand`](../../trusted/rustc-capture/src/ir/rvalues.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `copy` | `Copy` | Captured & Modeled |
| `move` | `Move` | Captured & Modeled |
| `constant` | `Constant` | Captured & Modeled |
| — | `CopyPlace` | Capture-Only / Lowered |
| — | `MovePlace` | Capture-Only / Lowered |

### Constant Literals

- Lean (4):
  [`ConstLit`](../../trusted/lean/Trusted/MirAst/Places.lean)
- Rust capture IR (4):
  [`ConstLit`](../../trusted/rustc-capture/src/ir/types.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `scalar` | `Scalar` | Captured & Modeled |
| `zeroSized` | `ZeroSized` | Captured & Modeled |
| `rodataBytes` | `RodataBytes` | Captured & Modeled |
| `rodataRef` | `RodataRef` | Captured & Modeled |

## Operators and Rvalues

### Rvalues

- Lean (20):
  [`Rvalue`](../../trusted/lean/Trusted/MirAst/Rvalues.lean)
- Rust capture IR (19):
  [`Rvalue`](../../trusted/rustc-capture/src/ir/rvalues.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `use` | `Use` | Captured & Modeled |
| `binaryOp` | `Binary` | Captured & Modeled |
| `unaryOp` | `Unary` | Captured & Modeled |
| `cast` | `Cast` | Captured & Modeled |
| `discriminant` | `Discriminant` | Captured & Modeled |
| `useRetag` | `UseRetag` | Captured & Modeled |
| `ref` | `Ref` | Captured & Modeled |
| `addressOf` | `AddressOf` | Captured & Modeled |
| `fakeAddressOf` | `FakeAddressOf` | Captured & Modeled |
| `aggregateTuple` | `AggregateTuple` | Captured & Modeled |
| `aggregateArray` | `AggregateArray` | Captured & Modeled |
| `repeat_` | `Repeat` | Captured & Modeled |
| `aggregateRangeTo` | `AggregateRangeTo` | Captured & Modeled |
| `aggregateRangeFrom` | `AggregateRangeFrom` | Captured & Modeled |
| `aggregateRange` | `AggregateRange` | Captured & Modeled |
| `aggregateOption` | `AggregateOption` | Captured & Modeled |
| `aggregateStruct` | `AggregateStruct` | Captured & Modeled |
| `aggregateAdtEnum` | `AggregateAdtEnum` | Captured & Modeled |
| `aggregateOrdering` | `AggregateOrdering` | Captured & Modeled |
| `unsupported` | — | Fail-Closed Sentinel |

### Binary Operators

- Lean (26):
  [`BinOp`](../../trusted/lean/Trusted/MirAst/Rvalues.lean)
- Rust capture IR (26):
  [`BinOp`](../../trusted/rustc-capture/src/ir/rvalues.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `add` | `Add` | Captured & Modeled |
| `addUnchecked` | `AddUnchecked` | Captured & Modeled |
| `addWithOverflow` | `AddWithOverflow` | Captured & Modeled |
| `sub` | `Sub` | Captured & Modeled |
| `subUnchecked` | `SubUnchecked` | Captured & Modeled |
| `subWithOverflow` | `SubWithOverflow` | Captured & Modeled |
| `mul` | `Mul` | Captured & Modeled |
| `mulUnchecked` | `MulUnchecked` | Captured & Modeled |
| `mulWithOverflow` | `MulWithOverflow` | Captured & Modeled |
| `div` | `Div` | Captured & Modeled |
| `rem` | `Rem` | Captured & Modeled |
| `bitXor` | `BitXor` | Captured & Modeled |
| `bitAnd` | `BitAnd` | Captured & Modeled |
| `bitOr` | `BitOr` | Captured & Modeled |
| `shl` | `Shl` | Captured & Modeled |
| `shlUnchecked` | `ShlUnchecked` | Captured & Modeled |
| `shr` | `Shr` | Captured & Modeled |
| `shrUnchecked` | `ShrUnchecked` | Captured & Modeled |
| `eq` | `Eq` | Captured & Modeled |
| `lt` | `Lt` | Captured & Modeled |
| `le` | `Le` | Captured & Modeled |
| `ne` | `Ne` | Captured & Modeled |
| `ge` | `Ge` | Captured & Modeled |
| `gt` | `Gt` | Captured & Modeled |
| `cmp` | `Cmp` | Captured & Modeled |
| `offset` | `Offset` | Captured & Modeled |

### Unary Operators

- Lean (3):
  [`UnOp`](../../trusted/lean/Trusted/MirAst/Rvalues.lean)
- Rust capture IR (3):
  [`UnOp`](../../trusted/rustc-capture/src/ir/rvalues.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `not` | `Not` | Captured & Modeled |
| `neg` | `Neg` | Captured & Modeled |
| `ptrMetadata` | `PtrMetadata` | Captured & Modeled |

### Cast Kinds

- Lean (8):
  [`CastKind`](../../trusted/lean/Trusted/MirAst/Rvalues.lean)
- Rust capture IR (8):
  [`CastKind`](../../trusted/rustc-capture/src/ir/rvalues.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `intToInt` | `IntToInt` | Captured & Modeled |
| `ptrToPtr` | `PtrToPtr` | Captured & Modeled |
| `intToPtr` | `IntToPtr` | Captured & Modeled |
| `ptrToInt` | `PtrToInt` | Captured & Modeled |
| `unsize` | `Unsize` | Captured & Modeled |
| `boxAsRef` | `BoxAsRef` | Captured & Modeled |
| `transmute` | `Transmute` | Captured & Modeled |
| `unsupported` | — | Fail-Closed Sentinel |
| — | `BoxAsRawPtr` | Capture-Only / Lowered |

## Statements and Control Flow

### Statements

- Lean (8):
  [`StatementKind`](../../trusted/lean/Trusted/MirAst/Statements.lean)
- Rust capture IR (9):
  [`Statement`](../../trusted/rustc-capture/src/ir/rvalues.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `assign` | `Assign` | Captured & Modeled |
| `storageLive` | `StorageLive` | Captured & Modeled |
| `storageDead` | `StorageDead` | Captured & Modeled |
| `nop` | `Nop` | Captured & Modeled |
| `placeMention` | `PlaceMention` | Captured & Modeled |
| `intrinsicAssume` | `IntrinsicAssume` | Captured & Modeled |
| `intrinsicCopyNonoverlapping` | `IntrinsicCopyNonoverlapping` | Captured & Modeled |
| `unsupported` | — | Fail-Closed Sentinel |
| — | `AssignPlace` | Capture-Only / Lowered |
| — | `PlaceMentionPlace` | Capture-Only / Lowered |

### Terminators

- Lean (14):
  [`TerminatorKind`](../../trusted/lean/Trusted/MirAst/Terminators.lean)
- Rust capture IR (13):
  [`Terminator`](../../trusted/rustc-capture/src/ir/terminators.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `goto` | `Goto` | Captured & Modeled |
| `switchInt` | `SwitchInt` | Captured & Modeled |
| `return_` | `Ret` | Captured & Modeled |
| `unreachable` | `Unreachable` | Captured & Modeled |
| `unwindResume` | — | Lean Model-Only |
| `assert` | `Assert` | Captured & Modeled |
| `call` | `Call` | Captured & Modeled |
| `coreCall` | `CoreCall` | Captured & Modeled |
| `sysrootCall` | `SysrootCall` | Captured & Modeled |
| `callNe` | `CallNe` | Captured & Modeled |
| `callVia` | `CallVia` | Captured & Modeled |
| `vtableCall` | `VtableCall` | Captured & Modeled |
| `drop` | `Drop` | Captured & Modeled |
| `unsupported` | `Unsupported` | Captured & Modeled |

### Assert Kinds

- Lean (8):
  [`AssertKind`](../../trusted/lean/Trusted/MirAst/Terminators.lean)
- Rust capture IR (7):
  [`AssertKind`](../../trusted/rustc-capture/src/ir/terminators.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `overflow` | `Overflow` | Captured & Modeled |
| `overflowNeg` | `OverflowNeg` | Captured & Modeled |
| `divByZero` | `DivByZero` | Captured & Modeled |
| `remByZero` | `RemByZero` | Captured & Modeled |
| `boundsCheck` | `BoundsCheck` | Captured & Modeled |
| `misalignedPtrDeref` | `MisalignedPtrDeref` | Captured & Modeled |
| `nullPtrDeref` | `NullPtrDeref` | Captured & Modeled |
| `unsupported` | — | Fail-Closed Sentinel |

### Unwind Actions

- Lean (4):
  [`UnwindAction`](../../trusted/lean/Trusted/MirAst/Terminators.lean)
- Rust capture IR (3):
  [`UnwindAction`](../../trusted/rustc-capture/src/ir/terminators.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `continue_` | `Continue` | Captured & Modeled |
| `unreachable` | `Unreachable` | Captured & Modeled |
| `terminate` | `Terminate` | Captured & Modeled |
| `cleanup` | — | Lean Model-Only |

### ABI Kinds

- Lean (3):
  [`AbiKind`](../../trusted/lean/Trusted/MirAst/Body.lean)
- Rust capture IR (3):
  [`AbiKind`](../../trusted/rustc-capture/src/ir/terminators.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `rust` | `Rust` | Captured & Modeled |
| `c` | `C` | Captured & Modeled |
| `system` | `System` | Captured & Modeled |

## Modeled Core and Sysroot Calls

### Core Call Operations

- Lean (137):
  [`CoreCallOp`](../../trusted/lean/Trusted/MirAst/Terminators.lean)
- Rust capture IR (137):
  [`CoreCallOp`](../../trusted/rustc-capture/src/ir/terminators.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `sliceLen` | `SliceLen` | Captured & Modeled |
| `sliceGetUncheckedRangeTo` | `SliceGetUncheckedRangeTo` | Captured & Modeled |
| `sliceGetUncheckedRangeFrom` | `SliceGetUncheckedRangeFrom` | Captured & Modeled |
| `sliceGetUncheckedRange` | `SliceGetUncheckedRange` | Captured & Modeled |
| `sliceGetUncheckedIndex` | `SliceGetUncheckedIndex` | Captured & Modeled |
| `sliceIndexRange` | `SliceIndexRange` | Captured & Modeled |
| `sliceIndexRangeFrom` | `SliceIndexRangeFrom` | Captured & Modeled |
| `sliceIsEmpty` | `SliceIsEmpty` | Captured & Modeled |
| `sliceSplitAt` | `SliceSplitAt` | Captured & Modeled |
| `sliceAsPtr` | `SliceAsPtr` | Captured & Modeled |
| `sliceAsMutPtr` | `SliceAsMutPtr` | Captured & Modeled |
| `sliceFromRawParts` | `SliceFromRawParts` | Captured & Modeled |
| `sliceFromRawPartsMut` | `SliceFromRawPartsMut` | Captured & Modeled |
| `numIsMultipleOf` | `NumIsMultipleOf` | Captured & Modeled |
| `numNextMultipleOf` | `NumNextMultipleOf` | Captured & Modeled |
| `numDivCeil` | `NumDivCeil` | Captured & Modeled |
| `numCheckedAdd` | `NumCheckedAdd` | Captured & Modeled |
| `numCheckedMul` | `NumCheckedMul` | Captured & Modeled |
| `numCheckedSub` | `NumCheckedSub` | Captured & Modeled |
| `numCheckedShl` | `NumCheckedShl` | Captured & Modeled |
| `numSaturatingAdd` | `NumSaturatingAdd` | Captured & Modeled |
| `numSaturatingSub` | `NumSaturatingSub` | Captured & Modeled |
| `numSaturatingMul` | `NumSaturatingMul` | Captured & Modeled |
| `numWrappingShl` | `NumWrappingShl` | Captured & Modeled |
| `numWrappingShr` | `NumWrappingShr` | Captured & Modeled |
| `numRotateLeft` | `NumRotateLeft` | Captured & Modeled |
| `numRotateRight` | `NumRotateRight` | Captured & Modeled |
| `numLeadingZeros` | `NumLeadingZeros` | Captured & Modeled |
| `numCountOnes` | `NumCountOnes` | Captured & Modeled |
| `numTrailingZeros` | `NumTrailingZeros` | Captured & Modeled |
| `numCountZeros` | `NumCountZeros` | Captured & Modeled |
| `numSwapBytes` | `NumSwapBytes` | Captured & Modeled |
| `numReverseBits` | `NumReverseBits` | Captured & Modeled |
| `numToLe` | `NumToLe` | Captured & Modeled |
| `numFromLe` | `NumFromLe` | Captured & Modeled |
| `numToBe` | `NumToBe` | Captured & Modeled |
| `numFromBe` | `NumFromBe` | Captured & Modeled |
| `numNextPowerOfTwo` | `NumNextPowerOfTwo` | Captured & Modeled |
| `numIsPowerOfTwo` | `NumIsPowerOfTwo` | Captured & Modeled |
| `numOverflowingAdd` | `NumOverflowingAdd` | Captured & Modeled |
| `numOverflowingSub` | `NumOverflowingSub` | Captured & Modeled |
| `numOverflowingMul` | `NumOverflowingMul` | Captured & Modeled |
| `nonZeroGet` | `NonZeroGet` | Captured & Modeled |
| `nonZeroNew` | `NonZeroNew` | Captured & Modeled |
| `nonZeroNewUnchecked` | `NonZeroNewUnchecked` | Captured & Modeled |
| `cmpMin` | `CmpMin` | Captured & Modeled |
| `cmpMax` | `CmpMax` | Captured & Modeled |
| `cmpClamp` | `CmpClamp` | Captured & Modeled |
| `memReplace` | `MemReplace` | Captured & Modeled |
| `memSwap` | `MemSwap` | Captured & Modeled |
| `manuallyDropNew` | `ManuallyDropNew` | Captured & Modeled |
| `manuallyDropIntoInner` | `ManuallyDropIntoInner` | Captured & Modeled |
| `manuallyDropDeref` | `ManuallyDropDeref` | Captured & Modeled |
| `memSizeOf` | `MemSizeOf` | Captured & Modeled |
| `memZeroed` | `MemZeroed` | Captured & Modeled |
| `memSizeOfVal` | `MemSizeOfVal` | Captured & Modeled |
| `memAlignOfVal` | `MemAlignOfVal` | Captured & Modeled |
| `strAsBytes` | `StrAsBytes` | Captured & Modeled |
| `fmtWriteStr` | `FmtWriteStr` | Captured & Modeled |
| `ptrCast` | `PtrCast` | Captured & Modeled |
| `optionIsSome` | `OptionIsSome` | Captured & Modeled |
| `optionIsNone` | `OptionIsNone` | Captured & Modeled |
| `optionTake` | `OptionTake` | Captured & Modeled |
| `optionUnwrap` | `OptionUnwrap` | Captured & Modeled |
| `tryBranchResult` | `TryBranchResult` | Captured & Modeled |
| `tryBranchOption` | `TryBranchOption` | Captured & Modeled |
| `fromResidualResult` | `FromResidualResult` | Captured & Modeled |
| `fromResidualOption` | `FromResidualOption` | Captured & Modeled |
| `defaultVal` | `DefaultVal` | Captured & Modeled |
| `refIntPartialEq` | `RefIntPartialEq` | Captured & Modeled |
| `refIntOrdCmp` | `RefIntOrdCmp` | Captured & Modeled |
| `unitPartialEq` | `UnitPartialEq` | Captured & Modeled |
| `ptrAdd` | `PtrAdd` | Captured & Modeled |
| `ptrOffset` | `PtrOffset` | Captured & Modeled |
| `ptrSub` | `PtrSub` | Captured & Modeled |
| `ptrWrappingOffset` | `PtrWrappingOffset` | Captured & Modeled |
| `ptrWrappingAdd` | `PtrWrappingAdd` | Captured & Modeled |
| `ptrWrappingSub` | `PtrWrappingSub` | Captured & Modeled |
| `ptrByteOffset` | `PtrByteOffset` | Captured & Modeled |
| `ptrByteAdd` | `PtrByteAdd` | Captured & Modeled |
| `ptrByteSub` | `PtrByteSub` | Captured & Modeled |
| `ptrWrappingByteOffset` | `PtrWrappingByteOffset` | Captured & Modeled |
| `ptrWrappingByteAdd` | `PtrWrappingByteAdd` | Captured & Modeled |
| `ptrWrappingByteSub` | `PtrWrappingByteSub` | Captured & Modeled |
| `ptrIsNull` | `PtrIsNull` | Captured & Modeled |
| `ptrNull` | `PtrNull` | Captured & Modeled |
| `ptrSliceFromRawParts` | `PtrSliceFromRawParts` | Captured & Modeled |
| `ptrIsAligned` | `PtrIsAligned` | Captured & Modeled |
| `ptrReadUnaligned` | `PtrReadUnaligned` | Captured & Modeled |
| `ptrWriteUnaligned` | `PtrWriteUnaligned` | Captured & Modeled |
| `ptrCopyNonoverlapping` | `PtrCopyNonoverlapping` | Captured & Modeled |
| `ptrCopyFromNonoverlapping` | `PtrCopyFromNonoverlapping` | Captured & Modeled |
| `ptrRead` | `PtrRead` | Captured & Modeled |
| `ptrWrite` | `PtrWrite` | Captured & Modeled |
| `ptrCopy` | `PtrCopy` | Captured & Modeled |
| `ptrCopyFrom` | `PtrCopyFrom` | Captured & Modeled |
| `ptrSwap` | `PtrSwap` | Captured & Modeled |
| `nonNullNewUnchecked` | `NonNullNewUnchecked` | Captured & Modeled |
| `usizeUncheckedSub` | `UsizeUncheckedSub` | Captured & Modeled |
| `intToLeBytes` | `IntToLeBytes` | Captured & Modeled |
| `intFromLeBytes` | `IntFromLeBytes` | Captured & Modeled |
| `intToBeBytes` | `IntToBeBytes` | Captured & Modeled |
| `intFromBeBytes` | `IntFromBeBytes` | Captured & Modeled |
| `intToNeBytes` | `IntToNeBytes` | Captured & Modeled |
| `intFromNeBytes` | `IntFromNeBytes` | Captured & Modeled |
| `arrayEq` | `ArrayEq` | Captured & Modeled |
| `panicAbort` | `PanicAbort` | Captured & Modeled |
| `vecNew` | `VecNew` | Captured & Modeled |
| `vecWithCapacity` | `VecWithCapacity` | Captured & Modeled |
| `vecLen` | `VecLen` | Captured & Modeled |
| `vecPush` | `VecPush` | Captured & Modeled |
| `vecResize` | `VecResize` | Captured & Modeled |
| `vecExtendFromSlice` | `VecExtendFromSlice` | Captured & Modeled |
| `vecIndex` | `VecIndex` | Captured & Modeled |
| `vecIndexMut` | `VecIndexMut` | Captured & Modeled |
| `vecDeref` | `VecDeref` | Captured & Modeled |
| `vecDerefMut` | `VecDerefMut` | Captured & Modeled |
| `vecReserve` | `VecReserve` | Captured & Modeled |
| `boxFromVec` | `BoxFromVec` | Captured & Modeled |
| `boxDeref` | `BoxDeref` | Captured & Modeled |
| `boxDerefMut` | `BoxDerefMut` | Captured & Modeled |
| `boxClone` | `BoxClone` | Captured & Modeled |
| `boxNew` | `BoxNew` | Captured & Modeled |
| `partialEqNe` | `PartialEqNe` | Captured & Modeled |
| `scalarClone` | `ScalarClone` | Captured & Modeled |
| `unsafeCellNew` | `UnsafeCellNew` | Captured & Modeled |
| `unsafeCellGet` | `UnsafeCellGet` | Captured & Modeled |
| `unsafeCellRawGet` | `UnsafeCellRawGet` | Captured & Modeled |
| `unsafeCellGetMut` | `UnsafeCellGetMut` | Captured & Modeled |
| `unsafeCellIntoInner` | `UnsafeCellIntoInner` | Captured & Modeled |
| `cellNew` | `CellNew` | Captured & Modeled |
| `cellAsPtr` | `CellAsPtr` | Captured & Modeled |
| `cellGet` | `CellGet` | Captured & Modeled |
| `cellSet` | `CellSet` | Captured & Modeled |
| `cellReplace` | `CellReplace` | Captured & Modeled |
| `cellGetMut` | `CellGetMut` | Captured & Modeled |
| `cellIntoInner` | `CellIntoInner` | Captured & Modeled |

### Sysroot Numeric Call Kinds

- Lean (6):
  [`SysrootNumKind`](../../trusted/lean/Trusted/MirAst/Terminators.lean)
- Rust capture IR (6):
  [`SysrootNumKind`](../../trusted/rustc-capture/src/ir/terminators.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `uncheckedAdd` | `UncheckedAdd` | Captured & Modeled |
| `uncheckedSub` | `UncheckedSub` | Captured & Modeled |
| `uncheckedMul` | `UncheckedMul` | Captured & Modeled |
| `wrappingAdd` | `WrappingAdd` | Captured & Modeled |
| `wrappingSub` | `WrappingSub` | Captured & Modeled |
| `wrappingMul` | `WrappingMul` | Captured & Modeled |

### Call Dispatch Modes

- Lean (3):
  [`CallVia`](../../trusted/lean/Trusted/MirAst/Terminators.lean)
- Rust capture IR (3):
  [`CallVia`](../../trusted/rustc-capture/src/ir/terminators.rs)

| Lean Constructor | Rust IR Variant | Status |
| --- | --- | --- |
| `refPartialEq` | `RefPartialEq` | Captured & Modeled |
| `boxClone` | `BoxClone` | Captured & Modeled |
| `partialOrd` | `PartialOrd` | Captured & Modeled |
