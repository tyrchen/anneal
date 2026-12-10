---
name: repo-scan
description: >-
  Use when scanning any Rust repository or multi-workspace monorepo with
  `cargo anneal scan`, triaging and fixing refuted integer overflow,
  div-by-zero, bounds, unwrap, IEEE-754 float, concurrency lock-order,
  sync-lock-across-await, state-transition, or unsafe/FFI memory-safety bugs,
  authoring `@anneal:*` doc-comment contracts, running `--ai-prove`, or gating
  PRs with `--diff`, `--sarif-out`, `--emit-tests`, and `--emit-kani`.
---

# Whole-Repository Formal Verification with `cargo anneal scan`

`cargo anneal scan` isolates production Rust functions from external crate
dependencies, verifies scalar & projected slices in Lean 4 + `con-ron`
(Receipt Schema v3) and `bv_decide` (CaDiCaL), checks caller preconditions,
unbounded loop invariants, concurrency lock-order & state-transition protocols,
unsafe/FFI memory-safety obligations, and audits IEEE-754 float functions.

## Quick Commands

```sh
# 1. Full repository scan (human summary + core-logic risk coverage)
cargo anneal scan .

# 2. PR / incremental scan (changed files + 1-hop reverse callers)
cargo anneal scan . --diff origin/main

# 3. CI / IDE SARIF 2.1.0 + regression unit tests + Kani harnesses
cargo anneal scan . \
  --sarif-out target/anneal.sarif \
  --emit-tests tests/anneal_regressions.rs \
  --emit-kani tests/anneal_kani.rs

# 4. Zero-trust contract synthesis & unbounded loop-invariant synthesis
cargo anneal scan . --ai-prove

# 5. External zero-diff contract overlay
cargo anneal scan . --contracts .anneal-scan.json

# 6. Install Anneal skills into ~/.agents/skills (or ./.agents/skills with --project)
cargo anneal skill --install
```

## Five Zero-Dependency `@anneal:*` Contract Directives

All five directives live in ordinary Rust comments — zero `Cargo.toml`
dependencies and zero runtime overhead:

1. **Function Precondition (`/// @anneal:requires <expr>`)**
   Constrains valid inputs for the function **and** generates caller-side
   obligations verified at every workspace call site by Lean 4 `bv_decide`.
   ```rust
   /// @anneal:requires align > 0 && align <= 4096 && x <= u64::MAX - align
   pub fn align_up(x: u64, align: u64) -> u64 { ... }
   ```
2. **Function Postcondition (`/// @anneal:ensures <expr>`)**
   Proves functional correctness over `result` across all bitvector inputs via
   Lean 4 `bv_decide` and propagates across callers via Assume-Guarantee.
   ```rust
   /// @anneal:ensures result >= x
   /// @anneal:ensures result % align == 0
   pub fn align_up(x: u64, align: u64) -> u64 { ... }
   ```
3. **Struct State-Machine Invariant (`/// @anneal:invariant <expr>`)**
   Inductively proved across constructors and sync/async `&mut self` methods,
   and inherited by `&self` methods. Prefer writing runtime checks inside
   `Struct::validate(&self) -> Result<...>` — Anneal infers those invariants
   automatically!
   ```rust
   /// @anneal:invariant self.head_dim > 0 && self.head_dim <= 256
   pub struct AttentionConfig { pub head_dim: usize }
   ```
4. **Unbounded Loop Invariant (`/// @anneal:loop_invariant <expr>` or `// @anneal:loop_invariant <expr>`)**
   Proved for **arbitrary** iteration counts via Lean 4 `bv_decide`
   (Base + Inductive Step + Loop-Body Overflow Freedom + Exit Postcondition).
   ```rust
   /// @anneal:requires n <= 1_000_000
   /// @anneal:ensures result == n
   pub fn count_to(n: u64) -> u64 {
       let mut i = 0u64;
       // @anneal:loop_invariant i <= n
       while i < n {
           i += 1;
       }
       i
   }
   ```
5. **Enum State-Transition Protocol (`/// @anneal:transitions Src -> Dst1 | Dst2; ...`)**
   Verifies every `self.<state> = Enum::Dst` across sync and `async fn`
   `&mut self` methods respects the declared transition graph.
   ```rust
   /// @anneal:transitions Pending -> Paid | Cancelled; Paid -> Shipped | Refunded
   pub enum OrderState { Pending, Paid, Shipped, Cancelled, Refunded }
   ```

For third-party or no-diff audits, place `struct_invariants` and
`function_contracts` in `.anneal-scan.json` instead of editing source files.

## Standard 4-Step Agent Workflow

1. **Baseline Scan**: Run `cargo anneal scan . --format json` (or `--diff origin/main`
   for a PR). Inspect:
   - `refuted_bugs` (overflow, div-by-zero, bounds, unguarded `unwrap()`/`expect()`/`map[&k]`)
   - `caller_obligations` (`Violated` call sites failing a callee's `@anneal:requires`)
   - `loop_invariants` (`Refuted` base/step/body-overflow/exit obligations)
   - `concurrency_protocol` (`sync_locks_across_await`, `lock_order_cycles`, `illegal_transitions`)
   - `v2_auto_proofs.unsafe_checks` (`from_raw_parts`, `ptr::add`/`offset`, `get_unchecked` UB risks)
   - `float_audit.findings` (`NaN` sort panics, `NaN`/`Inf` from finite inputs)
   - `overflow_risks` (wrapping UB-free, but MIR still has an unchecked panic assert)
2. **Fix Real Bugs First (Strict Anti-Cheating Rule)**:
   - **NEVER** add an artificial `@anneal:requires` (e.g. `x < 100`) to hide a
     genuine overflow, division-by-zero, bounds, unwrap, or unsafe UB bug.
   - Fix real bugs in Rust code using `checked_*`, `saturating_*`, explicit
     bounds/empty checks returning `Result`/`Option`, dropping sync lock guards
     before `.await`, enforcing canonical lock order, or validating state before
     transitioning.
   - Only add `@anneal:requires` or `@anneal:invariant` when the constraint is a
     true domain invariant enforced at construction/API boundaries (and verify
     caller obligations remain clean!).
3. **Author Business Postconditions (`@anneal:ensures`)**:
   - On high-value core logic (billing, quotas, pagination, alignment, tensor
     shapes, cryptography, protocol state machines), write `@anneal:ensures`,
     `@anneal:loop_invariant`, and `@anneal:transitions` to prove functional
     correctness beyond crash-freedom.
4. **Re-verify & Lock In Regressions**:
   - Re-run `cargo anneal scan` until exit code is `0` (zero refuted bugs,
     caller violations, loop refutations, concurrency violations, and unsafe UB
     risks).
   - Emit regression tests with `--emit-tests` for every fixed counterexample.

## Companion Skills

- `cargo anneal skill` (`cargo-anneal`): single-crate `cargo anneal verify` CLI & Receipt v3 workflow
- `cargo anneal skill spec-authoring`: authoring & auditing full `Spec.lean` specifications
- `cargo anneal skill proof-scaling`: scaling manual Lean 4 `Proof.lean` proofs
- `cargo anneal skill boundary-audit`: auditing proof-to-crate trust boundaries
