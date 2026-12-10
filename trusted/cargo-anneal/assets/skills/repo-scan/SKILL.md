---
name: repo-scan
description: >-
  Use when scanning any Rust repository or multi-workspace monorepo with
  `cargo anneal scan`, triaging and fixing refuted integer overflow,
  div-by-zero, bounds, unwrap, termination, unbounded allocation, relational
  equivalence/idempotency/roundtrip/monotonicity, secret/taint/authz security
  flow, IEEE-754 float interval, concurrency lock-order, sync-lock-across-await,
  ARM64 weak atomic ordering, channel liveness, state-transition, unsafe/FFI,
  or Rust-to-Metal/CUDA ABI layout & GPU dispatch bugs, authoring `@anneal:*`
  contracts, or gating PRs with `--diff`, `--sarif-out`, `--emit-tests`, and
  `--emit-kani`.
---

# Whole-Repository Formal Verification with `cargo anneal scan`

`cargo anneal scan` isolates production Rust functions from external crate
dependencies, verifies scalar & projected slices in Lean 4 + `con-ron`
(Receipt Schema v3) and `bv_decide` (CaDiCaL), checks caller preconditions,
unbounded loop invariants & termination, allocation bounds, relational
hyperproperties, security information flow, sound IEEE-754 float intervals,
concurrency/ARM64 atomics/channel liveness, state-transition protocols,
unsafe/FFI memory safety, and Rust ↔ Metal/CUDA/C ABI & GPU dispatch safety.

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

## Zero-Dependency `@anneal:*` Contract Directives

All directives live in ordinary Rust comments — zero `Cargo.toml`
dependencies and zero runtime overhead:

### Core Functional & Safety Contracts
1. **`/// @anneal:requires <expr>`**: Function precondition; also checked at
   every workspace call site by Lean 4 `bv_decide` (`anneal/caller-precondition-violation`).
2. **`/// @anneal:ensures <expr>`**: Functional postcondition over `result`,
   proved by Lean 4 `bv_decide` and propagated via Assume-Guarantee.
3. **`/// @anneal:invariant <expr>`**: Struct invariant proved inductively
   across constructors and sync/async `&mut self` methods (also auto-inferred
   from `Struct::validate(&self)`).
4. **`/// @anneal:loop_invariant <expr>` / `// @anneal:loop_invariant <expr>`**:
   Unbounded loop induction (Base + Step + Overflow-Free + Exit).
5. **`/// @anneal:decreases <expr>` / `// @anneal:decreases <expr>`**:
   Strict ranking-function termination proof for `while`/`for` loops and direct
   recursive functions (eliminates infinite-loop DoS).
6. **`/// @anneal:transitions Src -> Dst1 | Dst2; ...`**:
   Enum state-machine protocol verified across sync and `async fn` `&mut self` methods.

### Relational & Hyperproperty Proofs (Lean 4 `bv_decide`)
7. **`/// @anneal:equiv <other_fn>`**: Bit-for-bit equivalence `∀ x, f(x) == other_fn(x)`.
8. **`/// @anneal:idempotent`**: Idempotency `f(f(x)) == f(x)` (or 2-arg `f(f(s, r), r) == f(s, r)`).
9. **`/// @anneal:roundtrip <inverse_fn>`**: Codec round-trip `inverse_fn(f(x)) == x`.
10. **`/// @anneal:monotonic`**: Order preservation `x <= y => f(x) <= f(y)`.

### Security, Formal Float Intervals, Collections, Algebraic & Cross-Language GPU/ABI
11. **`/// @anneal:secret <var>`**, **`/// @anneal:noninterference <secret>`**,
    **`/// @anneal:tainted <var>`**, **`/// @anneal:sanitizer`**,
    **`/// @anneal:requires_authz <guard_fn>`**:
    Checks secret non-interference (both explicit log/timing checks AND Lean 4
    2-Safety `bv_decide` implicit-flow proofs), taint sanitization, and authz
    guard completeness.
12. **`/// @anneal:terminal StateA | StateB`**:
    Paired with `@anneal:transitions`, runs Lean 4 kernel model checking
    (`decide`) to prove deadlock-freedom (every non-terminal state reaches a
    terminal state).
13. **`/// @anneal:float_domain x in [lo, hi]`**,
    **`/// @anneal:float_ensures finite | [lo, hi]`**,
    **`/// @anneal:float_approx <ref_fn> eps=<tol>`**:
    Sound outward-rounded IEEE-754 interval proofs of NaN/Inf-freedom and
    approximation error bounds across continuous domains.
14. **`/// @anneal:preserves_len`**, **`/// @anneal:binary_search`**,
    **`/// @anneal:sorted`**, **`/// @anneal:collection_inv <expr>`**:
    Unbounded `List`/`Nat` Lean 4 proofs for arbitrary collection lengths.
15. **`/// @anneal:algebraic <prop>`**:
    Unbounded `Nat` Lean 4 `omega`/`grind` prover for nonlinear 64/128-bit
    `div_ceil`, `align_up`, and tensor stride identities.
16. **`/// @anneal:abi_match <ForeignStruct>`**:
    Matches a Rust `#[repr(C)]` struct against a `.metal`/`.cu`/`.cuh`/`.h`
    struct to verify byte-for-byte ABI layout; Anneal also proves `.metal`/`.cu`
    kernel write-index bounds (1D offset, 2D, 3D, grid-stride/SIMD-lane loops,
    pointer aliases, and `threadgroup` shared arrays), write-write data-race
    freedom (injectivity) in Lean 4, and detects thread-divergent GPU barriers.
17. **`/// @anneal:pattern <name>` & Anneal Verified Prelude (`cargo anneal prelude`)**:
    Bind pre-proved, sorry-free Lean 4.35.0 theorems from the bundled
    `AnnealPrelude.lean` library (`ceil_div_tile`, `align_up`, `align_down`,
    `clamp_bounds`, `bps_fee`, `fixed_point`, `tensor_2d_stride`,
    `tensor_3d_stride`, `tensor_4d_stride`, `ring_buffer`, `bsearch`,
    `split_at`, `subslice`, `binary_heap`, `grid_stride`, `quant_pack`,
    `vec4_load`, `ct_select`, `cursor_parser`). Use `cargo anneal prelude list`,
    `cargo anneal prelude export <DIR>`, and `cargo anneal prelude verify`.

For third-party or no-diff audits, place `struct_invariants` and
`function_contracts` in `.anneal-scan.json` instead of editing source files.

## Standard 4-Step Agent Workflow

1. **Baseline Scan**: Run `cargo anneal scan . --format json` (or `--diff origin/main`
   for a PR). Inspect:
   - `refuted_bugs`, `caller_obligations`, `loop_invariants` (including `alloc_checks`)
   - `relational` (`equiv`/`idempotent`/`roundtrip`/`monotonic` refutations)
   - `security_flow` (`secret_leak`, `timing_side_channel`, `taint_unsanitized`, `missing_authz_guard`)
   - `float_audit` (adversarial probes + formal `interval_proofs`)
   - `concurrency_protocol` (`sync_locks_across_await`, `lock_order_cycles`, `weak_atomic_orderings`, `channel_liveness_risks`, `illegal_transitions`)
   - `gpu_ffi` (`abi_results` mismatches + `dispatch_results` threadgroup UB)
   - `v2_auto_proofs.unsafe_checks` (`from_raw_parts`, `ptr::add`/`offset`, `get_unchecked`)
2. **Fix Real Bugs First (Strict Anti-Cheating Rule)**:
   - **NEVER** add an artificial `@anneal:requires` (e.g. `x < 100`) to hide a
     genuine overflow, division-by-zero, bounds, unwrap, allocation DoS, or unsafe UB bug.
   - Fix real bugs in Rust code using `checked_*`, `saturating_*`, explicit
     bounds/empty checks returning `Result`/`Option`, `Ordering::Release`/`Acquire`
     on ARM64 pub/sub atomics, dropping sync lock guards before `.await` or
     blocking channel sends, `ct_eq` for secrets, parameterized SQL, and
     matching `#[repr(C)]` GPU structs.
   - Only add `@anneal:requires` or `@anneal:invariant` when backed by a true
     domain invariant enforced at construction/API boundaries (and verify
     caller obligations remain clean!).
3. **Author Deeper Functional & Cross-Boundary Contracts**:
   - Write `@anneal:ensures`, `@anneal:decreases`, `@anneal:equiv`/`@anneal:idempotent`,
     `@anneal:float_domain`, `@anneal:transitions`, and `@anneal:requires_authz`
     on critical logic to prove functional correctness beyond crash-freedom.
- **Offline auto-synthesis (on by default)**: `cargo anneal scan` automatically
  runs deterministic loop-invariant synthesis, `bv_decide`-certified contract
  suggestions, and zero-annotation AST matching against `AnnealPrelude`
  (disable with `--no-auto-synth`; forbid outbound HTTP with `--offline`).
- **Zero-trust LLM proof loop (`--ai-prove`)**: supports local `qwen4-rs` /
  Ollama OpenAI-compatible endpoints (`--ai-endpoint`), Anthropic `/v1/messages`,
  local Agent CLIs (`--ai-cmd "claude -p"` / `"codex exec"`), Tier-2 fallback
  (`--ai-fallback-endpoint` / `--ai-fallback-cmd`), `<think>` tag stripping,
  180s default timeout (`--ai-timeout`), and persistent `con-ron`-replayed
  proof caching in `<repo>/.anneal/proofs`.
- **Deterministic unified-diff fixes**: `--emit-fixes anneal-fixes.patch`
  writes `git apply`-compatible patches for unbounded `Vec::with_capacity`,
  ARM64 `Ordering::Relaxed`, and zero-dimension GPU dispatch guards.
- **Re-verify & Lock In Regressions**:
  - Re-run `cargo anneal scan` until exit code is `0`.
  - Emit regression tests with `--emit-tests` for every fixed counterexample.

## Companion Skills

- `cargo anneal skill` (`cargo-anneal`): single-crate `cargo anneal verify` CLI & Receipt v3 workflow
- `cargo anneal skill spec-authoring`: authoring & auditing full `Spec.lean` specifications
- `cargo anneal skill proof-scaling`: scaling manual Lean 4 `Proof.lean` proofs
- `cargo anneal skill boundary-audit`: auditing proof-to-crate trust boundaries
