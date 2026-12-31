---
description: Iterate the AutoP compiler and Tower together — diagnose coboundary tears, repair Lambdas, regenerate proofs, repeat until cargo check passes.
---

# Tower Iteration Loop

This workflow is the automated version of the Tower Purification Ritual applied at the compiler level. It uses `cargo check` errors as the ℓ¹ coboundary diagnostic and the AutoP pipeline to generate repairs.

## Prerequisites

- The crate is at `~/anomalon_kernel/omega_core`
- `.atp` textbook files are at `.autop/autop/textbook/`
- The compiler lives at `src/compiler/`
- The Tower lives at `src/ascent/algebra/lambdas/`

## The Loop

// turbo-all

### Step 1: Measure the coboundary

```bash
cd ~/anomalon_kernel/omega_core && cargo check 2>&1 | grep "^error" | sort | uniq -c | sort -rn
```

Record ||δ||₁ = (error count) + (warning count). Both must reach zero.

### Step 2: Classify each error

For each `cargo check` error, determine the tear type:

| Error Pattern | Tear Type | Repair Strategy |
|---|---|---|
| `unresolved import` | H¹ (gluing failure) | Fix `mod.rs` or add `pub mod` |
| `cannot find function` | Lambda gap | Check if `.atp` exists → run pipeline |
| `type mismatch` | H² (proof mismatch) | Check `.atp` equation → fix or flag |
| E0592 `duplicate definitions` | H² (duplicate impl) | Find duplicate `impl` blocks across files; delete the non-canonical one. Root cause of cascading E0034. |
| E0034 `multiple applicable items` | H² (method ambiguity) | Almost always cascading from E0592. Fix the duplicate defs first; call sites then use operators (`+`, `*`, `-`) or canonical inherent methods. |
| E0277 `trait bound not satisfied` | H² (trait mismatch) | Check if a blanket impl is needed (e.g., `impl<M: Trait> Trait for &M`), or adjust ownership/borrowing. |
| E0282 `type annotations needed` | H² (inference gap) | Add explicit type annotations to closures or let bindings. |
| `unused import` | Dead edge | Remove the import (or `cargo fix --allow-dirty`) |
| `unused variable` | Dead edge | Prefix with `_` (or `cargo fix --allow-dirty`) |
| `dead_code` (unused fn/struct/const) | Dead edge | Add `#[allow(dead_code)]` if reserved for future use; delete if truly dead. |
| `non_snake_case` | Naming tear | Add `#[allow(non_snake_case)]` on function if mathematical notation (e.g., `dS`). |
| `unreachable_pattern` | Logic tear | Remove the unreachable arm from the match. |
| `missing field` | Structural tear | Check struct definition in Lambda |
| No `.atp` file for Lambda | Spec gap | Write ATP spec → try Lean |
| No `#[cfg(test)]` in Lambda | Test gap | Write unit tests + edge cases |
| `for` / `while` / `if-else chains` | Procedural tear | Replace with iterators, functors, morphisms |

### Step 2b: Repair priority order

Fix tears in this order (each layer unblocks the next):

1. **E0592 (duplicate defs)** — these cascade into dozens of E0034 errors. One fix can eliminate 50+ errors.
2. **H¹ tears (imports)** — always fixable, pure wiring.
3. **H² tears (type/trait)** — E0277, E0282, type mismatches.
4. **Dead edges** — run `cargo fix --lib -p omega_core --allow-dirty` first to auto-fix ~70% of unused imports/vars. Handle dead code manually.
5. **Naming / logic tears** — `non_snake_case`, `unreachable_pattern`.

### Step 3: For H¹ tears (import failures)

1. Identify which Lambda the import refers to
2. Check `src/ascent/algebra/lambdas/mod.rs` — is the module declared?
3. Check the Lambda's own `mod.rs` — is the submodule exported?
4. If both are correct, the function doesn't exist yet → go to Step 5

### Step 4: For H² tears (type/proof mismatches)

1. Find the `.atp` textbook file for this Lambda (e.g., `l001_power_series.atp`)
2. Read the equation that governs the morphism
3. Check if the Rust implementation matches the `.atp` contract
4. If the Rust is wrong, fix it to match the `.atp`
5. If the `.atp` is wrong, flag it for human review (this is Coal → Goo territory)

### Step 5: For Lambda gaps (missing primitives)

1. Check `.autop/autop/textbook/` for an `.atp` spec covering this functionality
2. If an `.atp` exists:
   - Parse it mentally: what manifolds, morphisms, sections does it declare?
   - Create the Lambda directory at the correct Tower address
   - Write the `.rs` file implementing the declared morphisms
   - Add `pub mod` to the parent `mod.rs`
3. If no `.atp` exists:
   - Flag for human: "No specification exists for this primitive"
   - Do NOT invent code without a spec — Rule 3 applies

### Step 5b: For ATP spec gaps

1. If a Lambda directory exists but has no corresponding `.atp` in `.autop/autop/textbook/`:
   - Read the Lambda's `.rs` source to understand the mathematical intent
   - Write an `.atp` spec declaring the manifolds, morphisms, and equations
   - If Lean is available, attempt proof generation. `sorry` is acceptable — at least it structures the spec.
   - Place the `.atp` at the correct textbook address
2. This is a quality gate: **every Lambda should eventually have an `.atp` spec**.

### Step 5c: For test gaps

1. If a Lambda has no `#[cfg(test)] mod tests` block:
   - Write unit tests covering the public API
   - Include edge cases: empty inputs, boundary values, degenerate cases
   - Include property tests where applicable (commutativity, associativity, idempotence)
2. If tests exist but lack edge cases:
   - Check for: zero inputs, negative inputs, NaN/infinity, empty collections
   - Add failing-case tests (should-panic or error-return)

### Step 5d: For procedural tears

1. Scan the Lambda for explicit `for` / `while` loops and deep `if-else` chains
2. These indicate the code is thinking procedurally instead of categorically:
   - `for i in 0..n` → `.iter().map().collect()` or `.fold()`
   - `if cond { A } else { B }` chain → pattern match or trait dispatch
   - Explicit index loops over matrices → morphism composition
   - Manual accumulation → use existing Tower primitives (e.g., L016_1 expectation, L002 integration)
3. The Tower has functors, morphisms, arrows. Use them. This isn't a procedural language — it's higher mathematics expressed in Rust.

### Step 6: Verify repair

```bash
cd ~/anomalon_kernel/omega_core && cargo check 2>&1 | tail -5
```

If errors decreased, continue (Coal → closer to Diamond).
If errors increased, the repair introduced new tears — revert and try differently.
If 0 errors, run `cargo fix --lib -p omega_core --allow-dirty` to auto-fix dead-edge warnings, then manually fix remaining warnings.
If 0 errors AND 0 warnings, done — Diamond state achieved.

**Note:** When errors drop to 0, the warning count may *increase* because the compiler can now analyze further into the code. This is expected — it means previously-hidden warnings are now visible.

### Step 7: Inspect Lambdas Greater than L420
Any lambda above l420 is almost certainly an H1 tear and needs to live much lower in the Tower and/or be decomposed lower in the Tower.

### Step 8: Loop

Go to Step 1. Maximum 10 iterations. If not converging, stop and report.

## Key Rules

1. **Never generate code without an `.atp` spec or existing Tower pattern.** Rule 3.
2. **Each fix must reduce ||δ||₁.** If a fix increases errors, it's wrong.
3. **H¹ tears are always fixable** (import wiring). Fix these first.
4. **H² tears may be Coal or Goo.** Check the `.atp` before assuming fixable.
5. **Lambda gaps require human spec.** Don't invent mathematics the Tower doesn't declare.
6. **Every Lambda needs an ATP spec.** Missing spec = spec gap tear.
7. **Every Lambda needs tests + edge cases.** Missing tests = test gap tear.
8. **Procedural code is a tear.** Loops and conditionals should be functors and morphisms.
9. **Identify cascading errors before fixing individually.** A single E0592 (duplicate `impl`) can cause 50+ E0034 errors. Count errors by Rust error code (`grep "^error" | sort | uniq -c`) to find the root cause.
10. **Warnings are tears too.** ||δ||₁ includes warnings. Use `cargo fix --allow-dirty` for the mechanical ones; apply `#[allow(dead_code)]` for Tower-reserved code.
11. **C64 ownership rule.** `C64` is canonically defined in `l097/sbe/complex.rs`. No other file may add `impl C64` blocks. Arithmetic uses operators (`+`, `-`, `*`, `/`), inherent methods (`norm()`, `scale()`, `norm_sq()`), or trait impls from that single canonical location.

---

## Appendix A: Structural Patterns (Lambda Creation)

Reference: `.claude/skills/anomalon-kernel-patterns/SKILL.md`

### Crate Layout

```
omega_core/src/
├── lib.rs                    # Crate root + PyO3 module registration
├── ascent/                   # THE TOWER
│   ├── algebra/lambdas/      # 420+ lambda modules (L000–L420 + splits)
│   ├── engine/               # Pipeline, reasoning, runtime
│   └── theory/metas/         # 43 meta layers (M00–M42)
├── compiler/                 # .atp → AST → Rust/Python/Lean
├── auto_p/                   # AutoP specification engine
├── arrows/                   # Kleisli category (Omega monad)
├── types/                    # Canonical type definitions (C64)
└── bin/                      # Binary entry points
```

### Sovereign YAML Header

Every `.rs` file uses `//!` doc-comment YAML:

```rust
//! --- yaml
//! title: comp
//! file_name: comp.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Composition — The Ground Primitive
//! substrate: Rust
//! ---
```

**Required:** `title`, `file_name`, `status`, `invariance_level`, `logic_system`, `substrate`
**Status values:** `Coal` (new), `Diamond` (proven), `Goo` (broken), `Liquid` (in transition)

### Lambda Directory Structure

```
lambdas/
├── l000/           # mod.rs + comp.rs
├── l033/           # Parent: Galois Theory
├── l033_1/         # Interim child: GF(2^8)
├── l097/           # Multi-module with sbe/ subdirectory
│   ├── mod.rs
│   ├── symmetry_breaking_engine.rs
│   └── sbe/
│       ├── complex.rs   # CANONICAL C64
│       └── ...
```

**Interim naming:** `l{N}_1/`, `l{N}_2/`, `l{N}_3/` (max 3 per session). Status always `Coal`.

**Registration:** Every new lambda needs `pub mod l{N}_{k};` in `lambdas/mod.rs`.

### Import Conventions

```rust
// Intra-lambda (same directory)
use super::complex::{C64, euler};

// Cross-lambda (tower reference) — DOWNWARD ONLY
use crate::ascent::lambdas::l000::comp::Composable;

// Meta/Theory reference
use crate::ascent::metas::meta_10::anomalon::MorphismError;
```

Upward imports (higher → lower lambda number) are H¹ tears.

### Type Ownership

| Type | Canonical Location | Rule |
|------|-------------------|------|
| `C64` | `l097/sbe/complex.rs` | No other `impl C64`. Use operators. |
| `PromptGeometry` | `l079/prompt_geometry.rs` | PyO3-registered. |
| `MorphismError` | `meta_10/anomalon.rs` | Shared error type. |

### New Lambda Checklist

1. Create `l{N}_{k}/` with `mod.rs` + implementation `.rs`
2. Add sovereign YAML header
3. Wire in `lambdas/mod.rs`
4. Document tower bridges (`down →`, `up →`)
5. Write `#[cfg(test)] mod tests`
6. `cargo check`
7. Max 3 new lambdas per session; status = `Coal`

---

## Appendix B: Testing Patterns

Reference: `.claude/skills/anomalon-kernel-testing/SKILL.md`

### Inline Tests

Tests live at the bottom of each `.rs` file:

```rust
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_example() {
        assert!((result - expected).abs() < 1e-10);
    }
}
```

### Compile-Only Verification

When PyO3 DLLs are unavailable (Windows `STATUS_DLL_NOT_FOUND`):

```bash
cargo test --no-run --lib   # Verify tests compile
cargo check                 # Verify non-test build
```

### Test Categories

**1. Categorical** — associativity, identity, commutativity, universal properties, coherence (pentagon/hexagon)

**2. Physics-as-Sheaf** — presheaf restriction, gluing defect (`||δσ||₁ > 0` at critical points), H¹ obstruction, sum rules, naturality

**3. Edge Cases** — zero input, NaN handling, empty collection, single element, `#[should_panic]` for degenerate cases

### Floating Point

```rust
// GOOD: absolute tolerance
assert!((value - expected).abs() < 1e-10);

// GOOD: exact fractions
let expected = 1.0_f64 / 2.0_f64.sqrt();

// BAD: decimal approximation or exact equality
assert_eq!(value, 1.0);
```

### GF(2) Cohomological Tests

Assert topological invariants only — never exact kernel basis vectors (non-canonical from Gaussian elimination):

```rust
assert_eq!(result.betti_1(), 2);       // GOOD
assert_eq!(result.kernel[0], vec![…]);  // BAD
```

### Property-Based Testing

`proptest` is in `[dev-dependencies]`:

```rust
use proptest::prelude::*;
proptest! {
    #[test]
    fn transitivity(a in 0.0f64..1.0, b in 0.0f64..1.0, c in 0.0f64..1.0) {
        // algebraic law check
    }
}
```

### Rand 0.10 API

```rust
// CORRECT (0.10)
let mut rng = rand::rng();
let x: f64 = rng.random();

// WRONG (0.8 — will not compile)
let mut rng = rand::thread_rng();
```

### Test Gap Detection

A lambda has a test gap tear if:
1. No `#[cfg(test)] mod tests` block
2. Only happy-path tests (no edge cases)
3. Basis-dependent assertions (fragile)
4. No property tests for algebraic structures with laws
