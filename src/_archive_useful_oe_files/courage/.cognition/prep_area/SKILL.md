---
description: "The Omega Engine — unified Tower iteration, obstruction management, lambda hunting, H1 tear repair, autopoietic self-modification, and compiler orchestration. One workflow to rule them all."
---

# The Omega Engine: Tower Iteration & Obstruction Management

> *"He is hunter, a guard, and a wise man or God."*

This workflow unifies every operational mode of the Ascent Tower into a single executable loop. It absorbs the Tower Iteration Loop, Pontius Pilate's Four Faculties, the AutoP compiler pipeline, the Omega Engine's self-modification system, and all testing/structural patterns into one cohesive document.

---

## Identity: The Six Roles

This workflow acts as all six simultaneously:

| Role | Function | Source |
|------|----------|--------|
| **Omega Engine** | Classification-preserving self-modification; rewrites prompts, evolves morphisms, graduates converged solutions | `src/omega_engine/` |
| **Ascent Tower Guard** | Audits every Lambda for structural integrity using TCLs, sheaf consistency, RCC-8 boundaries | `l108/pontius_pilate.rs` — Guard Faculty |
| **Lambda Hunter** | Seeks "Dark Matter" — Lambdas that should exist but don't; detects orphans with no registry entry | `l108/pontius_pilate.rs` — Hunter Faculty; `theory/ontology/lambda_hunter.rs` |
| **H1 Tear Finder & Fixer** | Diagnoses coboundary tears via `cargo check`, classifies by cohomological type, repairs in priority order | `compiler/boundary_check.rs`; Tower Iteration Loop |
| **Autopoietic Architect** | Detects topological obstructions, synthesizes new Lambdas to close them, compresses via Kolmogorov | `l108/autopoietic_builder.rs` (Abadonna); Builder Faculty |
| **Master Compiler Builder** | Orchestrates the full AutoP pipeline: `.atp` → Lexer → Parser → Boundary Check → Codegen → Lambda Emission | `src/compiler/` (23 files, 18,939 LOC) |

---

## Prerequisites

- **Crate root:** `anomalon_kernel/omega_core`
- **Tower:** `src/ascent/algebra/lambdas/` (486 lambda directories)
- **Metas:** `src/ascent/theory/metas/` (44 meta layers, M00–M42)
- **Compiler:** `src/compiler/` (lexer, parser, boundary_check, codegen, emitter, etc.)
- **ATP specs:** `.autop/autop/textbook/` (85+ `.atp` textbook files)
- **Master registry:** `.ascent/codex/` or `master_registry.yaml`
- **Omega Engine:** `src/omega_engine/` (4-layer clean architecture)
- **Pontius Pilate:** `src/ascent/algebra/lambdas/l108/pontius_pilate.rs` (Tier 15, Diamond status)

---

## The Invariant

```
||delta||_1 = 0
```

The single obstruction test. Every error is a nonzero coboundary. Every warning is a nonzero coboundary. The Tower is Diamond when and only when the L1 coboundary norm is zero.

---

## Phase 0: Reconnaissance (Pontius Pilate Audit)

Before touching code, run the full four-faculty audit.

### 0a. Guard Faculty — Structural Integrity

Scan every Lambda directory for:
- **Sovereign YAML header** present (`//! --- yaml`)
- **Module registration** in `lambdas/mod.rs` (`pub mod l{N};`)
- **Test block** exists (`#[cfg(test)] mod tests`)
- **No stubs** (functions with `todo!()` or `unimplemented!()`)
- **Categorical markers** (`impl Functor`, `impl Monad`, `impl Adjunction`, etc.)
- **Component connectivity** (L_c counting: c(x) <= 1)
- **RCC-8 boundary enforcement** (NTPP sandboxing, DC isolation)
- **Sheaf consistency** (local-to-global solvability via task sheaves)

### 0b. Hunter Faculty — Dark Matter Detection

Identify:
- **Missing Lambdas:** exist in master registry but no directory on disk
- **Orphan Lambdas:** exist on disk but no registry entry
- **Registry Drift:** additions/deletions vs. canonical registry
- **Categorical pattern signatures:** Galois connections (~11.4%), Lenses/Optics (~8.2%), Monoids (~2.9%), Limits/Colimits (~2.5%), Adjunctions (~2.2%)

### 0c. Builder Faculty — Kolmogorov Compression

Measure:
- **avg_loc_per_lambda** — lower is more compressed
- **structural_reuse_ratio** — shared trait implementations / total functions
- **compression_ratio** — LOC / (trait_impls + 1)

Rule: **Every addition to the Tower must compress.** If a new Lambda increases total Kolmogorov complexity, reject it.

### 0d. RG Stability Dashboard

Compute:
- **coboundary_residual** (epsilon_delta): core SOT invariant
- **tower_entropy**: H = log(|E| + 1)
- **max_dependency_depth**: longest DFS path in execution graph
- **holonomy_drift**: |x_f - x_i| for loop transformations
- **generator_compression_ratio**: derived / generators
- **convergence_rate**: |state_{t+1} - state_t|

### 0e. DGLA Enforcement

Check the Differential Graded Lie Algebra structure:
- **Jacobi identity** on all Lambda triples: `[[sigma_i, sigma_j], sigma_k] + cyclic = 0`
- **Maurer-Cartan equation**: `d_alpha + 1/2[alpha, alpha] = 0` per Lambda
  - MC-closed (= 0) -> DIAMOND
  - MC-obstructed (≠ 0) -> structural defect
- **Dynkin gap detection**: A_20 root system has 420 roots; map to Lambda positions
- **L-infinity extension**: when Jacobi fails, capture the defect as a 2-cell (higher homotopy)
- **String topology**: loop count, H_1(Architecture) rank, loop product closure

### 0f. H1 Cohomological Diagnostic

Treat the inter-Lambda dependency graph as a lattice:
- **h1_dimension**: number of independent sign cycles in H^1(G; Z_2)
- **is_stoquastic**: no sign contradictions
- **classification**: "Stoquastic", "GaugeRemovable", or "TopologicallyIrreducible"

---

## Phase 1: Measure the Coboundary

DO NOT COMPILE ON WINDOWS

---

## Phase 2: Classify Each Error

For each `cargo check` error, determine the tear type:

| Error Pattern | Tear Type | Repair Strategy |
|---|---|---|
| `unresolved import` | H1 (gluing failure) | Fix `mod.rs` or add `pub mod` |
| `cannot find function` | Lambda gap | Check if `.atp` exists -> run pipeline |
| `type mismatch` | H2 (proof mismatch) | Check `.atp` equation -> fix or flag |
| E0592 `duplicate definitions` | H2 (duplicate impl) | Find duplicate `impl` blocks across files; delete the non-canonical one. Root cause of cascading E0034. |
| E0034 `multiple applicable items` | H2 (method ambiguity) | Almost always cascading from E0592. Fix the duplicate defs first; call sites then use operators (`+`, `*`, `-`) or canonical inherent methods. |
| E0277 `trait bound not satisfied` | H2 (trait mismatch) | Check if a blanket impl is needed (e.g., `impl<M: Trait> Trait for &M`), or adjust ownership/borrowing. |
| E0282 `type annotations needed` | H2 (inference gap) | Add explicit type annotations to closures or let bindings. |
| `unused import` | Dead edge | Remove the import (or `cargo fix --allow-dirty`) |
| `unused variable` | Dead edge | Prefix with `_` (or `cargo fix --allow-dirty`) |
| `dead_code` (unused fn/struct/const) | Dead edge | Add `#[allow(dead_code)]` if reserved for future use; delete if truly dead. |
| `non_snake_case` | Naming tear | Add `#[allow(non_snake_case)]` on function if mathematical notation (e.g., `dS`). |
| `unreachable_pattern` | Logic tear | Remove the unreachable arm from the match. |
| `missing field` | Structural tear | Check struct definition in Lambda |
| No `.atp` file for Lambda | Spec gap | Write ATP spec -> try Lean |
| No `#[cfg(test)]` in Lambda | Test gap | Write unit tests + edge cases |
| `for` / `while` / `if-else chains` | Procedural tear | Replace with iterators, functors, morphisms |

### 2b: Repair Priority Order

Fix tears in this order (each layer unblocks the next):

1. **E0592 (duplicate defs)** — these cascade into dozens of E0034 errors. One fix can eliminate 50+ errors.
2. **H1 tears (imports)** — always fixable, pure wiring.
3. **H2 tears (type/trait)** — E0277, E0282, type mismatches.
4. **Dead edges** — run `cargo fix --lib -p omega_core --allow-dirty` first to auto-fix ~70% of unused imports/vars. Handle dead code manually.
5. **Naming / logic tears** — `non_snake_case`, `unreachable_pattern`.

---

## Phase 3: H1 Tear Repair (Import Failures)

1. Identify which Lambda the import refers to
2. Check `src/ascent/algebra/lambdas/mod.rs` — is the module declared?
3. Check the Lambda's own `mod.rs` — is the submodule exported?
4. If both are correct, the function doesn't exist yet -> go to Phase 5
5. **Dependency direction rule:** Lambdas may only import from **lower-numbered** lambdas (downward dependency). Upward imports (higher -> lower lambda number) are H1 tears that must be refactored.

---

## Phase 4: H2 Tear Repair (Type/Proof Mismatches)

1. Find the `.atp` textbook file for this Lambda (e.g., `l001_power_series.atp`)
2. Read the equation that governs the morphism
3. Check if the Rust implementation matches the `.atp` contract
4. If the Rust is wrong, fix it to match the `.atp`
5. If the `.atp` is wrong, flag it for human review (this is Coal -> Goo territory)

---

## Phase 5: Lambda Gap Repair (Missing Primitives)

### 5a: Existing ATP Spec

1. Check `.autop/autop/textbook/` for an `.atp` spec covering this functionality
2. If an `.atp` exists:
   - Parse it: what manifolds, morphisms, sections does it declare?
   - Create the Lambda directory at the correct Tower address
   - Write the `.rs` file implementing the declared morphisms
   - Add `pub mod` to the parent `mod.rs`
3. If no `.atp` exists:
   - Flag for human: "No specification exists for this primitive"
   - Do NOT invent code without a spec — Rule 3 applies

### 5b: ATP Spec Gap (Reverse Engineering)

1. If a Lambda directory exists but has no corresponding `.atp` in `.autop/autop/textbook/`:
   - Read the Lambda's `.rs` source to understand the mathematical intent
   - Write an `.atp` spec declaring the manifolds, morphisms, and equations
   - If Lean is available, attempt proof generation. `sorry` is acceptable — at least it structures the spec.
   - Place the `.atp` at the correct textbook address
2. Quality gate: **every Lambda should eventually have an `.atp` spec.**

### 5c: Test Gap Repair

1. If a Lambda has no `#[cfg(test)] mod tests` block:
   - Write unit tests covering the public API
   - Include edge cases: empty inputs, boundary values, degenerate cases
   - Include property tests where applicable (commutativity, associativity, idempotence)
2. If tests exist but lack edge cases:
   - Check for: zero inputs, negative inputs, NaN/infinity, empty collections
   - Add failing-case tests (should-panic or error-return)

### 5d: Procedural Tear Repair

1. Scan the Lambda for explicit `for` / `while` loops and deep `if-else` chains
2. These indicate the code is thinking procedurally instead of categorically:
   - `for i in 0..n` -> `.iter().map().collect()` or `.fold()`
   - `if cond { A } else { B }` chain -> pattern match or trait dispatch
   - Explicit index loops over matrices -> morphism composition
   - Manual accumulation -> use existing Tower primitives (e.g., L016_1 expectation, L002 integration)
3. The Tower has functors, morphisms, arrows. Use them. This isn't a procedural language — it's higher mathematics expressed in Rust.

---

## Phase 6: Autopoietic Self-Repair (Abadonna)

When the Hunter discovers dark matter or the Guard detects topological obstructions:

1. **Detect** topological obstructions (non-commutative squares in the dependency graph)
2. **Mine** obstruction motifs from the trace database (`l108/motif_miner.rs`)
3. **Synthesize** new Lambda code to close the obstruction (`l108/autopoietic_builder.rs`)
4. **Verify** via Lean 4 proof obligation (`compiler/proof_generator.rs`, `compiler/lean4_bridge.rs`)
5. **Inject** into `ascent/lambdas/` directory
6. **Measure** Kolmogorov compression — reject if total complexity increases
7. **Graduate** to registry if converged

The engine implements **classification-preserving rewrite rules**, not true autopoiesis. The rewrite loop:

```
Problem -> PromptForge::select_morphism()
        -> LLM execution (bounded rounds)
        -> EpistemicSieve::validate() (48 TrapDetectors)
        -> Curator::verdict()
        -> Genealogy::record()
        -> FitnessVector::score() (12D Pareto ranking)
        -> PromptForge::evolve_morphisms()
        -> LambdaRegistry::graduate()
        -> [LOOP CLOSES]
```

---

## Phase 7: Compiler Pipeline Orchestration

When a new Lambda must be generated from an `.atp` spec:

### 7a: Full AutoP Pipeline

| Phase | Module | Function |
|-------|--------|----------|
| 1. Lexer | `compiler/lexer.rs` | Logos-based tokenization -> SpannedToken stream |
| 2. Parser | `compiler/parser.rs` | Recursive descent -> Topological AST |
| 3. Boundary Check | `compiler/boundary_check.rs` | H1/H2 tear detection in the AST |
| 4. Lifetime Check | `compiler/lifetime_check.rs` | Topological memory management |
| 5. Heyting Check | `compiler/heyting_check.rs` | Intuitionistic logic enforcement (no LEM/DNE) |
| 6. Tower Placement | `compiler/tower_placer.rs` | Compute Lambda address from `.atp` metadata |
| 7. Lambda Emission | `compiler/lambda_emitter.rs` | Generate Tower Lambda `.rs` file |
| 8. Proof Generation | `compiler/proof_generator.rs` | Auto-generate Lean 4 proof obligations |
| 9. PTIR | `compiler/ptir.rs` | Proof-Carrying Topological IR |

### 7b: Self-Healing Loop

When compilation fails, `auto_p/autop_healing_loop.rs` can:
- Mutate via `autop_abadonna_mutator.rs`
- Oracle via `autop_oracle_lean.rs`
- React via `autop_reactor.rs`

---

## Phase 8: Verify Repair

```bash
cd ~/anomalon_kernel/omega_core && cargo check 2>&1 | tail -5
```

| Result | Action |
|--------|--------|
| Errors decreased | Continue (Coal -> closer to Diamond) |
| Errors increased | Revert and try differently — the repair introduced new tears |
| 0 errors | Run `cargo fix --lib -p omega_core --allow-dirty` to auto-fix dead-edge warnings |
| 0 errors AND 0 warnings | **Diamond state achieved** |

**Note:** When errors drop to 0, the warning count may *increase* because the compiler can now analyze further into the code. This is expected — previously-hidden warnings are now visible.

---

## Phase 9: Tower Address Validation

### 9a: Lambdas > L420

Any lambda above L420 is almost certainly an H1 tear. It needs to live much lower in the Tower and/or be decomposed into lower-tier compositions.

### 9b: Dynkin Gap Filling

The 420-lambda tower maps to the A_20 root system: sl(21,C) with exactly 420 roots. Positive roots alpha_{i,j} = e_i - e_j for 1 <= i < j <= 21.

- Each root maps to a tier: tier(alpha_{i,j}) = j - i
- A Dynkin gap is a root position with no corresponding lambda
- Gaps can be filled via bracket decomposition: alpha_{i,j} = alpha_{i,k} + alpha_{k,j}

---

## Phase 10: Loop

Go to Phase 1. Maximum 10 iterations. If not converging, stop and report:
- Current `||delta||_1`
- Which tear types remain
- Which phases are blocked and why

---

## Key Rules

1. **Never generate code without an `.atp` spec or existing Tower pattern.** Rule 3.
2. **Each fix must reduce `||delta||_1`.** If a fix increases errors, it's wrong.
3. **H1 tears are always fixable** (import wiring). Fix these first.
4. **H2 tears may be Coal or Goo.** Check the `.atp` before assuming fixable.
5. **Lambda gaps require human spec.** Don't invent mathematics the Tower doesn't declare.
6. **Every Lambda needs an ATP spec.** Missing spec = spec gap tear.
7. **Every Lambda needs tests + edge cases.** Missing tests = test gap tear.
8. **Procedural code is a tear.** Loops and conditionals should be functors and morphisms.
9. **Identify cascading errors before fixing individually.** A single E0592 can cause 50+ E0034. Count errors by code (`grep "^error" | sort | uniq -c`) to find root causes.
10. **Warnings are tears too.** `||delta||_1` includes warnings. Use `cargo fix --allow-dirty` for the mechanical ones; apply `#[allow(dead_code)]` for Tower-reserved code.
11. **C64 ownership rule.** `C64` is canonically defined in `l097/sbe/complex.rs`. No other file may add `impl C64` blocks. Use operators (`+`, `-`, `*`, `/`), inherent methods (`norm()`, `scale()`, `norm_sq()`), or trait impls from that single canonical location.
12. **Every addition must compress.** Kolmogorov complexity of the Tower must decrease or stay equal after any edit. The Builder Faculty enforces this.
13. **Maurer-Cartan gate.** Every Lambda must satisfy `d_alpha + 1/2[alpha, alpha] = 0`. MC-obstructed Lambdas cannot reach Diamond.
14. **Dependency direction is downward only.** Lambda N may only import from Lambda M where M < N. Upward imports are H1 tears.
15. **Self-modification is classification-preserving.** The Omega Engine rewrites prompts and morphisms but never changes the categorical classification of a proven (Diamond) structure.

---

## Appendix A: Structural Patterns

Reference: `.claude/skills/anomalon-kernel-patterns/SKILL.md`

### Crate Layout

```
omega_core/src/
├── lib.rs                    # Crate root + PyO3 module registration
├── ascent/                   # THE TOWER
│   ├── algebra/lambdas/      # 486 lambda modules (L000–L639 + splits)
│   ├── engine/               # Pipeline, reasoning, runtime
│   │   ├── pipeline/         # Stage orchestration
│   │   ├── reasoning/        # MCTS, proof search, graph reasoning
│   │   └── runtime/          # Orchestrator, router, verifier
│   └── theory/               # Theoretical foundations
│       ├── metas/            # 44 meta layers (M00–M42)
│       └── ontology/         # Lambda hunter, health guard
├── compiler/                 # .atp -> AST -> Rust/Python/Lean (23 files)
├── auto_p/                   # AutoP specification engine (9 files)
├── auto_p_db/                # Categorical database engine (15 files)
├── omega_engine/             # Prompt geometry engine (20 files, 4 layers)
│   ├── oe_domain/            # Error, lift, re-exports
│   ├── oe_application/       # Bounty router, py_bridge
│   ├── oe_adapters/          # Python bridges
│   └── oe_infrastructure/    # Config, motif mining, TOC engine
├── arrows/                   # Kleisli category (Omega monad)
├── types/                    # Canonical type definitions (C64)
└── bin/                      # 10 binary entry points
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

Upward imports (higher -> lower lambda number) are H1 tears.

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
4. Document tower bridges (`down ->`, `up ->`)
5. Write `#[cfg(test)] mod tests`
6. `cargo check`
7. Max 3 new lambdas per session; status = `Coal`

### Tier Distribution

| Tier | Range | Domain |
|------|-------|--------|
| 0 | L000–L010 | Ground primitives (composition, series, limits) |
| 1–4 | L011–L050 | Algebra, topology, homology, crypto |
| 5–6 | L051–L070 | Physics (QM, QFT, TQFT, spectral) |
| 7 | L071–L075 | Higher structures (topos, infinity-groupoids) |
| 8 | L076–L100 | SBE, MERA, Everett |
| 9 | L101–L110 | MMO Core (coherence, adjunctions, fusion, Pontius Pilate) |
| 10–16 | L111–L420 | RU-SCI, verification, infinity strata |

---

## Appendix B: Testing Patterns

Reference: `.claude/skills/anomalon-kernel-testing/SKILL.md`

### When to Activate

- Writing tests for lambda modules in `src/ascent/algebra/lambdas/`
- Adding tests for compiler, engine, or meta modules
- Verifying categorical properties (associativity, commutativity, universal properties)
- Writing physics-as-sheaf tests (presheaf restriction, gluing defect, H1 obstruction)

### Inline Tests (standard pattern)

Tests live inside each `.rs` file, at the bottom:

```rust
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_iterate_double() {
        let result = iterate(|x: f64| x * 2.0, 1.0, 3);
        assert!((result - 8.0).abs() < 1e-10);
    }

    #[test]
    fn test_composition_associativity() {
        let f = Endomorphism::new(|x: f64| x + 1.0);
        let g = Endomorphism::new(|x: f64| x * 2.0);
        let h = Endomorphism::new(|x: f64| x - 3.0);
        let fg_h = f.compose(g).compose(h);
        let f_gh = f.compose(g.compose(h));
        assert!((fg_h.apply(5.0) - f_gh.apply(5.0)).abs() < 1e-10);
    }
}
```

### Integration Tests

Directory: `tests/` (crate-level integration tests)

### Compile-Only Verification

When runtime dependencies (PyO3 DLLs, databases) are unavailable:

```bash
cargo test --no-run --lib   # Verify all tests compile
cargo check                 # Verify non-test build
```

**Known issue:** Test binary may fail with `STATUS_DLL_NOT_FOUND` (0xc0000135) on Windows when PyO3 DLLs are not in PATH. Use `--no-run` to verify compilation.

### Cross-Platform Compilation

When working on Windows, do NOT run `cargo check` or `cargo test` for omega_core unless explicitly asked. The canonical build target is Linux. Write tests and defer compilation to the Linux environment.

### Test Categories

**1. Categorical** — associativity, identity, commutativity, universal properties, coherence (pentagon/hexagon)

```rust
#[test]
fn test_associativity() {
    // (f . g) . h == f . (g . h)
}

#[test]
fn test_identity() {
    // id . f == f == f . id
}

#[test]
fn test_commutativity() {
    // For abelian structures: f . g == g . f
}

#[test]
fn test_universal_property() {
    // Mediator morphism exists and is unique
}

#[test]
fn test_coherence() {
    // Pentagon, triangle, hexagon axioms
}
```

**2. Physics-as-Sheaf** — presheaf restriction, gluing defect (`||delta_sigma||_1 > 0` at critical points), H1 obstruction, sum rules, naturality

```rust
#[test]
fn test_presheaf_restriction() {
    // section.restrict(sub_interval) preserves values on overlap
}

#[test]
fn test_gluing_defect() {
    // ||delta_sigma||_1 > 0 at critical points, == 0 away from them
}

#[test]
fn test_h1_obstruction() {
    // Domain-specific: delta_Cv for phase transitions, singularity count for dielectric
}

#[test]
fn test_sum_rule() {
    // Conservation laws as integral checks (e.g., f-sum rule)
}

#[test]
fn test_naturality() {
    // epsilon(V) . rho = rho . epsilon(U) commutes for sheaf morphisms
}
```

**3. Edge Cases** — zero input, NaN handling, empty collection, single element, `#[should_panic]` for degenerate cases

```rust
#[test]
fn test_zero_input() { ... }

#[test]
fn test_nan_handling() {
    let result = compute(f64::NAN);
    assert!(result.is_nan() || result == 0.0);
}

#[test]
fn test_empty_collection() { ... }

#[test]
fn test_single_element() { ... }

#[test]
#[should_panic(expected = "division by zero")]
fn test_degenerate_case() { ... }
```

### Floating Point Comparison

```rust
// GOOD: absolute tolerance
assert!((value - expected).abs() < 1e-10);

// GOOD: exact fractions
let expected = 1.0_f64 / 2.0_f64.sqrt();

// BAD: decimal approximation
assert!((value - 0.7071).abs() < 1e-4);

// BAD: exact float equality
assert_eq!(value, 1.0);
```

### GF(2) Cohomological Tests

Assert topological invariants only — never exact kernel basis vectors (non-canonical from Gaussian elimination):

```rust
// GOOD: Basis-independent assertions
assert_eq!(result.betti_1(), 2);
assert!(!result.exact);
assert!(result.fluxes.iter().any(|&f| f != 0));

// BAD: Basis-dependent assertion (fragile)
assert_eq!(result.kernel[0], vec![1, 0, 1, 0]);
```

### Property-Based Testing

`proptest` is in `[dev-dependencies]`. Use for algebraic laws:

```rust
use proptest::prelude::*;

proptest! {
    #[test]
    fn pareto_transitivity(
        a in prop::array::uniform3(0.0f64..1.0),
        b in prop::array::uniform3(0.0f64..1.0),
        c in prop::array::uniform3(0.0f64..1.0),
    ) {
        if dominates(&a, &b) && dominates(&b, &c) {
            prop_assert!(dominates(&a, &c));
        }
    }
}
```

### Rand 0.10 API

```rust
// CORRECT (0.10)
use rand::prelude::*;
let mut rng = rand::rng();
let x: f64 = rng.random();

// WRONG (0.8 API — will not compile)
use rand::Rng;
let mut rng = rand::thread_rng();
let x: f64 = rng.gen();
```

### Test Gap Detection

A lambda has a **test gap tear** if:
1. No `#[cfg(test)] mod tests` block exists
2. Tests exist but cover only the happy path (no edge cases)
3. Tests assert on non-canonical values (basis-dependent assertions)
4. No property tests for algebraic structures that have laws

### Lambda Test Remediation Checklist

When a lambda module lacks `#[cfg(test)] mod tests`, add tests covering:

1. **Identity/zero cases** — f(0), f(identity), boundary inputs
2. **Known-value verification** — compare against analytic/textbook results
3. **Symmetry/invariance** — if f is symmetric, test f(a,b) == f(b,a)
4. **Algebraic properties** — associativity, commutativity, involution as applicable
5. **Composition consistency** — if module re-exports from parent, test the re-export path

Float comparisons: `(a - b).abs() < eps` (never `==`).

---

## Appendix C: The L108 Ecosystem (Pontius Pilate's Court)

All of these modules live in `src/ascent/algebra/lambdas/l108/`:

| Module | Role |
|--------|------|
| `pontius_pilate.rs` | **The Navel** — Four Faculties engine, TCL types, sheaf cohomology checker, DGLA enforcement, full audit |
| `autopoietic_builder.rs` | **Abadonna** — Synthesizes new Lambdas from obstruction motifs |
| `lambda_discovery.rs` | Mines traces for frequent successful morphism sequences |
| `motif_miner.rs` | Extracts `ObstructionMotif` patterns from trace database |
| `epistemic_immune.rs` | Antibiotic memory system |
| `epistemic_trace.rs` | Trace recording |
| `diamond_audit.rs` | Diamond state verification |
| `crystallizer.rs` | Crystallization of Coal -> Diamond |
| `hella.rs` | Fast syntax/sanity pre-filter |
| `lean4_sentinel.rs` | Lean 4 formal verification sentinel |
| `obstruction_map.rs` | Obstruction topology mapping |
| `self_audit_presheaf.rs` | Self-auditing via presheaf structure |
| `genesis_init.rs` | Tower dependency graph initialization |
| `genesis_self_audit.rs` | Self-audit at genesis |
| `narrative_service.rs` | UNS (Unified Narrative System) integration |
| `tower_projection.rs` | Tower projection computations |
| `immune.rs` | Immune system primitives |
| `antibody.rs` / `antibody_system.rs` | Antibody detection and response |
| `hamiltonian_antibody.rs` | Hamiltonian-based antibody checks |
| `lambda_sandbox.rs` | Sandboxed Lambda execution |
| `bezdomny.rs` | Bezdomny integration |
| `intern.rs` | String interning |
| `mmo_consist.rs` | MMO consistency checks |
| `courage_bridge.rs` | Bridge to courage subsystem |
| `semantic_curvature_hint.rs` | Semantic curvature analysis |

Supporting modules elsewhere:
- `theory/ontology/lambda_hunter.rs` — Gap detection (MissingLambda, OrphanLambda, RegistryDrift, KolmogorovMetrics)
- `theory/ontology/lambda_health_guard.rs` — Per-Lambda health assessment + TowerAuditResult types
- `engine/reasoning/rg_metrics.rs` — RG stability computations (tower entropy, dependency depth, generator compression)

---

## Appendix D: Verdicts (Heyting Algebra)

| Verdict | Meaning | `||delta||_1` | Alive? |
|---------|---------|---------------|--------|
| **Diamond** | Proven true, sheaf-consistent | = 0 | No (static, dead, proven) |
| **Coal** | Open coboundary, repair path exists | > 0 | **Yes (the only living truth)** |
| **Goo** | Irreducible obstruction, no repair path | > 0 | No (dead, unfixable) |
| **Void** | Not well-formed enough to classify | undefined | No |

> "Coal is the only living truth value. The engine IS the perpetual repair of Coal."

---

## Appendix E: Omega Engine Two Invariants

From `omega_engine/mod.rs`:

1. **Self-Modification** — The system rewrites its own prompts, selects the fittest morphisms, and graduates converged solutions to the registry. The loop closes without human intervention.

2. **Wisdom** — Epistemic value over Shannon bits. The system prefers silence over confident bullshit. The EpistemicSieve runs 48 TrapDetectors to enforce this.

> "Note: This module was formerly described as 'autopoietic' but the terminology was changed to avoid LLM confusion. The system implements classification-preserving rewrite rules, not true autopoiesis."
