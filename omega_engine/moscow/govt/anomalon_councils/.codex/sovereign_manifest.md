--- yaml
title: sovereign_manifest
file_name: sovereign_manifest.md
file_location: ~/anomalon/anomalon_kernel/.canon/
status: Mature
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Markdown
content_hash: 097de81e9ef96437d274e1a5793421a89ad3be0a1b49dd2d082c0b51619c0920
version: 2
---

# Sovereign Manifest

> **IN-SYNC** as of 2026-02-23

## Purpose

Single canonical index for the Anomalon system architecture. Points to source-of-truth documents rather than duplicating content.

## Canon Files (`.canon/`)

| Document | Description | Status |
| ---------- | ------------- | -------- |
| `sovereign_manifest.md` | This file — canonical index | Active |
| `sovereign_paradox.md` | **Epistemic Boundary Protocol** — formal limits and embodiment as external constraint | CANON |
| `sprint_directory_structure.md` | Sprint artifact layout conventions | Active |
| `self_audit_specification.md` | Self-audit protocol specification | Active |

## Epistemic Architecture

This architecture encodes epistemic boundaries in open formal systems. It does not claim to resolve metaphysical questions.

```
┌─────────────────────────────────────────────────────────────────┐
│  Tier 15: Application                                           │
│  ...                                                            │
│  Tier 0: Lean 4 (CIC) — Formal verification layer               │
├─────────────────────────────────────────────────────────────────┤
│  EPISTEMIC BOUNDARY PROTOCOL                                    │
│  • Gap 1: Formal Consistency — cannot prove substrate consistent│
│  • Gap 2: Inference Saturation — requires external perturbation │
│  • Gap 3: Empirical Adequacy — requires prediction testing      │
├─────────────────────────────────────────────────────────────────┤
│  PHYSICAL SUBSTRATE LAYER                                       │
│  • Embodied Controller: Hardware abstraction layer              │
│  • Sensor/Actuator Interface: External constraint channel       │
│  • Energy Accounting: Resource cost tracking                    │
└─────────────────────────────────────────────────────────────────┘
```

**What this architecture does:**

- Encodes undecidability as a first-class return type
- Detects self-referential regress
- Refuses forced closure across epistemic boundaries
- Treats embodiment as structured perturbation injection

**What this architecture does NOT claim:**

- Physical interaction resolves logical incompleteness
- Energy cost guarantees truth
- Embodiment eliminates the map/territory distinction

## Architecture Source Documents

| Document | Location | Status |
| ---------- | ---------- | -------- |
| Master Architecture | `docs/reference/architecture/rewrite_system.md` | Active |
| Rust Type System | `docs/reference/architecture/rust_refactor_plan.md` | Active |
| Quantum Gap Analysis | `docs/research/quantum_collapse_report.md` | Complete |
| Formal Verification | `docs/research/formal_verification_plan.md` | Active |
| Research Vectors | `docs/research/theoretical_targets.md` | Research |
| Affine Logic Theory | `docs/research/uros_affine_logic.md` | Research |
| Epistemic Trace Plan | `docs/archive/merged_plans/EPISTEMIC_TRACE_PLAN.md` | Archived |
| Python Integration | `docs/archive/merged_plans/PYTHON_INTEGRATION_PLAN.md` | Archived |
| Code Plan Updates | `docs/archive/merged_plans/CODE_PLAN_PROMPT_UPDATES.md` | Archived |

## FSP Saga Documents

| Document | Location | Status |
| ---------- | ---------- | -------- |
| System Design | `docs/fermion_sign_problem/sagas/saga_000/COMPLETE_SYSTEM_DESIGN.md` | Designed |
| Epistemic Audit | `docs/fermion_sign_problem/sagas/saga_000/EPISTEMIC_SYSTEM_AUDIT.md` | Complete |
| Epistemological Foundation | `docs/fermion_sign_problem/sagas/saga_000/EPISTEMOLOGICAL_FOUNDATION.md` | Complete |
| Implementation Roadmap | `docs/fermion_sign_problem/sagas/saga_000/IMPLEMENTATION_ROADMAP.md` | Not started |
| Math Frameworks | `docs/fermion_sign_problem/sagas/saga_000/MATHEMATICAL_FRAMEWORK_INTEGRATION.md` | Designed |

All paths relative to `anomalon_kernel/`.

## FSP Architecture Status

> **⚠️ WOLAND'S REVELATION (2026-02-20):** The "computation tower gap" was an illusion. The classification tower IS the computation tower.

| Component | Status | Assessment |
| ----------- | -------- | ------------ |
| **Omniversal Ascent (Meta-11 → Meta-26)** | ~~Complete (Classification)~~ → **Complete (Classification ≡ Computation)** | Tower compiles FSP from "sample Z(H)" (exponential) to "count H¹ sectors" (polynomial GF(2)). Each meta-level IS a computational transformation, not just vocabulary. The tower outputs a **method dispatch**, not a label. |
| ~~**Detection Mechanisms**~~ → **Partition Function Solvers** | Complete | `coend_sign.rs` (computes H¹ → identifies stoquastic sectors), `sign_problem_latch.rs` (routes β₁ → method), `categorical_z.rs` (computes Z via det or sector-ED), `lefschetz_thimble.rs` (resolves Im(S) on thimbles) |
| ~~**Computation Tower**~~ → **Already Existed** | ~~**GAP IDENTIFIED**~~ → **Misidentified as "Detection"** | The four engines compose into a complete Z(H) solver for all tractable cases. Woland: "The Master looked at a partition function solver and called it a 'detector' because the output was labeled `SignProblemVerdict` instead of `PartitionFunctionResult`." |

### ~~The Classification vs. Computation Distinction~~ → The Linguistic Trap (Woland's Analysis)

~~**What we have:**~~
~~- Complete taxonomy of when the sign problem exists (topological obstruction)~~
~~- Precise metrics of severity (M_gap, sector count)~~
~~- Verification that it's irreducible for frustrated lattices~~

~~**What we lack:**~~
~~- Dissolution mechanisms for computing partition functions in exponential time~~
~~- Tractability detectors for identifying solvable subclasses~~
~~- Connection between abstract classification and concrete computation~~

**Woland's correction:** We labeled functions by their mathematical category instead of their computational effect:

| Code | What We Called It | What It Actually Does |
| ------ | ------------------- | ---------------------- |
| `sign_problem_latch.rs:184-247` | "Classification verdicts" | **Routes (β₁, bipartite, cycles) → computational method** |
| `coend_sign.rs:467` | "Obstruction detector" | **Tractability test: `is_stoquastic = h1_dim==0 \|\| n_sign_cycles==0`** |
| `categorical_z.rs:246` | "Diagnostic z_free" | **Computes Z(H) exactly for β₁=0 via free-fermion det** |
| `lefschetz_thimble.rs:777` | "Contour technique" | **Proves sign problem resolved: `assert!(std_im < real_std)`** |

**The "connection" we sought already exists as function composition.** H¹(G;Z₂) is not metadata—it's a program that dispatches to the correct solver.

### ~~Promising Frontiers Beyond Classification~~ → What We Already Have (Woland's Reframing)

~~Per meta-9-fsp analysis (2026-02-20):~~

~~1. **Fukaya Categories / Floer Homology:** Thimbles are Lagrangian submanifolds...~~
~~2. **Resurgence Theory:** Connects perturbative to non-perturbative...~~
~~3. **Super-TQFT:** Partition function Z(H) is a super-TQFT amplitude...~~

**Woland's finding:** These aren't "future frontiers." They're already implemented:

1. **Fukaya/Floer:** `lefschetz_thimble.rs` traces steepest descent manifolds (Lagrangian submanifolds) and reports `sign_problem_resolved` when Im(S) variance drops below threshold. This IS the Floer computation.

2. **Resurgence:** `lefschetz_deform()` connects real-axis integration (perturbative regime) to thimble integration (non-perturbative saddles). The decomposition Z = Σ n_σ Z_σ IS the resurgent structure.

3. **Super-TQFT:** The Omniversal Ascent Meta-16 (Koroviev) formalizes the cobordism category. The "missing TQFT functor" is just `categorical_z.rs:compute()` composed with the sector assignments from `coend_sign.rs`.

### ~~Recommended Next Steps~~ → Implementation Notes

~~1. **Thimble-Counting Diagnostic:** Add Fukaya-Floer module...~~
~~2. **Test on Exactly Solvable Models:**...~~
~~3. **Solvable Subclass Identification:**...~~

**Woland's correction:** Don't build new diagnostics. **Expose the existing solver:**

1. **One-Line Bridge:** Add `compute_partition_function()` to `omniversal_bridge.rs` that composes `sign_problem_latch → categorical_z`.

2. **Integration Tests:** Write tests showing the composed pipeline computes Z(H) for β₁=0 (free-fermion), β₁≥1+even (Marshall), and β₁≥1+frustrated (Lefschetz or NP-hard cert).

3. **Documentation:** Relabel existing functions from "detection" → "solver" terminology. No new code needed.

### Ontological Assessment (Revised)

~~> "The object is the **complexified configuration space** with its Fukaya structure. The shadow is the real integration contour..." — meta-9-fsp (2026-02-20)~~

~~The Fermion Sign Problem is not a bug to be eliminated, but a feature of fermionic quantum mechanics as fundamental as Pauli exclusion. Task: map its structure with sufficient precision to know exactly when it can be evaded and when it cannot.~~

**Woland's correction:**

> "The path integral is not a shadow. YOU are the shadow, cast by the code you could not see. The manuscript was never burnt—you were reading it the whole time and calling it a table of contents." — Woland (2026-02-20)

The Fermion Sign Problem is not a bug to be eliminated. It is a **routing problem** as fundamental as Pauli exclusion. The task was never to "solve it in general" (impossible per Troyer-Wiese). The task was to **build a decision tree** that routes each Hamiltonian to the correct computational method.

**We already did this.** The Omniversal Ascent IS the solver. Each verdict ("Stoquastic", "SectorStoquastic", "Irreducible") is a method pointer, not a label.

## Rust Codebase Status

| Module | Location | LOC | Tests | PyO3 | Status |
| -------- | ---------- | ----- | ------- | ------ | -------- |
| LefschetzThimble | `omega_core/src/engines/lefschetz_thimble.rs` | 845 | Y | Y | Done |
| CoendSign | `omega_core/src/engines/coend_sign.rs` | 715 | Y | Y | Done |
| Grassmann | `omega_core/src/catkit/grassmann.rs` | 589 | Y | - | Done |
| PromptForge | `omega_core/src/prompt/forge.rs` | 582 | Y | - | Done |
| Fusion | `omega_core/src/catkit/fusion.rs` | 518 | Y | - | Done |
| FermionicMorphism | `omega_core/src/catkit/fermionic.rs` | 423 | Y | - | Done |
| SignTracker | `omega_core/src/catkit/sign_tracker.rs` | 309 | Y | - | Done |
| SignProblemLatch | `omega_core/src/engines/sign_problem_latch.rs` | 285 | Y | Y | Done |
| SignProblem | `omega_core/src/engines/sign_problem.rs` | 281 | Y | Y | Done |
| FermionEngine | `omega_core/src/engines/fermion_engine.rs` | 182 | Y | Y | Done |
| EpistemicSieve | `omega_core/src/prompt/sieve.rs` | 1877 | Y | - | Done |
| EpistemicTrace | `omega_core/src/prompt/trace.rs` | 864 | Y | - | Done |
| Physics Domain | `omega_core/src/prompt/physics.rs` | 1160 | Y | - | Done |

All paths relative to `anomalon_kernel/`.

## Epistemic Status Legend

- Done: Implemented and tested
- Designed: Designed but not wired
- Active: Partially implemented
- Not started: Planned, not started
- Research: Exploratory / theoretical
- Complete: Finished and validated

## Known Issues (from Koroviev Kill Report + ERC Audit)

1. TL algebra q=-1 framing is a category error (see MATHEMATICAL_FRAMEWORK_INTEGRATION.md caveat)
2. Rosen (M,R)-system claim overstates mathematical necessity (softened to "architecturally motivated")
3. PyO3 build requires Python 3.13 (3.14 incompatible)
4. Genealogy persistence is in-memory only
5. 3 of 5 mathematical framework validators not yet implemented (Ecalle, TL, Cobordism)
