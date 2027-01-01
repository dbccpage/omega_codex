# Council Theory

## Council Theory -- Reconciliation as Governance Fibration

**Status:** DEFINITIONAL / PROVED-PROSE · **Decision of record:** [`todo.md`](./todo.md)
**Problem statement:** [`council_model_reconciliation.md`](./council_model_reconciliation.md)
**Date:** 2026-05-30

This file records the *answer* to the two-model conflict and the invariants the crate must
enforce. The decision (M2 + M4) is implemented incrementally in code; this doc is the spec.

---

## Decision

* **Model A (registry)** is the institutional **base category** `CouncilRegistry` -- YAML-backed,

  source of truth for *who exists, domain, parent/peer, cadence, contract scope*.

* **Model B (`governance/`)** is the **operational fiber** `CouncilOps` over a registered

  council -- meetings, motions, decisions, evidence, morphisms, enforcement records.

* They are joined by a **projection functor** -- not merged:

  > **π : CouncilOps → CouncilRegistry**

  Each registered council `c` has a fiber `π⁻¹(c)` of its operational states.

* **Blackrod and Woland are NOT councils** -- they are orthogonal functors:
  * **Blackrod : CouncilOps → EnforcementCat**
  * **Woland : ArtifactCat → ObstructionCat**
* **`omega_contracts` is the authority ground lattice.** Councils do not mint authority;

  `governance::AuthorityScope` *projects down* to `omega_contracts::AuthorityEffect`:

  > **AuthorityScope --π_effect→ AuthorityEffect**,  admissible iff
  > `scope.project_effect() ≤ contract.allowed_effect`.

* Councils are **embodied governance agents with bounded contract roles** -- they deliberate,

  remember minutes, dissent, escalate, request enforcement; they are not sovereign or
  self-authorizing.

## Theorem (Council Reconciliation as Governance Fibration)

Let `CouncilRegistry` be the category whose objects are registered council records and whose
morphisms are declared registry routes, parent/peer/escalation links. Let `CouncilOps` be the
category whose objects are operational council states over a registered council and whose
morphisms are meetings, decisions, escalations, contract patches, and enforcement requests.

There is a projection functor `π : CouncilOps → CouncilRegistry` sending every operational state
to its registered council identity. A runtime council action is **admissible** only if it lies in
a fiber `π⁻¹(c)` for some registered council `c` and its projected `AuthorityScope` is bounded by
the corresponding `omega_contract`.

Blackrod and Woland are not objects of `CouncilRegistry`; they are orthogonal functors
`Blackrod : CouncilOps → EnforcementCat` and `Woland : ArtifactCat → ObstructionCat`.

Therefore the registry and operational models are **not competing definitions of council**: the
registry supplies institutional identity, the operational model supplies runtime governance
dynamics, and authority remains bounded by `omega_contracts` and terminalized finite descent.

## Two axes (do not merge)

* **RegistryLevel** -- institutional position: L0 Λ_Ω · L1 Curious · L2 Logos/Nous · L3 domain · L4 teams.
* **OperationalRole** -- runtime governance function.

Model B's `Horizon/Blackrod/Woland/Sentinel` tier system is retired: Horizon = an operational
view over the top registry boundary (not = Λ_Ω as a tier); Blackrod/Woland = functors; Sentinel =
operational role / domain-council alias only if mapped to the registry.

## Governance invariants (C1-C12)

These become compile/runtime/test checks as the implementation lands.

| # | Invariant | Enforcement site (now → target) |

| --- | --- | --- |
| C1 | Every operational council comes from exactly one registered council id | `operational::instantiate` (✅) → drift test |
| C2 | No operational council invents its own authority lattice | `AuthorityScope::project_effect` (✅) |
| C3 | Every `AuthorityScope` projects to `omega_contracts::AuthorityEffect` | `project_effect` / `within_contract` (✅) |
| C4 | No quorum ⇒ no decision | `meeting` + `governance::meeting` (✅) |
| C5 | No evidence ⇒ no credit | `meeting` + `governance::evidence` (✅) |
| C6 | Blackrod may witness/block/escalate, may not vote or count to quorum | `BlackrodWitness` (✅) → `BlackrodFunctor` |
| C7 | Woland may obstruct/review, may not terminalize authority | `WolandFunctor` (TODO) |
| C8 | Every meeting decision cites an omega_contract | `Decision.contract_id` + `validate_decision` (✅) |
| C9 | Every enforcement action carries a contract witness | `functors::EnforcementRecord::new` (✅) |
| C10 | Every morphism declares preconditions, postconditions, failure modes | `CouncilMorphism` (✅) |
| C11 | Composition of morphisms preserves contract bounds | `CouncilMorphism::compose_bounds` → `ComposedBounds` (✅) |
| C12 | Any registry/operational mismatch is a typed refusal | `CouncilError` / `instantiate` Result (✅) |

## Implementation status

* ✅ Projection functor `instantiate_operational_council` (π's fiber map) + `OperationalCouncilView`.
* ✅ `AuthorityScope::project_effect()` / `within_contract()` grounding to `AuthorityEffect` (C2/C3).
* ✅ Conformance/drift test: every operational view comes from a registry id, bounded ≤ council ceiling.
* ✅ Blackrod/Woland `well_known` Council constructors deprecated (they are functors, not councils).
* ✅ `BlackrodFunctor`/`WolandFunctor` typed functors (C6/C7); duplicate meeting objects collapsed

  into the one canonical `governance::meeting::Meeting`.

* ✅ C8 (`Decision.contract_id` + `validate_decision`), C9 (`EnforcementRecord`), C11

  (`compose_bounds`/`ComposedBounds`). All of C1-C12 now have an enforcement site.

* ⏳ TODO: the §9 physical directory reorg (registry/ operational/ morphisms/ enforcement/

  adversarial/ contracts/ conformance/) -- cosmetic; wire C8 `contract_id` into the contract gate
  so a decision's cited contract is checked against the live `omega_contracts` registry.

## Keystone function

```rust
pub fn instantiate_operational_council(
    registry: &CouncilFile,
) -> Result<OperationalCouncilView, CouncilError>
//  = the functor  Instantiate : CouncilRegistry → CouncilOps

```
