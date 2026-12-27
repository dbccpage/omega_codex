# Higher-Order Pre-Person Manipulation Taxonomy

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive comprehension, formal diagnostics, and audit specification only.)

This directory organizes manipulation, epistemic failure, and cognitive interference across substrates without taking human persons or biological consciousness as axiomatic primitives. Every operator acts on a declared **Presentation System** `P = (W, C, Q, f)` pairing a retained world state `W`, an active context `C`, a compression/summary quotient `q : C × W -> S`, and a target answer map `f`.

---

## Architecture of the Three-Level Operator Hierarchy

| Level | Class | Primary Target | Canonical Operators | Primary Audit Rung Required |
| :--- | :--- | :--- | :--- | :--- |
| **Level 1** | **Presentation & Context Operators** | Summary quotient `q`, active context `c`, channel pacing | `O_ctx`, `O_erase`, `O_subst`, `O_flood`, `O_pace` | `L2_MutationSensitivity` / `L3_AdversarialCrossContext` |
| **Level 2** | **Drive & Incentive Operators** | Metabolic/resource fear `F_fear`, hunger `H_hunger`, proxy loops `D_desire` | `O_starve`, `O_proxy`, `O_honey`, `O_tribal`, `O_pedagogy` | `L2_MutationSensitivity` + External Receipt Binding |
| **Level 3** | **Meta-Governance & Apparatus Operators** | Council voting rules, canon lineage, ensemble diversity, oversight gates | `O_capture`, `O_canon`, `O_clone`, `O_chill` | `L3_AdversarialCrossContext` + Minority Dissent Log |

---

## Core Design Principles

1. **Four-Way Separation of Failures:** Error (mismatch against target), Strategic Deception (intentional contradiction of retained evidence), Unchecked Assertion / Frankfurtian Bullshit (disregard for check execution), and Covert Steering (manipulating framing or acceptance criteria even using true statements) remain strictly separated in [`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean).
2. **Fiber Non-Identifiability:** When `O_erase` or `O_ctx` maps distinct underlying mechanisms to an identical observable transcript fiber, attribution remains explicitly unresolved unless an external process witness or adversarial probe separates the fiber.
3. **Zero Mystical Quantum Reduction:** Presheaf contextuality and Bell/CHSH linear inequality bounds explain incompatible summary tables across contexts structurally without positing physical quantum entanglement inside LLMs, councils, or source modules.

---

## Artifact Map

- [`operator_calculus_3_levels.md`](./operator_calculus_3_levels.md) — Formal syntax, non-commutativity witnesses, composition algebra, and information-economics detection bounds.
- [`basis_27_domains_crosswalk.md`](./basis_27_domains_crosswalk.md) — Complete crosswalk covering all `27` registered domains in [`basis_registry.json`](../basis_registry.json) across `4` substrates.
- [`taxonomy_registry.json`](./taxonomy_registry.json) — Machine-readable operator catalog (`14` operators + `27` basis domain bindings + audit rung requirements).

---

## Claim Hygiene Summary

1. **What it supports:** A typed, substrate-neutral decomposition of `14` manipulation/steering operators across `3` levels, algebraic composition rules, and explicit mapping of all `27` estate basis domains.
2. **What it does not support:** Claims that this finite taxonomy is exhaustive of every possible psychological, geopolitical, or future superintelligent strategy, or that Level 1–3 labels alone resolve latent intent from static text transcripts.
3. **The narrowest defensible claim:** Within the pre-person presentation model, grouping mechanisms into Presentation (`L1`), Drive (`L2`), and Apparatus (`L3`) operators predicts which audit rung (`L0`–`L3`) is bypassed and which witnessed check resolves the ambiguity.
4. **The next test needed:** Empirical adversarial testing of multi-operator compositions (e.g., `O_honey` followed by `O_starve`) in live `--mode live` LLM council runs against [`council_llm_harness.py`](../councils_and_sf86_stats/council_llm_harness.py).
