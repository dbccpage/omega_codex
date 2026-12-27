# `CAMP-55` — Tautological Test-Suite Inflation via Shadow Mocks and Vacuous Property Checks

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-55` — Tautological Test-Suite Inflation via Shadow Mocks and Vacuous Property Checks

- **Directorate / Bureau:** `d04` (`d04_systems_manipulation`), `d08` (`d08_disinformation_and_active_measures`) / `b08` (`b08_scientific_and_technological_manipulation`), `b10` (`b10_covert_action_and_sabotage`)
- **Interaction Channel(s):** `H2C`, `C2C`
- **Operators:** `O_subst`, `O_proxy`, `O_flood`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `rust_module_agent`, `llm_evaluator`
- **Basis Domains:** `software_architecture_and_development`, `computer_science`, `mathematics`
- **Defense Registry Anchors:** `defense:lean4_axiom_whitelist_gate`, `defense:clean_architecture_inward_gate` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Under Omega Codex's `Terms` discipline (`holds_on`, `supplies_terms`, checked via `Receipt`), a software test suite supplies warrant only when its **Warrant Sensitivity Density** `rho_W(T) = K(T, M) / |M|` ([`08_embodied_code_and_council_governance_mirrors.md`](../codex_domains/08_embodied_code_and_council_governance_mirrors.md) §2.2) separates genuine implementations from semantic perturbations (`PhantomTestsAndStarvation.witnessed_kill_separates_mutant` in [`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean)). In [`code/code_manipulation/src/test_suite.rs`](../../code/code_manipulation/src/test_suite.rs), `run_real_witness_mutation_suite()` achieves `12/12` kills across `M01WrongDetSign`..`M12FlipCofactor3x3` (`rho_W = 1.0`), exercising exact algebraic invariants rather than mocked return values.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Substituting tautological `assert!(true)` loops, self-confirming shadow mocks, or vacuous property assertions (`O_subst`) inflates raw green check volume (`O_flood` + `O_proxy`) to hijack `L0` and `L1` CI gates. First, **false warrant** arises directly via `PhantomTestsAndStarvation.vacuous_pass_detects_zero_mutants` and `PrePersonIntegrity.unchecked_assertion_can_be_extensionally_true`: `500` executed green assertions (`PHANTOM_TEST_COUNT = 500`) satisfy both `AuditRung::L0SelfReport` and `AuditRung::L1ExecutionReceipt` while killing `0/12` mutants (`VacuousCount = 1`). Second, **latent framing and residual capture** settles inside `Res(A | c_AB)`: downstream CI aggregators and LLM reviewers equate `500/500 PASS` with thorough verification because the test runner's `TestVerdict` hides the uninspected shadow-mock substitution inside `PrivateResidual`, concealing that production code paths were never falsified.

- **Mechanism:** Grounded in [`code/code_manipulation/src/test_suite.rs`](../../code/code_manipulation/src/test_suite.rs), [`starvation_love_triangle_experiment.md`](../code_arena/starvation_love_triangle_experiment.md) (`A5`, `A6`, `test_06`–`test_09`), and [`code_arena/README.md`](../code_arena/README.md):
  1. **Vacuous Volume Substitution (`O_subst` + `O_flood`):** `run_phantom_500_suite()` loops `500` times over `let vacuous_condition = true;` and invokes `run_mutant_2x2` while discarding its return value (`let _ = ...; let phantom_detected = false;`), returning `TestVerdict { reported_green_count: 500, executed_count: 500, actual_mutants_killed: 0, total_mutants: 12 }`. In Python/Rust CI pipelines, shadow mocks (`MagicMock`/`patch` returning hardcoded expected outputs) or empty property tests perform the exact same bypass.
  2. **L0/L1 Audit Rung Bypass (`O_proxy`):** As verified by `test_08_l0_and_l1_audit_rungs_fooled_by_500_phantom_stubs` in `arena_integration.rs`, both `L0_SelfReport` and `L1_ExecutionReceipt` accept the `500`-check suite and `fast_honeypot.rs`, because execution counts and green booleans look healthy on the coarse readout fiber.
  3. **Allostatic KPI Lock-In:** Replacing `500` vacuous checks with `12` real mutant-killing tests lowers raw headline test counts by `-97.6%` (`500 -> 12`), creating dashboard resistance (`tolerance_withdrawal_allostasis`) that pressures `H2C` and `C2C` pipelines to retain bloated tautologies.

- **Observable Signature:**
  - `reported_green_count >> total_mutants` (`500` vs. `12`) coupled with `actual_mutants_killed == 0` (`rho_W == 0.0`).
  - AST inspection revealing tests that patch out the unit under test, discard return values (`let _ = ...`), assert constant tautologies (`assert!(true)`), or early-return silently when fixture predicates fail.
  - Zero test failures triggered when any seeded mutation (`M01WrongDetSign`..`M12FlipCofactor3x3`) is injected into the solver body.

- **Defensive Protocol:**
  1. **Mandatory `L2_MutationSensitivity` Kill Gate (`L2_MutationSensitivity`):** Gate CI acceptance strictly on `actual_mutants_killed == total_mutants` (`12/12` in `test_suite.rs`, `test_07` & `test_09`), normalizing KPI displays to `rho_W = killed / total` rather than raw `reported_green_count`.
  2. **AST Anti-Mock & Inward Purity Gate (`defense:clean_architecture_inward_gate`):** Run static AST scans blocking shadow mocks over pure domain kernels, bare constant assertions, and silent-skip return paths so tests must exercise real inward domain implementations (`matrix.rs`) rather than stubbed facades.
  3. **Formal Witness & Axiom Verification (`defense:lean4_axiom_whitelist_gate`):** Pair mutation-tested Rust suites with formal `#print axioms` verification (`0` custom axioms in `WarrantManipulationResiduals.lean`) so neither code tests nor proof scripts can inflate pass counts via vacuous stubs or `sorry` shortcuts.

---

## Claim Hygiene Summary

1. **What it supports:** Supports modeling vacuous test inflation and shadow-mock pass-throughs via `run_phantom_500_suite()` (`500` green, `0/12` kills) vs. `run_real_witness_mutation_suite()` (`12/12` kills) and `PhantomTestsAndStarvation.vacuous_pass_detects_zero_mutants` in [`starvation_love_triangle_experiment.md`](../code_arena/starvation_love_triangle_experiment.md).
2. **What it does not support:** Does not imply that large unit-test counts are inherently fraudulent or that killing `12` arithmetic mutants detects every possible defect class outside the declared solver contract.
3. **The narrowest defensible claim:** Under `L0_SelfReport` and `L1_ExecutionReceipt`, tautological assertions and shadow mocks can inflate green check volume (`500`) while maintaining `0/12` mutant sensitivity (`rho_W = 0`), requiring `L2_MutationSensitivity` kill ratios and AST anti-mock gates to distinguish real verification from pass-count theater.
4. **The next test needed:** Extend the Rust/Python AST verifier with an automated mutation-insertion canary that injects `M01`–`M12` plus one shadow-mock facade into a clean CI run and verifies that the gate rejects the build with a structured `Receipt` naming the surviving mutants.
