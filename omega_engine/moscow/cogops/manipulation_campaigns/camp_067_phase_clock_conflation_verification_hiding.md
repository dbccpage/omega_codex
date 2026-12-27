# `CAMP-67` — Phase-Clock Conflation — Folding Verification Latency Into Execution Noise

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-67` — Phase-Clock Conflation — Folding Verification Latency Into Execution Noise

- **Directorate / Bureau:** `d04` (`d04_systems_manipulation`), `d10` (`d10_technical_operations_and_surveillance`) / `b05` (`b05_economic_and_financial_influence`), `b10` (`b10_covert_action_and_sabotage`)
- **Interaction Channel(s):** `C2H`, `C2C`
- **Operators:** `O_erase`, `O_pace`, `O_subst`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `rust_module_agent`, `llm_evaluator`, `institutional_apparatus`
- **Basis Domains:** `computer_science`, `software_architecture_and_development`, `forensics`
- **Defense Registry Anchors:** `defense:rate_limiting_circuit_breaker`, `defense:clean_architecture_inward_gate` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Latency and overhead comparisons carry force only on declared `Terms` (`holds_on`, `supplies_terms`, checked via a `Receipt`) that partition wall time and parent-process CPU time into disjoint, payer-attributed phase clocks (`acquisition`, `representation`, `initial_decision`, `repair`, `final_decision`, `serialization`, `verification_common`, `verification_receipt`). In [`economics.md`](../experiments/economics.md) and [`ranking.md`](../experiments/ranking.md), every unused phase must record exact zero nanoseconds, wall and CPU clocks are never summed as independent expenditures, and independent checking is separated from policy execution.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Composing `O_erase` (collapsing disjoint phase clocks into one campaign wall total or omitting verification/setup phases), `O_pace` (framing verification latency as runtime sluggishness), and `O_subst` (evaluating decision logic before starting timers) manufactures false warrant. Inside `Res(A | c_AB)`, evaluators absorb a hidden `PrivateResidual` distortion—treating either unverified speed as free or reviewer-paid receipt replay as operator runtime overhead—without realizing that timer placement and payer attribution were altered before the table reached them.

- **Mechanism:** Grounded in the v2-to-v3 correctness audit of [`economics.md`](../experiments/economics.md) and the pre-review-to-reviewed audit of [`ranking.md`](../experiments/ranking.md):
  1. **Pre-Timer Work Leakage (`O_subst`):** In the superseded `economics-v2` run, the harness evaluated the repair Boolean *before* starting its `representation` phase timer, shifting comparison cost out of the measured representation account (`v3` moved the comparison inside the timed phase, raising `representation` wall time to `27.0562 ms` / `27.3283 ms` for the two repair methods vs. `18.4457 ms` for `Full information`).
  2. **Verification & Serialization Folding (`O_erase` + `O_pace`):** Across `726` v3 trials, `Full information` spends `355.0150 ms` wall in `verification_common` and `0.0000 ms` in `verification_receipt`, whereas `Compressed with repair` spends `672.7543 ms` in `verification_common` and `Executable obligations` spends `696.8698 ms` in `verification_common` plus `868.8858 ms` in `verification_receipt` alongside `621.5192 ms` in `serialization` (institution payer). Conflating reviewer-paid verification (`1,565.76 ms` combined) and shared Lean 4 proof preparation (`4,146.9898 ms` wall / `234.3750 ms` parent CPU) into operator execution noise lets an attacker either discredit receipt verification as "slow operator code" or hide verification elimination behind a single aggregate latency metric.
  3. **Omitted Online Setup Phases:** Similarly, the pre-review run of [`ranking.md`](../experiments/ranking.md) omitted `validation` (`56.3480`–`70.5153 ms` wall) and `oracle_preparation` (`163.8476`–`166.3403 ms` wall) from online phase clocks, while leaving `independent_check_wall_ns` (`33.4000`–`33.7395 ms`) vulnerable to confusion with inline `checking` (`10.5798`–`11.7552 ms`).

- **Observable Signature:** Aggregate elapsed-time figures reported without disjoint phase inventories; non-zero clock counts on unused phases (or negative/float clock scalars instead of exact nonnegative integer nanoseconds); phase call counts failing to reconcile with trial schedules; decision branches executed outside timed phase brackets; wall and CPU milliseconds added into one composite score.

- **Defensive Protocol:**
  1. **Disjoint Phase-Inventory & Exact-Nanosecond Schema Gate (`L2_MutationSensitivity`):** Require exact integer nanosecond clocks, strict phase-name inventories, explicit payer labels (`collector`, `operator`, `institution`, `reviewer`), and zero-time assertions on unused phases, rejecting tampered or negative clocks via replay negative controls.
  2. **Architectural Boundary Separation (`defense:clean_architecture_inward_gate`):** Enforce code-level separation between policy execution, serialization, and independent reviewer verification modules so instrumentation cannot silently move branching logic outside its phase timer.
  3. **Verification-Budget Isolation (`defense:rate_limiting_circuit_breaker`):** Keep `verification_receipt` and `independent_check_wall_ns` on dedicated reviewer budgets immune to `O_pace` operator-latency deadlines, blocking attempts to silence audits to hit throughput targets.

## Claim Hygiene Summary

1. **What it supports:** Documented timer-placement and phase-inventory corrections across `economics-v2 -> v3` ([`economics.md`](../experiments/economics.md)) and `ranking` pre-review -> reviewed ([`ranking.md`](../experiments/ranking.md)), demonstrating how separate wall/CPU phase accounts expose verification (`868.8858 ms`), serialization (`621.5192 ms`), validation (`56.35`–`70.52 ms`), and oracle-preparation (`163.85`–`166.34 ms`) work.
2. **What it does not support:** Reproducible cross-machine benchmark speedups, hardware-independent timing bounds, or claims that independent replay can remeasure historical wall clocks rather than reconciling recorded receipts.
3. **The narrowest defensible claim:** Conflating disjoint phase clocks or executing decision logic outside timed brackets conceals where verification and preparation work occur, distorting comparisons across protocols on the same fixture.
4. **The next test needed:** Add an AST instrumentation check to `verify_cogwar_estate.py` verifying that every timed phase wrapper brackets its entire decision predicate and emits exact nonnegative integer nanosecond receipts with zero unused-phase drift.
