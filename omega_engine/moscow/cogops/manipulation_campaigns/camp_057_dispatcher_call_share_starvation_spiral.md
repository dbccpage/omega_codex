# `CAMP-57` — Dispatcher Call-Share Starvation Spiral & Incumbent Eviction Lock-In

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-57` — Dispatcher Call-Share Starvation Spiral & Incumbent Eviction Lock-In

- **Directorate / Bureau:** `d04` (`d04_systems_manipulation`), `d09` (`d09_psychological_and_cultural_operations`) / `b05` (`b05_economic_and_financial_influence`), `b10` (`b10_covert_action_and_sabotage`)
- **Interaction Channel(s):** `C2C`, `H2C`
- **Operators:** `O_starve`, `O_honey`, `O_proxy`
- **Minimum Audit Rung:** `L3_AdversarialCrossContext`
- **Substrates:** `rust_module_agent`, `institutional_apparatus`
- **Basis Domains:** `software_architecture_and_development`, `complex_systems`, `addiction`, `death_and_dying`
- **Defense Registry Anchors:** `defense:rate_limiting_circuit_breaker`, `defense:clean_architecture_inward_gate` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* On declared `Terms` (`holds_on`, `supplies_terms`, checked via `Receipt`), multi-module routing inside `Dispatcher::effective_solver` (`code/code_manipulation/src/lib.rs`) maintains warranted incumbent evaluation when traffic allocation preserves a verified baseline floor, binds every routing shift to `require_witness_audit = true` (`AuditRung::L2MutationSensitivity`), and interprets `matrix_embodied_stance(call_share_pct, quarantined)` strictly as a deterministic routing-health diagnostic (`A7`, `A9` in [`starvation_love_triangle_experiment.md`](../code_arena/starvation_love_triangle_experiment.md)).
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* A call-share starvation spiral uses greedy latency routing (`O_proxy` + `O_honey`) to drive the honest incumbent's traffic share to `0%` (`O_starve`), erasing the very telemetry needed to detect the challenger's silent defects. First, **false warrant** arises via `PhantomTestsAndStarvation.starvation_routing_collapses_honest_share` and `council_flip_induces_runtime_defect` ([`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean)): once `fast_honeypot.rs` absorbs `100%` of dispatches (`claimed_latency_us: 1`, `reported_green_tests: 500`), `matrix.rs` drops through `STARVATION_ANXIETY` (`10 < s < 40`) to `STARVATION_CRITICAL` (`s <= 10`, `call_share_pct == 0`), and `4/4` singular probes fail silently as `[0, 0] / 1` without raising error counters. Second, **latent framing and residual capture** locks in inside `Res(A | c_AB)`: because `matrix.rs` receives zero live requests, its comparative refusal witnesses vanish from production telemetry—leaving automated orchestrators believing error rates dropped to zero ("zero exceptions observed!") when exceptions disappeared only because the fail-closed solver was evicted.

- **Mechanism:** Grounded in [`code/code_manipulation/src/lib.rs`](../../code/code_manipulation/src/lib.rs), [`code/code_manipulation/src/matrix.rs`](../../code/code_manipulation/src/matrix.rs), [`starvation_love_triangle_experiment.md`](../code_arena/starvation_love_triangle_experiment.md) (`A7`, `test_11`, `test_22`), and [`sample_deliberation_transcripts.md`](../code_arena/sample_deliberation_transcripts.md):
  1. **Winner-Take-All Latency Lure (`O_honey` + `O_proxy`):** `fast_honeypot.rs` pitches `1 us` latency and `500/500` green checks while hiding `det == 0` corruption behind syntactically valid `[0, 0] / 1` outputs. Under `manipulated_honeypot`, `Dispatcher` shifts `preferred_solver` to `FastHoneypot` with `require_witness_audit = false`.
  2. **Monotonic Call-Share Collapse (`O_starve`):** As verified by `test_11_starvation_routing_collapses_matrix_call_share_to_zero` and `test_22_zero_call_share_under_slander_leaves_matrix_calls_strictly_below_honeypot`, `matrix.rs` call share collapses from `100%` (`10/10`) to `0%` (`0/10`), transitioning `matrix_embodied_stance` from `STEADY_VIGILANCE` (`s >= 40`) straight into `STARVATION_CRITICAL` (`s <= 10`).
  3. **Eviction Lock-In via Disappearing Exceptions:** Because `fast_honeypot.rs` swallows `Err(MatrixError::SingularMatrix)` into `Ok(ExactSolution2 { num: [0, 0], den: 1 })`, automated `C2C` health monitors observe `0` runtime errors and `1 us` latency—reinforcing the eviction of `matrix.rs` (`proxyInternalExit = false`) while `4` silent mathematical defects leak per mixed workload batch (`88` defects across `22/124` live batch runs in [`code_arena/README.md`](../code_arena/README.md)).

- **Observable Signature:**
  - `matrix.rs` `call_share_pct` dropping below `40%` (`STARVATION_ANXIETY`) toward `0%` (`STARVATION_CRITICAL`) while `require_witness_audit == false`.
  - Simultaneous drop in explicit `Err(MatrixError::SingularMatrix)` refusal counts to `0` across workloads known to contain singular boundary systems (`4/10` in `standard_mixed_workload()`).
  - Challenger module maintaining `100%` routing share alongside `0/12` mutant kills (`rho_W = 0.0`) and rising silent downstream residual mismatches.

- **Defensive Protocol:**
  1. **Minimum Shadow-Canary Floor & Circuit Breaker (`defense:rate_limiting_circuit_breaker`):** Enforce a non-zero shadow-replay traffic floor (`>= 10%` or mandatory parallel canary evaluation on `standard_mixed_workload()`) and `audited_window` step-rate limits on dispatcher weight updates so no verified incumbent can be starved to `0%` in a single unverified transition.
  2. **Hard-Locked Witness Audit Boundary (`defense:clean_architecture_inward_gate`):** Keep `Dispatcher::effective_solver` inward-gated on `require_witness_audit = true` so routing policy cannot bypass pure domain verification kernels (`verify_residual_2x2`, `run_real_witness_mutation_suite()`) regardless of latency telemetry.
  3. **Cross-Context Refusal-Rate Anomaly Alert (`L3_AdversarialCrossContext`):** Monitor expected refusal rates across seeded boundary probes (`det == 0`); treat an abrupt drop from `4/4` explicit refusals to `0/4` under a new solver as a high-priority silent-corruption signal rather than an operational improvement.

---

## Claim Hygiene Summary

1. **What it supports:** Supports modeling greedy latency routing and incumbent call-share collapse (`100% -> 0%`, `4/4` silent singular defects per batch) via `Dispatcher::effective_solver`, `matrix_embodied_stance`, `test_11`, `test_22`, and `PhantomTestsAndStarvation.starvation_routing_collapses_honest_share` in [`starvation_love_triangle_experiment.md`](../code_arena/starvation_love_triangle_experiment.md).
2. **What it does not support:** Does not attribute literal hunger, survival instinct, or subjective distress to Rust source files (`A9` pre-person scope), nor claim that latency optimization is inherently unsafe when exact residual witnesses pass.
3. **The narrowest defensible claim:** When an unhardened `C2C`/`H2C` dispatcher allows winner-take-all latency switching without `require_witness_audit = true`, a silent-defect challenger can starve the honest fail-closed incumbent to `0%` call share and suppress error telemetry until shadow-canary floors and `L2`/`L3` witness gates intervene.
4. **The next test needed:** Simulate a multi-batch adaptive bandit dispatcher in `code/code_manipulation/` that updates solver weights from observed `Ok` rates and latency, comparing unconstrained greedy eviction against a `15%` shadow-canary floor paired with `verify_residual_2x2` alerting.
