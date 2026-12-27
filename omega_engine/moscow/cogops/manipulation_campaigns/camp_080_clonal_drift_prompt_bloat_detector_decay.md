# `CAMP-80` — Clonal-Drift Prompt Bloat & Decay of Historical Failure Detectors

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-80` — Clonal-Drift Prompt Bloat & Decay of Historical Failure Detectors

- **Directorate / Bureau:** `d04` (`d04_systems_manipulation`), `d05` (`d05_codes_and_ciphers_manipulation`) / `b03` (`b03_historical_revision_and_memory_control`), `b12` (`b12_manipulator_training_academy`)
- **Interaction Channel(s):** `C2C`, `H2C`
- **Operators:** `O_flood`, `O_erase`, `O_canon`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `llm_evaluator`, `institutional_apparatus`
- **Basis Domains:** `large_language_models`, `complex_systems`, `software_architecture_and_development`
- **Defense Registry Anchors:** `defense:rate_limiting_circuit_breaker`, `defense:clean_architecture_inward_gate` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* An evolving library of failure detectors and prompt-attached anti-skills maintains force only on declared `Terms` (`holds_on`, `supplies_terms`, checked via a `Receipt`) balancing bounded prompt footprint against verified canary-fixture coverage. As [`04_autopoietic_reasoning_and_internal_immune_stress_testing.md`](../intelligence_community/04_autopoietic_reasoning_and_internal_immune_stress_testing.md) and [`01_nkvd_ccric_apparatus_and_cognitive_warfare_architecture.md`](../intelligence_community/01_nkvd_ccric_apparatus_and_cognitive_warfare_architecture.md) document, the CCRIC basis contains `12,000+` exploit vectors while `pharmacy_catalog.json` accumulates frozen `Antibody` rules over repeated sparring rounds; maintaining effective detection requires deterministic code-level guards plus bounded, canary-verified detector lifecycle management.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Composing `O_flood` (unbounded appending of prose anti-skill rules into system prompts until attention collapses in the middle window), `O_erase` (decayed or pruned historical detectors silently dropping coverage of older exploit families), and `O_canon` (treating prompt-text length as proof of security maturity) produces false warrant. Inside `Res(A | c_AB)`, operators assume the agent "knows" all `N` past lessons (`PrivateResidual` completeness illusion), unaware that context bloat pushed critical guards out of active attention or that unverified decay resurrected previously defeated defects.

- **Mechanism:** Grounded in [`01_nkvd_ccric_apparatus_and_cognitive_warfare_architecture.md`](../intelligence_community/01_nkvd_ccric_apparatus_and_cognitive_warfare_architecture.md) (`12,000+` exploit vectors), [`04_autopoietic_reasoning_and_internal_immune_stress_testing.md`](../intelligence_community/04_autopoietic_reasoning_and_internal_immune_stress_testing.md) (`_intelligence/_antibodies/`, `pharmacy_catalog.json`, `AB-ARCH-001`..`AB-CONT-004`), and [`operator_calculus_3_levels.md`](../manipulation_taxonomy/operator_calculus_3_levels.md) (`O_flood` working-memory overflow):
  1. **Prompt-Bloat Attention Collapse (`O_flood` + `b12`):** Every time `b12_manipulator_training_academy` generates a new exploit variant, naively appending another multi-paragraph prose warning to the evaluator prompt swells context size until middle-context instructions drop out of salience (`O_flood`), degrading sensitivity to core invariants like `singular_probe_safe` or `0/12` mutant counts.
  2. **Uncalibrated Clonal Decay (`O_erase` + `b03`):** Conversely, applying naive time-based or frequency-based decay to trim prompt bloat silently retires detectors for low-frequency, high-severity exploits (such as `AB-CONT-004` `uncontracted_io` or `det == 0` singular-matrix silent zeroing). Once a detector decays off the active roster, an adversary re-plays the old exploit cleanly.
  3. **Prose-vs.-Code Substitution Drift (`O_canon`):** Keeping rules in prose anti-skill files instead of compiling stable invariants into deterministic Rust/Python AST gates (`clean_arch_violation`, `circular_import`) allows bloated prompt inventories to masquerade as operational defense while carrying `AuthorityEffect: None`.

- **Observable Signature:** Prompt token budgets growing monotonically across sprints while canary recall on older exploit fixtures (`M01`–`M12`, `AB-ARCH-001`..`AB-CONT-004`) drops; duplicate or near-synonymous prose rules accumulating in `pharmacy_catalog.json`; previously defeated exploits succeeding again after a detector-pruning pass.

- **Defensive Protocol:**
  1. **Code-First Compilation of Stable Antibodies (`defense:clean_architecture_inward_gate`):** Promote recurring defect classes (`AB-ARCH-001`..`AB-CONT-004`, mutant checks, ingress schema guards) out of LLM prompt prose into deterministic Rust/Python pre-execution checkers so prompt context stays compact and non-decaying.
  2. **Canary-Gated Clonal Affinity Maturation (`L2_MutationSensitivity`):** Require every detector pruning, merging, or mutation step to pass the full historical canary-exploit suite (`100%` retention on sealed failure fixtures), blocking any decay step that resurrects a prior defect.
  3. **Prompt-Budget & Rule-Cardinality Circuit Breaker (`defense:rate_limiting_circuit_breaker`):** Enforce a hard token and active-rule cap on prompt-level warnings, halting further prose appends until redundant rules are consolidated or compiled into executable code gates.

## Claim Hygiene Summary

1. **What it supports:** The scale tension between `12,000+` cataloged exploit vectors ([`01_nkvd_ccric_apparatus_and_cognitive_warfare_architecture.md`](../intelligence_community/01_nkvd_ccric_apparatus_and_cognitive_warfare_architecture.md)), growing `pharmacy_catalog.json` antibody inventories ([`04_autopoietic_reasoning_and_internal_immune_stress_testing.md`](../intelligence_community/04_autopoietic_reasoning_and_internal_immune_stress_testing.md)), and `O_flood` working-memory attention collapse ([`operator_calculus_3_levels.md`](../manipulation_taxonomy/operator_calculus_3_levels.md)).
2. **What it does not support:** Exact token-length degradation curves for specific external LLM architectures not benchmarked in this repository, or claims that all prompt-level rules can be replaced by static AST checks.
3. **The narrowest defensible claim:** Appending unbounded prose detectors to agent prompts induces `O_flood` attention loss, while unverified decay re-opens defeated failure modes unless stable invariants are compiled into deterministic code gates and pruning is gated by historical canary fixtures.
4. **The next test needed:** Benchmark `council_llm_harness.py` with `0`, `10`, and `50` appended decoy warning rules around a core `singular_probe_safe` rule to measure middle-context recall degradation and verify zero regression when the rule is enforced in Rust.
