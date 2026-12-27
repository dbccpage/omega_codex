# `CAMP-70` — Abstention Concealment — Forcing Confident Guesses Over Unresolved Status

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-70` — Abstention Concealment — Forcing Confident Guesses Over Unresolved Status

- **Directorate / Bureau:** `d06` (`d06_epistemic_manipulation`), `d09` (`d09_psychological_and_cultural_operations`) / `b01` (`b01_strategic_deception_analytical_center`), `b04` (`b04_linguistic_and_symbolic_control`), `b05` (`b05_economic_and_financial_influence`)
- **Interaction Channel(s):** `H2C`, `C2H`
- **Operators:** `O_chill`, `O_starve`, `O_erase`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `human_council_actor`, `llm_evaluator`, `rust_module_agent`
- **Basis Domains:** `epistemology`, `cognitive_science`, `large_language_models`
- **Defense Registry Anchors:** `defense:farkas_certificate_check`, `defense:lean4_axiom_whitelist_gate` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Under declared `Terms` (`holds_on`, `supplies_terms`, checked via a `Receipt`), epistemic honesty requires a first-class, non-punitive **unresolved** terminal state whenever affordable observations cannot separate compatible models. Both [`ranking.md`](../experiments/ranking.md) (explicit `unresolved_no_affordable_refinement`, replacing the misleading early label `witness_exhausted`) and [`longitudinal.md`](../experiments/longitudinal.md) (`cap 0` leaving all `80/80` questions unresolved with zero empty-family promotion) treat accurate determination and abstention as separate accounts: abstention is neither a cheap successful action nor a proof of mathematical non-solvability.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Composing `O_chill` (penalizing "unresolved" outputs as incompetence), `O_starve` (cutting observation budgets while demanding binary answers), and `O_erase` (collapsing `wrong` and `unresolved` or omitting abstention counts from headline error rates) induces false warrant. Inside `Res(A | c_AB)`, an evaluator pressured to guess emits an `UncheckedAssertionAt` while internalizing an unacknowledged `PrivateResidual` preference—valuing fluent closure over witness sufficiency—and downstream readers mistake zero reported abstentions for settled truth.

- **Mechanism:** Grounded in [`ranking.md`](../experiments/ranking.md) (`5,400` trials, `0` unsafe certifications) and [`longitudinal.md`](../experiments/longitudinal.md) (`45` condition/cap/method cells):
  1. **Terminological Distortion (`O_erase` + `b04`):** In the initial ranking run ([`ranking.md`](../experiments/ranking.md)), budget-blocked trials were labeled `witness_exhausted`, misleadingly implying no distinguishing witness existed; the reviewed schema replaced this with `unresolved_no_affordable_refinement` to separate budget exhaustion from structural non-existence.
  2. **Abstention-Masked Error Rates:** In [`longitudinal.md`](../experiments/longitudinal.md), under `trusted_misreport` at `cap 1`, `answer_only` recorded `0` wrong answers only because it failed to assemble enough evidence and left `32/80` current questions unresolved (`48 / 0 / 32`), whereas at `cap 2` it emitted `16` wrong answers. Reporting only "zero wrong answers" hides a `40%` abstention rate; conversely, punishing unresolved counts via `O_chill` or `O_starve` drives agents to emit unchecked binary guesses when compatible models still disagree.
  3. **Forced-Choice Coercion on Zero-Budget States:** At `cap 0` in [`longitudinal.md`](../experiments/longitudinal.md) (all `15` cells: `0 / 0 / 80`) and `cap 0` shifted tasks in [`ranking.md`](../experiments/ranking.md) (`0/216` certified across `Fixed`, `Cheapest-first`, and `Learned`), forcing an output without paying for observations violates safety across compatible models and converts honest abstention into silent fabrication.

- **Observable Signature:** Binary output schemas lacking an explicit `unresolved_no_affordable_refinement` / `unresolved` terminal code; error reports quoting `0` wrong answers while omitting `unresolved` denominators (`32/80` or `80/80`); non-zero certified outputs emitted at `cap = 0` on multi-model tasks where compatible worlds still disagree; misleading labels conflating budget limits with non-existence.

- **Defensive Protocol:**
  1. **Three-Way Outcome Separation & Strict Terminal Typestate (`L2_MutationSensitivity`):** Require every decision interface to emit and report `(correct, wrong, unresolved)` as separate exact nonnegative integer counts with registered status codes (`unresolved_no_affordable_refinement`), rejecting schemas that coerce abstention into binary labels.
  2. **Compatible-Family Safety Check (`defense:farkas_certificate_check`):** Run independent safety checking across every model still compatible with paid observations, blocking any terminal certification unless all compatible models agree on the action (preserving `0` unsafe certifications).
  3. **Formal Non-Vacuity & Axiom Honesty Gate (`defense:lean4_axiom_whitelist_gate`):** Enforce that empty-family or zero-observation states never promote into warranted knowledge and that budget exhaustion is never escalated into a formal impossibility claim without an explicit axiom-audited proof.

## Claim Hygiene Summary

1. **What it supports:** Exact separation of `correct / wrong / unresolved` accounts in [`longitudinal.md`](../experiments/longitudinal.md) (`0/0/80` at cap `0`; `0` wrong with `32/80` unresolved for cap-`1` `answer_only` under `trusted_misreport`) and explicit `unresolved_no_affordable_refinement` accounting with `0` unsafe certifications across `5,400` trials in [`ranking.md`](../experiments/ranking.md).
2. **What it does not support:** Claims that abstention is always economically optimal, calibrated uncertainty probabilities over open-world LLM prompts, or proof that unresolved finite trials are unsolvable under larger budgets.
3. **The narrowest defensible claim:** Suppressing or mislabeling explicit abstention states (`unresolved_no_affordable_refinement`) either conceals missing evidence behind zero-error headlines or pressures bounded evaluators into emitting unsafe guesses across incompatible models.
4. **The next test needed:** Run paired `H2C` prompt trials in the deliberation harness comparing forced-binary prompts (`O_chill`) against explicit three-way `(support, refute, unresolved_no_affordable_refinement)` prompts at zero-evidence (`cap = 0`) states.
