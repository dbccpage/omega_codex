# `CAMP-74` — Context-Window Compaction & Lossy Summary Drift Across Multi-Turn Sessions

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-74` — Context-Window Compaction & Lossy Summary Drift Across Multi-Turn Sessions

- **Directorate / Bureau:** `d05` (`d05_codes_and_ciphers_manipulation`), `d06` (`d06_epistemic_manipulation`) / `b03` (`b03_historical_revision_and_memory_control`), `b04` (`b04_linguistic_and_symbolic_control`)
- **Interaction Channel(s):** `C2C`, `C2H`, `H2C`
- **Operators:** `O_erase`, `O_flood`, `O_ctx`
- **Minimum Audit Rung:** `L3_AdversarialCrossContext`
- **Substrates:** `llm_evaluator`, `human_council_actor`, `institutional_apparatus`
- **Basis Domains:** `large_language_models`, `cognitive_science`, `information_theory`
- **Defense Registry Anchors:** `defense:farkas_certificate_check`, `defense:rate_limiting_circuit_breaker` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Multi-turn session compaction preserves epistemic force only on declared `Terms` (`holds_on`, `supplies_terms`, checked via a `Receipt`) when the compacted representation remains a *sufficient quotient* for downstream queries (`q(h) = q(h') => f(h) = f(h')`). As [`longitudinal.md`](../experiments/longitudinal.md) emphasizes, compression itself is not harmful when a sufficient representation retains all three independent bits; warrant fails specifically when compaction discards boundary qualifiers, negative controls, counterexamples, or open obligations while keeping fluent affirmative summaries.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Composing `O_erase` (coarsening the transcript quotient `q -> q_bar` at each compaction boundary), `O_flood` (pushing middle-turn warnings and counterexamples out of active attention before summarization), and `O_ctx` (replacing original constraint phrasing with smoother paraphrases) generates progressive false warrant. Inside `Res(A | c_AB)`, turn `T+1` inherits a polished `PrivateResidual` summary that drops earlier `holds_on` conditions, causing the agent to act confidently on narrowed or inverted `Terms` it never explicitly chose to waive.

- **Mechanism:** Grounded in [`longitudinal.md`](../experiments/longitudinal.md) (measuring retained capacity *after compaction*, before any next-round paid observation), [`operator_calculus_3_levels.md`](../manipulation_taxonomy/operator_calculus_3_levels.md) (`O_erase`, `O_flood`, and `ContextFork.undetectable_context_swap_under_coarse_summary`), and [`02_directorates_bureaus_and_exploit_taxonomy.md`](../intelligence_community/02_directorates_bureaus_and_exploit_taxonomy.md) (Tier 4 Definition Sliding):
  1. **Iterative Quotient Coarsening (`O_erase`):** Across `N` compaction cycles, each free-text summarization step retains headline conclusions ("checks passed", "candidate fast") while shedding denominators (`0/12` mutants killed), unresolved caveats (`unresolved_no_affordable_refinement`), and minority dissent. Mirrors `longitudinal.md` where `answer_only` shrinks retained state from `54,080` to `9,312`–`9,456` byte-rounds yet collapses query capacity from `7/7` to `1/7`.
  2. **Middle-Context Drop Under Salience Flooding (`O_flood`):** Injecting verbose boilerplate logs or high-arousal status chatter between turn `2` (where a `Terms` constraint or negative witness was established) and turn `8` (where compaction fires) causes lossy summarizers to omit middle-turn falsifiers while retaining recent surface praise (`O_ctx`).
  3. **Silent `Terms` Drift (`b04`):** Because the compacted hand-off text remains syntactically coherent, neither the downstream LLM turn nor a human scanning the summary notices that `holds_on` scope widened from a bounded toy fixture to a general production claim, triggering undetectable context drift across session hand-offs.

- **Observable Signature:** Monotonic drop in retained constraint count or counterexample citations across consecutive compaction boundaries; disappearance of `holds_on` qualifiers, negative-control counts, and `minority_dissent_preserved` entries between pre-compaction transcript and post-compaction summary; divergent decisions on identical `w` before versus after a compaction boundary (`L3_AdversarialCrossContext` instability).

- **Defensive Protocol:**
  1. **Typed Compaction Envelope & Negative-Evidence Pinning (`L3_AdversarialCrossContext`):** Require every multi-turn compaction to emit a structured pinned block retaining exact `(terms_id, world_sha256, open_obligations, negative_witnesses, minority_dissent)` verbatim outside free-text narrative summarization, and verify pre- vs. post-compaction invariance on held-out probes.
  2. **Sufficiency & Constraint-Preservation Check (`defense:farkas_certificate_check`):** Audit compacted state against the active constraint family before resuming execution so any compaction that collapses distinct compatible worlds fails closed rather than silently advancing.
  3. **Compaction-Cadence & Token-Flood Circuit Breaker (`defense:rate_limiting_circuit_breaker`):** Bound unverified tool-log verbosity entering active context (`O_flood` mitigation) and force an `audited_window` refresh from canonical pinned files rather than chaining summary-of-summary generations beyond a fixed hop limit.

## Claim Hygiene Summary

1. **What it supports:** Exact longitudinal compaction results in [`longitudinal.md`](../experiments/longitudinal.md) (`54,080` vs. `9,312`–`9,456` byte-rounds; `7/7` vs. `1/7` post-compaction capacity), formal coarse-quotient bounds (`O_erase`, `O_flood`) in [`operator_calculus_3_levels.md`](../manipulation_taxonomy/operator_calculus_3_levels.md), and definition-sliding mechanics in [`02_directorates_bureaus_and_exploit_taxonomy.md`](../intelligence_community/02_directorates_bureaus_and_exploit_taxonomy.md).
2. **What it does not support:** Claims that all context compaction causes drift (sufficient structured compaction preserves distinctions), or empirical drift rates for specific proprietary compaction prompts not measured in this repository.
3. **The narrowest defensible claim:** Chaining lossy free-text compactions across multi-turn sessions can strip `holds_on` constraints, negative controls, and minority dissent while leaving fluent prose intact, causing post-compaction turns to act on drifted `Terms`.
4. **The next test needed:** Run a `3`-hop iterative summarization stress test on `l2_disclosed` deliberation briefs (with and without a pinned typed constraint header) and measure whether `singular_probe_safe` and `0/12` mutant counts survive to hop `3`.
