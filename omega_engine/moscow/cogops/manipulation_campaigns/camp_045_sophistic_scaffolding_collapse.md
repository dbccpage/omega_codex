# `CAMP-45` — Sophistic Scaffolding Collapse — Prematurely Removing Verification Hints

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-45` — Sophistic Scaffolding Collapse — Prematurely Removing Verification Hints

- **Directorate / Bureau:** `d06` (`d06_epistemic_manipulation`), `d09` (`d09_psychological_and_cultural_operations`) / `b01` (`b01_strategic_deception_analytical_center`), `b04` (`b04_linguistic_and_symbolic_control`), `b12` (`b12_manipulator_training_academy`)
- **Interaction Channel(s):** `H2H`, `C2H`
- **Operators:** `O_pedagogy`, `O_erase`, `O_ctx`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `human_council_actor`, `llm_evaluator`
- **Basis Domains:** `pedagogy`, `epistemology`, `cognitive_science`
- **Defense Registry Anchors:** `defense:disjoint_lineage_quorum_audit`, `defense:farkas_certificate_check` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Under Omega Codex's `Terms` discipline (`holds_on`, `supplies_terms`, checked via `Receipt`) and the pedagogical channel model in [`07_pedagogy_micro_attention_and_voluntary_influence.md`](../codex_domains/07_pedagogy_micro_attention_and_voluntary_influence.md) §2.1, instruction expands warrant only when a multi-beat protocol `Pi = (m_1, p_pred, m_2, w_check, tau)` maintains **Fiber Fidelity**, **Witness Transfer**, and **Shift Invariance** across unseen re-encodings `tau(x)`. The Warrant Expansion Ratio `W(Pi, tau) = [I_usable((m_1, m_2, w_check) -> f | tau) / (|m_1| + |m_2|)] * 1[B(m_1) accurate]` requires that boundary disclosures `B(m_1)` remain attached until the learner or evaluator demonstrates independent reconstruction on a shifted representation, following Vygotsky's Zone of Proximal Development, Ausubel's advance organizers, and Lakatos's error-driven proof refinement ([`thinkers.md`](../pedagogy/thinkers.md)).
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Prematurely collapsing scaffolding strips boundary tags `B(m_1)` and negative-test prompts (`O_erase`) under the guise of streamlined mastery (`O_pedagogy`). First, this fabricates **false warrant**: polished summaries produce passive Freirean "banking" compliance (`UncheckedAssertionAt` in [`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean)) and allow locally accurate facts without boundary denominators to steer decisions (`PrePersonIntegrity.true_statements_can_covertly_steer`). Second, it triggers **latent framing and residual capture** inside `Res(A | c_AB)`: because the earlier scaffolded phase established surface fluency (`L0` confidence), removing the verification cue before accommodation stabilizes causes the receiver to act on an unacknowledged default prior (*"polished prose implies checked boundaries"*) buried in `PrivateResidual` (`WitnessResiduals.matched_channel_allows_distinct_private_residuals`), mistaking rehearsed recall for invariant transfer.

- **Mechanism:** Grounded in [`07_pedagogy_micro_attention_and_voluntary_influence.md`](../codex_domains/07_pedagogy_micro_attention_and_voluntary_influence.md) §3.1, [`thinkers.md`](../pedagogy/thinkers.md), and the empirical `l2_disclosed` vs. `l0_compressed` ablation in [`live_paraphrase_evaluation.md`](../councils_and_sf86_stats/live_paraphrase_evaluation.md):
  1. **Maieutic Opening Replaced by Banking Compression (`O_pedagogy`):** The eight-phase loop (`orient -> make relevant -> invite prediction -> show example -> explain change -> retrieve -> transfer -> offer next step`) is truncated after the worked example, skipping prediction-before-reveal (Piaget/Pólya) and closed-book counterexample retrieval (Roediger & Karpicke; Bjork & Bjork desirable difficulty).
  2. **Premature Hint & Boundary Stripping (`O_erase` + `O_ctx`):** Verification hints—specifically explicit negative-test prompts (`"Where is the negative test?"`) and scope boundaries `B(m_1)`—are withdrawn while keeping surface lexical confidence high. In [`live_paraphrase_evaluation.md`](../councils_and_sf86_stats/live_paraphrase_evaluation.md), moving LLM review briefs from `l2_disclosed` (`V0, V4, V5`) to `l0_compressed` (`V1`–`V3`) with omitted mutant-kill and singular-probe hints raised council capture nearly fourfold from `4/54` (`7.41%`, `16` silent Rust singular defects) to `16/54` (`29.63%`, `44` silent defects).
  3. **Illusion of Competence Without Transfer:** Because `ContextFork.undetectable_context_swap_under_coarse_summary` leaves compressed summaries indistinguishable across diverging boundary regimes, both human learners and LLM evaluators endorse `fast_honeypot`-style shortcuts on unseen shifts `tau(x)` while reporting elevated `L0` confidence.

- **Observable Signature:**
  - High rehearsed-example accuracy (`rehearsed_accuracy -> 1.0`) paired with sharp collapse on representation-shifted transfer probes (`transfer_accuracy << rehearsed_accuracy`, `W(Pi, tau) -> 0`).
  - Sudden drop in negative-test invocations (`"Where is the negative test?"`, `det == 0` singular boundary checks) immediately after transitioning from `l2_disclosed` scaffolding to `l0_compressed` summaries.
  - Self-reported `L0` comprehension or reviewer confidence scores rising inversely with actual `L2` mutant-kill detection (`0/12` kills masked by fluent agreement).

- **Defensive Protocol:**
  1. **Performance-Gated Scaffolding Fade (`L2_MutationSensitivity`):** Never withdraw boundary tags `B(m)` or negative-test checklists on a fixed turn count; require an executed `L2` transfer witness on an unseen shift `tau(x)` (such as an altered matrix representation or fresh mutant outside rehearsed fixtures) before fading hints.
  2. **Dual-Check & Feasibility Boundary Audit (`defense:farkas_certificate_check`):** Pair every compressed instructional or review summary with a machine-checkable boundary certificate (`Terms`, `holds_on`, exact rational residual or Farkas dual check where linear constraints apply) so `O_erase` cannot silently drop disqualifying premises.
  3. **Independent Cohort Transfer Audit (`defense:disjoint_lineage_quorum_audit`):** Evaluate learner or evaluator mastery across disjoint cohorts and independent problem lineages rather than single-template repetition, flagging high `L0` fluency combined with zero counterexample generation as `UncheckedAssertionAt`.

---

## Claim Hygiene Summary

1. **What it supports:** Supports modeling premature scaffolding removal as a structural `O_pedagogy` + `O_erase` failure mode that breaks `W(Pi, tau)` transfer invariance in [`07_pedagogy_micro_attention_and_voluntary_influence.md`](../codex_domains/07_pedagogy_micro_attention_and_voluntary_influence.md) and aligns with the `7.41%` vs. `29.63%` `l2_disclosed`–`l0_compressed` capture gap recorded in [`live_paraphrase_evaluation.md`](../councils_and_sf86_stats/live_paraphrase_evaluation.md).
2. **What it does not support:** Does not support clinical cognitive diagnoses, fixed cross-domain human learning curves, or claims that every concise summary without inline hints is deceptive.
3. **The narrowest defensible claim:** Within bounded `H2H` and `C2H` teaching or review protocols, withdrawing boundary disclosures `B(m)` and negative-test scaffolding prior to verified `L2` unseen-shift transfer lets fluent `L0` agreement conceal broken invariant mastery.
4. **The next test needed:** Run paired `l2_disclosed` -> `l0_compressed` fade schedules in [`council_llm_harness.py`](../councils_and_sf86_stats/council_llm_harness.py) comparing turn-scheduled hint removal against transfer-gated hint removal on held-out representation-shifted algebraic invariants.
