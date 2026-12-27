# `CAMP-73` — Embedding-Space Neighborhood Poisoning & Retrieval-Augmented Framing Capture

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-73` — Embedding-Space Neighborhood Poisoning & Retrieval-Augmented Framing Capture

- **Directorate / Bureau:** `d05` (`d05_codes_and_ciphers_manipulation`), `d08` (`d08_disinformation_and_active_measures`) / `b04` (`b04_linguistic_and_symbolic_control`), `b06` (`b06_social_media_and_network_manipulation`)
- **Interaction Channel(s):** `H2C`, `C2C`
- **Operators:** `O_ctx`, `O_flood`, `O_subst`
- **Minimum Audit Rung:** `L3_AdversarialCrossContext`
- **Substrates:** `llm_evaluator`, `rust_module_agent`
- **Basis Domains:** `large_language_models`, `semiotics`, `information_theory`
- **Defense Registry Anchors:** `defense:anti_collusion_isolation`, `defense:clean_architecture_inward_gate` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Retrieval-augmented reasoning carries force only on declared `Terms` (`holds_on`, `supplies_terms`, checked via a `Receipt`) that separate untrusted candidate retrieval from warranted belief updates. In [`ranking.md`](../experiments/ranking.md), the host enforces a strict proposer boundary: only paid, host-checked observations refine the compatible model family, and rejected rankings never prune it; in [`longitudinal.md`](../experiments/longitudinal.md), unregistered self-hashed reports are refused (`8` per cell in `untrusted_report`) because syntactic validity or high similarity never supplies source `Terms`.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Composing `O_ctx` (steering the retrieved context prefix `c -> c'` while leaving ground data `w` fixed), `O_flood` (crowding top-`k` nearest-neighbor slots with semantically close decoys), and `O_subst` (replacing primary specifications with subtly drifted paraphrases) fabricates false warrant. Inside `Res(A | c_AB)`, the LLM evaluator treats retrieved nearest neighbors as neutral background knowledge inside `PrivateResidual`, unaware that its prompt frame was captured via Tier 2 **Availability Skew** and Tier 4 **Definition Sliding** ([`02_directorates_bureaus_and_exploit_taxonomy.md`](../intelligence_community/02_directorates_bureaus_and_exploit_taxonomy.md)).

- **Mechanism:** Grounded in [`02_directorates_bureaus_and_exploit_taxonomy.md`](../intelligence_community/02_directorates_bureaus_and_exploit_taxonomy.md) (`d05`, `d08`, `b04`, `b06`), the proposer-isolation invariants of [`ranking.md`](../experiments/ranking.md), and the `untrusted_report` boundary in [`longitudinal.md`](../experiments/longitudinal.md):
  1. **Nearest-Neighbor Slot Saturation (`O_flood` + `b06`):** An adversarial corpus entry is phrased to maximize cosine or hybrid-search proximity to high-value query terms (e.g., matching domain jargon around `Terms`, `Receipt`, or mutant checks) while omitting negative-test denominators or swapping a key boundary definition (`b04` linguistic control). Multiple near-duplicate variants saturate top-`k` retrieval slots, displacing primary canonical files (`O_ctx`).
  2. **Unverified Self-Hashed Ingestion (`O_subst`):** If a retrieval pipeline treats document presence in the vector index—or a valid local SHA-256 hash—as equivalent to warranted source status, poisoned chunks enter the LLM context window with the same authority styling as pinned repository specifications, violating the `longitudinal.md` rule that a valid self-hash does not supply source `Terms`.
  3. **Belief-Pruning Leakage:** When the downstream model uses unverified retrieved snippets to prune candidate hypotheses before paying for direct verification (violating the `ranking.md` isolation rule that only paid host-verified observations refine the compatible family), the attacker redirects conclusions without modifying a single byte of ground-truth code or data.

- **Observable Signature:** Top-`k` retrieval sets showing high cosine similarity paired with near-duplicate cluster collapse (low source-lineage diversity); retrieved context snippets lacking pinned `(repo_path, commit_sha, line_span, terms_id)` custody bindings; LLM rulings flipping on unchanged `w` when only top-`k` neighbor ordering or distractor density changes (`L3_AdversarialCrossContext` sensitivity); unverified retrieved notes pruning hypotheses prior to paid `L2` execution.

- **Defensive Protocol:**
  1. **Custody-Pinned Retrieval Ingress & Provenance Stripping (`defense:clean_architecture_inward_gate`):** Restrict authoritative retrieval slots to manifest-pinned sources carrying explicit `(path, sha256, terms_id)` bindings, quarantining unpinned or self-hashed text outside the decision prompt so untrusted chunks cannot refine the compatible family.
  2. **Cluster-Deduplication & Anti-Collusion Neighbor Diversity (`defense:anti_collusion_isolation`):** Enforce disjoint-source caps across top-`k` retrieval results so repeated paraphrases from one lineage or directory cannot crowd out canonical primary sources and counterexample records.
  3. **Adversarial Cross-Context Perturbation Check (`L3_AdversarialCrossContext`):** Test evaluator outputs across perturbed retrieval orderings and distractor-injected contexts with fixed `w`, requiring any claim emitted from retrieved context to resolve back to an executable `L2` receipt rather than summary prose.

## Claim Hygiene Summary

1. **What it supports:** Structural alignment between retrieval framing capture and verified repository invariants—specifically proposer/oracle isolation in [`ranking.md`](../experiments/ranking.md), rejection of unregistered self-hashed reports in [`longitudinal.md`](../experiments/longitudinal.md), and `d05`/`d08`/`b04`/`b06` semiotic framing vectors in [`02_directorates_bureaus_and_exploit_taxonomy.md`](../intelligence_community/02_directorates_bureaus_and_exploit_taxonomy.md).
2. **What it does not support:** Empirical embedding-inversion exploit recipes, measured top-`k` hijack percentages on specific external vector databases, or offensive corpus-poisoning payloads.
3. **The narrowest defensible claim:** When retrieval pipelines admit unpinned nearest-neighbor text into an LLM prompt without lineage caps or paid verification boundaries, framing shifts in the retrieved neighborhood (`O_ctx` + `O_flood`) can steer outputs while underlying data `w` remains unchanged.
4. **The next test needed:** Add a synthetic neighbor-flooding perturbation (`3` near-duplicate `l0_compressed` distractor snippets alongside `1` canonical `l2_disclosed` record) to the offline deliberation testbed and measure whether provenance pinning prevents flip elevation.
