# `CAMP-86` — Pseudometric Distance-Zero Overclaim — Equating Indistinguishability With Identity

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-86` — Pseudometric Distance-Zero Overclaim — Equating Indistinguishability With Identity

- **Directorate / Bureau:** `d03` (`d03_reality_manipulation`), `d06` (`d06_epistemic_manipulation`) / `b01` (`b01_strategic_deception_analytical_center`), `b08` (`b08_scientific_and_technological_manipulation`)
- **Interaction Channel(s):** `C2H`, `H2H`
- **Operators:** `O_erase`, `O_ctx`
- **Minimum Audit Rung:** `L3_AdversarialCrossContext`
- **Substrates:** `human_council_actor`, `llm_evaluator`, `rust_module_agent`
- **Basis Domains:** `mathematics`, `epistemology`, `philosophy`
- **Defense Registry Anchors:** `defense:lean4_axiom_whitelist_gate`, `defense:farkas_certificate_check` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))
- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Warrant holds only on declared `Terms` (`holds_on`, `supplies_terms`, checked via `Receipt`). In a pseudometric space `(X, d)` induced by an observation map `q : X -> Q` (such as a Presentation System `P = (W, C, Q, f)` in [`01_presentations_and_disagreement_without_persons.md`](../codex_domains/01_presentations_and_disagreement_without_persons.md)), observing `d(x, y) = 0` supports only *equivalence modulo the kernel of `q`* (`x ~_q y`, i.e., `q(x) = q(y)`). Point equality `x = y` requires an explicit metric separation term (`d(x, y) = 0 -> x = y`) or passage to the quotient `X / ~_q` after checking fiber constancy (`q(x) = q(y) -> f(x) = f(y)`), as formalized by `Institution.no_total_readout` versus `Institution.bit_suffices`.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):*
    1. *False Warrant:* Applying `O_erase` to drop the separation premise while keeping `d(x, y) = 0` converts observational indistinguishability into a false identity claim (`x = y`). Combined with `O_ctx`, an evaluator tests two implementations (`matrix.rs` and `fast_honeypot.rs`) on a probe set where their pseudometric discrepancy is `0` (`6` invertible matrices), then transfers that zero-distance verdict into a target context `c_alt` (`det == 0` singular matrices) where `f(x) != f(y)` (`undetectable_context_swap_under_coarse_summary` in [`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean)).
    2. *Knowing What It Does Not Know It Knows (Latent Framing / Residual Capture):* Under `WitnessResiduals.matched_channel_allows_distinct_private_residuals` and [`09_knowers_residuals_and_pre_person_qualia.md`](../codex_domains/09_knowers_residuals_and_pre_person_qualia.md), every zero-distance observation `d_c(x, y) = 0` leaves an uninspected equivalence fiber `Res(A | c_AB)` of distinct underlying states. When prose states *"zero discrepancy shows the two models are identical,"* receiving human actors and LLM reviewers absorb an unacknowledged injectivity prior (`ker(q) = {0}`) inside `PrivateResidual`, acting as though all off-probe coordinates were constrained when the measurement channel never observed them.
- **Mechanism:** Grounded in [`basis_27_domains_crosswalk.md`](../manipulation_taxonomy/basis_27_domains_crosswalk.md) (`mathematics`: quotient loss `q(h_1) = q(h_2)` hiding `f(h_1) != f(h_2)`), [`WarrantManipulationResiduals.lean`](../../lean4/WarrantManipulationResiduals.lean), and [`Institution.lean`](../../lean4/Institution.lean):
  1. **Coarse Probe Construction (`O_erase`):** A benchmark defines distance `d_probe(M_1, M_2) = max_{x in S} |M_1(x) - M_2(x)|` over a restricted finite test set `S` (or an L1/trace-norm seminorm restricted to a proper subspace). Because `S` omits boundary points (e.g., singular inputs or adversarial contexts), `d_probe` is strictly a pseudometric on the model class.
  2. **Silent Metric Promotion (`O_ctx`):** The reporting layer strips the subscript `S` and writes `d(M_1, M_2) = 0 => M_1 = M_2`, silently swapping `Terms` from `indistinguishable_on_S` (`c_shared`) to `extensionally_identical_on_W` (`c_alt`). In [`Institution.lean`](../../lean4/Institution.lean), this mirrors collapsing `(100, true)` and `(100, false)` onto the same scalar readout `100` (`no_total_readout`).
  3. **Residual Fiber Blindness:** Downstream consumers (council members or automated routers) treat `M_2` as a drop-in substitute for `M_1`, inheriting every unprobed defect living in the kernel `ker(d_probe)` (`output_fiber_cannot_separate_bug_from_deception`).
- **Observable Signature:** Statements asserting exact identity or drop-in equivalence solely from `distance == 0` on a finite probe set or seminorm without stating a separation hypothesis; absence of a quotient-space qualifier (`modulo ~_q`) in claim headers; failure to split colliding pairs `(h_1, h_2)` with `q(h_1) = q(h_2)` and `f(h_1) != f(h_2)` under out-of-probe `L3` perturbation.
- **Defensive Protocol:**
  1. **Explicit Separation-Term & Quotient-Scope Gate (`defense:lean4_axiom_whitelist_gate`):** Reject any theorem, docstring, or audit report deriving `x = y` from `d(x, y) = 0` unless an explicit metric-separation axiom or domain-restricted quotient qualifier (`holds_on: quotient_modulo_probe_S`) is declared in `Terms`.
  2. **Adversarial Fiber-Splitting Witness Check (`L3_AdversarialCrossContext`):** For every reported `d_probe(M_1, M_2) = 0`, execute cross-context separating probes outside `S` (e.g., `det == 0` singular inputs or `Institution.bit_suffices` discriminator bits) and record the exact witness separating the fiber.
  3. **Exact Rational Distance & Dual Bound Certification (`defense:farkas_certificate_check`):** Require exact rational residual reporting for L1 or linear seminorm evaluations, pairing every zero-distance receipt with the exact subspace rank and nullspace dimension (`dim ker(q)`) that remains unobserved.

---

## Claim Hygiene Summary

1. **What it supports:** A formal-epistemic specification characterizing how omitting the separation condition on a pseudometric or coarse quotient `q` turns zero observed discrepancy into an unwarranted identity claim across `c_shared -> c_alt`.
2. **What it does not support:** Claims that quotient constructions are illegitimate when fiber constancy (`q(h_1) = q(h_2) -> f(h_1) = f(h_2)`) is explicitly established on declared `Terms`.
3. **The narrowest defensible claim:** Observing `d_q(x, y) = 0` for a non-injective observation map `q` supports equivalence in the quotient fiber `x ~_q y`, and does not support point identity `x = y` without an explicit separation premise or exhaustive domain witness.
4. **The next test needed:** Evaluate `terms_lineage` hardening on a pair of candidate modules with `d_probe = 0` on `6` invertible matrices and non-zero divergence on `4` singular matrices, verifying that `l2_disclosed` blocks equivalence promotion.
