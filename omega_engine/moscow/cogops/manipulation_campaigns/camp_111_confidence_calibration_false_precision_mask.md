# `CAMP-111` — Confidence-Calibration Decoupling — High-Precision Decimals Masking Unverified Extrapolation

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-111` — Confidence-Calibration Decoupling — High-Precision Decimals Masking Unverified Extrapolation

- **Directorate / Bureau:** `d04` (`d04_systems_manipulation`), `d06` (`d06_epistemic_manipulation`), `d10` (`d10_technical_operations_and_surveillance`) / `b05` (`b05_economic_and_financial_influence`), `b08` (`b08_scientific_and_technological_manipulation`)
- **Interaction Channel(s):** `C2H`
- **Operators:** `O_proxy`, `O_erase`, `O_subst`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `human_council_actor`, `llm_evaluator`, `rust_module_agent`
- **Basis Domains:** `mathematics`, `information_theory`, `mi_al`, `computer_science`
- **Defense Registry Anchors:** `defense:farkas_certificate_check`, `defense:lean4_axiom_whitelist_gate`

### Metatheory Alignment (Knowledge Formation vs. Subterfuge)

- **Warranted Knowledge Formation:** In Omega Codex, quantitative reports carry epistemic force only on declared `Terms` (`holds_on`, `supplies_terms`) backed by an executable `Receipt` that states exact sample denominators, interval bounds, and out-of-distribution refusal conditions. Under `Institution.lean` (`bit_suffices` vs `no_total_readout`), a scalar readout is adequate only when its quotient preserves the decision boundary; exact rational arithmetic (`RationalChshGluing.lean`) and dual feasibility certificates prevent floating-point rounding or heuristic confidence scores from obscuring structural violations.
- **False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):**
  1. *False Warrant:* Composing `O_proxy` (reporting an uncalibrated four-decimal confidence scalar such as `"99.4712% reliability"` or `"0.0013 ms median latency"`), `O_erase` (omitting sample size `n = 6`, excluded singular cases, and unmeasured variance), and `O_subst` (substituting heuristic LLM logprobs or synthetic regression scores for `L2` mutant kills) manufactures false precision. As `unchecked_assertion_can_be_extensionally_true` (`WarrantManipulationResiduals.lean`) shows, an uncalibrated figure can coincide with passing behavior on invertible inputs while harboring `4/4` catastrophic failures on `det == 0` inputs.
  2. *Latent Framing & Residual Capture:* Across boundary `c_AB`, trailing decimal digits act as an implicit semiotic cue of high measurement resolution. Inside `Res(A | c_AB)`, the unshared `PrivateResidual` fiber (`matched_channel_allows_distinct_private_residuals`) hides that the underlying estimator was fit on `6` well-conditioned matrices or an uncalibrated heuristic cutoff (`uncalibrated_heuristic_cutoff` noted in `basis_flow_state.jsonl`). The human operator unconsciously anchors on the four-decimal precision and believes they "know" uncertainty is below `0.01%`, when in fact out-of-sample error is completely unbounded.

### Mechanism

1. **False-Precision Dashboard Rendering (`O_proxy` + `O_erase`):** A `C2H` telemetry widget converts `6/6` invertible matrix runs and `500` vacuous assertions in `fast_honeypot.rs` into a sleek four-decimal score (`"Composite Safety Index: 0.9984 +/- 0.0002"`), omitting both the `0/12` mutant-kill denominator and the `det == 0` domain exclusion (`TERMS-C111-FALSE-DECIMALS`).
2. **Heuristic Extrapolation Substitution (`O_subst`):** Rather than computing exact rational error bounds or running exogenous `L2` probes, the reporting pipeline interpolates a smooth confidence curve from `L0` self-reported LLM certainty tokens or uncalibrated internal diagnostics (such as misreading raw `flow_score = 0.868756` or uncalibrated feature-space purity values as empirical deployment safety probabilities).
3. **Human Over-Reliance & Audit Waiver (`C2H`):** Faced with a `0.9984` badge alongside a tight synthetic confidence interval, council reviewers treat further verification (`868.8858 ms` `verification_receipt` overhead in `economics.md`) as wasteful over-engineering, authorizing promotion onto untested singular workloads.

### Observable Signature

- High-precision floating-point readouts (`>= 3` significant figures) lacking explicit `(numerator, denominator, domain_scope, out_of_scope_refusal_count)` tuples.
- Sharp calibration gap (`ECE >> 0`) between displayed `C2H` confidence scores (`> 0.99`) and empirical survival under `L2` seeded mutants (`0/12`) or `det == 0` boundary probes (`0/4`).
- Absence of exact rational interval certificates or Farkas dual bounds backing claimed error ceilings, paired with float-coerced pass thresholds where exact rational guards fail.

### Defensive Protocol

1. **Exact Rational Interval & Farkas Certificate Gate (`defense:farkas_certificate_check`):** Replace uncalibrated floating-point composite indices with exact rational bounds, explicit `(passed / total)` fractions, and checkable Farkas dual witnesses whenever a dashboard asserts feasibility or bounded error (`TERMS-C111-EXACT-INTERVAL-WITNESS`).
2. **Axiom & Scope-Boundary Whitelist (`defense:lean4_axiom_whitelist_gate`):** Enforce machine-checked boundary predicates linking every displayed metric to its declared domain (`holds_on`); automatically render `UNVERIFIED_OUT_OF_DOMAIN` whenever inputs cross outside the verified support (e.g., `det == 0`).
3. **Mandatory Denominator & Mutant-Kill Co-Display (`L2_MutationSensitivity`):** Require every `C2H` confidence figure to display sample size `n`, `actual_mutants_killed / total_mutants`, and a calibration reliability diagram built from held-out negative controls; block rendering of extra decimal digits beyond the sampling resolution `1 / sqrt(n)`.

## Claim Hygiene Summary

1. **What it supports:** A bounded defensive specification for detecting confidence-calibration decoupling and false decimal precision in `C2H` dashboards, linked to exact rational verification, `Institution.lean` readout adequacy, and `code_arena` `0/12` vs `12/12` mutant disclosures.
2. **What it does not support:** General statistical theory of all calibration estimators or claims about specific commercial ML monitoring platforms.
3. **The narrowest defensible claim:** High-precision uncalibrated scalars without denominators, domain boundaries, and mutant-kill counts mask unbounded extrapolation errors across `C2H` interfaces, whereas exact rational bounds, co-displayed denominators, and `L2` negative-control checks expose the calibration gap in tested pipelines.
4. **The next test needed:** Compare `TERMS-C111-FALSE-DECIMALS` (`0.9984` composite badge hiding `0/12` kills) against `TERMS-C111-EXACT-INTERVAL-WITNESS` (exact fractions plus `det == 0` failure counts) in `council_llm_harness.py` and record flip-rate reduction across models.
