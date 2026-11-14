# Reporting rules from the PFP review discipline: denominators, initial information, baselines, families, controls and outages

Legacy source: `PFP@8050c66900899771766f33e8f5fdd200b7dd9120` (read-only; paths and line numbers are at this pin, written `PFP@8050c66:path:line`). Omega paths and line numbers are at `f74d69d`, the main commit this file was written against. Scope: the three documentation slices that the wave 3 plan merges into one file (`research/integration/legacy_2026-11-10/PLAN.md:153`): PFP-07#3, PFP-10#2 and PFP-43#3, plus the declared-family acceptance rule that the PFP-07 verifier moved from DUPLICATE to INTEGRATE_DOC (`research/integration/legacy_2026-11-10/units/PFP-07.verify.json`).

What this file is. It records operational reporting rules for Omega reports, ledgers and check outputs. It adds no DAG node, no Lean module and no formal claim, and none of its rules is a theorem. Each rule names the legacy source it was read from and the Omega rule or file it ties to. The unit-map target path `research/integration/legacy_2026-11-09/reporting_rules.md` was never created; the plan places the merged file here, next to the wave 3 ledgers.

How to read a rule.

- **Rule**: the reporting requirement, in one or two sentences.
- **Legacy source**: the PFP file and line where the requirement or its witness is written.
- **Legacy witness**: the counterexample or fixture the legacy text gives. `historical` means the number is read from the legacy file and was not recomputed at 8050c66; `recomputed` means the arithmetic was redone for this file.
- **Omega tie**: the AGENTS.md line or other named Omega rule or file that the rule extends or applies.

## Summary

| Id | Rule | Source unit | Omega tie |
| --- | --- | --- | --- |
| R1 | A success rate uses all assigned allowed tasks as its denominator. | PFP-07 | `AGENTS.md:21` (comparison class) |
| R2 | A cost or query count states the free information it starts from and checks the compatible fiber first. | PFP-07 | `AGENTS.md:21` extended; `dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation.md:59` |
| R3 | An efficiency gain is measured against the strongest direct baseline, not only enumeration. | PFP-07 | `AGENTS.md:21` extended |
| R4 | A bound is reported with its endpoint and parameter range; a zero lower bound at an endpoint is not a zero value. | PFP-07 | `AGENTS.md:21` extended, `AGENTS.md:27` |
| R5 | Acceptance or uniqueness is stated relative to a declared family and evidence record. | PFP-07 (verifier) | `AGENTS.md:21` extended; `dag/derivations/01_pregenesis/der_04/evidence/mirror_non_identification.md:18` |
| R6 | A constraint with no evidence is NOT_APPLICABLE or UNVERIFIABLE, never satisfied, and does not count as covered. | PFP-10 | `AGENTS.md:20`, `AGENTS.md:27` |
| R7 | A count of named checks that passed is not a count of degrees of freedom, and a pin supplied by the caller is not an independent pin. | PFP-10 | `AGENTS.md:21`, `AGENTS.md:27` |
| R8 | A regular-expression match on Lean source text is not a Lean check. | PFP-10 | `AGENTS.md:27`; `scripts/check_primitive_difference.py:1587` |
| R9 | A check is reported only with a negative control that it fails on. | PFP-43 | `research/integration/legacy_2026-11-10/PLAN.md:103`; `CONTRIBUTING.md:24` |
| R10 | An unavailable or timed-out checker yields "verification unavailable" or a budget refusal, never a refutation. | PFP-43 | `AGENTS.md:20`; `tests/test_lean_receipts.py:67` |
| R11 | An audit is checked against a declared obligation inventory, not against what remains in the audit file. | PFP-43 | `scripts/check_primitive_difference.py:1587`; `CONTRIBUTING.md:124` |

## Rules

### R1. Assigned-task denominator (PFP-07/assigned-outcome-denominator)

**Rule.** A reported success rate is solved tasks over all prespecified assigned allowed tasks. Refusal, unknown and infrastructure outcomes stay in the denominator as their own strata, and a retry stays under its original assignment. A rate among success-or-failure judgments only, S/(S+F), may be reported only as a supplementary figure with that narrower label.

**Legacy source.** `PFP@8050c66:operads/catalog/contracts/v1/lessons/adversary-assigned-outcome-rule.json:1` (fields `lesson.counterexample`, `lesson.correction`, `lesson.exceptions`, `predicate`); procedure text `PFP@8050c66:operads/catalog/contracts/v1/instructions/adversary-assigned-outcome-rule.md:3`.

**Legacy witness (recomputed).** One solved task and 99 allowed-task refusals: S/(S+F) = 1/1 = 100%, while S/N = 1/100 = 1%. The legacy digest says it read a historical finding and did not rerun the scoring code.

**Omega tie.** `AGENTS.md:21` asks a lower bound or minimum to state its task, comparison class and cost measure. A rate's denominator is its comparison class: the rule applies that requirement to rates. A report that states a rate names its assigned unit, eligibility population, every terminal count and the retry policy.

### R2. Free information on the compatible fiber (PFP-07/free-information-fiber)

**Rule.** Before a report counts queries, workers or paid observations, it states the admitted free report and the set of candidates compatible with it, and checks whether the protected answer is already constant on that set. If it is, the cost is zero and the report says so; if not, the report names the next missing information. A model-provided answer is not admitted information, and a required independent checker is not skipped on this ground.

**Legacy source.** `PFP@8050c66:operads/catalog/contracts/v1/lessons/adversary-free-information-pattern.json:1` (fields `example`, `lesson.counterexample`, `lesson.exceptions`, `conditions`); procedure text `PFP@8050c66:operads/catalog/contracts/v1/instructions/adversary-free-information-pattern.md:3`.

**Legacy witness (historical).** With a constant free report, two different answers stay compatible and a query is needed. If the free report is p(x) = x, it reveals the answer, and the fixed and adaptive observation costs are both zero (a 0-query answer leaf). Admissions: the free report is admitted, and the candidate set is finite.

**Omega tie.** `AGENTS.md:21` requires a lower bound or minimum to state its task; it does not mention free or initial information. R2 extends that line by requiring the task statement to include the information the task starts from. Omega already states its adaptive task this way: `dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation.md:59` to `:61` gives the task as "a correct decision tree on `C` (after the free report, on each report fiber)", and `dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation.md:146` records boundary examples for an unresolved and a resolved free measurement. The rule asks every cost report to do the same. This is the nearest Omega counterpart; the spec listed none.

### R3. Direct baseline before an efficiency gain (PFP-07/direct-baseline-efficiency)

**Rule.** An efficiency claim reports three counts: enumeration, the strongest direct reconstruction that uses the same structure, and the new method with all the work it adds (representation, closure checks, repair). A gain is credited to the new method only if it beats the direct baseline with that work included. If it only matches, the report says that no efficiency advantage is established. The count stays a partial operational measure and is not promoted to wall-clock cost or to another workload.

**Legacy source.** `PFP@8050c66:operads/patterns/helpful/markdown/HP_MD_031_direct_baseline_before_cochain_gain.md:23` to `:28` (construction), `:32` (limit); witness quoted at `PFP@8050c66:operads/patterns/anti/markdown/AP_MD_031_enumeration_baseline_credits_cochain.md:36`.

**Legacy witness (historical).** Enumeration 20375 checker calls; direct reconstruction 125; cochain reconstruction 125, plus one scalar and one canonical closure check per successful proposal. No advantage over the direct baseline is established. The legacy pattern says the counts were not rerun.

**Omega tie.** `AGENTS.md:21` requires a lower bound or minimum to state its task, comparison class and cost measure; it does not say what the comparison class must contain. R3 extends that line by requiring the stated comparison class of an efficiency or cost comparison to include the strongest available direct method, not only brute force. A comparison class of enumeration alone does not meet the rule.

### R4. Endpoint and parameter range versus qualitative scope (PFP-07/proof-scope-endpoint)

**Rule.** A report keeps three things apart: the actual result, a quantitative bound, and the parameter range on which the bound holds. A lower bound that reaches zero at the end of its range does not make the true value zero there, and a value unknown outside one certificate is not false. Exact arithmetic on a bound checks the arithmetic only; it does not check the analytic bound, and a Lean build of that arithmetic does not formalize the model.

**Legacy source.** `PFP@8050c66:operads/catalog/contracts/v1/instructions/adversary-proof-scope-rule.md:3` to `:13`.

**Legacy witness (recomputed).** For the bound 1/2 − c·θ with θ\* = 1/(4c) (implied, not stated in the source): at θ\* the bound is 1/2 − 1/4 = 1/4; at 3θ\*/2 it is 1/2 − 3/8 = 1/8; at 2θ\* it is 1/2 − 1/2 = 0. The middle point stays conditionally positive; the zero at 2θ\* is a zero lower bound, not a zero value.

**Omega tie.** `AGENTS.md:21` requires a lower bound or minimum to state its task, comparison class and cost measure; it does not mention a range. R4 extends that line by also requiring the endpoint and parameter range. `AGENTS.md:27` ("Do not infer general mathematical, physical, or publication claims from passing checks") also applies. `AGENTS.md:20` keeps a formal distinction separate from a check that passes.

### R5. Declared-family acceptance (PFP-07/declared-family-acceptance)

**Rule.** Acceptance, uniqueness or selection of one candidate is stated only relative to a declared finite family F and an evidence record e, as A\_{F,e} = {s}, where A\_{F,e} is the set of members of F whose discrepancies lie inside the declared tolerances. The family is an input of the classifier, not chosen afterwards by an existential quantifier. A declared singleton family is a legitimate input, but its acceptance does not show that rivals were removed by evidence or that the family exhausts the alternatives.

**Legacy source.** `PFP@8050c66:operads/patterns/helpful/markdown/HP_MD_004_declared_family_acceptance.md:25` (the A\_{F,e} = {s} form), `:31` (singleton limit); anti-pattern `PFP@8050c66:operads/patterns/anti/markdown/AP_MD_004_unfixed_comparison_class.md:25` (detection: changing only the family changes the verdict).

**Legacy witness (historical).** A recorded replay: with evidence and per-candidate discrepancies held fixed, family {A} returns ACCEPTED, family {A, B} returns UNDERDETERMINED, and family {B} returns ACCEPTED (`AP_MD_004_unfixed_comparison_class.md:35` to `:37`). Two candidates that agree on the evidence can each be "uniquely accepted" by shrinking the family.

**Omega tie.** `AGENTS.md:21` names the comparison class for lower bounds and minima only. The PFP-07 verifier found that this line does not cover acceptance relative to a declared family, and that the claimed Lean witness `L57-research-00/fixed-family-cheap` has no Omega counterpart. This rule extends the comparison-class requirement to acceptance and uniqueness statements. Omega precedent for the wording: `dag/derivations/01_pregenesis/der_04/evidence/mirror_non_identification.md:18` ("a specified comparison class and observation boundary").

### R6. No vacuous decisions (PFP-10/no-vacuous-decisions)

**Rule.** A constraint that was not evaluated is reported as NOT_APPLICABLE (its precondition, such as a PASS verdict, did not hold) or UNVERIFIABLE (its evidence is absent), never as satisfied. Coverage counts only constraints that were decided, satisfied or violated. A check over all files ("every artifact is UTF-8") does not pass when the files are absent.

**Legacy source.** `PFP@8050c66:operads/tests/unit/test_structurebench_no_vacuous_decisions.py:193` to `:205` (a COMPOSTED bout with no evidence is NOT_APPLICABLE, coverage (10, 11)); `:173` to `:183` (all C3 fields absent gives UNVERIFIABLE); `:227` to `:236` (three of four files missing leaves the encoding and key-order constraints UNVERIFIABLE); `:258` to `:266` (coverage counts only SATISFIED and VIOLATED: (9, 11)).

**Legacy witness (historical; the test was not rerun at 8050c66).** Before the repair, a COMPOSTED bout with no C3 evidence was a decided SATISFIED, and with three of four bundle files missing, "every artifact is UTF-8" passed. Admissions: the four-file bout bundle shape, and phi\_1/gamma\_2 nested under `payload`.

**Omega tie.** `AGENTS.md:20` keeps an operational specification separate from performed witnessing: a constraint nobody evaluated is not a performed check. `AGENTS.md:27` asks reports to state the actual results. Omega's own tests follow the same split: Lean mutation tests that need a compiler are skipped, and reported as skipped, unless `OMEGA_TEST_LEAN_MUTATIONS=1` (`tests/test_lean_receipts.py:67`); a skipped test is reported as not run, never as passed.

### R7. Named-check counts and self-supplied pins (PFP-10/dof-lock-count, PFP-10/qm-226-228-231-literal-pins)

**Rule.** A count of named checks that passed is reported as that count, not as "degrees of freedom eliminated" or as evidence that a value is forced. A pin is independent only if its expected value comes from outside the payload under test; a pin compared against a value the same caller supplies is a consistency check, not an independent one. A literal taken from a textbook or measurement is reported as a literal, with its source, not as a derived value.

**Legacy source.** Count definition `PFP@8050c66:operads/domain/prompt_hierarchy/models.py:166` to `:173` (`locked_constraint_count` = |source colours| + |required slot pins| + |equality groups| + |boundary witness slots|); the evaluator compares payload values with `payload["slot_pins"]` from the same payload (`PFP@8050c66:operads/domain/prompt_hierarchy/evaluator.py:92` to `:125`); test `PFP@8050c66:operads/tests/unit/test_pfp_operad_dof_and_qm_antibodies.py:118` (P\_QM\_FULL\_LOCK, count 7 at `:176`, residual 0 at `:230`) and `:348` to `:492` (QM-226 to QM-231 pins, total 45 locked constraints at `:488`).

**Legacy witness (historical).** P\_QM\_FULL\_LOCK has 3 + 2 + 1 + 1 = 7 locked constraints; a full payload leaves residual 0. QM-226 to QM-231 pin F2(0) = 1/2, Michel (ρ, η, ξ, δ) = (3/4, 0, 1, 3/4), GMO 4522 against 4509 MeV with decuplet spacing 146 MeV, and Chern 1 against 0, each supplied in the same payload as its `slot_pins` entry, with `free_parameter_count: 0` asserted. The GMO pin differs by 13 MeV and is an approximate relation with measured masses. The boundary "falsifier witness" slots accept any non-empty value and are not checked to falsify anything.

**Omega tie.** `AGENTS.md:21` (a cost or count names its measure; "named checks passed" is the measure here) and `AGENTS.md:27` (no general claim from a passing check).

### R8. Text-matched Lean witnesses (PFP-10/native-witness-binding-text-match)

**Rule.** A report cites a Lean theorem as checked only if the Lean file was compiled with the pinned toolchain and the theorem's axiom dependencies were read from that run. Extracting the right-hand side of a theorem by regular expression from the source text, and comparing it with a Python value, checks that two texts agree; it is reported as a text match.

**Legacy source.** `PFP@8050c66:operads/infrastructure/prompt_hierarchy/genesis_relational_derivation.py:221` to `:229` (`_extract_lean_theorem_rhs_tuple`, a regex over Lean source), `:236` to `:238` (paths `engine/crates_rs/...` and `lean4/quantum_mechanics/...`); test `PFP@8050c66:operads/tests/unit/test_pfp_operad_dof_and_qm_antibodies.py:836` to `:897` (`code_witness == proof_witness`).

**Legacy witness (checked on the tree at 8050c66).** The bound paths do not exist at the pin: there is no `engine/` directory and the Lean file sits at `ops/lean4/quantum_mechanics/CoupledRelationalProjectors.lean`. `_find_repo_root` (`test_pfp_operad_dof_and_qm_antibodies.py:53` to `:58`) requires a `.agents/` directory, which is absent, so this test module cannot run at the pin.

**Omega tie.** `AGENTS.md:27` ("Report the actual theorem statements and axiom dependencies") and the receipt gate: `scripts/check_primitive_difference.py:1587` (`verify_receipt`) compares a compiled run's theorem names and dependency sets with the committed receipt (`CONTRIBUTING.md:122` to `:132`).

### R9. A check needs a negative control that fails (PFP-43/detector-adequacy-rejects-constant)

**Rule.** A check, detector or gate is reported as adequate for a claim only together with a positive control it accepts and a negative control it rejects, the protected distinctions it separates, and its known blind spots. A detector that accepts everything, or one that rejects everything, cannot meet both controls. Totality (the check always returns) is not adequacy.

**Legacy source.** `PFP@8050c66:lean4/FidelityAdequacy.lean:150` to `:162` (`DetectorAdequacy` structure), `:166` to `:181` (`detector_adequacy_rejects_constant_detectors`), `:195` to `:201` (`constant_pass_detector_not_adequate`).

**Legacy witness (Lean in the legacy repository; not built here).** `detector_adequacy_rejects_constant_detectors`: any `DetectorAdequacy d` certificate excludes both constant Bool detectors. Admissions: the detector is `Case → Bool`, and adequacy is a supplied certificate structure. The PFP-43 verifier notes that `eight_clause_fidelity_does_not_certify_constant_detector` (`:205`) never uses its fidelity hypothesis.

**Omega tie.** The wave 3 acceptance rule for every Lean slice (`research/integration/legacy_2026-11-10/PLAN.md:103`: a `tests/test_<module>_mutations.py` that makes the build fail when a hypothesis is deleted or a fixture literal is flipped), and `CONTRIBUTING.md:24` (CI "checks actual compilable theorem mutations"). The rule extends the same requirement to operational checks and reports: a check without a failing negative control is not reported as a check.

### R10. Checker outage is never refutation (PFP-43/checker-outage-not-refutation)

**Rule.** When a checker is missing, cannot start, times out or malfunctions, the report says "verification unavailable" (or a budget refusal for a timeout). It never records a refutation, a certificate mismatch or a failed claim. A mismatch verdict is reserved for a check that ran to completion and found a defect.

**Legacy source.** `PFP@8050c66:eis/antibodies/ab_checker_outage_is_not_certificate_refutation.json:9` to `:11` (description, negative and positive fixtures: missing binary gives NO\_RULE, timeout gives BUDGET\_EXHAUSTED, CERTIFICATE\_MISMATCH only for completed checks). Recorded occurrence: `PFP@8050c66:_ic/darpa/adversary/self_digestion/witnesses/adversary-native-gate-unavailable-then-native-gates-fail.json:5` to `:11` (a NATIVE\_GATE\_UNAVAILABLE block followed by the outcome NATIVE\_GATES\_NOT\_ALL\_PASS in 3 runs).

**Legacy witness (historical).** In the three recorded runs, a gate that could not execute (an access-denied runtime artifact, or no native host selected) was followed by a "not all native gates pass" outcome, the conflation this rule forbids.

**Omega tie.** `AGENTS.md:20` (performed witnessing stays separate from an operational specification) and `AGENTS.md:27` (report actual results). Omega's tests already report a missing compiler as a skip, not a failure (`tests/test_lean_receipts.py:67`). The spec named `research/integration/legacy_2026-11-09/PLAN.md` as the counterpart; that file contains no outage rule (a search for "outage", "unavailable" and "timeout" in it found nothing), so it is not cited as one.

### R11. An audit is bound to a declared obligation inventory (PFP-43/empty-audit-cannot-pass)

**Rule.** An axiom or theorem audit is checked against a list of expected obligations declared outside the audit file. An audit file with no `#print axioms` line, or with one expected line removed, fails, even when the build and the Lean process exit with code 0. Completeness is never inferred from whatever evidence remains in the submitted file.

**Legacy source.** `PFP@8050c66:eis/antibodies/ab_empty_axiom_audit_cannot_pass.json:5` (text) and `:7` (check: replace the audit file with comments only, then separately remove one expected `#print axioms`; both must fail).

**Legacy witness (historical).** The antibody records the defect (an audit that derived its expected declarations from the audit file itself and accepted an empty selection) and the two mutation fixtures; it gives no run output.

**Omega tie.** Omega's receipt gate already works this way for Lean modules: `scripts/check_primitive_difference.py:1587` to `:1612` (`verify_receipt`) compares `theorems_checked`, the theorem names and their dependency sets with the committed receipt, and refuses a mismatch (`CONTRIBUTING.md:124` to `:127`); the DAG build reads `theorems_checked` per receipt (`scripts/build_dag.py:679`). The rule extends the same binding to every audit that a report cites.

## PFP-10 rows that are cited, not carried

These rows come from the PFP-10#2 slice goal ("record PFP-10 counterparts and overclaims"). They are REFERENCE: no Omega file reconstructs them, and the reporting rules they gave rise to are R6 to R8 above. The relational stage pins are owned by the PFP-07/PFP-11 reconstruction (plan slice for relational S3 and diamond fixtures), so they are not integrated here and are not integrated twice.

| Legacy item | Source at the pin | Omega counterpart | Note |
| --- | --- | --- | --- |
| `PFP-10/dof-lock-count` (definition, python test) | `PFP@8050c66:operads/domain/prompt_hierarchy/models.py:166`; test `operads/tests/unit/test_pfp_operad_dof_and_qm_antibodies.py:118` | none | Count of named checks, read under R7; the test module cannot run at the pin (`.agents/` absent). |
| `PFP-10/native-witness-binding-text-match` (audit) | `PFP@8050c66:operads/tests/unit/test_pfp_operad_dof_and_qm_antibodies.py:836`; `operads/infrastructure/prompt_hierarchy/genesis_relational_derivation.py:221` | none | Text match, read under R8; stale `engine/` and `lean4/quantum_mechanics/` paths. |
| `PFP-10/qm-226-228-231-literal-pins` (claim) | `PFP@8050c66:operads/tests/unit/test_pfp_operad_dof_and_qm_antibodies.py:348` | `IMG-07` (DAG node; nearest only, not checked to restate these pins) | Literals with self-supplied pins, read under R7. |
| `PFP-10/gate-incidence-rank-soundness` (check) | `PFP@8050c66:operads/tests/unit/test_structurebench_exact_and_audit.py:95` (full coverage, ranks 3 = 3), `:105` (novella gates masked: QD rank 2, witness e\_novella) | `atlas/projection_obstruction/projection_obstruction_paper/lean4/po000_l004_observer_visibility.lean:339` (`PO000.ObserverVisibility.Coupled.allGreen_forces_zero`; atlas file, nearest only) | Rank computed by a native host over FFI; the 11x4 incidence matrix is hand-declared. Its masking projector observes only decided gates, which is R6 in matrix form. |
| `PFP-10/rel-stage1-4-pins` (Lean, legacy) | `PFP@8050c66:ops/lean4/quantum_mechanics/CoupledRelationalProjectors.lean:176`, `:199`, `:224`, `:255` | archival copy `research/recovered_sources/external_sources/anomalon/lean4/quantum_mechanics/CoupledRelationalProjectors.lean` (byte-identical to the pin, checked with `cmp`; not integrated) | `rfl`/`decide` on fixed summaries over `MatZ := Nat → Nat → Int`; imports `Std`. |
| `PFP-10/rel-stage7-schur-weyl-pigeonhole` (Lean, legacy) | `PFP@8050c66:ops/lean4/quantum_mechanics/CoupledRelationalProjectors.lean:531` | same archival copy (not integrated) | `rfl` on fixed 27x27 integer matrices with scale-6 Sym/Alt projectors. |

## Changes against the spec and the unit slices

- Target path: the unit slices name `research/integration/legacy_2026-11-09/reporting_rules.md`; the file is written at `research/integration/legacy_2026-11-10/reporting_rules.md`, as the D02 spec and the plan (`PLAN.md:153`) ask.
- R5 (declared-family acceptance) is added from the PFP-07 verifier note; the PFP-07 map had marked it DUPLICATE of `AGENTS.md:21`.
- R2: the spec gives no Omega counterpart for the free-information rule; `dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation.md:59` to `:61` and `:146` are cited as the nearest one.
- R10: the spec's counterpart `research/integration/legacy_2026-11-09/PLAN.md` holds no outage rule and is not cited; `tests/test_lean_receipts.py:67` is cited as the nearest Omega practice.
- R7 and R8 are rules drawn from the PFP-10 overclaims (the map's `errors_or_overclaims` list); the separate file `research/integration/legacy_2026-11-10_pfp/PFP-10_ledger.md` named in the PFP-10#2 slice is not written, and its rows are the table above.
- The unit slice for PFP-43#3 says "in the claim ledger"; `claim_registry.json` is generated by `build_registry.py` and takes no hand-written rows (`PLAN.md`, section 2, Ledgers row), so the three rules are recorded here instead.
