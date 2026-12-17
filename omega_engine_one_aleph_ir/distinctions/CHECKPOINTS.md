# MUSE-IR-004 — Which distinctions must survive? Checkpoints

**Integration repair (PR #1286):** The checkpoint records below are historical author reports, not new verification receipts. CP4 now delegates to CP2; the legacy CP4 receipt was retired. The old staging and toolchain claims remain scoped to the original runs. See `README.md` for replay and remaining gates.

AuthorityEffect: None. Nothing pushed; parent pushes small stacked PRs. Reference merge 06242533 (#1283+#1284). Subsequent change recorded: `omega_engine_one_aleph_ir/` is on main with final-review repair (schema v4, 196 tests 193 pass/3 skip, `test_llr_integration.py`); local staging `~/workspace/aleph_ir` is schema v3 / 194 tests — rebase staging onto main before pushing. Atlas packet: guide located (`omega_engine_applications/omega_codex_apps/codex_search/atlas/README.md`), packet unobtainable in scope (needs checkout + DAG store) — gap recorded, exploratory evidence kept separate.

## Verdict headline
Characterization PROVED (Lean 4.35.0 core-only, axioms [propext, Quot.sound]) and FINITELY CHECKED (fibres, not counts): all-futures = singleton-probe profile = marked partition. Cost minimized = distinctions (coarsest adequate report), explicitly not bits/computation; dictionary representation ≠ storage lower bound. Probe threshold: injectivity iff ≤1 unprobed literal; min fixed named probes max(0,|A|−1).

## Checkpoint 1 — boundary (cp1/)
- Surviving: staging suite 194 OK; strict regression 27/27; reference_sweep script+module identical pass (7,381). Owners prove unmarked characterization; signatures quoted file:line; no marked/P version exists. Lean partitionWord = last-literal, Python = first-occurrence, same relation.
- Failed/stale: GOAL-LLR-APPEND-002 expects combineLLROption_* absent from owners; host_verifier sees only #print axioms lines → REJECTED. Actual owner combineChecked_normalizeColumn (0.8.1.0.7:91); rejects-oob general form unresolved, missing implication stated, no substitution. campaigns.py verified_theorems 7/9 names nonexistent. LLR differential/canonical/compiler/import audits exit 1 from staging (no lake/fm/lean) — fenced.
- Smallest witness: K([7])=K([8]), append 7 separates; P={7}: [8]/[9] indistinguishable, boundary suffix [8] separates. 4-state absorbing fixture ≠ unbounded append.
- Next obligation: restate/bind GOAL-LLR-APPEND-002 to actual owners (owner's call).

## Checkpoint 2 — finite quotient (cp2/)
- Surviving: spec v1 (empty carrier rejected, refusal explicit, samples rejected for coarseness); solver partition refinement, all-pairs shortest witnesses lex tie-break, budget exhaustion explicit exit 3; independent checker (no solver import) verifies digest/coverage/congruence/realizability/coarseness/shortestness/log replay. 654 systems vs brute-force oracle, 7,425 assertions ALL_TESTS_PASSED (re-verified by coordinator). Mutation rejections all pass. Defect found+repaired: 1 vs true readout conflation, canonical-JSON comparison, regression retained.
- Failed: none in scope; scaling quadratic witnesses/log unbounded — next obligation held-out non-author systems + scaling bound.

## Checkpoint 3 — infinite family (cp3/)
- Regression targets all VERIFIED from scratch, fibres compared: 23/282, 63/58 ×3, 121/0 ×3, 121/0; marked=singleton=suffix≤3 both conventions. Held-out pre-registered: P2 REFUTED (predicted 51, actual 50), P5 refined (unprobed append determined given known-alphabet sole-unprobed term, now explicit).
- Proof PROOF.md inspectable; Lean MarkedPartition.lean 20 theorems, coordinator recompiled 4.35.0 exit 0, axioms [propext, Quot.sound] (k_alone [propext]). Open O1 encoding-variant formal equivalence, O2 last-label Lean, O3–O5 in PROOF.md.
- Next obligation: O1/O2 or accept Python-rank encoding as canonical.

## Checkpoint 4 — transfer/attack (cp4/)
- Transfer: length-2 distinguishing word minimal; redundant state merged; occurrence-selection invalid intermediate → REFUSAL, checker transfers only with refusal as outcome (erased-refusal counterexample 031F). Ordered values/source binding/partial selection/joint constraints distinct.
- Attacks all rejected/demoted/witnessed. Frozen 12-statement: name search 6 false promotions; tree matching 7 unresolved-on-REJECT (not correct negatives); typed 11/12, 0 FP. Metrics single-run author-constructed set.
- One-page argument 546 words, declaration names hidden; reader test UNPERFORMED (simulation labelled). run.py deterministic replay byte-identical, P-change invalidation demonstrated (coordinator re-ran).
- Reconciliation: original CP4 was self-contained; integration replaces its solver/checker with CP2 calls. CP4 refusal states are explicit readouts in a total machine, not implicit partial-operation refusals.

## Counts
Obligations: 12 slices. Reused lemmas: 6 owner signatures verified, 0 duplicated. New general lemmas: 20 Lean theorems. Explanation: ONE_PAGE 3,404 B / 546 words; PROOF 10,038 B. Checker: cp2 checker.py 19,851 B/469 LOC; solver 15,856 B/424 LOC. Evidence: receipts 7,206 B + 3,705 B fixtures; cp4 evidence 46,471 B. Replay: cp2 tests ~0.75–10 s (load-dependent), cp3 20 tests 1.7 s, Lean compile ~14 s wall incl. axiom prints.

## Proposed PR stack (parent pushes, merge Jeremy's)
1. `arlo/muse-ir-004-cp1-boundary` — cp1 counterexample + stale-campaign binding report (docs only, no goal/receipt edits).
2. `arlo/muse-ir-004-cp2-quotient` — omega_engine_one_aleph_ir/distinctions/{SPEC,schema,quotient,checker,tests,fixtures} on main schema v4.
3. `arlo/muse-ir-004-cp3-marked` — marked.py + tests + PROOF + MarkedPartition.lean (Discovery or aleph_ir/lean per owner call).
4. `arlo/muse-ir-004-cp4-transfer` — transfer/attacks/one-page/run, after cp4↔cp2 checker reconciliation (single checker shipped).

## Smallest unresolved question
Must REFUSAL vs REFUSAL_UNLAWFUL remain distinct readouts, or may refusal granularity merge without changing lawful-response semantics? (Mathematical core is settled; encoding equivalence O1 is the smallest formal gap.)
