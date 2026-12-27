# Projection Obstruction — canonical receipt (condensed 2026-12-26)

This file replaces 17 overlapping receipt/audit files that previously sat in
this directory (list below). It was built by mechanically extracting, from each
source, every heading, every table row, and every line carrying a count, a
verdict, or a fence (a statement of what is *not* established). The claim-level
record is `CLAIM_LEDGER.tsv` in this directory, which is unchanged. The full
originals remain in git history at base `1e5c008061c16456f41568ebab1686e36ea7f691`.

Kept beside this receipt, and why:

- `CLAIM_LEDGER.tsv` — the claim-level ledger (352-row fidelity audit in `fidelity_audit.tsv`).
- `PROMOTION_POLICY.md` — machine-parsed by `check_crosswalk_reconciliation.py`; not prose.
- `CONTROL_COUNTS.md` — defines the receipt semantics the `controls/*.py` comments cite.
- `AXIOM_AUDIT.txt`, `AXIOM_AUDIT_ABSORB_v4.35.0.txt` — current axiom audits.
- `check_*.py`, `controls/*.py` — the checkers and controls themselves.
- `projection_obstruction_crosswalk.tsv` — input read by `check_crosswalk_reconciliation.py`.

Deleted as byte-identical or superseded, not digested: `AXIOM_AUDIT_ABSORB_v4.33.0.txt`
(byte-identical to the v4.35.0 file, md5 `feb531169de3885ce26d0732fcf81a8e`),
`AXIOM_AUDIT_W6_v4.33.0.txt` (superseded toolchain lane). Deleted as generated
outputs, regenerable by `check_axiom_audit.py`: `AXIOM_AUDIT_C_raw.txt`,
`AXIOM_AUDIT_RECEIPT_C.md`.

## Digest of `ABSORPTION_AUDIT.md` (247 lines, 15692 bytes in source)

# Slice B — Absorption audit + generalizations (PR #1531 head 81b193e2, base stage)
**S** specialization or package of owners · **C** countermodel ·
## Census (pre-existing declarations in the 3 modules + gauge appends)
| Module | Decls | G | O | S | C | R |
|---|---:|---:|---:|---:|---:|---:|
| 0.2.3.1.8.FiberDescentClassifier | 36 | 13 | 7 | 8 | 3 | 5 |
| 0.4.1.13.11.CoveringHigherSynthesis | 19 | 1 | 2 | 11 | 5 | 0 |
| 0.4.2.11.0.ObserverDynamicsSeparation | 37 | 7 | 0 | 11 | 14 | 5 |
| Gauge appends (11.0/12.1/12.2/6.0) | 19 | 5 | 0 | 8 | 3 | 3 |
| **Total audited** | **111** | **26** | **9** | **38** | **25** | **13** |
3 are gauge definitions). Countermodels: 25. Redundant: 13.
decl is the explicit noncommuting-idempotents countermodel.
all-inner selected-composition converse. Observer is a countermodel
fixture module: 14 countermodels, no general theorem before Slice B.
## Per-declaration classification
### 0.2.3.1.8.FiberDescentClassifier (`Aleph.Discovery.FiberDescent` — owner namespace, correct; no alias needed)
- C: `findObstruction_none_not_covering_countermodel`,
### 0.4.1.13.11.CoveringHigherSynthesis (`Aleph.CoveringHigher` — new namespace; owners are mixed `Aleph.Discovery.*` and top-level `CapBoundedElimination`/`FiniteSupportGluing`/`PairwiseGlobalObstruction`/`ContextGraphBoundary`. No alias added: synthesis theorems are packages, aliasing them to owners would misstate the conjunctions. Namespace inconsistency is pre-existing in owners, not created here.)
  `graded_square_fence` (projection `.1`, weaker than owner conjunction).
- C (transferred countermodels, owner-proved): `pairwise_satisfiable_not_joint`,
### 0.4.2.11.0.ObserverDynamicsSeparation (`Aleph.ObserverDynamicsSeparation`, import-free — deliberate isolation, but it re-derives owner content in plain form; no alias possible without adding an import, which Slice B does not do)
### Gauge appends (owner namespaces, correct; no aliases needed)
  four invariance theorems S, `quarterTurn_invariance_not_select` G/C package.
## Adversarial findings (vacuous / hypothesis–conclusion / classical / empty / nonsurjective / restricted quantifiers / stronger-or-weaker than existing)
   only Quot.sound; extraction/joint/search-representative theorems are
   covered variables (restricted quantifier, correctly fenced).
   no minimality. Slice B coverage theorems state the exact price of
   for dynamical adequacy (constant-demand and negation countermodels);
   vs universe-polymorphic fiber law), `graded_square_fence` (`.1` of owner),
   theorem is not vacuous where it matters.
## Slice B generalizations (44 new theorems, 0 new definitions)
### Dynamical fiber descent — `KernelLe P (D ∘ T)` iff `D∘T` constant on P-fibers
Classifier §6 (11): `dyn_kernelLe_iff_fiberConstant` (defeq, fenced as such),
`static_not_dyn_countermodel`, `dyn_not_static_countermodel`,
### Minimal obstruction-removing joint refinement = least informative
`joint_coarsest_not_literal_unique`, `joint_not_globally_least_countermodel`
`joint_static_not_dyn_countermodel` (adjoin `D∘T`, not `D`).
### Restricted search coverage — negative finite search → universal adequacy
`restricted_search_not_covering_countermodel`,
countermodel. It is not claimed necessary for a fixed `(r,d)` — adequacy
## Verification
+77/−0, Observer +143/−0. Axiom audit: all 44 new theorems printed
axiom declarations in staged files (grep clean).
## Residuals / fences
  checks not run — same fence as PR #1531. Do not merge on this alone.
- Observer module remains import-free; its plain-form theorems duplicate
  deprecation-alias pass, not silent deletion.

## Digest of `AXIOM_MANIFEST_REPAIR.md` (93 lines, 4765 bytes in source)

# Axiom manifest repair — PR #1531, Slice B
## Manifest: 151, not 138 (delta named)
Declaration verification is by elaborated environment, not regex: a Lean
program importing the 7 modules enumerates theorem constants by module index
(`env.getModuleIdxFor?`), excluding generated/field theorems (parent name is
itself a declaration: `eq_*`, `injEq`, structure fields). Result: 358
declarations in the 7 modules, 263 theorems, **206 user theorems**
**13 further PR-introduced theorems** not in that union, so a 138 manifest
  `joint_coarsest_not_cost_minimal_countermodel`,
Per-module manifest counts: Classifier 63, Observer 47, CoveringHigher 24,
SignedCoordinateGauge 3. The remaining 55 whole-file theorems are
## Verification (fresh build, no symlink reuse)
output `sorryAx` count 0. `check_axiom_audit.py` was updated accordingly
151/151 reported, missing [], `sorryAx`/non-standard axioms none (0).
Whole-file control (all 206 user theorems, `#check` + `#print axioms`):
## Aggregate `lake build Aleph` — BLOCKED, exact
50 modules absent. 845-job graph; 55 failed targets = 50 missing modules +
(`0.2.3.1.5.FutureFaithfulCompression` → missing
`error: build failed`; **no type errors in any present module**; `sorryAx`
owed and is the merge gate.
## Files

## Digest of `BUILD_RECEIPT_REPAIR.md` (112 lines, 6371 bytes in source)

# Build receipt — Repair A, PR #1531 exact head `a209d5c4`
## Pins (verified this pass, GitHub connector read)
  `3deaf5d7118b78a2363fbbbf427c6af3741238d1`, open, unmerged,
  `Aleph/Discovery/ProjectionObstruction/`, and the 1175-row crosswalk TSV
## Exact-head aggregate build — BLOCKED (no exact tree locally)
pass: **435/485** imports present; **50 modules absent from every local
anywhere else), first missing import #66 `Aleph.«0.2.3.1.6.Diagnostics»`,
`Aleph.Woland.*` (5) families. The 435 present modules are stale-mirror
sources, not established identical to head `a209d5c4`.
tree). 845-job graph; 55 failed jobs = the 50 missing modules + 2 present
missing `0.8.6.0.0.ProposalFidelityCore`; `0.3.6.0.0.HorizonCertificates` →
(55 bad-import errors; the only other error line is `error: build failed`);
`lake build Aleph` on the exact `a209d5c4` tree remains owed and is the
## `pr-fast` diagnosis — pre-existing stale `anomalon` paths, not this PR
logs — the failing step is inferred from workflow source + tree contents at
   blob `766ab90998281943d28d304f06d8210fc745ff99`). The same stale module
3. Second stale path, masked by the route failure: the `fast-gate` job
   route job fails at Select lanes regardless of its outcome. Whether the
   import-boundary check itself passes at `a209d5c4` is **not** established
   here (script not present in the local mirrors; owed on the exact tree).
Conclusion: `pr-fast` red on PR #1531 is base-reproducible — stale workflow
## Owed
   (fetch the 50 missing modules / exact tree first; do not substitute the

## Digest of `CROSSWALK_003_ABSORB.md` (278 lines, 28187 bytes in source)

# CROSSWALK_003_ABSORB — 220 claims vs Aleph/Discovery owners
`owners_local.md` (352 public + 7 private theorems, 8 Discovery modules,
`AbsorbResidue.lean` (this task, 29 theorems). NO GitHub fetching
(429 fence), NO push. Relationship and verification status are
## Census (sums to 220)
| relationship | count |
|---|---:|
| already-absorbed | 13 |
| partial-fragment | 66 |
| duplicate-withdrawn | 26 |
| residue-new | 9 |
| refuted | 5 |
| open-analytic-Term | 26 |
| external | 27 |
| supplied-unfetched | 48 |
| **total** | **220** |
Verification-status census: countermodel=8, countermodel+supplied=4, countermodel-fragment+unchecked=3, fixture=12, kernel=12, kernel+fixture=1, kernel-fragment+supplied=52, supplied=93, unchecked=35.
## Five fidelity-unmapped rows (owners_local §4) — disposition
  listing; bodies unfetched, import surface absent locally. Fenced as
- `B070-08` (070 placement row, not among the 220): statement not
  recoverable from fetched ledgers/raw. Fenced supplied-unfetched;
  missing fidelity mapping — `SixPredicates.model_composition_defect`
  Name/statement check, not a new theorem.
## Rows
| claim id | paper | relationship | verification status | owner module+theorem (where established) |
|---|---|---|---|---|
| C1 | 020 | partial-fragment | kernel-fragment+supplied | GaugeCountermodels.thm1_k2, sepAdd_sym_separable (k=2 Int; real H1-H5 supplied) |
| C2 | 020 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| C3 | 020 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| C4 | 020 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| C5 | 020 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| C6 | 020 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| C7 | 020 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| C8 | 020 | partial-fragment | kernel-fragment+supplied | GaugeCountermodels.thm1_k2, sepAdd_sym_separable (k=2 Int; real H1-H5 supplied) |
| C9 | 020 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.orbit_weight_bridge, prop71_two_edge (two-edge; orbit structure supplied) |
| C10 | 020 | residue-new | kernel | AbsorbResidue.wsumTo_uniform_collapse (general finite carrier; real Thm 3 supplied) |
| C11 | 020 | supplied-unfetched | fixture | ledger fixture; code body unfetched (429), not replayed |
| C12a | 020 | partial-fragment | countermodel+supplied | GaugeCountermodels.maxGauge_*, weightedGauge_*, coupledGauge_* (finite analogues; real witnesses supplied) |
| C12b | 020 | open-analytic-Term | countermodel-fragment+unchecked | GaugeCountermodels.indGauge_* (p outside candidate range; CE5 open) |
| C13 | 020 | open-analytic-Term | unchecked | — (open/interpretive) |
| C14 | 020 | residue-new | kernel | AbsorbResidue.wsumTo_congr_diag; converse refuted: AbsorbResidue.wsumTo_total_not_determine_diag |
| C15 | 020 | residue-new | kernel+fixture | AbsorbResidue.weighted_fixture_13_17 (values realized; ledger example not transcribed) |
| C16 | 020 | residue-new | countermodel | AbsorbResidue.wsumTo_zero_profile_blind (finite fragment; EPK reading supplied) |
| C17 | 020 | open-analytic-Term | unchecked | — (open/interpretive) |
| GS-000 | 020 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| 1 | 030 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.direction_independence_bridge, orbit_weight_bridge (analytic endpoint supplied) |
| 2 | 030 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| 2b | 030 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| 3 | 030 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| 4 | 030 | external | supplied | standard result; not constructed |
| 5 | 030 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.order_reversal (finite form) |
| 6 | 030 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.direction_independence_bridge, orbit_weight_bridge (analytic endpoint supplied) |
| 7 | 030 | external | supplied | standard result; not constructed |
| 8 | 030 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| 9 | 030 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.pyth_rotation_sq, circle_const_bridge (SO(k) bridge supplied) |
| 10 | 030 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.signedPerm_iff, signedPerm_not_select (k=2 Int) |
| 11 | 030 | partial-fragment | countermodel+supplied | MCompatibleGauge.diagCompat_of_mono, spike_diagCompat, spike_not_mono (real converse needs division) |
| 12 | 030 | partial-fragment | countermodel+supplied | MCompatibleGauge.diagCompat_of_mono, spike_diagCompat, spike_not_mono (real converse needs division) |
| 13 | 030 | external | supplied | standard result; not constructed |
| 14 | 030 | open-analytic-Term | unchecked | — (interpretive/conjecture; PCC quotient supplied) |
| 15 | 030 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.trivial_admits_all |
| 16 | 030 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.direction_independence_bridge, orbit_weight_bridge (analytic endpoint supplied) |
| 17 | 030 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.direction_independence_bridge, orbit_weight_bridge (analytic endpoint supplied) |
| 18 | 030 | supplied-unfetched | fixture | ledger fixture; code body unfetched (429), not replayed |
| 19 | 030 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.p1_necessity..p4_necessity (S9b finite witnesses) |
| 20 | 030 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.prop71_two_edge |
| 21 | 030 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.prop71_two_edge (finite form) |
| 22 | 030 | external | supplied | standard result; not constructed |
| 23 | 030 | open-analytic-Term | unchecked | — (interpretive/conjecture; PCC quotient supplied) |
| 24 | 030 | open-analytic-Term | unchecked | — (interpretive/conjecture; PCC quotient supplied) |
| 25 | 030 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| GS-001 | 030 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| C1 | 040 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.pyth_rotation_sq, l1/max_not_rotation_invariant, circle_const_bridge, k1_invariance_vacuous |
| C2 | 040 | external | supplied | imported Term; not constructed |
| C3 | 040 | external | supplied | imported Term; not constructed |
| C4 | 040 | external | supplied | imported Term; not constructed |
| C5 | 040 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.circle_const_bridge (group action supplied) |
| C6 | 040 | external | supplied | imported Term; not constructed |
| C7 | 040 | external | supplied | standard result; not constructed |
| C8 | 040 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| C9 | 040 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.pyth_rotation_sq, l1/max_not_rotation_invariant, circle_const_bridge, k1_invariance_vacuous |
| C10 | 040 | partial-fragment | kernel-fragment+supplied | MCompatibleGauge.thm32_two_edge, thm32_unequal_weights_not_scalar |
| C11 | 040 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| C12 | 040 | external | supplied | standard result; not constructed |
| C13 | 040 | partial-fragment | kernel-fragment+supplied | CertifiedHolonomy.circ_zero_iff_coboundary (triangle; general graph supplied) |
| C14 | 040 | partial-fragment | kernel-fragment+supplied | CertifiedHolonomy.stickiness_value, stickiness_dual_witness (triangle) |
| C15 | 040 | partial-fragment | kernel-fragment+supplied | CertifiedHolonomy.stickiness_value, stickiness_dual_witness (triangle) |
| C16 | 040 | partial-fragment | kernel-fragment+supplied | GaugeCountermodels.triangle_gauge_separation, triangle_l1_lower/attained (sqrt2 priced, I7) |
| C17 | 040 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| C18 | 040 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| C19 | 040 | external | supplied | imported Term; not constructed |
| C20 | 040 | open-analytic-Term | unchecked | — (conjecture/scope) |
| C21 | 040 | external | supplied | imported Term; not constructed |
| C22 | 040 | external | supplied | imported Term; not constructed |
| C23 | 040 | open-analytic-Term | unchecked | — (conjecture/scope) |
| C24 | 040 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| C25 | 040 | duplicate-withdrawn | supplied | withdrawn in ledger; not formalized |
| C26 | 040 | duplicate-withdrawn | supplied | withdrawn in ledger; not formalized |
| C27 | 040 | duplicate-withdrawn | supplied | withdrawn in ledger; not formalized |
| P003-G1 | 040 | duplicate-withdrawn | supplied | duplicate supplementary ID of C9/C10/C12/C16 respectively |
| P003-N1 | 040 | duplicate-withdrawn | supplied | duplicate supplementary ID of C9/C10/C12/C16 respectively |
| P003-D1 | 040 | duplicate-withdrawn | supplied | duplicate supplementary ID of C9/C10/C12/C16 respectively |
| P003-T1 | 040 | duplicate-withdrawn | supplied | duplicate supplementary ID of C9/C10/C12/C16 respectively |
| P003-C1 | 040 | duplicate-withdrawn | supplied | duplicate supplementary ID of C18 / packaging row |
| I1 | 040 | external | supplied | imported Term; not constructed |
| I2 | 040 | external | supplied | imported Term; not constructed |
| I3 | 040 | external | supplied | imported Term; not constructed |
| I4 | 040 | external | supplied | imported Term; not constructed |
| I5 | 040 | external | supplied | imported Term; not constructed |
| I6 | 040 | external | supplied | imported Term; not constructed |
| I7 | 040 | external | supplied | imported Term; not constructed |
| I8 | 040 | external | supplied | imported Term; not constructed |
| GS-002 | 040 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| UTF-8-clean | 040 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| A1 | 050 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| A2 | 050 | external | supplied | imported Term; not constructed |
| A3 | 050 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| A4 | 050 | partial-fragment | kernel-fragment+supplied | GaugeCountermodels.tv_reduction_determines_diag (Helstrom selection supplied) |
| B1 | 050 | external | supplied | standard result; not constructed |
| B2 | 050 | partial-fragment | kernel-fragment+supplied | GaugeCountermodels.triangle_l1_lower, triangle_l1_attained, triangle_gauge_separation |
| B3 | 050 | partial-fragment | kernel-fragment+supplied | GaugeCountermodels.triangle_l1_lower, triangle_l1_attained, triangle_gauge_separation |
| B4 | 050 | partial-fragment | supplied | ledger-named MixedVectorDuality/QuantumTraceDuality (bodies unfetched, 429) |
| B5 | 050 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| C1 | 050 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| C2 | 050 | external | supplied | standard result; not constructed |
| C3 | 050 | partial-fragment | kernel-fragment+supplied | GaugeCountermodels.telescoping_circulation_zero |
| C4 | 050 | partial-fragment | kernel-fragment+supplied | GaugeCountermodels.phiQ_diag_lower, phiQ_diag_attained (diagonal) |
| C5 | 050 | partial-fragment | kernel-fragment+supplied | GaugeCountermodels.phiQ_dual_attains (diagonal) |
| C6 | 050 | partial-fragment | supplied | ledger-named MixedVectorDuality/QuantumTraceDuality (bodies unfetched, 429) |
| C7 | 050 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| C8 | 050 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| C9 | 050 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| D1 | 050 | refuted | countermodel | GaugeCountermodels.halving_monotone, doubled_gauge_distinct_monotone, monotone_scale |
| D2 | 050 | open-analytic-Term | unchecked | — (interpretive/scope fence) |
| D3 | 050 | supplied-unfetched | fixture | ledger fixture; code body unfetched (429), not replayed |
| QM-081-C1 | 050 | refuted | countermodel | GaugeCountermodels.halving_monotone, doubled_gauge_distinct_monotone, monotone_scale |
| QM-081-C2 | 050 | partial-fragment | countermodel+supplied | GaugeCountermodels.halving_monotone |
| QM-081-C3 | 050 | partial-fragment | kernel-fragment+supplied | GaugeCountermodels.tv_reduction_determines_diag (Helstrom selection supplied) |
| QM-081-C4 | 050 | external | supplied | standard result; not constructed |
| QM-081-C5 | 050 | partial-fragment | kernel-fragment+supplied | GaugeCountermodels.stochastic_l1_contraction_scaled |
| QM-081-C6 | 050 | external | supplied | standard result; not constructed |
| QM-082-C1 | 050 | residue-new | kernel | AbsorbResidue.stochastic_comp_column_sums, stochastic_comp_nonneg, stochastic_identity_comp (2x2 scaled; general finite supplied) |
| QM-082-C2 | 050 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| QM-082-C3 | 050 | open-analytic-Term | unchecked | — (interpretive/scope fence) |
| ENC-0246 | 050 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| ENC-0247 | 050 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| ENC-1055 | 050 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| ENC-1127 | 050 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| GS-003 | 050 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| OB-E19-2 | 050 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| OB-E19-5 | 050 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| OB-E19-6 | 050 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| OB-E19-7 | 050 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| OB-E19-8 | 050 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| PKT-20260722-RES-EPOCH19 | 050 | duplicate-withdrawn | unchecked | packaging-sync registration; not a claim |
| C01 | 110 | already-absorbed | supplied | ledger-named Aleph owners (O_blocks_factors, exists_descent_iff_fiber_law, projected_comp, quarterTurn_*, stopBit_blocked); example-file bodies unfetched (429), not rechecked here |
| C02 | 110 | partial-fragment | supplied | directed_not_obstruction_relation (read per ledger, not applied) |
| C03 | 110 | partial-fragment | supplied | ledger-named realized_fiber_decode_iff / adequate_iff_quotient / induced_unique_on_image (read, not applied) |
| C04 | 110 | already-absorbed | supplied | ledger-named Aleph owners (O_blocks_factors, exists_descent_iff_fiber_law, projected_comp, quarterTurn_*, stopBit_blocked); example-file bodies unfetched (429), not rechecked here |
| C05 | 110 | already-absorbed | supplied | ledger-named Aleph owners (O_blocks_factors, exists_descent_iff_fiber_law, projected_comp, quarterTurn_*, stopBit_blocked); example-file bodies unfetched (429), not rechecked here |
| C06 | 110 | partial-fragment | supplied | ledger-named realized_fiber_decode_iff / adequate_iff_quotient / induced_unique_on_image (read, not applied) |
| C07 | 110 | already-absorbed | supplied | ledger-named Aleph owners (O_blocks_factors, exists_descent_iff_fiber_law, projected_comp, quarterTurn_*, stopBit_blocked); example-file bodies unfetched (429), not rechecked here |
| C08 | 110 | already-absorbed | supplied | ledger-named Aleph owners (O_blocks_factors, exists_descent_iff_fiber_law, projected_comp, quarterTurn_*, stopBit_blocked); example-file bodies unfetched (429), not rechecked here |
| C09 | 110 | residue-new | kernel | AbsorbResidue.fiber_law_of_selected_comp_all_inner, selected_comp_all_inner_factors |
| C10 | 110 | residue-new | countermodel | AbsorbResidue.selected_comp_single_inner_not_enough (T(a,b)=(b,b)) |
| C11 | 110 | refuted | countermodel | FiberDescent.descent_unique_empty_unit / sufficient_not_constant_within_answer_classes |
| C12 | 110 | partial-fragment | kernel-fragment+supplied | FiberDescent.descent_unique_iff (ledger: read, boundaries replayed) |
| C13 | 110 | partial-fragment | kernel-fragment+supplied | FiberDescent.descent_unique_iff (ledger: read, boundaries replayed) |
| C14 | 110 | partial-fragment | supplied | ledger-named realized_fiber_decode_iff / adequate_iff_quotient / induced_unique_on_image (read, not applied) |
| C15 | 110 | supplied-unfetched | fixture | ledger fixture; code body unfetched (429), not replayed |
| C16 | 110 | already-absorbed | supplied | ledger-named Aleph owners (O_blocks_factors, exists_descent_iff_fiber_law, projected_comp, quarterTurn_*, stopBit_blocked); example-file bodies unfetched (429), not rechecked here |
| C17 | 110 | partial-fragment | kernel-fragment+supplied | SixPredicates.observationalZero_* (six-predicate carrier) |
| C18 | 110 | partial-fragment | kernel-fragment+supplied | SixPredicates.observationalZero_* (six-predicate carrier) |
| C19 | 110 | partial-fragment | fixture | controls_six.py exhaustive 256 maps x 4 sections (local, supplied count) |
| C20 | 110 | partial-fragment | fixture | controls_six.py exhaustive 256 maps x 4 sections (local, supplied count) |
| C21 | 110 | supplied-unfetched | fixture | ledger fixture; code body unfetched (429), not replayed |
| C22 | 110 | partial-fragment | kernel-fragment+supplied | CertifiedHolonomy.null_line_self_orthogonal, null_line_not_split, splitting_control (integer form) |
| C23 | 110 | supplied-unfetched | fixture | ledger fixture; code body unfetched (429), not replayed |
| C24 | 110 | open-analytic-Term | unchecked | — (open) |
| C25 | 110 | supplied-unfetched | supplied | historical receipt; not rerun |
| C26 | 110 | supplied-unfetched | fixture | ledger fixture; code body unfetched (429), not replayed |
| C27 | 110 | already-absorbed | supplied | ledger-named Aleph owners (O_blocks_factors, exists_descent_iff_fiber_law, projected_comp, quarterTurn_*, stopBit_blocked); example-file bodies unfetched (429), not rechecked here |
| C28 | 110 | refuted | countermodel | FiberDescent.descent_unique_empty_unit / sufficient_not_constant_within_answer_classes |
| C29 | 110 | partial-fragment | kernel-fragment+supplied | FiberDescent.sufficient_iff_refines, minimally_sufficient_iff_kernel_eq |
| C30 | 110 | partial-fragment | kernel-fragment+supplied | FiberWidth.machine_injective_report_fin_width_ge_four, FiberDescent.stop_bit_obstruction |
| C31 | 110 | supplied-unfetched | fixture | ledger fixture; code body unfetched (429), not replayed |
| C32 | 110 | open-analytic-Term | unchecked | — (open) |
| C33 | 110 | supplied-unfetched | fixture | ledger fixture; code body unfetched (429), not replayed |
| C34 | 110 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| C35 | 110 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| C36 | 110 | supplied-unfetched | supplied | historical receipt; not rerun |
| C37 | 110 | open-analytic-Term | unchecked | — (open) |
| C38 | 110 | open-analytic-Term | unchecked | — (open) |
| C39 | 110 | refuted | unchecked | statement mismatch read in ledger; no owner claimed |
| PO001-C01 | 060 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| PO001-C02 | 060 | partial-fragment | kernel-fragment+supplied | CoveringDescent.diamond_path_independence (scalar; Banach presheaf supplied) |
| PO001-C03 | 060 | partial-fragment | kernel-fragment+supplied | CoveringDescent.diamond_path_independence (scalar; Banach presheaf supplied) |
| PO001-C04 | 060 | external | supplied | standard result; not constructed |
| PO001-C05 | 060 | already-absorbed | kernel | CoveringDescent.curvature (scalar Def 3.1) |
| PO001-C06 | 060 | already-absorbed | kernel | CoveringDescent.d1_d0_eq_curvature, flat_iff_d1_d0_zero, scalar_diamond_curvature, d2_curvature_boundary, delta2_curvature_zero (scalar full-strength, B060-02) |
| PO001-C07 | 060 | already-absorbed | kernel | CoveringDescent.d1_d0_eq_curvature, flat_iff_d1_d0_zero, scalar_diamond_curvature, d2_curvature_boundary, delta2_curvature_zero (scalar full-strength, B060-02) |
| PO001-C08 | 060 | already-absorbed | kernel | CoveringDescent.d1_d0_eq_curvature, flat_iff_d1_d0_zero, scalar_diamond_curvature, d2_curvature_boundary, delta2_curvature_zero (scalar full-strength, B060-02) |
| PO001-C09 | 060 | already-absorbed | kernel | CoveringDescent.d1_d0_eq_curvature, flat_iff_d1_d0_zero, scalar_diamond_curvature, d2_curvature_boundary, delta2_curvature_zero (scalar full-strength, B060-02) |
| PO001-C10 | 060 | partial-fragment | kernel-fragment+supplied | FiberDescent.factors_iff_fiberConstant (payload factor owned; curvature failure supplied) |
| PO001-C11 | 060 | already-absorbed | kernel | CoveringDescent.d1_d0_eq_curvature, flat_iff_d1_d0_zero, scalar_diamond_curvature, d2_curvature_boundary, delta2_curvature_zero (scalar full-strength, B060-02) |
| PO001-C12 | 060 | partial-fragment | countermodel | CoveringDescent.delta2_delta1_residual_six (generic H2 not established) |
| PO001-C13 | 060 | open-analytic-Term | unchecked | — (interpretive/scope/open H2) |
| PO001-C14 | 060 | open-analytic-Term | unchecked | — (interpretive/scope/open H2) |
| PO001-C15 | 060 | open-analytic-Term | unchecked | — (interpretive/scope/open H2) |
| PO001-C16 | 060 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| PO001-C17 | 060 | residue-new | kernel | AbsorbResidue.four_term_curvature_identity; sign mutant refuted: AbsorbResidue.four_term_sign_mutant_fails (operator form supplied) |
| PO001-C18 | 060 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| PO001-C19 | 060 | partial-fragment | kernel-fragment+supplied | CoveringDescent.normal_form_curvature, gauge_flat_iff, diamond_no_flat_extension |
| PO001-C20 | 060 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| PO001-C21 | 060 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| PO001-C22 | 060 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| PO001-C23 | 060 | partial-fragment | kernel-fragment+supplied | CoveringDescent.delta2_curvature_zero (face-poset instantiation supplied) |
| PO001-C24 | 060 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| PO001-C25 | 060 | residue-new | kernel | AbsorbResidue.sqrt2_enclosure_lower/upper_scaled, sqrt2_enclosure_width_and_sharpness (real sqrt priced) |
| PO001-C26 | 060 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| PO001-C27 | 060 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| PO034-C1 | 070 | partial-fragment | kernel-fragment+supplied | CertifiedHolonomy.proj_idempotent, proj_marginal_a/b (diagonal; manifold reading supplied) |
| PO034-C1-NS | 070 | open-analytic-Term | unchecked | — (bridge, no status) |
| PO034-C2 | 070 | partial-fragment | kernel-fragment+supplied | HigherCellOnset.q_idempotent, p_q_zero, r_idempotent, proper_support_annihilated |
| PO034-C3 | 070 | partial-fragment | kernel-fragment+supplied | CertifiedHolonomy.c6_edge_bound_halved (halving arithmetic analogue; analytic bound supplied) |
| PO034-C3a | 070 | open-analytic-Term | supplied | — (analytic refinements; no finite fragment discharged) |
| PO034-C3b | 070 | open-analytic-Term | supplied | — (analytic refinements; no finite fragment discharged) |
| PO034-C3c | 070 | open-analytic-Term | supplied | — (analytic refinements; no finite fragment discharged) |
| PO034-C3d | 070 | open-analytic-Term | supplied | — (analytic refinements; no finite fragment discharged) |
| PO034-C3e | 070 | open-analytic-Term | supplied | — (analytic refinements; no finite fragment discharged) |
| PO034-C3f | 070 | open-analytic-Term | supplied | — (analytic refinements; no finite fragment discharged) |
| PO034-C4 | 070 | partial-fragment | countermodel | CertifiedHolonomy.c3_not_best, c3_sign_witness (diagonal) |
| PO034-C5 | 070 | partial-fragment | kernel-fragment+supplied | HigherCellOnset.hodge_hollow_scaled, hodge_components_unique (triangle; standard theorem external) |
| PO034-C6 | 070 | partial-fragment | kernel-fragment+supplied | HigherCellOnset.graded_square, semigroup_coeff_tangent (analytic part supplied) |
| PO034-C7 | 070 | supplied-unfetched | supplied | definition/declared Term; no Aleph owner established locally |
| PO034-C8 | 070 | supplied-unfetched | supplied | prose claim; manuscript/Lean body unfetched (429) |
| PO033-C1 | 080 | partial-fragment | kernel-fragment+supplied | CertifiedHolonomy.c1_finite_sum_bound (finite-sum core; CPTP/integral supplied) |
| PO033-C2 | 080 | partial-fragment | kernel-fragment+supplied | CertifiedHolonomy.proj_marginal_a/b, proj_idempotent, proj_kernel_iff (diagonal) |
| PO033-C3 | 080 | partial-fragment | kernel-fragment+supplied | CertifiedHolonomy.c3_residual, c3_not_best, c3_sign_witness, identity_pairing_traceless |
| PO033-C4 | 080 | open-analytic-Term | countermodel-fragment+unchecked | CertifiedHolonomy.c4_sampled_estimate_not_bound (heuristic uncertified) |
| PO033-C5 | 080 | partial-fragment | kernel-fragment+supplied | CertifiedHolonomy.c5_one_step_rate, c5_observable_cancellation |
| PO033-C6 | 080 | partial-fragment | kernel-fragment+supplied | CertifiedHolonomy.c6_edge_bound_halved, c6_matching_fixtures (Pinsker/matching supplied) |
| PO033-C4-LR | 080 | open-analytic-Term | countermodel-fragment+unchecked | CertifiedHolonomy.c4_sampled_estimate_not_bound (heuristic uncertified) |
| (no id) supplied-budget arithmetic | 070 | supplied-unfetched | fixture | ledger fixture; code body unfetched (429), not replayed |
| (20 theorems, no claim ids) | 070 | supplied-unfetched | supplied | ledger-claimed kernel; body unfetched (429) |
## Fences
  recomputed. Named paper-local Lean theorems are pointers.
  PR #1288 delta; current-main state beyond that is not established.
- `already-absorbed` for 110 kernel rows rests on the fetched 110

## Digest of `CROSSWALK_AUDIT_COMPLETE.md` (132 lines, 8076 bytes in source)

# Slice A — build authority + crosswalk audit (PR #1531, head `81b193e2`)
modules + 1175-row crosswalk). Head `81b193e2` is as supplied by the parent;
## 1. Complete-Aleph build attempt — BLOCKED (no exact-head mirror)
(`missing_modules.txt`), first missing import #66
hashes (stale-mirror conflicts, listed in `build_provenance.json`), so even
the 435 present are not established identical to head `81b193e2`.
Every failure is a missing-import cascade from the 50 absent modules
→ missing `0.8.6.0.0.ProposalFidelityCore`; `0.3.6.0.0.HorizonCertificates`
is assembled-closure evidence only, on stale-mirror sources for 428/485
`lake build Aleph` on the exact PR tree remains owed, together with address
## 2. Crosswalk audit (every row, scripted)
1175 rows, CRLF preserved), per-row `crosswalk_audit.tsv`, `audit_summary.json`.
Relation classification is syntactic (row text + disposition), not a semantic
statement-diff; `equivalence-claimed` means the row asserts a named decl in a
resolvable module with no missing hypotheses — equivalence was not re-proved.
| Check | Result |
|---|---|
| Unique source identity `(source_path, claim_id)` | 1175/1175 unique; `claim_id` alone non-unique on 80 rows (C1… across papers); `source_declaration` absent on 173 rows (paper-claim rows; identity rests on claim_id) |
| Source exists in a local mirror | 1168/1175; 7 rows cite `080…/033_certified_adaptive_quantum_dynamics_claim_ledger.md`, absent locally (mirror holds `claim_ledger.md`); path left unchanged, flagged unfetched |
| Canonical module resolvable to a local file | 358 resolvable, 4 partially, 39 unresolvable, 296 candidate, 328 candidate/TBD, 36 split-candidates, 39 imported-owners-vague, 58 empty, 11 packaging, 6 infrastructure |
| Canonical declaration named | 275/1175 (900 rows name no destination declaration) |
| Named decl found in a local copy of resolved module | all but 4 rows (predecessor/unfetched names: `order_reversal` ×2 rows, `signedPerm_iff/signedPerm_not_select`, `p4_necessity`) |
| Relation class | equivalence-claimed 10 · specialization 281 · specialization-conditional 108 · conditional 109 · thematic 210 · countermodel 13 · unresolved 211 · none-fence 233 |
| Unfetched/429/predecessor markers | 248 rows; after corrections, 0 rows claim a verified owner on an unfetched/unresolved destination |
| Remaining obligation present | 1175/1175 after filling 28 empty |
Headline: only **10/1175** rows support even an equivalence *claim* to a
resolvable canonical owner; 389 rows are finite specializations
(301/308 name no canonical declaration) — the corrected TSV keeps that
fence in-row; it is not promotion.
## 3. Zero-promotions vs inherited PROMOTED — resolved: 26, neither 0 nor 28
modules are imported by staged `Aleph.lean`, and 26 rows name 42 declarations
rows). Inherited 28 overcounts by 2, both corrected:
  registration row, empty canonical declaration (content is the W3-* rows).
Gauge-owner appends (16 theorems in 11.0/12.1/12.2/6.0) carry **no** PROMOTED
rows — paper rows pointing at them stay CONDITIONAL/EXISTING_OWNER — so
row-count promotions (26) ≠ promoted theorems (42 named + 16 gauge appends).
Stale PROMOTED obligations ("Aleph.lean import registration", empty,
## 4. Other corrections (125 rows changed, downgrades/fences only)
- Systematic typo `0.4.1.13.13.X`→`0.4.1.13.X` in 12 OWNER rows (Wave 6's
- 58 empty canonical modules / 67 empty canonical declarations / 10 empty
  receipts made explicit fences; 28 empty obligations filled by disposition;
  decl-missing fence appended on the 4 predecessor-name rows.
- Corrected counts: DISCHARGED 308 · CONDITIONAL 281 · INVALID 233 ·
  BLOCKED 130 · OPEN 81 · EXISTING_OWNER 62 · DUPLICATE 41 · PROMOTED 26 ·
  COUNTERMODEL 13. Verified: PROVED 439 · CHECKED 171 · ASSUMED 109 ·
## 5. Remaining obligations (exact)
1. `lake build Aleph` exit 0 on the exact `81b193e2` tree (50 modules missing
   113 predecessor BLOCKED rows and 4 predecessor-name rows only after that.
3. Confirm canonical owners for 660 candidate/TBD + 36 split rows and name
   destination declarations for 900 rows before any transfer/retirement;
4. Verify the 080 ledger path (7 rows) at exact head.
5. Equivalence statement-diffs for the 10 equivalence-claimed rows.
## Files
- `assemble_and_build.py`, `build_provenance.json`, `missing_modules.txt`,

## Digest of `CROSSWALK_RECONCILIATION_REPAIR.md` (187 lines, 11463 bytes in source)

# Crosswalk reconciliation — Repair A, PR #1531 exact head `a209d5c4`
merge, no deletions. Every change in this repair is a downgrade or a fence;
(fail-closed; negative controls in §6). The authoritative definition of
rows**, neither 0 nor 28); the checker parses its machine-readable
identity block rather than hard-coding the count. Input TSV:
`fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv`, 1175 rows,
correspondence claim is never promoted by the shape of its row.
## 1. The 151-row excess: 1175 = 217 + 807 + 151, disjoint and exhaustive
1175 rows" sums to 1024 and does not account for 151 rows. The rows
| Category | Rows | Definition |
|---|---:|---|
| Atlas paper claims | 217 | `source_path` under `atlas/papers/003_projection_obstruction/` (020:19 · 030:27 · 040:42 · 050:41 · 060:27 · 070:15 · 080:7 · 110:39) |
| Current Discovery declarations | 807 | `original_status = Discovery declaration at 3deaf5d7` (13 Discovery modules; DISCHARGED 301 · INVALID 226 · CONDITIONAL 164 · OPEN 65 · EXISTING_OWNER 27 · DUPLICATE 18 · COUNTERMODEL 6) |
| **Extra** | **151** | neither of the above |
| — Predecessor / module-registration | 113 | `source_paper = Discovery`: 109 `kernel-checked predecessor (2026-12-13 receipt)` rows (GaugeCountermodels 77 + MCompatibleGauge 32, current bodies unfetched after the 429 fence) + 4 `present per master prompt` module-registration rows (GaugeLedgerStatements / GaugeLedgerProofs / ProvedGaugeClaims / Undischarged, 1 each). All 113 are BLOCKED/BLOCKED. |
| — Owner / new-theorem | 38 | W3 CoveringHigherSynthesis 20 (19 PROMOTED + 1 INVALID registration) · W1 FiberDescentClassifier 4 (3 PROMOTED + 1 EXISTING_OWNER) · W4 ObserverDynamicsSeparation 3 PROMOTED · canonical owners `0.4.1.13.0–13.10` 11 EXISTING_OWNER. These are the same 38 rows tabulated in the snippets' secondary tables (060: 31, 110: 4, 050: 3). |
217 + 807 + 151 = 1175; 113 + 38 = 151. No row is double-counted and none
is unaccounted. The 151 are not additional paper claims and not additional
current-Discovery declarations: 113 are predecessor mass held BLOCKED
pending a declaration-diff against the unfetched `0.4.1.11.3/11.4` and
GaugeLedger bodies, and 38 are the owner/new-theorem rows the waves added.
decls + 113 predecessor (BLOCKED) + 38 owner/new-theorem rows = 1175-row
Totals after repair (unchanged from the corrected TSV; this repair changed
BLOCKED 130 · OPEN 81 · EXISTING_OWNER 62 · DUPLICATE 41 · PROMOTED 26 ·
COUNTERMODEL 13. Verified: PROVED 439 · BLOCKED 360 · CHECKED 171 ·
## 2. PROMOTED: 26, neither 0 nor 28; C09 included
rows it enumerates govern and this text is corrected.
Both are wrong against the staged tree. Recomputed: **26 PROMOTED rows**,
naming 42 declarations, every one verified present by the audit script in
  in `0.2.3.1.8.FiberDescentClassifier` — the only PROMOTED atlas row.
- W1-01/02/03 → FiberDescentClassifier (3 rows). With C09, 4 classifier rows.
- W3-* → `0.4.1.13.11.CoveringHigherSynthesis` (19 rows).
  (3 bundled rows naming 8+5+6 = 19 declarations).
Inherited 28 overcounted by exactly 2, both already corrected in the TSV
(module-registration row, no declaration → INVALID/BLOCKED; its content is
the 19 W3 rows) and `QM-082-C1` (destination is Discovery `AbsorbResidue`,
gauge-owner appended theorems carry no PROMOTED rows. Row-count promotions
(26) ≠ promoted declarations (42) ≠ new theorems; do not conflate.
## 3. Unfetched destinations: 0 verified-owner claims
Definitions matter, so both counts are stated. Rows carrying an
unfetched/429/predecessor marker anywhere in canonical module, declaration
or receipt: **248** (BLOCKED 120 · CONDITIONAL 84 · DUPLICATE 20 · OPEN 8 ·
EXISTING_OWNER 6 · INVALID 4 · COUNTERMODEL 3 · PROMOTED 3) — most of those
markers are receipt fences ("re-verify at HEAD, 429 fence") on rows whose
destination is in fact local; e.g. the 3 PROMOTED W4 rows and 6
EXISTING_OWNER rows name fetched canonical modules. Rows whose
module or declaration fields: **19** (CONDITIONAL/ASSUMED 9 ·
OPEN/CONJECTURE 1). Verified-owner claims (PROMOTED / EXISTING_OWNER /
DISCHARGED) among those 19: **0**. The 2 CONDITIONAL/CHECKED rows
(030 claim 5, 040 C3) name a predecessor declaration alongside the fetched
verified-owner, and the fence is in-row. The 113 predecessor rows are all
unfetched mass stays fenced until the `0.4.1.11.3/11.4` and GaugeLedger
bodies are fetched and declaration-diffed at the exact head.
## 4. Snippet fixes staged (downgrades only, 6 files)
pre-repair stage fails with 12 failures on 8 rows (negative control);
after the staged fixes it passes (255 snippet rows checked = 217 atlas +
38 owner/new, 0 failures). Downgrades propagated to table row, counts line
| Snippet | Row | Was | Now (= TSV) |
|---|---|---|---|
| 030 | 5 | PROVED/EXISTING_OWNER | CHECKED/CONDITIONAL |
| 030 | 15 | PROVED/EXISTING_OWNER, exact, verified_ref unfetched | BLOCKED/BLOCKED, thematic, ref moved to candidate |
| 040 | C3 | PROVED/EXISTING_OWNER | CHECKED/CONDITIONAL |
| 050 | D3 | CHECKED/BLOCKED, specialization, verified_ref unfetched | BLOCKED/BLOCKED, thematic, ref moved to candidate |
| 050 | QM-082-C1 | CHECKED/PROMOTED | CHECKED/CONDITIONAL |
| 060 | OWNER-13.11 | PROVED/PROMOTED | BLOCKED/INVALID, registration fence |
| 070 | PO034-C7 | PROVED/INVALID, specialization | BLOCKED/INVALID, thematic, ref moved to candidate |
| 110 | C25 | CHECKED/BLOCKED | BLOCKED/BLOCKED |
path typo in all 12 OWNER rows (060); W1-04's declaration home
`81b193e2` → `a209d5c4` in the 6 touched snippets and in 43 TSV rows
unverified fences those rows carry remain true at `a209d5c4`).
PROMOTED=26 policy line with the snippet's own promoted-row count
sum 26), and contain no stale `81b193e2` pin. No snippet table row was
Still not in this stage, stale on the PR and owed by whoever owns the
`81b193e2` pin. Per `PROMOTION_POLICY.md` those texts are superseded on
## 5. Remaining obligations
   bodies at exact head; declaration-diff the 113 predecessor rows and the
   19 destination-unfetched rows before any status change.
   declarations before any transfer/retirement; 301 DISCHARGED fragments
## 6. Repair 2: checker uniqueness (duplicate/missing identities)
key silently overwrote) and accepted a bare snippet row count of 255.
That combination is unsound: duplicating snippet row 110 `C01` over
`C02` preserves the count, and the old checker exits 0 on that fixture
  `(source_path, claim_id)` over all 1175 rows (duplicates named with
  counts, never overwritten);
  and per-header pin/policy/count checks (§4).
with the offending identity named): duplicate-plus-missing snippet row
with count preserved; missing snippet row; duplicate TSV row appended;
duplicate TSV row replacing another row (count preserved); policy
identity removed; extra `PROMOTED` row in the TSV; stale `81b193e2`
header pin; wrong per-snippet PROMOTED header count; missing 080
snippet identities, 26/26 promoted identities, 42 promoted declarations

## Digest of `FINAL_CENSUS_C.md` (112 lines, 7680 bytes in source)

# Final census — Slice C, PO→Aleph (PR #1531)
## Pins and build
  axiom audit 93/93 theorems, sorryAx 0, standard axioms only
  in this directory. Negative control: unknown declaration in manifest → exit 1.
## Status vocabulary (precise)
PROVED = kernel-checked Lean statement, exactly as scoped in the declaration (a finite
not a general theorem. ASSUMED = imported/analytic Term or supplied premise, not Lean-proved.
CONJECTURE = open statement, no proof claimed. REFUTED = false as stated, by kernel-checked
countermodel or withdrawn ledger row. BLOCKED = verification could not be completed
(fetch 429 fence, unfetched body, no aggregate mirror) — not a mathematical verdict.
Crosswalk (1175 rows): PROVED 444 · CHECKED 171 · ASSUMED 109 · CONJECTURE 89 ·
REFUTED 7 · BLOCKED 355. BLOCKED 355 is mostly fence mass (226 INVALID-fence current-Discovery
rows + 113 predecessor rows + 16 paper rows), not 355 open theorems.
Dispositions: DISCHARGED 308 · CONDITIONAL 278 · INVALID 232 · BLOCKED 129 · OPEN 81 ·
EXISTING_OWNER 65 · DUPLICATE 41 · PROMOTED 28 · COUNTERMODEL 13.
## Paper–Lean correspondences (217 paper claims, 8 families)
| Correspondence | Count | Meaning |
|---|---:|---|
| exact | 19 | verified ref states the paper claim as stated |
| specialization | 62 | verified finite/restricted/diagonal/scalar fragment or extra-hypothesis form; broader paper statement not proved |
| conditional | 56 | ASSUMED claim, candidate ref modulo listed missing hypotheses/Terms |
| thematic | 80 | CONJECTURE/BLOCKED/REFUTED-without-countermodel/no candidate |
81 verified refs = 76 PROVED/CHECKED with a declaration (77 PROVED/CHECKED paper rows minus
110-C25, a CHECKED absence with no declaration) + 5 REFUTED rows with kernel-checked
countermodels. By ref kind: canonical Lean 44 · canonical-but-body-unfetched (429 fence) 3 ·
080 0/2/3/2 (7) · 110 14/12/0/13 (39). The 38 owner/new-theorem rows from the base snippets
not counted as paper claims. Each snippet ends with its unresolved obligations in priority
## Genuinely new / transferred / duplicates
  `0.4.1.13.11.CoveringHigherSynthesis`, `0.4.2.11.0.ObserverDynamicsSeparation`; 77 theorems)
  + 16 appended theorems in 4 gauge owners (`0.4.1.11.0/12.1/12.2/6.0`, append-only) +
  3 `Aleph.lean` imports (482→485). PROMOTED crosswalk rows: 28.
- Transferred: **0 declarations moved or deleted.** 301 DISCHARGED current-Discovery finite
  local deletion in the same commit; deletion is Jeremy's call). EXISTING_OWNER rows: 65.
- Duplicates eliminated: **0 from the codebase**; 41 DUPLICATE rows identified
  (18 current Discovery, 23 paper), and 39 duplicate crosswalk rows were folded in the
  Wave-6 merge (1214→1175, folds recorded in-row). No shim/forwarding layer staged.
## Unresolved Discovery
Current Discovery: 807 declarations, all dispositioned, 0 deleted.
Verified: PROVED 351 · CHECKED 149 · ASSUMED 16 · CONJECTURE 65 · BLOCKED 226 (INVALID fences).
Disposition: DISCHARGED 301 (transfer pending) · CONDITIONAL 164 · INVALID 226 · OPEN 65 ·
EXISTING_OWNER 27 · DUPLICATE 18 · COUNTERMODEL 6.
OPEN 65 = FocLaterClaims 48 · GaugeLedgerStatements 14 · Foc001Claims 2 · CoveringClaimGaps 1
(e.g. `po001_c15_open`: "Promoting curvature to a generic H2 class requires a flat-complex
hypothesis or a curved-cohomology construction and a s[uitable gauge rectification]" — fence,
not proof). Plus 113 predecessor GaugeCountermodels/MCompatibleGauge rows, BLOCKED pending
declaration-diff against `0.4.1.11.3/11.4` bodies.
## Top remaining obligations (exact statements)
2. PO001-C15 (060, CONJECTURE/OPEN): "Open H2 promotion" — missing flat-complex hypothesis or
3. 65 OPEN Discovery rows (above) + 16 OPEN paper rows, incl. 020-C12b "CE5 p-power 0<p<1
   filtering" (HEURISTIC_UNCERTIFIED), 110-C32/C37/C38. Discharge or refute; fences are not proofs.
5. Declaration-diff the 113 predecessor rows vs `0.4.1.11.3/11.4`; re-verify the 25
   Discovery/predecessor and 3 unfetched-body paper refs at HEAD (429 fences).
   040 has 0 exact and 22 thematic rows — the analytic core is ASSUMED, not proved.
    `13.10` trivial rows; rewire Discovery `M2`/`curv`/`iabsC` to canonical owners.

## Digest of `HASH_RECEIPT_REPAIR2.md` (67 lines, 5300 bytes in source)

# Hash receipt — Repair 2, Slice A (PR #1531)
aggregate `lake build Aleph` passes (BLOCKED; see
## Slice A files (changed or newly staged, plus the unchanged TSV)
| Path | Lines | sha256 |
|---|---:|---|
| `fm/lean/Aleph/Discovery/ProjectionObstruction/PROMOTION_POLICY.md` | 134 | `76d2b358bcd71f52aa761d06fc330055449f75c393f38fe3732db3c4ded6d406` |
| `fm/lean/Aleph/Discovery/ProjectionObstruction/check_crosswalk_reconciliation.py` | 369 | `660c5dbc56f6b21c334d8e5f6865a282befd98cf554e76b946c10fc88560d8fb` |
| `fm/lean/Aleph/Discovery/ProjectionObstruction/CROSSWALK_RECONCILIATION_REPAIR.md` | 187 | `17d380d60e80a9ea04b4477f63427ff69326436221240d73965e44ba89a8adba` |
| `atlas/papers/003_projection_obstruction/020_coordinate_wise_additivity/paper_claim_ledger.canonical_refs.md` | 53 | `8958e4a3d43fba2136c02f2a8fb7c014b4cee393d2ce68d3cb7d7e3939089740` |
| `atlas/papers/003_projection_obstruction/030_m_compatible_gauge_classification/paper_claim_ledger.canonical_refs.md` | 71 | `c9552e617cd68b5a78ceaf0a362b1902c5a91c86e6890332f8a1be3dad93872e` |
| `atlas/papers/003_projection_obstruction/040_so_k_invariant_gauge_classification/paper_claim_ledger.canonical_refs.md` | 101 | `51407eb3e13acd7c0f347405163f2c710777d40e435b51fe26e6511991319c91` |
| `atlas/papers/003_projection_obstruction/050_vector_and_quantum_observer_geometries/paper_claim_ledger.canonical_refs.md` | 106 | `0089e7bca98cb102e9d65d1bca008e9ac635b04fe1b568a0a2f56865ade40e43` |
| `atlas/papers/003_projection_obstruction/060_covering_edge_descent_to_functorial_presheaves/paper_claim_ledger.canonical_refs.md` | 106 | `1a7d379e6bdb0a87ca89424bee3b7b2f0fa427851ec1fe6d029816f404d9d24f` |
| `atlas/papers/003_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/paper_claim_ledger.canonical_refs.md` | 47 | `fb34cbd27758125307d69bd774098cd2b7d827c6bf48cc7ac36e08f5ca043bb2` |
| `atlas/papers/003_projection_obstruction/080_certified_adaptive_quantum_dynamics/paper_claim_ledger.canonical_refs.md` | 31 | `700cfd7a9ed8b255d44d536962620baccbad6b41510772747ce5f0908e624f59` |
| `atlas/papers/003_projection_obstruction/110_fiber_descent_and_observational_obstruction/paper_claim_ledger.canonical_refs.md` | 90 | `8a295869f69075c88b1732dcb41fbe8dc168c4bc06098c4f1dff335edd8faf78` |
| `fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv` | 1176 | `b6865caf5b66762ce4b088cdfd0213a6bba50686df0bc0efaed3c2aedf324d83` |
The TSV is listed to pin that Repair 2 changed no crosswalk row: its
## Lean modules present in the stage copy (observed, not edited by Slice A)
| `fm/lean/Aleph/0.2.3.1.8.FiberDescentClassifier.lean` | 1086 | `50464aac5c9d386f410f8d0e5ef51c9e0d2be7fa7d22efa8c7685b0b58fcb844` |
| `fm/lean/Aleph/0.4.1.11.0.MaximalGaugeEndpoint.lean` | 208 | `da5523599f11aaac533f5eebb3406d9a6fb251b1b875c4ba3af6c0c700bd7ba1` |
| `fm/lean/Aleph/0.4.1.12.1.PlanarRotationGauge.lean` | 195 | `c5697a63738c187f58221802b4157fc0794b6e1b8affb9e559697cf1364a8875` |
| `fm/lean/Aleph/0.4.1.12.2.CycleQuotient.lean` | 301 | `07d61edfd56256c5fcd960018830dd93b4e59926c57ce3772ab724de7b527b51` |
| `fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean` | 490 | `b6966aa36122da1f4994898f0e060f53ffd0e537d9504d94629bf251bb1e51f4` |
| `fm/lean/Aleph/0.4.1.6.0.SignedCoordinateGauge.lean` | 435 | `27854faa01453a7f91ea772e018929b6fb6d253e2e6829f97a8a5e014a9ade9c` |
| `fm/lean/Aleph/0.4.2.11.0.ObserverDynamicsSeparation.lean` | 638 | `7ab8a30bbbcdde5f89db602bd0555f9937a7b409951fc343db17d525f01ebd4e` |
These supersede the stale line/hash prefixes for
re-census these modules; declaration counts from that census do not
## Non-repo draft
time, which will stale this hash by design.

## Digest of `README_ABSORB_RESIDUE.md` (112 lines, 5240 bytes in source)

# PO absorb Task C — residue + crosswalk (staged, not pushed)
AuthorityEffect: None. Pin `abc966fa`. NO GitHub fetching (429 fence
## Deliverables (this directory)
  open-analytic-Term 26, external 27, supplied-unfetched 48.
- `AbsorbResidue.lean` — 29 theorems, 7 defs, core-only (no imports),
  Name/statement-checked against the 352 public + 7 private theorems
## Residue formalized (genuine finite fragments, not already owned)
1. Weighted diagnostic totals (020 C14/C15/C10/C16): general-carrier
   collapse, converse refuted by counterexample, zero-profile
   C10 single-inner insufficiency countermodel `T(a,b)=(b,b)`;
Counterexample search first, per discipline: converse of C14,
## Five fidelity-unmapped rows
  fenced, not formalized from a listing.
  fenced supplied-unfetched; triangle owners are leads only.
  is exactly that model; the fidelity mapping was missing, not the
  theorem. No duplicate built.
## Receipt (exact commands, run 2026-12-16)
# check_absorb_residue: 53195 exact checks passed
Axiom audit: `#print axioms` on all 29 theorems, exactly once;
## Aggregate import proposal (proposal only, not staged)
and current main is unfetched under the 429 fence. Staging a
modified aggregate from a stale copy would not be an exactly-
## Fences
  Every `supplied` row in the crosswalk is ledger-claimed, not
  recomputed; 48 rows remain supplied-unfetched, 26 open-analytic,
- Supplied rows remaining after this task: the analytic claims
  behind every partial-fragment (66) and residue-new (9) row —
  fetched raw ledger, so nothing was formalized for that row.
- 070 ProjectionBounds (20 theorems): Mathlib bodies unfetched;

## Digest of `RECEIPT.md` (521 lines, 26450 bytes in source)

# Piece 7 receipt (2026-12-13) — 030 M-compatible + 040 SO(k) gauge
## Follow-up after PR #1278
Counts, scope, and what was re-run are in `CONTROL_COUNTS.md`.
New module Discovery/MCompatibleGauge.lean: 25 theorems,
Lake aggregate not run; CI failures pre-existing.
# Piece 6 receipt (2026-12-13) — 070 higher-cell + 010 Thm 5.16
New module Discovery/HigherCellOnset.lean: 52 theorems,
from 070 manuscript; Thm 5.16 row omitted load-bearing
# Piece 5 receipt (2026-12-13) — 020 CE1-CE5 + 050 fixtures
New module Discovery/GaugeCountermodels.lean: 58 theorems,
151 (pieces 1-3) + 31 (piece 4) + 58 = 240 theorems.
Lake aggregate not run; CI pr-fast failures pre-existing at base.
CE5 real p-power remains OPEN/NOT_VERIFIED (finite carrier settled).
Swap identity requires projector P^2=P (counterexample without).
> fetched in full; new `../CoveringDescent.lean` (31 theorems,
> diamond path-independence + converse failure, flat coboundary
> 4.1 all-degree algebra and general-poset/Banach forms owed.
> Ledger 117 rows, B060 updated in place.
# Verification receipt — piece 3 (110 six predicates)
Built: `Discovery/SixPredicates.lean` (54 theorems) +
  failure, projected motion, composition defect single-map form,
  CD=>descent failure, LI=>observational zero [reflexive Z]);
  27 non-implications as explicit BoolxBool model theorems
  descentFailure_iff_not_fiber_law,
  descentFailure_iff_selectedMap_not_descends,
- Fences: full lake build / Aleph aggregate not run; CI pr-fast
  failures pre-existing at base (round-2 tree evidence);
  080/090 headline-level, 020-070 manuscripts owed;
Historical receipts below preserved as written, superseded
# Verification receipt — piece 1 (003 → Discovery)
## Round-3 minor remediation receipt (2026-12-13, current)
written at their dates, superseded where they conflict.
1. Collision multiplicity: `collisionPairs` counted ordered
   `decide` as `collisionOccurrenceCount_multiplicity`). Renamed
   `collisionOccurrenceCount` (legacy abbrev alias + theorem names
   preserved); new `distinctCollisionCount` over `dedupList`
   (`distinctCollisionCount_perm`), duplicate-insertion invariance
   (`distinctCollisionCount_cons_of_mem`), equality on
   duplicate-free lists, zero/positive detection for both counts,
   none detector/count/listed-witness.
3. Stale documentation: FiberWidth header (manuscripts fetched;
   sideWidth iff §6), README/RECEIPT/CONTROL_COUNTS banners with
   current counts, PLACEMENT round-3 notes, PR description
   recomputed (97 theorems, 36 axiom-free, 117 ledger rows --
Controls: controls_width.py 172,646 passed (E 172,610 / W 35 /
CI: pr-fast failures pre-existing at base (round-2 tree
evidence); CI green not claimed. Owed: 080/090 bodies, 020–070
> **Superseded statements (PR #1274 review remediation, 2026-12-13,
> pushed / push blocked" is stale; (b) ledger is **117 rows**, 110/130
> 080/090 still headline-fenced; (c) toolchain pin is known:
> **unverified**, pins unchanged here, separate toolchain-upgrade PR
> recommended — "pin not verified / still unverified" below now means
> compatibility unverified, not pin unknown; (d) boundary exact form
## Sources and fences
  fetched**; their ledger rows are headline-level from prior local
- Values: ledger counts and control counts recomputed below; manuscript
## Lean (kernel-checked)
New file `../FiberDescent.lean`: 29 theorems, no sorry/admit/axiom
declarations, imports exactly `Aleph.Discovery.ObservationalAdequacy`.
`#print axioms` audit in-file: every audited theorem depends only on
## Python controls (exact int/Fraction, no floats)
`controls_fiber.py`, Python 3.12.3: **6,277 controls, all passed** —
empty-demand boundary, sharpness, rational cycle `Φ = |mean|`
the Lean file, counted separately.
## Ledger
`CLAIM_LEDGER.tsv`: 100 rows (010: 47 statement-level; 020–130: 53
analytic-Term-priced 47, external 4, open 7. Verification status is a
separate column; 010 rows are manuscript-claim except Thm 7.9
020–130 rows are supplied/unfetched.
## Open obligations
## Piece 2 receipt (2026-12-13)
### Fetch-repair: partial, 429 hard stop
fetched. Ledger rows for 020–130 remain headline-level with listing
paper); new reconstruction rows B110-04/B130-03 added. Ledger now
102 rows: 010 47 statement-level; 020–130 54 headline-level +
external 4, open 7.
### Lean (kernel-checked)
`../FiberWidth.lean`: 25 theorems, imports exactly
declarations. Compiled with Lean 4.35.0
4 audited theorems axiom-free (`collisionPairs_stop_bit`,
Not run: `lake build`, import-boundary checker, repo CI (same fences
as piece 1). Repo toolchain pin still unverified.
### Python controls (exact, no floats)
`controls_width.py`, Python 3.12.3: **59,434 controls, all passed** —
decoder existence on 3-carriers; collision counting zero/bound;
detection count = 2 before negative/empty cases, local one-bit
separation, global one-bit refusal over all 8 sides, empty-decoder
Piece-1 `controls_fiber.py` re-run: 6,277 passed.
### Open obligations
## Ledger upgrade receipt (fetch-repair round 2, 2026-12-13)
429; 080/090 bodies not obtained, rows headline+fence.
`CLAIM_LEDGER.tsv` 102 → 117 rows (15 suffixed splits; per-paper and
finite-core 50, analytic-Term-priced 54, external 6, open 7.
fetched text. B110-04/B130-03 comparison verdicts recorded in row
Controls re-run in this directory: see delivery report for counts
## PR #1274 review remediation receipt (2026-12-13, staged, not pushed)
reused, `Aleph.Refinement` `Joint` reused, exact boundary theorem
`Discovery/TransformationDescent.lean` declarations
`projected_comp`/`representative_counterexample`),
`0.2.1.3.0.FiniteReportWidth.lean` headline declarations
pin v4.33.0 (both toolchain files); **pin compatibility unverified**
import-boundary checker, repo CI still not run (fence unchanged).
counterexample `X = R = Q = ∅`; failure case `X = ∅, R = Unit, Q = ∅`.
Ledger: 117 rows preserved, 110/130 rows amended in place
and implemented-vs-outstanding distinguished per row. TSV revalidated
### Control counts (run in this remediation, 2026-12-13)
historical 6,277 fiber count is superseded. Receipt semantics and
reconciliation: `CONTROL_COUNTS.md` (sibling).
- `controls_fiber.py`: **6,330 controls, all passed**
  counterexamples 0, independent decoder comparisons 1,595).
- `controls_width.py`: **59,434 controls, all passed**
  counterexamples 0, independent decoder comparisons 1,753).
- Axiom audit: `AXIOM_AUDIT.txt`, complete per-declaration audit
  (63 theorems: FiberDescent 29, FiberWidth 34; axiom-free 28,
## Round-2 remediation receipt (2026-12-13, incremental review)
review's `e606f590`/no-remediation premise was stale). Manuscripts
(fiberDemandCount, sideWidth, idxOf + lemmas,
form, not total-map uniqueness; FiniteReportWidth owns
Controls: controls_width.py 64,639 passed (E 64,610 / W 28 / S 1;
6,330 passed unchanged. Exact int/Fraction, no floats.
pr-fast fast-gate/web failures are pre-existing at base, not
integrated verification remains owed via CI once infra paths exist.
## Piece 8 (2026-12-13): 080/090 fetch + 100/120 split
fetched in full from main; headline fence closed, all
010-130 statement-level. CertifiedHolonomy.lean 34 theorems
absent in fetched tree). Ledger 117 rows: finite-core 52,
analytic-Term-priced 51, external 7, open 7 (B020-04 CE5 real,
Lake aggregate not run; CI pr-fast failures pre-existing.

## Digest of `REPAIR_CENSUS_1531.md` (290 lines, 17437 bytes in source)

# Repair census — PR #1531 (PO→Aleph), part C audit
## 0. Inputs actually audited (provenance fences)
  theorems (byte-identical to `po_aleph_complete/work_b/stage`): their
  audited the pre-Slice-B sources. The 93-theorem receipt is stale for the
  differs (`32189cc771cd…`): the parallel worker added one theorem,
  — remove before push. Counts below are for the audited sources; add +1
  theorem/decl for the repair stage as it stands, and +1 to the §4 manifest
  target (137→138) if that theorem lands.
| Module | Role | Lines | sha256 (prefix) | Decls (thm/def/struct) |
|---|---|---:|---|---:|
| `0.2.3.1.8.FiberDescentClassifier` | new | 953 | `a0187f262ed8` | 65 (60/5/0) |
| `0.4.1.13.11.CoveringHigherSynthesis` | new | 490 | `b6966aa36122` | 24 (24/0/0) |
| `0.4.2.11.0.ObserverDynamicsSeparation` | new | 464 | `5b39718b0072` | 47 (37/9/1) |
| `0.4.1.11.0.MaximalGaugeEndpoint` | extended | 208 | `da5523599f11` | 13 (10/3/0) |
| `0.4.1.12.1.PlanarRotationGauge` | extended | 195 | `c5697a63738c` | 22 (15/6/1) |
| `0.4.1.12.2.CycleQuotient` | extended | 277 | `efba40716fc1` | 23 (17/6/0) |
| `0.4.1.6.0.SignedCoordinateGauge` | extended | 435 | `27854faa0145` | 45 (29/14/2) |
Declaration census is grep-based (line-anchored
`theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque`,
CycleQuotient, removed by hand). Total: **239 declarations, 192 theorems**
across the 7 files. No `sorry`, no `admit`, no `axiom` declarations, no
doc comments (MaximalGaugeEndpoint, CycleQuotient: analytic counterpart
grep level. Anonymous instances, if any, are not counted by this census.
PR-introduced subset: 3 new modules entire (136 decls, 121 theorems =
decls, 16 theorems). The other 84 gauge declarations (55 theorems) are
## 1. Duplicate ownership audit
fully-qualified names across all 239 declarations in the 7 modules, and zero
any declaration in its 4 imported owners (checked against build_tree mirror
(Slice B classification, re-verified by name above; elimination count for
  theorems) and duplicates CoveringHigher separations in fixture form
- Crosswalk-level: 41 DUPLICATE rows identified (18 current Discovery,
  rows were folded in Wave 6 (1214→1175) — that is row folding, not code
## 2. Import-cycle audit
  It does **not** import `0.4.1.13.10.CochainBoundary`; no declaration in it
## 3. Namespace audit
- FiberDescentClassifier: `Aleph.Discovery.FiberDescent` — **reopens the
  mirror, to be re-run at exact head. `open Aleph.Obstruction`,
  `open InstitutionalReasoning` inside.
  owners, not created here; no alias added (aliasing package theorems to
  owners would misstate the conjunctions). `open Aleph.Discovery` inside —
  the broadest `open` in the set; combined with owner namespace
  (with `open Aleph.MaximalGaugeEndpoint`), `Aleph.CycleQuotient`,
reopening its owner's, which is outside the set). No `export` re-exports.
## 4. Axiom-audit manifest update plan
Current state: `check_axiom_audit.py` manifest `NAMES` = **93 theorems**
but against **pre-Slice-B source hashes** for the 3 new modules — stale.
Slice B's 44 theorems were audited separately (`work_b/axiom_audit_b.txt`,
Update plan (for whoever lands the repair; do not hand-edit counts):
1. Extend `NAMES` by the 44 Slice B theorems (29 Classifier §6–8,
   `work_b/axiom_audit_b.txt`) → **137 = every PR-introduced theorem**.
   55 pre-existing gauge-owner theorems). Recommendation: 137 for the PR
   silently auditing only 93 of 137 introduced theorems is the defect;
   absorbing 55 owner theorems into a PR receipt would overstate its scope.
2. If the Lean repair worker renames, deletes, or adds any theorem, the
   §0 method), not patched by memory. The script already fails (exit 1) on
5. Acceptance: reported = manifest count, missing = [], sorryAx/non-standard
   = none, allowed set unchanged {propext, Classical.choice, Quot.sound}.
   Any theorem acquiring `Classical.choice` in repair must be named in the
## 5. Status census (precise vocabulary)
exact check, not a general theorem. ASSUMED = imported/analytic Term or
supplied premise, not Lean-proved. CONJECTURE = open statement, no proof
claimed. REFUTED = false as stated, by kernel-checked countermodel or
withdrawn ledger row. BLOCKED = verification could not be completed
(unfetched body, 429 fence, no exact-head mirror) — not a mathematical
Crosswalk, counted directly from the staged TSV (1175 rows; this supersedes
  OPEN 81 · EXISTING_OWNER 62 · DUPLICATE 41 · PROMOTED 26 · COUNTERMODEL 13.
- BLOCKED 360 is mostly fence mass (226 INVALID-fence current-Discovery rows
  + 113 predecessor rows + paper/unfetched rows), not 360 open theorems.
  Only 10/1175 rows support even an equivalence *claim* to a resolvable
  (301/308 name no canonical declaration) — not promotion.
- The 137 PR-introduced theorems are PROVED exactly as stated in their
  declarations (assembled-closure kernel check, §4 receipt pending re-run);
  decls: genuinely new 26, already-owned/transfer 47, countermodels 25,
## 6. Remaining obligations (priority order)
4. **CONJECTURE/OPEN** — PO001-C15 generic H² promotion: missing
   δ²δ¹=6). Plus 65 OPEN Discovery rows (FocLaterClaims 48,
   GaugeLedgerStatements 14, Foc001Claims 2, CoveringClaimGaps 1) and 16 OPEN
   paper rows incl. 020-C12b, 030-23/040-C20 reflective completion,
   080-PO033-C4 (HEURISTIC_UNCERTIFIED), 110-C32/C37/C38. Fences are not proofs.
   18 current-Discovery DUPLICATE rows; split-promote AbsorbResidue;
6. **BLOCKED** — declaration-diff the 113 predecessor
   GaugeCountermodels/MCompatibleGauge rows against `0.4.1.11.3/11.4` bodies
   statements; audit/retire `13.10` trivial rows; rewire Discovery
## 7. What this audit does not establish
census, no semantic equivalence between crosswalk rows and canonical
declarations beyond Slice A's syntactic classification, and no coverage of

## Digest of `SYNTHESIS_REDUNDANCY_AUDIT.md` (341 lines, 20076 bytes in source)

# Synthesis redundancy audit — PR #1531, Slice C
counts for these three modules and says so.
## 0. Inputs, provenance fences, drift from prior pins
| Module | Lines | sha256 (prefix) | Decls | Census pin |
|---|---:|---|---:|---|
| FiberDescentClassifier | 1086 | `50464aac5c9d` | 68 (63 thm / 5 def) | 953 lines, 65 decls — **drifted** |
| CoveringHigherSynthesis | 490 | `b6966aa36122` | 24 (24 thm / 0 def) | 490 lines — matches census hash |
| ObserverDynamicsSeparation | 638 | `7ab8a30bbbcd` | 57 (47 thm / 9 def / 1 structure) | 464 lines, 47 decls — **drifted** |
Drift is repair work already in the stage, not an error in either count:
Classifier gained the §7 cost fence (3 theorems,
`joint_coarsest_not_cost_minimal_countermodel`,
import of the Classifier and a 10-theorem bridge section (it is no longer
arithmetic (93 → 137 PR-introduced theorems) is **stale again**: the three
modules now carry 63 + 24 + 47 = **134 theorems** (was 121), before gauge
Method: line-anchored declaration census + proof-shape classification
Owner bodies were consulted only in the stale mirror, so owner-overlap
Classification used below, per theorem:
  owner and no earlier declaration in the set.
- **B — derived / fence / countermodel**: new statement, short proof from
  owners or earlier declarations; includes finite fixtures. B-content can
  not new mathematics and must not be counted as such.
## 1. Counts
| Module | Thm | A | B | C | Conjunction-headed |
|---|---:|---:|---:|---:|---:|
| Classifier | 63 | 6 | 35 | 22 | — (packages named in §2) |
| CoveringHigher | 24 | 1 | 5 | 18 | 20 / 24 |
| Observer | 47 | 0 | 33 | 14 | — |
| **Total** | **134** | **7** | **73** | **54** | |
40% of the theorems in the three synthesis modules are repackaging by
Zero `sorry`/`admit`/`axiom` declarations (grep). `#print axioms` surface
is inconsistent: Classifier prints all 63 theorems, CoveringHigher 5/24
## 2. CoveringHigherSynthesis (24 thm, 0 def): a conjunction surface
This module defines nothing. Of its first 19 theorems, **18 are C**:
14 are anonymous-constructor conjunctions of named owner theorems
owner theorem verbatim; `graded_square_fence` = `.1` of
anonymous pair of two `ResidualDistance` theorems). The sole B is
fenced in doc comments (each clause's owner is named), so this is
packaging, not misattribution — but the 19 crosswalk PROMOTED rows
`W3-*` (§5) promote *packages*, and a reader counting PROMOTED rows as
new results overcounts new mathematics by 18/19 in this module. The
`restricted_search_none_of_representatives` (A) plus 4 B fences
(countermodel, strict-weakness, outside-family, permutation invariance) —
and those 5 are precisely the theorems with **no crosswalk row** (§5).
(census §2, unchanged). No declaration references `13.10`.
delete.** Deleting C-packages would break 19 PROMOTED crosswalk rows and
correct repair is accounting: PR-body / census language must say
"19 packages over 10 owners + 5 restricted-search theorems", not
"19 promoted theorems" unqualified.
## 3. ObserverDynamicsSeparation (47 thm): fixtures + triple representation
   crosswalk-referenced from different rows (`sqNorm_not_vector_demand`
   either is **not** trivially safe without a same-commit row edit.
   Title fence (census §5, still open): `leakage_grows_report_constant`
   countermodels — proved in plain decoder/fiber form. Every one
   `dyn_not_static` ≈ `dyn_not_static_countermodel`;
   `restricted_decoder_not_universal` ≈ restricted-search fences).
   9 are direct applications of named Classifier theorems, 1 is
## 4. FiberDescentClassifier (63 thm, 5 def): real core, packaged shell
| § | Content | Thm | A | B | C |
|---|---|---:|---:|---:|---:|
| 1 | Kernel inclusion & three decoders | 7 | 0 | 0 | 7 |
| 2 | `findPartner`/`findObstruction` extraction | 11 | 4 | 6 | 1 |
| 3 | Coarsest admissible refinement | 5 | 0 | 4 | 1 |
| 4 | Selected composition (C09/C10) | 3 | 1 | 1 | 1 |
| 5 | Applied ledger rows C02/C06/C12–C14 | 5 | 0 | 1 | 4 |
| 6 | Dynamical adequacy `KernelLe P (D ∘ T)` | 11 | 0 | 7 | 4 |
| 7 | Joint least-informative + cost fence | 13 | 0 | 11 | 2 |
| 8 | Restricted search / representative coverage | 8 | 1 | 5 | 2 |
  realized/subtype/recoverable are `.symm` of owner theorems;
  four components are the preceding four theorems verbatim; only the
  `fiber_law_of_selected_comp_all_inner` (the only PROMOTED atlas row),
  countermodel suite + `dyn_kernelLe_of_static_of_fiberLaw` +
  iteration. These countermodels are the originals that Observer
  fences (forced separations, non-literal-uniqueness, not-globally-least,
  and the repair-added cost fence — monotone-cost transfer + two
  countermodels). Cost fence is B and correctly fenced; it is also
## 5. Cross-module duplicate clusters (disposition table)
| # | Cluster | Copies | Disposition |
|---|---|---:|---|
| 1 | `KernelLe` / `FiberConstant` / `Refines` / Observer `static_adequate_iff_kernelLe` | 4 names, 1 predicate | Keep; accepted definitional alias, fence in docs |
| 2 | Static ⇏ dynamical | Classifier countermodel, Observer fixture, Observer `static_not_dyn_int`, Observer bridge | Delete one Observer layer (§3), Jeremy's call |
| 3 | Dynamical ⇏ static | Classifier, Observer plain, Observer bridge | Same as #2 |
| 4 | Empty-boundary ambient failure | Classifier, Observer plain, bridge general form | Same as #2 |
| 5 | Nonsurjective decoder non-uniqueness | Classifier (Bool), Observer (Int) | Keep both only if carrier difference is cited; else fold |
| 6 | Representative-coverage restricted search | Classifier §8 (8 thm), Observer (2), CoveringHigher (5) — three schemas, one proof pattern | Keep statements (different predicates: `KernelLe`, decoder, `fits`); name the shared schema in each header; do not claim three independent results |
| 7 | Zero residual ≠ fidelity | CoveringHigher (`ResidualDistance`), Observer (`axisProj`) | Keep; different fixtures, same separation — cross-cite |
| 8 | Noncommuting projections | CoveringHigher (`Mat2` decide), Observer (`Bool × Bool`) | Keep; cross-cite |
| 9 | `no_decoder_of_collision` | Observer + 3 mirror owners + Classifier `O` form | Consolidate to one owner in a dedicated change; no shim |
| 10 | `sqNorm_*` exact duplicate | 2 in Observer | Delete one **with** same-commit crosswalk/snippet row edit; not trivially safe alone |
| 11 | Joint coarsest repair | Classifier §3/§7 (3 forms), Observer bridge `dyn_coarsest_admissible_repair` | Keep Classifier; bridge copy falls with §3 decision |
| 12 | Negative-search fence | Classifier `findObstruction`, CoveringHigher `capSearch` | Keep; different searches, same fence — cross-cite (cluster 6) |
| 13 | `descent_classifier` / `joint_least_informative_admissible` packages vs components | In-module | Keep as citable headlines; count as packages, not results |
## 6. Crosswalk integrity spot audit
Recomputed from the staged TSV (1175 rows, 14 columns); counts match
CONDITIONAL 281 · INVALID 233 · BLOCKED 130 · OPEN 81 ·
EXISTING_OWNER 62 · DUPLICATE 41 · PROMOTED 26 · COUNTERMODEL 13;
PROVED+INVALID/BLOCKED incoherent rows; all 7 REFUTED rows sit in
COUNTERMODEL/INVALID; `(source_path, claim_id)` unique (claim_id alone
mass is confined to `source_declaration` (173), `missing_hypotheses`
(192), `countermodel` (313); no empty disposition/verified/destination
1. **Checker fails on the staged subset.** Running
   exits 1: `snippet rows checked=229, expected 255`. The 26-row gap is
   status-mismatch failures among the 229 checked. So the staged repair
   remaining snippets or make the expected count a parameter with the
   staged-subset expectation recorded. Do not cite "checker passes"
2. **Crosswalk lags the repaired modules.** Declarations named anywhere
   content: all 5 CoveringHigher restricted-search theorems, all 10
   Observer bridge theorems, all 10 Observer Slice B dynamics theorems,
   Classifier §6–§8 almost entire (incl. the 3 cost-fence theorems).
   rows + 3 W4 bundled rows (19 fixture names) + W1-01/02/03 + C09.
   The genuinely new A/B content (§1) is largely the unrowed part.
   Repair should add rows or explicitly fence the TSV as
   pre-repair-surface; silently leaving PROMOTED 26 beside 134 theorems
   invites the overcount §2 warns about.
3. **PROMOTED destination check passes** for all 26 rows against staged
   files (script check 2, no failures) — but it is a name-presence
   `descent_classifier` conjunction package; W3 rows promote
   reconciliation doc's own fence.
4. **Unfetched-destination fence holds**: 19 destination-unfetched
   rows, 0 verified-owner claims among them (script check 3, passes).
   The 113 predecessor rows remain BLOCKED/BLOCKED. Unchanged from
5. Head-pin staleness noted in reconciliation §4 (`FINAL_CENSUS_C.md`
## 7. What this audit does not establish
census, no statement-equivalence between crosswalk rows and canonical
declarations, and no coverage of owner bodies beyond the stale local
## 8. Recommended bounded next steps (in order)
2. Accounting language: packages vs results (§2, §4) in PR body/census;
   `sqNorm` pair deletion with row edit (cluster 10). No shims either way.
4. Crosswalk rows or explicit pre-repair fence for Slice B / bridge /
   cost-fence declarations (finding 6.2).

## Digest of `AXIOM_AUDIT_RECEIPT_C.md` (21 lines, 2112 bytes in source)

# Axiom audit receipt — PR #1531 repair (PO->Aleph staged canonical modules)
- manifest theorems: 151; reported: 151; missing: []
- axiom-set counts: none: 91; Classical.choice: 1; Quot.sound: 4; propext: 23; propext+Classical.choice+Quot.sound: 16; propext+Quot.sound: 16

## Appendix: `TRACK_D_AXIOM_AUDIT.txt` (full text, 7,856 bytes in source)

```
Track D (PR #1530) axiom audit -- FiberDescent PSD companion
AuthorityEffect: None.

Module: fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean
  (namespace Aleph.Discovery.FiberDescent)
  sha256 3fdd84e5a47902cfa7836764505c2195e2194e11358d2d60cf7dc3be46d4a56d
  791 lines (base 684; +107 net)
Theorem count: 42 public theorems (38 base + 4 new PSD companion),
  plus 2 private List.any helpers = 44 theorem declarations total.
  All 44 audited below, in declaration order. The staged module
  retains the pre-existing convention of in-file `#print axioms`
  lines for the 42 public theorems; the 2 private helpers were
  audited from a scratch copy (hence the `_private._stdin.0.`
  prefix in their two lines -- a scratch-compilation artifact).
No sorry / admit / axiom declarations in the module (grep clean).
sorryAx occurrences in audit output: 0.

New theorems (scalar Int form; no matrix/Gram library, no Mathlib):
  psd_zero_diag_forces_zero_cross {a c r : Int}
    (hpsd : ∀ x y : Int, 0 ≤ a * x * x + 2 * r * x * y + c * y * y)
    (ha : a = 0) : r = 0
  psd_zero_diag_right_forces_zero_cross {a c r : Int}
    (hpsd : ∀ x y : Int, 0 ≤ a * x * x + 2 * r * x * y + c * y * y)
    (hc : c = 0) : r = 0
  joint_residual_psd_forces_zero_cross {r : Int}
    (hpsd : ∀ x y : Int, 0 ≤ 0 * x * x + 2 * r * x * y + 0 * y * y) : r = 0
  joint_residual_not_psd_of_cross_ne_zero {r : Int} (hr : r ≠ 0) :
    ¬ (∀ x y : Int, 0 ≤ 0 * x * x + 2 * r * x * y + 0 * y * y)
  Each of the four depends on axioms: [propext, Quot.sound]
  (no Classical.choice, no sorryAx).

Toolchain: leanprover/lean4 v4.33.0 (pinned)
  ~/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean
  Lean (version 4.33.0, x86_64-unknown-linux-gnu,
        commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)

Imports: Aleph.«0.2.3.1.2.ObservationalAdequacy»,
  Aleph.«0.0.0.0.4.Refinement», Aleph.«0.1.5.0.0.ReportCapacity»
  (core Lean only beyond the Aleph closure; no Mathlib).
  Compiled against the 10-module import-closure oleans previously
  built from mirror source in ~/workspace/track_d_final/work_c/oleans
  (closure build exit 0 in that campaign). Aggregate Aleph.lean
  build NOT verified here.

Compile (staged module, from ~/workspace/track_d_repair2):
  LEAN_PATH=$HOME/workspace/track_d_final/work_c/oleans \
    ~/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean \
    stage/fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean
  Exit code: 0. Only diagnostic: pre-existing unused-variable
  linter warning at line 512 (binder `e`, present in base file;
  not introduced by this change).

Axiom audit compile (scratch copy with `#print axioms` for all
44 declarations inserted before `end Aleph.Discovery.FiberDescent`,
existing in-file prints stripped to avoid duplicates):
  LEAN_PATH=$HOME/workspace/track_d_final/work_c/oleans \
    ~/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean \
    /tmp/trackd_psd/audit_scratch.lean
  Exit code: 0. 44 axiom lines captured; sorryAx count 0.

Mutation control: scratch copy plus
  theorem mutation_psd_arbitrary_cross (r : Int) :
      ∀ x y : Int, 0 ≤ 0 * x * x + 2 * r * x * y + 0 * y * y := by
    intro x y; omega
  compiled with the same command shape: exit code 1
  ("omega could not prove the goal", counterexample a ≤ -1).
  The arbitrary-cross PSD claim is correctly rejected.

Fences / does not establish: scalar Int entries only; PSD means
nonnegativity of the displayed form on integer pairs (weaker than
rational/real PSD, already sufficient to force r = 0). No matrix
or Gram type, Schur-complement congruence, Sylvester inertia,
signature, or rational/real PSD theory is formalized.

Axiom audit output (44 lines, declaration order):
'Aleph.Discovery.FiberDescent.fiberConstant_of_factors' does not depend on any axioms
'Aleph.Discovery.FiberDescent.factors_of_fiberConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Aleph.Discovery.FiberDescent.factors_iff_fiberConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Aleph.Discovery.FiberDescent.fiberConstant_not_factors_empty_demand' does not depend on any axioms
'Aleph.Discovery.FiberDescent.no_obstruction_iff_fiberConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Aleph.Discovery.FiberDescent.refines_refl' does not depend on any axioms
'Aleph.Discovery.FiberDescent.refines_trans' does not depend on any axioms
'Aleph.Discovery.FiberDescent.refines_postprocess' does not depend on any axioms
'Aleph.Discovery.FiberDescent.joint_refines_left' does not depend on any axioms
'Aleph.Discovery.FiberDescent.joint_refines_right' does not depend on any axioms
'Aleph.Discovery.FiberDescent.refines_joint_of_refines_both' does not depend on any axioms
'Aleph.Discovery.FiberDescent.obstruction_of_refines' does not depend on any axioms
'Aleph.Discovery.FiberDescent.fiberConstant_of_refines' does not depend on any axioms
'Aleph.Discovery.FiberDescent.factors_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'Aleph.Discovery.FiberDescent.refinement_destroys_obstruction' does not depend on any axioms
'Aleph.Discovery.FiberDescent.factors_joint_demand' does not depend on any axioms
'_private._stdin.0.Aleph.Discovery.FiberDescent.exists_mem_of_any_eq_true' does not depend on any axioms
'_private._stdin.0.Aleph.Discovery.FiberDescent.any_eq_true_of_mem' does not depend on any axioms
'Aleph.Discovery.FiberDescent.obstructionIn_sound' does not depend on any axioms
'Aleph.Discovery.FiberDescent.obstructionIn_complete' does not depend on any axioms
'Aleph.Discovery.FiberDescent.factors_of_obstructionIn_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'Aleph.Discovery.FiberDescent.obstructionIn_stop_bit' does not depend on any axioms
'Aleph.Discovery.FiberDescent.obstructionIn_identity_clean' does not depend on any axioms
'Aleph.Discovery.FiberDescent.exists_collision_of_report_fin_succ' depends on axioms: [propext]
'Aleph.Discovery.FiberDescent.stop_bit_obstruction' depends on axioms: [propext]
'Aleph.Discovery.FiberDescent.stop_bit_sharp' does not depend on any axioms
'Aleph.Discovery.FiberDescent.stop_bit_first_collision' depends on axioms: [propext]
'Aleph.Discovery.FiberDescent.joint_eq_iff' does not depend on any axioms
'Aleph.Discovery.FiberDescent.factors_postcompose_demand' does not depend on any axioms
'Aleph.Discovery.FiberDescent.factors_of_postcompose_report' does not depend on any axioms
'Aleph.Discovery.FiberDescent.one_bit_side_insufficient' depends on axioms: [propext]
'Aleph.Discovery.FiberDescent.exists_descent_iff_fiber_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'Aleph.Discovery.FiberDescent.descent_unique_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Aleph.Discovery.FiberDescent.descent_unique_empty_unit' depends on axioms: [Quot.sound]
'Aleph.Discovery.FiberDescent.descent_not_unique_unrealized' does not depend on any axioms
'Aleph.Discovery.FiberDescent.sufficient_iff_refines' does not depend on any axioms
'Aleph.Discovery.FiberDescent.minimally_sufficient_iff_kernel_eq' does not depend on any axioms
'Aleph.Discovery.FiberDescent.sufficient_not_constant_within_answer_classes' depends on axioms: [propext]
'Aleph.Discovery.FiberDescent.joint_schur_residual_zero_diag_obstruction' depends on axioms: [propext, Quot.sound]
'Aleph.Discovery.FiberDescent.cm_p_03_joint_schur_residual' does not depend on any axioms
'Aleph.Discovery.FiberDescent.psd_zero_diag_forces_zero_cross' depends on axioms: [propext, Quot.sound]
'Aleph.Discovery.FiberDescent.psd_zero_diag_right_forces_zero_cross' depends on axioms: [propext, Quot.sound]
'Aleph.Discovery.FiberDescent.joint_residual_psd_forces_zero_cross' depends on axioms: [propext, Quot.sound]
'Aleph.Discovery.FiberDescent.joint_residual_not_psd_of_cross_ne_zero' depends on axioms: [propext, Quot.sound]
```

<!-- condensed from 240122 bytes of source receipts -->
