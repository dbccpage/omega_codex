# CROSSWALK_003_ABSORB — 220 claims vs Aleph/Discovery owners

AuthorityEffect: None. Pin `abc966fa` (claims.md). Local evidence only:
`owners_local.md` (352 public + 7 private theorems, 8 Discovery modules,
stage + stage_followup overlay), fetched ledgers in `raw/`, and
`AbsorbResidue.lean` (this task, 29 theorems). NO GitHub fetching
(429 fence), NO push. Relationship and verification status are
separate columns: a partial-fragment relationship with kernel
verification means the named finite fragment is kernel-checked and
the full claim remains supplied — it does not promote the claim.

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

- `Thm 5.10.A` (010, not among the 220): finite-sum shadow formalized
  as `AbsorbResidue.abs_listSum_le_absSum`, `duhamel_finite_bound`,
  `listSum_zero_cons`; TDVP decomposition itself remains supplied.
- `B100-01`, `B100-01b` (100, not among the 220): external runner/checker
  listing; bodies unfetched, import surface absent locally. Fenced as
  external/supplied-unfetched; not formalized from a listing.
- `B070-08` (070 placement row, not among the 220): statement not
  recoverable from fetched ledgers/raw. Fenced supplied-unfetched;
  candidate triangle owners (`HigherCellOnset.hodge_*`,
  `CertifiedHolonomy.stickiness_*`) are leads, not claimed equivalence.
- `B110-03` (110 composition defect): already absorbed despite the
  missing fidelity mapping — `SixPredicates.model_composition_defect`
  is exactly the `T(a,b)=(b,¬a)`, `S₁=const false`, `S₂=¬` model.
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
| P003-C1 | 040 | duplicate-withdrawn | supplied | duplicate supplementary ID of C18 / packaging row |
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

- 86 Lean bodies + manuscripts of 030/040/050/060/070/080/110 unfetched
  (429); every `supplied` verification above is ledger-claimed, not
  recomputed. Named paper-local Lean theorems are pointers.
- Local owner state is stage+followup overlay at base `ad61f225` +
  PR #1288 delta; current-main state beyond that is not established.
- `already-absorbed` for 110 kernel rows rests on the fetched 110
  ledger's named owners, not on rechecking the example file.
