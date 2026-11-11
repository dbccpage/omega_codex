# LGGR / PFP / CW wave C report (2026-11-11)

Wave C carries 23 Lean slices from the LGGR, PFP and CW legacy repositories into Omega Codex, as DAG nodes DER-197..DER-219. Sources are read at LGGR@0b026fa, PFP@8050c66 and CW@15df75f (full revisions in each module docstring). Every module is core Lean 4.33.0 with propext and Quot.sound as its only axioms, and each was read by an independent reviewer who did not write it. The plan is `PLAN_waveCD.md`; the slice specs are in `waveC_specs/`, the DAG hunks in `waveC_hunks/`, and the registration script is `register_waveC.py`.

## Slices

| Slice | DAG id | Module | Theorems | Mutants |
|---|---|---|---|---|
| C01 | DER-197 | ProjectionObstruction.Curvature.GroupPlaquetteHolonomy | 75 | 30 |
| C02 | DER-198 | WitnessedDifference.WalkTransportCovariance | 21 | 13 |
| C03 | DER-199 | WitnessedDifference.DiscreteHodgeSplit | 70 | 19 |
| C04 | DER-200 | WitnessedDifference.ChshRepairFloor | 70 | 25 |
| C05 | DER-201 | WitnessedDifference.ContextualFractionCertificates | 85 | 29 |
| C06 | DER-202 | ProjectionObstruction.DualWitness.LinearCertificates | 61 | 22 |
| C07 | DER-203 | ProjectionObstruction.DualWitness.CombinatorialCertificates | 50 | 26 |
| C08 | DER-204 | WitnessedDifference.TorsionPairingCertificate | 29 | 22 |
| C09 | DER-205 | WitnessedDifference.ToricCodeSmallSurfaces | 35 | 23 |
| C10 | DER-206 | WitnessedDifference.Z2Associator | 27 | 16 |
| C11 | DER-207 | WitnessedDifference.ForwardDifferenceCertificates | 53 | 22 |
| C12 | DER-208 | WitnessedDifference.PrefixEndpointAdmissibility | 31 | 22 |
| C13 | DER-209 | SideRecordMinimum (new root library) | 38 | 17 |
| C14 | DER-210 | Computation.SeparatedWordsStateBound | 38 | 17 |
| C15 | DER-211 | Computation.SortingNetworkObstructions | 48 | 24 |
| C16 | DER-212 | WitnessedDifference.MinkowskiRepair | 41 | 28 |
| C17 | DER-213 | WitnessedDifference.AdjointProbing | 50 | 30 |
| C18 | DER-214 | WitnessedDifference.DetectorCarrierCollapse | 55 | 21 |
| C19 | DER-215 | WitnessedDifference.ZeroObstructionWithoutFidelity | 27 | 26 |
| C20 | DER-216 | WitnessedDifference.ForcedSignSlackness | 45 | 22 |
| C21 | DER-217 | WitnessedDifference.HollowSphereDualities | 41 | 28 |
| C22 | DER-218 | WitnessedDifference.RationalRepairMinima | 43 | 24 |
| C23 | DER-219 | WitnessedDifference.DecoderMinimax | 37 | 26 |

Each mutant is a statement edit that must fail to compile; the tests run under `OMEGA_TEST_LEAN_MUTATIONS=1`. The DAG ids above follow the registration order of `register_waveC.py`; `waveC_ids.json` is the authoritative map.

## Review outcomes

All 23 slices ended VERIFIED after review. Blocking findings that were fixed before registration:

- C04: the module said the `v <= 1/2` isotropic tables need the doubled scale because their extension weights are half-integers. That was false; the sentence was removed and the theorem restated at the scale it holds.
- C06: the Farkas and left-null refutation theorems had no countermodels for their hypotheses; countermodels were added, and one mutant anchor (M21) was widened so it matches once.
- C14: the module said the third-from-end language has no expected output in the source. That holds for the judge case `c056_b15_third_from_end.json` only; the public example `participant_packet/examples/dfa_ex_07.json` carries an 8-state certificate. The text now says so and cites the file.
- C17: the full-sign probing count allowed duplicate query points; the statement now fixes distinct points and the title reads "at Most 2^c".
- C13: a theorem name containing `?` broke `scripts/check_primitive_difference.py`; it is now `mem_of_getElem_eq_some`.

## Spec errors found

- C11: the spec title said the 2/3 rate holds for all n. It holds for n >= 1 only (the legacy range); `third_rate_fails_at_zero` records the failure at n = 0.
- C19: the spec admission "unit l1 weights" is not true of the legacy K4 game. With the recorded edge weights 1,2,3,1,2,1 the residual is 8 (brute force over potentials in [-8,8]^3); with unit weights it would be 6. The slice carries a unit-weight triangle and says it does not reproduce the K4 governor.
- C10, C14, C19: the hunks had empty `research_map_refs`, which the DAG validator refuses; they were set to the research map entries the slices cite.
- C15 and the computation slice C14 target `lean4/Computation/`, not the `WitnessedDifference` path in the spec, with `computation_` receipts.

## Legacy records found inconsistent

- C21 (CW pilot_0000190): `checker_output.json` reports the near-miss witness 2v* as `REFUSED_DUAL_WITNESS_NOT_CLOSED` with defect -1. With the d3 of the same pilot's `input.yaml` the chain 2v* is closed (`s4_near_miss_box`), and re-running the pilot's `checker.py` gives `REFUSED_DUAL_NORM_EXCEEDED`. The recorded output is stale; the case is still refused, but for the box bound.
- C15: the legacy mirror (reverse-complement) claim holds on its own carrier, where networks stay in range by definition. On the Omega carrier, which allows scratch channels, the range hypothesis is needed (`mirror_needs_inRange`). This is a carrier difference, not a legacy error.
- C20: a builder note cited `trace_gap_nonneg` in LGGR; no such declaration exists at the pin (only `trace_gap_identity`). Neither the module nor the node relies on it.

## Restatements

Rational statements are carried over Int with cleared denominators where core `Rat` lemmas pull Classical.choice (C04, C05, C16, C22), and over the choice-free field `FiniteHermitianization.Q` in C11. Each module docstring names its carrier and admissions; the node text gives the 7-character pins by repository convention.

## Verification

Before the commit, on a copy of the repository with the registration applied: `lake build` of the touched libraries, `validate_derivation_dag.py`, the tripartite audit and gap catalog generators, the full unittest suite (1055 tests, OK, 252 skipped), `validate_derivation_dag.py --run-checks`, and each wave C mutation test with `OMEGA_TEST_LEAN_MUTATIONS=1`. `scripts/check_wave2_and_po.py` pins the ProjectionObstruction receipt count; it moves from 25 to 28 (C01, C06, C07).

CI time: the new mutation step adds about 530 mutant compiles. The full step ran locally in about 36 minutes, all 23 tests OK; per slice it took between 9 s (C02) and 12.5 min (C05), with C01 and C15 near 4.5 min.
