# Slice 09_qm_homology_linalg

- Sources: anomalon/omega_engine/crates_rs at revision cdbd787a9f (omega_homology, omega_linear_algebra); theory_of_finite_quantum_mechanics/code/rust/src at revision e45ed2e13 (homology, linear_algebra, qm).
- File list: 404 files, 148,565 lines.
- Files read in full: 27 of 404 (6,962 of 148,565 lines). 377 files were NOT read; they are listed under "Not read".
- Note on method: the slice is too large for one reviewer context. A fan-out to sub-reviewers was refused (session agent limit reached), so one reviewer read as far as it could, in the order below. Everything not reached is listed under "Not read"; no verdict is given for an unread file.

Row format: | Path | What it computes | Exact or float | Omega Codex match | Verdict | Notes |

## theory_of_finite_quantum_mechanics/code/rust/src/homology (e45ed2e13)

| Path | What it computes | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| homology/mod.rs | Facade over the one admitted carrier C^0→C^1→C^2: serialises d0, d1, weights with blake3 digests; on load recomputes d1·d0=0, ranks and digests. Exposes dim Q^1 = c1 − rank d0 and dim H^1. | Exact (BigRational) | DER-51, TFQ-0546; code/python wdp/cochains.py, po/simplicial.py | FILLS-GAP | No Rust in omega_codex builds a checked C^0→C^1→C^2 carrier. Tests: filled triangle gives rank d0 = 2, rank d1 = 1, dim Q^1 = 1, dim H^1 = 0 (real computation); digest test rebuilds the byte layout independently and refuses zero denominators. |
| homology/carrier.rs | Carrier constructor: checks weights have length c1 and are positive, d1·d0 = 0, certifies both ranks, refuses rank d0 > c1 − rank d1. | Exact | DER-51, TFQ-0546, TFQ-0353 (weighted L1) | FILLS-GAP | Core of the group. Doc line 5 names `engine_homology::scalar::Q`, a crate that is not this one; a stale comment, not a defect. `dim_q1` (line 126) subtracts without a check, safe because rank ≤ c1 is certified. |
| homology/carrier_manifest.rs | Digest record of a carrier (dims, ranks, three hashes); `verifies` recomputes every field. | Exact | none (receipt plumbing) | SKIP | Serialization/receipt layer. Says itself that a digest proves nothing. |
| homology/boundary.rs, homology/coboundary.rs | Degree-checked matrix wrappers d_n: C_n→C_{n−1} and d^n: C^n→C^{n+1}; apply to a graded vector. | Exact | DER-13, DER-30 (uses), wdp/cochains.py | REFERENCE | Thin wrappers. One test (length mismatch is refused). |
| homology/chain.rs, homology/cochain.rs | Type aliases for graded vectors, plus tests of add, sub, scalar multiple and digest. | Exact | none | REFERENCE | Tests are real but pin only vector-space arithmetic. Hash tests check determinism and one inequality only. |
| homology/chain_complex.rs | Three-term chain complex C_2→C_1→C_0; refuses unless shapes fit and d1·d2 = 0. | Exact | DER-13, DER-30, DER-91 | REFERENCE | Depends on two external crates (`::linear_algebra`, `engine_homology`) at lines 31, 72, 140; a port must cut these. Tests check acceptance, one violation (d1·d2 = 2) and shape errors. |
| homology/cochain_complex.rs | Three-term cochain complex C^0→C^1→C^2; refuses unless d1·d0 = 0. Carries a caller-supplied provenance label. | Exact | DER-13, DER-30, DER-38, TFQ-0542 | FILLS-GAP | The provenance label is only checked for being non-blank (line 30); it verifies nothing, and the doc says so. Tests as for chain_complex. |
| homology/rank_certificate.rs | Rank of a rational matrix by row reduction, returned with a checkable certificate: M = UV, LU = I_r, VR = I_r. The checker replays the three products and does not trust the elimination. Also a Gauss–Jordan inverse. Cell and operation budgets. | Exact | DER-51, TFQ-0546 (ranks behind Q^1 and H^1); in spirit DER-253 (certificates with supplied inverses); code/python wdp/cochains.py, wdp/obstruction.py use ranks without certificates | FILLS-GAP | Sound: the three identities do force rank = r. Tests are real: all 729 ternary 2×3 matrices and their transposes against integer 2×2 minors (line 990); all 81 ternary 2×2 inverses against the adjugate (line 1001); each identity broken in turn (line 715). Budget counts do not bound bit growth; the doc says so. Default refuses matrices over 4096 cells (line 29). |
| homology/exact_carrier.rs | `graph_carrier`: signed incidence d0 (edge row −1 at source, +1 at target) and triangle rows d1 = (a,b) + (b,c) − (a,c) from node, edge and triangle lists; refuses self loops, parallel edges, missing edges. Second facade over the same carrier. | Exact | code/python wdp/cochains.py (`d0_matrix`, `d1_matrix`, `check_nilpotence_d1_d0`), po/simplicial.py; DER-13, DER-30, TFQ-0542, TFQ-0692 | PORT-NOW (wdp/cochains.py) | Tests compute: single edge (Q^1 = 0), path (0), hollow triangle (Q^1 = 1, H^1 = 1), filled triangle (Q^1 = 1, H^1 = 0), d1·d0 ≠ 0 refused, zero weight refused. The `Carrier` wrapper here duplicates homology/mod.rs; port one. `dim_h1` (line 69) subtracts unchecked, safe by the constructor check. No d2 here; wdp/cochains.py has `d2_matrix`. |
| homology/exact_scalar.rs | Admission of canonical rationals (positive denominator, lowest terms) and a bounded check that a matrix product is zero without storing the product. | Exact | none (support for the carrier) | REFERENCE | Test at line 193 compares the zero-product verdict with an integer oracle over every ternary matrix pair of three small shapes. Digest test rebuilds the byte frame by hand. Needed only if the carrier is ported with raw-rational inputs. |
| homology/graded_vector.rs | Coefficient vector tagged with degree, basis name and a sealed chain/cochain kind; add, sub, scalar multiple refuse mixed degree or basis. | Exact | none | REFERENCE | No tests in the file (tested through chain.rs and cochain.rs). Doc comments say "chain" for both kinds; harmless. |
| homology/simplicial.rs | Finite simplicial complex closed under faces (≤16 vertices per simplex, ≤65,535 faces); signed boundary matrix d_k with sign (−1)^i for the i-th removed vertex; coboundary as its transpose; checks d∘d = 0 in every degree; Euler characteristic; rational Betti numbers b_k = dim C_k − rank d_k − rank d_{k+1} with certified ranks. | Exact | code/python po/simplicial.py (`SimplicialComplex`), wdp/cochains.py (`d2_matrix`, `check_nilpotence_d2_d1`); DER-13, DER-30, DER-91, IMG-01; lean4 WitnessedDifference/HigherSimplicialCohomology.lean | PORT-NOW (po/simplicial.py) | Tests compute: 4-simplex face counts 5,10,10,5,1 and χ = 1; Betti vectors of hollow triangle (1,1), disk (1,0,0), tetrahedron boundary (1,0,1), 4-ball; d∘d = 0 entry by entry on the 4- and 5-simplex. `verify_boundary_law_at` (line 428) returns Ok(true) or an error, never Ok(false). `from_maximal_simplices` (line 244) discards the orientation sign of its inputs; the complex does not depend on it. Rational Betti only: torsion is invisible (compare ERRATA, UD₂(K₅)). |
| homology/l5a_challenges.rs (tests) | Pins: mixed basis/degree/kind arithmetic is refused; forged serialised carriers are refused; each broken rank identity is refused; rank d0 + rank d1 = dim C^1 does not replace d1·d0 = 0 (line 168); rank of a matrix with a 2^200 entry; all 81 ternary 2×2 ranks against the determinant; all 64 graphs on four vertices have dim H^1 = E − V + components (line 214). | Exact | DER-51, TFQ-0546, TFQ-0542 | REFERENCE | The assertions do check the claims: the component count is an independent label-merging oracle (line 235), not the code under test. Worth carrying over as acceptance tests if the carrier is ported. |
| homology/witness.rs | Plain records of hashes and dimensions written after a law check elsewhere. | n/a | none | SUSPECT (tests), SKIP (code) | Lines 201 and 213: `test_homology_witness_fields` and `test_cohomology_witness_fields` build a struct literal and assert its own fields back; line 187 the same for two shapes. They check nothing. `HomologyWitness`/`CohomologyWitness` (lines 160, 170) store ker, im and homology dimensions with no check that homology = ker − im; the module doc admits this. Receipt plumbing, not theory. |
| homology/errors.rs | Error enum for the homology module. | n/a | none | SKIP | Plumbing. Three tests check display strings and one conversion. Carries Smith-form and non-integral-map variants that no file in this directory raises. |
| homology/hashing.rs | blake3 digests with domain tags for matrices, vectors, weights, manifests. | n/a | none | SKIP | Serialization. Comment at line 145 says "v2" but the tag hashed at line 149 is `TFQM.CarrierManifest.v1`; comment and tag disagree. `hash_cochain_witness` (line 185) is not called from any file read in this directory. Tests check determinism, inequality and two hand-built byte frames. |
| homology/ids.rs | Newtype ids (nonzero u64), basis names, degree with checked ±1. | n/a | none | SKIP | Plumbing. `boundary_lowers_degree_by_one` (line 198) and `identifier_kinds_round_trip` (line 212) are run-time checks of facts about i32 and type names, not homology. Doc line 4 names `omega_homology`, a different crate. |

## theory_of_finite_quantum_mechanics/code/rust/src/qm (e45ed2e13), files read so far

| Path | What it computes | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| qm/obstruction_calc.rs | Lexicographic comparison of obstruction points (Φ1, then Γ2, then optional Ξ); ranks candidate branches; sums ledger weights by observer class; a five-item import checklist; a five-flag "licensed lift" record. | Exact (rational) | loosely TFQ-0003, TFQ-0595, TFQ-0695; not wdp/obstruction.py (that file solves the L1 quotient LP; this file only compares numbers already computed) | REFERENCE | No tests in the file. Line 138: the field named `probabilities` is each improvement divided by the total improvement in the best tier; it is a normalised score, not a probability derived from anything. `terminalize_reconstruction` (line 182) is a set difference against a fixed list of five names. Depends on five outside crates (`engine_number_theory`, `engine_solvers`, `engine_quantum_physics`, `engine_policy`, `::linear_algebra`), so it cannot be lifted alone. |
| qm/campaigns/cochain.rs | One fixed triangle: the 3×3 integer matrix [[-1,0,1],[1,-1,0],[0,1,-1]] times (1,1,1) is zero, computed two ways (matrix product and a hand-written telescope) with checked i64. | Exact (i64) | DER-13, TFQ-0692 | SKIP (one hard-coded instance of what homology/simplicial.rs does in general) | Line 87 `equivalent_square_matches` compares `verify()` with `verify()`; it cannot fail. The telescope at line 121 equals the matrix product only for the unflipped matrix, so "NotExact" is really a check on the matrix, not on the chain. The provenance string cites `lean4/FiniteCochain.lean` in the legacy repo. Tests do run the computation and three refusals. |
| qm/campaigns/contextuality_f2.rs | Largest independent set of the 5-cycle by brute force over 32 masks (= 2). | Exact | none (KCBS-style exclusivity; nearest are DER-116, DER-201 but neither states this) | SUSPECT | Line 7: the "fractional" bound 5/2 is a literal, not computed (no LP, no fractional packing). Line 8: `edge` is 1/2 + 1/2 compared with 1, a literal checked against itself. Only the independence number is computed. The file name says F2; nothing here is over F2. No tests. |
| qm/campaigns/mermin_peres.rs | Mermin–Peres square with two-qubit Paulis stored as (x bits, z bits, power of i): multiplies each row and column, finds all three row products +I, column products +I, +I, −I; then brute-forces 512 sign tables and finds none. | Exact (bits and Z/4 phase) | DER-116, DER-164, DER-260; lean4 WitnessedDifference/PauliStrings.lean, ContextParityCertificates.lean, CfNegativeMassFixtures.lean | FILLS-GAP (DER-260, DER-116) | Checked by hand: the phase rule at line 56 (extra 2 when left z meets right x) is right for i^p X^x Z^z, Y = iXZ is encoded right, and the products come out as stated. Weak link: the parity system at lines 95–100 is typed in by hand and is not built from the phases computed above it. No tests in the file. |
| qm/domain/primitive_difference.rs | `delta = y − x` on i64 with overflow checks; `sample_cocycle` checks antisymmetry and (y−x)+(z−y) = z−x on five integers. | Exact (i64) | none. Do not match to DER-01 or TFQ-0325 by name | REFERENCE | The identity checked holds for all integers, so the check on 125 triples shows only that checked subtraction works. This is not the two-slot primitive difference of DER-01. No tests. |

## Linear algebra files read so far

| Path | What it computes | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| omega_linear_algebra/src/exact_field/neville_aitken.rs (anomalon cdbd787a9f) | Neville–Aitken value at a point of the interpolating polynomial through each prefix of the nodes; the same recurrence on rational intervals (conservative); a Lagrange-weight interval image (tight); interval add, scale, divide, intersect. All under an operation budget. | Exact (BigRational) | DER-181 (Neville extrapolation exact on polynomial data), DER-179, DER-180; lean4 FiniteToContinuum/EnclosureAlgebra.lean | FILLS-GAP (DER-181) for the code; SUSPECT for its test | Code is sound: sign-aware interval scaling, duplicate nodes refused, division by zero refused. The doc says correctly that no remainder or limit is supplied. SUSPECT: the only test (line 318) asserts `Ok(1).is_ok()` and `Err(..).is_err()` on literals and never calls the module, while line 313 records "Mutation Accounting: killed=6". That record is not backed by anything in the file. Needs `rational_bareiss::RationalBudget` (not read). ERRATA cross-reference: the wrong Neville value 99562368/35 is in PFP `wdp_joint_continuum.rs`, not here. |
| linear_algebra/interpolation.rs (TFQM e45ed2e13) | Same functions as neville_aitken.rs with docs removed and helper functions inlined. | Exact | DER-181 | SKIP (duplicate of omega_linear_algebra/src/exact_field/neville_aitken.rs) | One difference: `interval_divide` charges 2 budget units (line 113), the anomalon copy charges 1. Its one test (line 244) checks [1,2]/2 = [1/2,1] and a budget count of 12. No test calls any interpolation function in either copy. |
| linear_algebra/second_jet.rs (TFQM) | Product of two matrix 2-jets (A, A′, A″): (AB)″ = A″B + 2A′B′ + AB″. | Exact (generic field) | lean4 ProjectionObstruction/Factorization/ShortTimeJets.lean; TFQ-0681; possibly code/python po/caqd.py (not compared line by line) | REFERENCE | The Leibniz rule is right. No tests. Depends on the crate's `matrix` helpers. |

## Search-only leads (from grep, files NOT read; not verdicts)

- ERRATA cross-reference: `verify_pseudo_state_diagonal_witness` is at qm/campaigns/gleason.rs line 364 (TFQM). ERRATA already lists it as a weaker witness than ρ₂. The file was not read.
- No definition of `stone_von_neumann_census`, `verify_central_character_classification`, `ising_f`, `has_y_junction_exchange_cycle`, or any Mednykh value was found by name in this slice's directories, so those ERRATA items live in other slices.
- The vacuous test module pattern found in neville_aitken.rs (`mod l4_mutation_checks_*`, asserting on literal Ok/Err values) also appears by name in 19 anomalon files of this slice: omega_homology block_embedding.rs:142, declared_incidence.rs:182, f2_cohomology.rs:410, finite_poset.rs:1321, finite_rational_homology.rs:340, homological_perturbation.rs:575, integral_chain_equivalence.rs:713, observed_2category.rs:236, permutohedral.rs:887, restriction_dga.rs:414, square_lattice.rs:350; omega_linear_algebra exact_field/tensor_projector.rs:723, exact_pfaffian.rs:91, gauge_pair_transport.rs:226, linear_algebra/graph_laplacian.rs:138, pair_table_canonical.rs:103, regge_exact/mod.rs:124, row_constraint_implication.rs:173 (and neville_aitken.rs:316, read). Only the neville_aitken.rs body was read; the others need checking by whoever reads them.
- Files in this slice that mention f64 or f32 (to check for floats where exactness is claimed): omega_homology bottleneck_distance, boundary_trace, coboundary_matrix, cochain_primitive_difference, cup_product, cycle_aware, cycle_space_projector, dgla, lefschetz, l_infinity_operad, maurer_cartan, numerical_dual_witness, primal_residual, representative_cycle, transition_scorer, wasserstein_distance; omega_linear_algebra exact_field/matrix.rs, hermitian_eigen, linear_algebra/{complex_matrix, density, eigen, graph_laplacian, hermitian_mul, image_kernel, l1_additivity, rank, support_operations, vector_space}, packed_hermitian, regge_exact/mod.rs, scalars.rs; TFQM qm/campaigns/{engine_bridge, mub_reports, tower_completion}.rs, qm/group_param.rs. A mention may be a refusal of floats; none of these was read.

## Not read

377 of 404 files (141,603 of 148,565 lines) were not read. Reason: the slice is about 2.2 million tokens of source, far beyond one reviewer context, and the attempt to split it across 20 sub-reviewers was refused because the session was already at its limit of 20 concurrent agents. No verdict is given for any file below. Ready-made lists for re-dispatch (at most 8,000 lines each, path<TAB>lines) are in the session scratchpad as slice09_parts/remaining_01.txt … remaining_19.txt.

```
anomalon/omega_engine/crates_rs/omega_homology/src/alpha_complex.rs
anomalon/omega_engine/crates_rs/omega_homology/src/a_infinity_algebra.rs
anomalon/omega_engine/crates_rs/omega_homology/src/barcode.rs
anomalon/omega_engine/crates_rs/omega_homology/src/block_embedding.rs
anomalon/omega_engine/crates_rs/omega_homology/src/bockstein_homomorphism.rs
anomalon/omega_engine/crates_rs/omega_homology/src/bottleneck_distance.rs
anomalon/omega_engine/crates_rs/omega_homology/src/boundary.rs
anomalon/omega_engine/crates_rs/omega_homology/src/boundary_map.rs
anomalon/omega_engine/crates_rs/omega_homology/src/boundary_trace.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cap_product.rs
anomalon/omega_engine/crates_rs/omega_homology/src/carrier.rs
anomalon/omega_engine/crates_rs/omega_homology/src/carrier_manifest.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cech_gate.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cell_grammar.rs
anomalon/omega_engine/crates_rs/omega_homology/src/certificates.rs
anomalon/omega_engine/crates_rs/omega_homology/src/chain.rs
anomalon/omega_engine/crates_rs/omega_homology/src/chain_complex.rs
anomalon/omega_engine/crates_rs/omega_homology/src/chain_map.rs
anomalon/omega_engine/crates_rs/omega_homology/src/clearing_optimization.rs
anomalon/omega_engine/crates_rs/omega_homology/src/clique_complex.rs
anomalon/omega_engine/crates_rs/omega_homology/src/coboundary.rs
anomalon/omega_engine/crates_rs/omega_homology/src/coboundary_matrix.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cochain.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cochain_complex.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cochain_primitive_difference.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cochain_realization.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cocycle.rs
anomalon/omega_engine/crates_rs/omega_homology/src/coefficient_domain.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cohomology.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cohomology_algebra.rs
anomalon/omega_engine/crates_rs/omega_homology/src/contract_property_witnesses.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cup_product.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cycle.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cycle_aware.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cycle_basis.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cycle_space_projector.rs
anomalon/omega_engine/crates_rs/omega_homology/src/cyclic_phase.rs
anomalon/omega_engine/crates_rs/omega_homology/src/declared_incidence.rs
anomalon/omega_engine/crates_rs/omega_homology/src/deformation_complex.rs
anomalon/omega_engine/crates_rs/omega_homology/src/dgla.rs
anomalon/omega_engine/crates_rs/omega_homology/src/diagram_plotting.rs
anomalon/omega_engine/crates_rs/omega_homology/src/dipha_io.rs
anomalon/omega_engine/crates_rs/omega_homology/src/directed_multigraph.rs
anomalon/omega_engine/crates_rs/omega_homology/src/discrete_morse_complex.rs
anomalon/omega_engine/crates_rs/omega_homology/src/discrete_morse_function.rs
anomalon/omega_engine/crates_rs/omega_homology/src/dowker_complex.rs
anomalon/omega_engine/crates_rs/omega_homology/src/error.rs
anomalon/omega_engine/crates_rs/omega_homology/src/errors.rs
anomalon/omega_engine/crates_rs/omega_homology/src/exact_betti.rs
anomalon/omega_engine/crates_rs/omega_homology/src/exact_carrier.rs
anomalon/omega_engine/crates_rs/omega_homology/src/e_infinity_operad.rs
anomalon/omega_engine/crates_rs/omega_homology/src/f2_cohomology.rs
anomalon/omega_engine/crates_rs/omega_homology/src/filtered_complex.rs
anomalon/omega_engine/crates_rs/omega_homology/src/filtration.rs
anomalon/omega_engine/crates_rs/omega_homology/src/finite_cliques.rs
anomalon/omega_engine/crates_rs/omega_homology/src/finite_directed_graph.rs
anomalon/omega_engine/crates_rs/omega_homology/src/finite_poset.rs
anomalon/omega_engine/crates_rs/omega_homology/src/finite_rational_homology.rs
anomalon/omega_engine/crates_rs/omega_homology/src/gradient_path.rs
anomalon/omega_engine/crates_rs/omega_homology/src/graph_carrier.rs
anomalon/omega_engine/crates_rs/omega_homology/src/graph_coloring.rs
anomalon/omega_engine/crates_rs/omega_homology/src/graph_f2.rs
anomalon/omega_engine/crates_rs/omega_homology/src/gudhi_io.rs
anomalon/omega_engine/crates_rs/omega_homology/src/hash.rs
anomalon/omega_engine/crates_rs/omega_homology/src/hashing.rs
anomalon/omega_engine/crates_rs/omega_homology/src/homological_contract_alignment.rs
anomalon/omega_engine/crates_rs/omega_homology/src/homological_perturbation.rs
anomalon/omega_engine/crates_rs/omega_homology/src/homology.rs
anomalon/omega_engine/crates_rs/omega_homology/src/homology_class.rs
anomalon/omega_engine/crates_rs/omega_homology/src/homology_computer.rs
anomalon/omega_engine/crates_rs/omega_homology/src/ids.rs
anomalon/omega_engine/crates_rs/omega_homology/src/integral_chain_complex.rs
anomalon/omega_engine/crates_rs/omega_homology/src/integral_chain_equivalence.rs
anomalon/omega_engine/crates_rs/omega_homology/src/interleaving_distance.rs
anomalon/omega_engine/crates_rs/omega_homology/src/join_complex.rs
anomalon/omega_engine/crates_rs/omega_homology/src/lambda_graph.rs
anomalon/omega_engine/crates_rs/omega_homology/src/lefschetz.rs
anomalon/omega_engine/crates_rs/omega_homology/src/lib.rs
anomalon/omega_engine/crates_rs/omega_homology/src/link_star.rs
anomalon/omega_engine/crates_rs/omega_homology/src/l_infinity_operad.rs
anomalon/omega_engine/crates_rs/omega_homology/src/mapping_cone.rs
anomalon/omega_engine/crates_rs/omega_homology/src/mapping_cylinder.rs
anomalon/omega_engine/crates_rs/omega_homology/src/matrix.rs
anomalon/omega_engine/crates_rs/omega_homology/src/matrix_reduction.rs
anomalon/omega_engine/crates_rs/omega_homology/src/maurer_cartan.rs
anomalon/omega_engine/crates_rs/omega_homology/src/mayervietoris_ss.rs
anomalon/omega_engine/crates_rs/omega_homology/src/morse_smale.rs
anomalon/omega_engine/crates_rs/omega_homology/src/numerical_dual_witness.rs
anomalon/omega_engine/crates_rs/omega_homology/src/observed_2category.rs
anomalon/omega_engine/crates_rs/omega_homology/src/permutohedral.rs
anomalon/omega_engine/crates_rs/omega_homology/src/perseus_io.rs
anomalon/omega_engine/crates_rs/omega_homology/src/persistence_diagram.rs
anomalon/omega_engine/crates_rs/omega_homology/src/persistence_pairing.rs
anomalon/omega_engine/crates_rs/omega_homology/src/persistent_homology.rs
anomalon/omega_engine/crates_rs/omega_homology/src/phat_io.rs
anomalon/omega_engine/crates_rs/omega_homology/src/ph_matrix_reduction.rs
anomalon/omega_engine/crates_rs/omega_homology/src/poset_census.rs
anomalon/omega_engine/crates_rs/omega_homology/src/presentation_symmetry.rs
anomalon/omega_engine/crates_rs/omega_homology/src/primal_residual.rs
anomalon/omega_engine/crates_rs/omega_homology/src/primitive_decomposition.rs
anomalon/omega_engine/crates_rs/omega_homology/src/quotient.rs
anomalon/omega_engine/crates_rs/omega_homology/src/relative_chain_map.rs
anomalon/omega_engine/crates_rs/omega_homology/src/relative_complex.rs
anomalon/omega_engine/crates_rs/omega_homology/src/relative_homology.rs
anomalon/omega_engine/crates_rs/omega_homology/src/representative_cycle.rs
anomalon/omega_engine/crates_rs/omega_homology/src/restriction_dga.rs
anomalon/omega_engine/crates_rs/omega_homology/src/scalar.rs
anomalon/omega_engine/crates_rs/omega_homology/src/serialization.rs
anomalon/omega_engine/crates_rs/omega_homology/src/serre_spectral_sequence.rs
anomalon/omega_engine/crates_rs/omega_homology/src/simplicial.rs
anomalon/omega_engine/crates_rs/omega_homology/src/smith_normal_form.rs
anomalon/omega_engine/crates_rs/omega_homology/src/sparse_filtration.rs
anomalon/omega_engine/crates_rs/omega_homology/src/spectral_sequence.rs
anomalon/omega_engine/crates_rs/omega_homology/src/square_lattice.rs
anomalon/omega_engine/crates_rs/omega_homology/src/subdivision.rs
anomalon/omega_engine/crates_rs/omega_homology/src/suspension.rs
anomalon/omega_engine/crates_rs/omega_homology/src/tests/mod.rs
anomalon/omega_engine/crates_rs/omega_homology/src/transition_scorer.rs
anomalon/omega_engine/crates_rs/omega_homology/src/tree_cochain.rs
anomalon/omega_engine/crates_rs/omega_homology/src/tree_cochain_loop.rs
anomalon/omega_engine/crates_rs/omega_homology/src/tree_cochain_wire.rs
anomalon/omega_engine/crates_rs/omega_homology/src/trichotomy_witness.rs
anomalon/omega_engine/crates_rs/omega_homology/src/twist_algorithm.rs
anomalon/omega_engine/crates_rs/omega_homology/src/upper_triangular_pairs.rs
anomalon/omega_engine/crates_rs/omega_homology/src/vietoris_rips.rs
anomalon/omega_engine/crates_rs/omega_homology/src/wasserstein_distance.rs
anomalon/omega_engine/crates_rs/omega_homology/src/witness.rs
anomalon/omega_engine/crates_rs/omega_homology/src/witness_complex.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/backend/basic_matrix.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/backend/mod.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/basic_matrix_serde.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/basis.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/change_basis.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/choice.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/contract_property_witnesses.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/determinant.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/characteristic_polynomial.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/commutant.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/complex_tensor/tests.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/complex_tensor.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/congruence.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/elimination.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/involution.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/laws.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/matrix.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/mod.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/ordered.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/pseudoinverse.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/rational_bareiss.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/second_order_jet.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/tensor_projector.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/test_support.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_ldlt.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_pfaffian.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_repair.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/finite_cochain_map.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/gauge_pair_table.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/gauge_pair_transport.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/hermitian_eigen.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/image_kernel.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/lib.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/complex_matrix.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/density.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/eigen.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/gram_schmidt.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/graph_laplacian.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/hermitian_mul.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/hermitian_mul_blocked.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/homology_basis.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/image_kernel.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/incidence_matrix.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/l1_additivity.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/mod.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/module.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/norm.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/projector.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/rank.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/sparse_operator.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/support_operations.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/vector_space.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/vec_category.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/vec_monoidal.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/vec_types.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_map.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/linear_observer_presentation.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/packed_hermitian.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/pair_table_canonical.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/proof.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/regge_exact/bivector.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/regge_exact/cayley_menger.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/regge_exact/gaussian.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/regge_exact/mod.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/regge_exact/so4.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/row_constraint_implication.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/scalars.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/self_adjoint.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/semiring_lumpability.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/semiring_matrix.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/similarity.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/smith_normal_form.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/tensor/mod.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/tensor/partial_transpose.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/tensor/tensor.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/tensor/tensor_view.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/vector/mod.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/vector/row_vector.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/vector/vector.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/vector/view.rs
anomalon/omega_engine/crates_rs/omega_linear_algebra/src/vector/view_mut.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/bareiss_det.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/basic_matrix.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/char_poly.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/commutant.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/complex_tensor/tests.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/complex_tensor.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/compositum_deg.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/congruence.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/cyclo_density.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/elimination.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/entropy_dichotomy.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/field_factors.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/field_squares.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/image_kernel.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/involution.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/json_admission.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/laws.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/matrix.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/mod.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/ordered.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/poly_roots.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/provider_scalars.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/pseudoinverse.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/quintic_split.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/rational_factors.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/scalars.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/smith_form.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/spectral_factors.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/splitting_deg.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/tensor_proj.rs
theory_of_finite_quantum_mechanics/code/rust/src/linear_algebra/test_support.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/api.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/born_effect_valuation.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/born_hermitian_valuation.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/bridge.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/advanced_targets.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/atomic_dirac.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/audit_map.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/axiom_selection.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/boost_composition.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/born_gleason.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/born_normalization.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/bound_spectra.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/branch_finegraining.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/buildability.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/busch_effects.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/cancellations.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/carrier.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/causal_order.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/channel_census.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/clock_tower_control.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/commuting_obs.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/composite_mub.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/context_barrier.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/context_parity.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/context_thresholds.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/continuum.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/continuum_lift.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/cptp_channel.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/density_matrix.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/derivation_closure.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/discrete_dynamics.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/discrete_walk.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/dressed_qed.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/dynamics.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/dynamics_dichotomy.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/electroweak_dfm.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/embedding_relativity.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/engine_bridge.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/everett.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/everett_tree.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/expressibility.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/finite_geometry_host.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/finite_qm_engine.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/foundational_targets.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/foundations.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/four_wall_operad.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/frame_function.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/gleason.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/gleason_cyclotomic.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/growth_refinement.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/heisenberg_unique.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/higher_dim.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/higher_entangle.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/holonomy_bridge.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/import_bundle.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/interference.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/lattice_gauge.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/locality_limit.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/lorentz_boost.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/matrix_recovery.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/mod.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/mub_reports.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/nonabelian_dfm.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/norm_frontier.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/no_signalling.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/operational_closure.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/page_wootters.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/pauli_spin_stat.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/phase_fiber.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/qcd_confinement.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/qc_self_obstruction.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/qed_hadronic.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/quadratic_readout.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/quantum_correlation.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/quantum_protocols.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/quantum_walk.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/ravera_dfm.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/refinement_tower.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/regge_gravity.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/residual_density.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/rotation_groups.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/rungs.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/sector_conditioning.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/separating_preds.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/simplicial_qm.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/spectral_claims.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/stabilizer_codes.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/stinespring.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/symanzik_two_forest.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/tensor_correlation.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/terminal_price_list.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/toric.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/tower.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/tower_completion.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/vacuum_polarization.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/ward_takahashi.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/campaigns/weyl_ccr_residual.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/causal_prices.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/cli.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/dag_witnesses.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/discrete_time_stone.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/domain/cyclotomic_tower.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/domain/finite_spinfoam_model.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/domain/gaussian_rational.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/domain/mod.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/domain/primitives.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/domain/simplicial_entropy_schedule.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/entropy_bounds.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/entropy_solver.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/entrypoints/consolidate.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/entrypoints/embeddings.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/entrypoints/mod.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/entrypoints/replay_receipts.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/entrypoints/replay_review.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/entrypoints/review_estate.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/entrypoints/score_block.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/entrypoints/verify_exec.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/evidence.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/evidence_routes.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/exact_token.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/finite_spinfoam.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/finite_wigner.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/finite_witness.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/group_param.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/hilbert_lift_completion.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/inner_product_uniqueness.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/legacy_suites.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/mod.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/observer_functor.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/packet_protocol.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/quantum_packet.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/report_fiber.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/simplicial_grav.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/suites.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/textbook_problems.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/tower_walk.rs
theory_of_finite_quantum_mechanics/code/rust/src/qm/u1_phase_completion.rs
```

## Top findings

Coverage first: only 27 of 404 files were read. These findings cover the TFQM `homology` directory (complete, 19 files) and eight other files. Nothing is claimed about the other 377.

- PORT-NOW: TFQM homology/simplicial.rs matches code/python po/simplicial.py and the d2 part of wdp/cochains.py. Exact boundary matrices in every degree, d∘d = 0 checks, Euler characteristic, rational Betti numbers with certified ranks. Its tests compute known Betti vectors (hollow triangle, disk, 2-sphere, 4-ball).
- PORT-NOW: TFQM homology/exact_carrier.rs `graph_carrier` matches wdp/cochains.py (`d0_matrix`, `d1_matrix`, `check_nilpotence_d1_d0`). Signed incidence from node, edge and triangle lists, with refusals for loops, parallel edges and missing edges.
- FILLS-GAP: TFQM homology/carrier.rs with homology/mod.rs and cochain_complex.rs give a checked carrier C^0→C^1→C^2 with positive weights, dim Q^1 = c1 − rank d0 and dim H^1 (DER-51, TFQ-0546). Omega Codex has no Rust for this.
- FILLS-GAP: TFQM homology/rank_certificate.rs gives rank over Q with a certificate M = UV, LU = I, VR = I that a checker replays. Tested against integer minors on all 729 ternary 2×3 matrices. Related in kind to DER-253.
- FILLS-GAP: anomalon omega_linear_algebra/src/exact_field/neville_aitken.rs computes exact Neville–Aitken values and rational interval enclosures (DER-181, DER-179, DER-180). It needs `rational_bareiss::RationalBudget`, which was not read. The TFQM copy linear_algebra/interpolation.rs is a duplicate.
- FILLS-GAP: TFQM qm/campaigns/mermin_peres.rs multiplies two-qubit Paulis with Z/4 phases and finds the Mermin–Peres sign clash (DER-260, DER-116). Small and exact; the parity system at lines 95–100 is typed by hand.
- Acceptance tests worth keeping if the carrier is ported: TFQM homology/l5a_challenges.rs, in particular line 214 (all 64 graphs on four vertices, dim H^1 = E − V + components, against an independent oracle) and line 168 (a rank count does not replace d1·d0 = 0).
- SUSPECT: anomalon omega_linear_algebra/src/exact_field/neville_aitken.rs line 318. The only test asserts on literal `Ok(1)` and `Err(..)` and never calls the module, yet line 313 records "killed=6" mutations. A name search finds the same `l4_mutation_checks_*` module in 18 more anomalon files of this slice (listed under search-only leads); they were not read.
- SUSPECT: TFQM qm/campaigns/contextuality_f2.rs line 7. The fractional bound 5/2 for the 5-cycle is a literal; only the independence number 2 is computed. Nothing in the file is over F2.
- SUSPECT: TFQM homology/witness.rs lines 187, 201, 213. Three tests build a struct and assert its own fields. `HomologyWitness` stores ker, im and homology dimensions with no check that they agree.
- SUSPECT (minor): TFQM qm/campaigns/cochain.rs line 87 compares `verify()` with `verify()`.
- SUSPECT (minor): TFQM homology/hashing.rs line 145 comment says v2, line 149 hashes the tag `...CarrierManifest.v1`.
- Naming trap: TFQM qm/domain/primitive_difference.rs is integer subtraction, not the primitive difference of DER-01. TFQM qm/obstruction_calc.rs line 138 calls normalised improvement sizes `probabilities`.
- Porting cost: TFQM homology/chain_complex.rs and qm/obstruction_calc.rs import outside crates (`::linear_algebra`, `engine_homology`, `engine_number_theory`, `engine_solvers`, `engine_policy`, `engine_quantum_physics`). The carrier, rank certificate and simplicial files need only the crate's own `BasicMatrix<Q>`.
- ERRATA cross-reference located but not read: `verify_pseudo_state_diagonal_witness` at TFQM qm/campaigns/gleason.rs line 364.
