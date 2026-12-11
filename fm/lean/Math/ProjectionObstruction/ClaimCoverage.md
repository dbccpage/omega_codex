# Lean coverage for PO-000 and GS-000

The tables account for the claim IDs in the two paper ledgers, the PO-000
extension requirements, and additional topics named in the manuscripts.
Each row gives the statement reached by Lean or the remaining obligation.
The paper editions and their recorded receipts are available at the source
links. [PO-000 ledger][po] · [GS-000 ledger][gs]

**Lean** means the stated result or concrete witness has a source in Aleph or
Math. **Partial** identifies the checked substatement or specialization.
**Paper Lean** identifies a declaration in the paper deposit, with its own
toolchain and verification record. **Written** identifies a mathematical
claim recorded in prose that still needs the matching Lean proof.
**Terms** identifies a definition, hypothesis, scope statement, or evidence
record. **Open** follows the paper's stated research boundary. A finite replay
is evidence for its supplied instance.

## Repository proof status · 2026-12-11

The GS manuscript and claim ledger report the status of their deposited proof
edition. The repository's Math modules now derive basis equality from
coordinate permutations, construct the directed edge action and its orbit
quotient, and verify the real power-gauge counterexample for every $0<p<1$.
Under a fixed profile the full vector of local scores determines the weighted
total. The single unweighted score determines it exactly when the edge
weights are uniform. [Real coordinate additivity][gsorbit] ·
[Directed classification and descent][gsdirected] · [PowerGauge][powergauge]

GS-000 derives the local coordinate ℓ¹ form before summing weighted edge
scores. PO-000 starts with a declared local gauge and derives replica
aggregation on those terms. In its quantum application the local gauge is
the Schatten-1 norm of the operator defect. The real unit-edge collision
isolates the effect of discarding the edge labels. [GS descent][gsdirected] ·
[PO-000 replica hierarchy][replicadeposit]

In PO-000, the deposited affine proof uses supplied linear approximations.
The Math calculus result starts from Fréchet derivatives on an open chart
domain. The concrete matrix jets use the sum of absolute entries. For the
all-ones $2×2$ matrix that sum is four, while its singular values are two and
zero. To obtain Theorem 5.1 on the paper's terms, a proof must connect the
complex density-state evolution to its partial traces, remove the product
tangent terms, establish the support-sensitive trace-norm derivative bounds
and apply Taylor's theorem to the resulting edge defect.
[Math paper bridge][papercore] · [LocalDifferentiableRetraction][localretraction] ·
[ShortTimeJets][jets]

### Verification

From the repository root with the toolchains pinned in each Lake package:

```sh
lake -d fm/lean build +Aleph +ProjectionObstruction.AlephBridge \
  +ProjectionObstruction.Factorization.IsingBond
lake -d fm/lean/Math/aleph_mathlib_bridge build ProjectionPaperCore \
  GaugeClassificationMathlib +ProjectionObstruction.GaugeRigidity.DirectedCoordinateAdditivity \
  +ProjectionObstruction.Factorization.LocalDifferentiableRetraction \
  +ProjectionObstruction.GaugeRigidity.PowerGauge
```

Both commands passed on the sources in this update (442 and 2,412 jobs).
The small Math bridge command explicitly includes the deposited replica,
affine, defect-transfer and uncertainty proofs. The main Math package also
registers the same deposit roots for its `ProjectionObstruction` modules.
The broad Math package's compatibility bootstrap needs the patch tree and
external checkouts. The explicit bridge verifies the proof sources here.

Lean's `#print axioms` reports `propext`, `Classical.choice` and `Quot.sound`
for `existsUnique_directed_orbit_weights`, `orbit_tally_faithful_of_positive`,
`directed_path_unequal_weights`, `weighted_total_obstruction`,
`weighted_total_factors_iff_uniform`, and
`nonconstant_fderiv_obstructs_affine_on_open`.

### Remaining proof sequence

- **GS-000** needs the real CE1–CE3 witnesses on their retained terms and
  weighted coarea on arbitrary real potentials. The finite threshold
  identity would give existence of a binary minimizer for the two-terminal
  problem. Cross-graph LGGR and the dynamical PCC question retain their own terms.
- **PO-000** needs the operator and Taylor proof for Theorem 5.1, followed by
  the real TFIM rate $2|J|$ and the all-time even-ring purity law. The
  physical observer mapping and real repair quotient also need a common
  carrier for the distance bound. Continuous numerical certificates need
  controlled integration, quadrature, and arithmetic errors.

## PO-000 — Projection Obstruction

| Claim IDs | Coverage | Lean owner or remaining obligation |
| --- | --- | --- |
| A1 | Partial | `leftover_with_still_picture` gives a finite residual even with stationary projected motion. `tally_lower_of_active_edges` gives the counting step. The composite normal-bundle and positive short-time density statement remains written. [ProjectionFactor][factor] · [ContractiveObservers][observers] |
| A2 | Terms | The observation map is supplied in §7.2. Instantiating it on physical edge residuals is a separate obligation per model. [PO-000 ledger][po] |
| A3 | Partial | `nonzero_period_not_exact` gives a concrete refusal on an oriented integer cycle. Applying it to a physical residual requires its declared adapter. [CyclePeriod][cycle] |
| A4, A5, A6, A7 | Terms | Authority, host assumptions, scope and evidentiary status. The numerical package records finite replays. [PO-000 ledger][po] |
| B1, B2 | Partial | `cob` and `sumNu` construct the finite list model. `IntegerCochains` gives an integer cochain complex. The arbitrary covering-edge restriction diagram remains the more general paper definition. [ObserverVisibility][visibility] · [IntegerCochains][integer] |
| B3 | Lean, discrete and rational | `swapStep_add` gives the finite model. `shear_add` and `diagonal_section` give an additive rational-time linear shear and a retraction. Both projected families fail composition at the displayed times. [ProjectedEvolution][evolution] |
| B4 | Terms | The cochain complex in `IntegerCochains` explicitly supplies both differentials. A native edge record alone leaves the next differential unspecified. [IntegerCochains][integer] |
| C1 | Lean for Theorem 3.1, partial for Proposition 3.B | `nonconstant_fderiv_obstructs_affine` proves the affine criterion from two distinct Fréchet derivatives. `nonconstant_fderiv_obstructs_affine_on_open` gives its open-domain version for a supplied field. `nonconstant_jacobian_implies_non_affine` is the deposited algebraic criterion. `leftover_with_still_picture` covers the finite control for Proposition 3.B. [LocalDifferentiableRetraction][localretraction] · [Math paper bridge][papercore] · [ProjectionFactor][factor] |
| C2 | Written | Constancy of parallel endomorphism tensors in a flat affine chart. |
| C3 | Terms | Scope is affine-coordinate linearity. Smooth conjugacy is a separate comparison. [PO-000 ledger][po] |
| C4 | Partial | `unqualified_chart_nonlinearity_fails` is the integer slope control. The full smooth retraction counterexample is Proposition 3.C. [ProjectionVisibility][projection] |
| C4a | Written | Affine chart transfer of the tangent-restricted ambient derivative. |
| C4b, C4c, C4d, C4e | Written | Vertical and sheared retractions, including dependence on the first fiber derivative. The integer slope control only checks the selected cancellation. [ChartAffine][affine] |
| C4f, C4g | Written | The parameter-chart derivative and the second-derivative change-of-chart identity on overlaps. |
| C4h | Partial | `manifold_chart_locally_injective` applies an inverse function result when the derivative is a continuous linear equivalence. The paper constructs the splitting, chart inverse and prescribed retraction derivative from a bounded left inverse. [Mathlib bridge][mathbridge] |
| C4i | Lean for the parameter-retraction criterion | `derivative_left_inverse` gives the bounded left inverse by differentiating the local identity. `tangent_projection_of_left_inverse` gives the associated idempotent projection and identifies its range, and `tangent_range_closed_of_left_inverse` proves that this range is closed. The neighborhood-retraction example remains written. [LocalDifferentiableRetraction][localretraction] |
| C4j, C4k, C4l | Written | Neighborhood retractions, local straightening, the inverse modulus and the non-closed-range example. [PO-000 ledger][po] |
| D1 | Terms | The paper declares RE1–RE5. Lean implements particular premises of the hierarchy below. [PO-000 ledger][po] |
| D2, D5 | Lean | `replica_sum` and `two_edge_calibration` give the Nat mask results. The Math paper bridge imports the deposit declarations `sum_singletons_of_replicaAdditive` and `unweighted_sum_of_replicaAdditive_of_singleton_calibration` over an additive cancellative commutative monoid. [ReplicaAdditivity][replica] · [Math paper bridge][papercore] · [Replica hierarchy deposit][replicadeposit] |
| D3 | Partial, Paper Lean | `nat_aggregator_linear` and `nat_weight_pos` cover natural-number singleton aggregation. The real singleton statements are `singleton_aggregator_linear` and `singleton_weight_pos` in the deposit. The assembly of the real hypotheses is still scoped to the paper. [ReplicaAdditivity][replica] · [Weighted hierarchy deposit][weighteddeposit] |
| D4 | Partial, Paper Lean | `graph_invariance_eq_weights` and `orbit_weighted_total` use actual incidence-preserving vertex and edge permutations for Nat-valued gauges. The deposit proves real equality for supplied matching gauges. [OrbitWeights][orbits] · [Weighted hierarchy deposit][weighteddeposit] |
| D6 | Partial, Paper Lean | The squared and capped gauges are finite controls. The deposited real counterexamples prove nonadditivity and failed unit calibration for the specified gauges. [SignedCoordinateGauge][signed] · [Weighted hierarchy deposit][weighteddeposit] |
| D7, D8a | Terms | Independence was withdrawn. Repairable mass is a separate quantity outside PO-000's scope. [PO-000 ledger][po] |
| D8 | Lean, finite | Positive raw tally occurs for exact and nonexact integer cochains. The two-edge quotient example separately proves attainment and distance 2. [ProjectionVisibility][projection] · [QuotientDistance][quotient] |
| P4-7 | Terms | Historical measurement counts, omitted from the current edition. The rank-nullity application has a written proof in the archived version. [PO-000 ledger][po] |
| E1 | Partial | A supplied singular-value list gives the finite Schatten profiles, and the Mathlib bridge defines the actual Schatten mass at power 2. The paper's dimension comparison and all three defect normalizations still need a common Lean statement. [SpectralSchatten][spectral] · [Mathlib bridge][mathbridge] |
| E2 | Partial | `concrete_4x4_kronecker_partial_trace_witness` and `concrete_8x8_multi_edge_partial_trace_and_degree_witness` give explicit finite partial-trace models. The product-tangent cancellation of general local and incident terms for quantum trace norms remains written. [ShortTimeJets][jets] |
| E3, E4-commutator | Lean for factors, partial for inequalities | `double_factor_k1` and `double_factor_k2` prove 8 and 24. `ShortTimeJets` carries an integer entrywise ℓ¹ model and bounds on its supplied operator data. The paper's reduced-state trace-norm estimates need a general operator proof. [ShortTimeFactors][factors] · [ShortTimeJets][jets] |
| E4 | Partial | `short_time_two_site_defect_lower_bound` gives the inequality for integer-scaled coefficients and time from a supplied remainder. The quantum evolution and trace-norm remainder derivation for general initial product states remain written. [ShortTimeJets][jets] |
| E4-second | Paper Lean, partial in Math | `SecondDerivBound.product_rule_second_deriv_bound` combines the supplied reduced-state bounds. The Math finite model assembles the corresponding factor and the paper dates its own proof. [Second derivative deposit][seconddeposit] · [ShortTimeJets][jets] |
| E3-general, E4-general | Partial | `factorial_normalization` and `integral_remainder_normalization` give the coefficient arithmetic. The all-orders derivative estimate and analytic remainder are additional results. [ShortTimeJets][jets] |
| E5, E9 | Partial | `tally_lower_of_active_edges` derives the finite count-times-floor step. The real edge and site normalization and the uniform positive-time window still require the quantum rate and remainder premises. [ContractiveObservers][observers] |
| E6 | Terms | Superseded premise claim. [PO-000 ledger][po] |
| E7 | Written | The unrestricted global versus edge trace-norm comparison is refuted by the paper's quantum examples. Raw versus quotient separation answers a different comparison. |
| E8 | Lean | `defect_transfer` covers finite distance models. The Math paper bridge imports the deposited normed transfer and the conditional product constant 3. [LipschitzDefect][lipschitz] · [Math paper bridge][papercore] · [ProjectionTransfer deposit][transferdeposit] |
| F1, F3 | Written | The exact two-qubit trace-norm value and interaction-norm count still require the matching operator model. |
| F2 | Partial | `commutator_eq`, `marginals_zero` and `gram_eq` check the field cancellation, the two vanishing marginals and the repeated diagonal value $J^2$ for the integer-matrix TFIM bond. The complex spectral trace norm for arbitrary real coupling and the uniform many-site window remain separate obligations. The classical graph energy supplies Gibbs weights and conditional probabilities. [IsingBond][isingbond] · [Ising Gibbs graph][classicalising] |
| G1, G2 | Terms and finite control | The finite retraction carries a separate exactness witness. The integer complex has `d₁d₀=0` on its declared data. These distinguish a residual, an observation and a coboundary. [ProjectionFactor][factor] · [IntegerCochains][integer] |
| G3, G4 | Written imports | Companion results on extensive total correlation and the semigroup-defect coefficient. The discrete composition counterexample covers a different statement. |
| H1, H2 | Partial, Paper Lean | The finite list watcher and joint kernel models live in Math. The deposit supplies the local seminormed carrier, raw norm and tally definitions. [ObserverVisibility][visibility] · [Seminormed observer deposit][obsdeposit] |
| H3, H4 | Partial, Paper Lean | `tally_le_raw`, `i_zero_forces_every_j_zero` and `allGreen_iff_joint_kernel` check finite carriers. The deposit gives the arbitrary seminormed-fiber statements under its carrier terms. [ContractiveObservers][observers] · [ObserverVisibility][visibility] · [Seminormed observer deposit][obsdeposit] |
| H5, H6 | Lean, finite | `three_patch_nat`, `no_nat_recovery_modulus` and the Math integer model give full-coverage blind examples with raw mass growing as $6\lvert\lambda\rvert$. The source with real scale and a realizable section is in the deposit. [ProjectionVisibility][projection] · [ObserverVisibility][visibility] · [Seminormed observer deposit][obsdeposit] |
| H7 | Partial, Paper Lean | `trivial_kernel_sound` is the finite watcher control. `rawNorm_eq_zero_of_allGreen` gives the stated sufficient condition in the deposited carrier. [ObserverVisibility][visibility] · [Seminormed observer deposit][obsdeposit] |
| H8 | Lean, integer specialization | `coupled_local_kernel_nontrivial` and `coupled_all_green_forces_zero` give the same two-coordinate coupling mechanism on integers. Each edge has its own observer. The real section-realized result is in the deposit. [ContractiveObservers][observers] · [Seminormed observer deposit][obsdeposit] |
| H9 | Lean, integer specialization | `phi_lower`, `phi_attained`, `phi_eq_two` and `omega_not_exact` give exact integer repair distance and nonexactness. The real diagonal-repair quantifier is proved in the deposit. [QuotientDistance][quotient] · [ProjectionVisibility][projection] · [Seminormed observer deposit][obsdeposit] |
| E-LIMITS | Written | Local dynamical convergence and spatial pair-defect density limit. |
| V65-METRIC, V65-PURE | Written | Nearest-product dual slope, mixed-state distortion, orthogonal excitation sectors and pure-state global rate identity. |
| V65-SUPPORT, V65-CUMULANT, V65-DENSITY | Partial | `connected_cumulant_steiner_onset_factor` is an arithmetic identity only. Reference supports, connected cumulant cancellation and the density limit are separate written claims. [ShortTimeJets][jets] |
| V65-PHASE, V65-PREDICTION | Partial | Fiber equivalence and `unique_Tbar_iff_congruent` give the descent mechanism. The specific phase-fiber intervals, all-time minimax and short-time floors remain written. [FiberQuotientEquivalence][fiber] · [UniqueDescendedDynamics][descent] |
| V65-OBSERVABILITY | Written | Joint curvature and retained-cohomology observation bound on the repair quotient. |
| V65-EXTENSION | Written | Conditional extension reductions and protected finite-group extension. |
| V66-ONSET, V66-APPLICATIONS | Written | Finite polynomial zero test, connected-cumulant onset bounds and their applications. |
| V68-CANCELLATION, V68-LOCAL-ZERO | Written | Algebraic strata, sharp tree witnesses and boundary-checked invariant-subspace criterion. |
| V68-PHYSICAL | Partial | Integer cycle period and holonomy examples exist. The physical cycle adapter, exact circulation readout, window and graph-state pair blindness are written. [CyclePeriod][cycle] · [SU2Curvature][su2] |
| V69-JORDAN | Partial, Paper Lean | The deposit constructs the associative complex product and a faithful left representation under its signed associator hypotheses. Mathlib bridge examples and the Physics catalogue supply separate Jordan results. The full B-relative classification and assessment of W1–W4 remain written. [Jordan deposit][jordandeposit] · [Mathlib bridge][mathbridge] · [Physics catalogue][physics] |
| V69-SELECTOR | Written | Purification selection and full composite channel reconstruction. |
| V6914-TRACE | Paper Lean | `Po000JordanTrace.Data.form_associative` and `form_self_pos` prove invariance and positivity under the deposited bilinear data and spectral witnesses. The Physics applications give normalized-square examples. [Trace deposit][tracedeposit] · [Physics applications][physicsapplications] |
| V6914-CENTER | Written | The general extension-purity ceiling and marginal-distance inequality still need a Lean proof. The paper includes a finite attainment fixture. |
| V6924-SCALED-CLIFFORD-LGGR | Written and numerical | Observation order and noisy equal-star minimax. The stochastic simulation runs remain finite evidence records. |
| V6925-COSINE-TAYLOR-WINDOW, V6925-CUT-ENTROPY | Written and exact replay | The continuous error bound, its crossing, and the cut-entropy coefficients use rational certificates in the paper package. |
| V6926-SIGNED-CYCLE-ONSET | Partial | Lean derives a graphic-circuit partition from even degrees, compares the surviving moment numerators, and checks the square phase moments and formal coefficient gap. The general real purity identification remains open. [Signed-cut derivation](#v6926-signed-cycle-onset) |
| V6926-EXACT-RING-CONTROLS | Lean at the square and hexagon endpoint, partial for the full time law | `square_endpoint` and `hexagon_endpoint` verify the required phase divisibility and compute the Gaussian integer reduced-matrix contractions, including the vertex switches. The endpoint gaps equal the rational prefactors. The all-time identity on arbitrary alternating even rings remains written. [IsingRingPurity][ringpurity] · [AlternatingRing][ring] · [Mathlib bridge][mathbridge] |
| PO-000, P001-G1, P001-L1, P001-D1, P001-R1, P001-DP1, P001-S1 | Terms | Packaging label and aliases for C1, C2, D1–D5, E4, E5 and C3 respectively. [PO-000 ledger][po] |
| R1 | Partial | `duhamel_observable_bound` is a discrete sum bound. Continuous locality weights and control of the integrated residual remain written. [CAQD Duhamel][duhamel] |
| R2, R3 | Written | Lindbladian short-time bound and support-dependent cumulant and temporal-jet error estimates. |
| R4 | Written | Closed PSD tangent-cone distance and the distinct product-cone result. |
| R5 | Partial | The integer cycle period vanishes on coboundaries. Detector-gain drift calibration in the physical model remains written and replayed. [CyclePeriod][cycle] |
| R6 | Partial | See V69-JORDAN and V69-SELECTOR. |
| R7, R8, R9 | Written | Graph-state girth results, quantum marginal cocycle identities, and the trace-zero Duhamel and K-cut laws. |
| R10 | Partial | Integer defects, periods, and short-time factors isolate pieces of the selected calculations. The continuous operator and quantum-model claims remain written or replayed. [Mathlib bridge][mathbridge] · [ShortTimeJets][jets] |
| NUM1 | Lean, conditional | The Math paper bridge imports `uncertain_onset`, `safe_horizon`, `transported_jump_bound` and `product_residual_uncertainty` for supplied bounds. A validated enclosure of the actual trajectory is a separate obligation. [Math paper bridge][papercore] · [ProjectionBounds deposit][boundsdeposit] |
| §6.4–6.6 and §7.8 publication supplements | Written and replayed | The rational controls, graph family claims, and simulator runs remain linked from their dated ledger entries. The ring and Taylor subclaims above give the extent of the Lean coverage. [PO-000 ledger][po] |
| §7.10 protected histories and Bell extensions | Companion imports | `joint_least` gives the abstract refinement theorem. The operational realization, positive Bell extension and relational-spacetime claims refer to companion papers with separate terms. [Aleph refinement][refine] · [PO-000 manuscript][pomanuscript] |

## GS-000 — Coordinate-Wise Additivity

| Claim IDs | Coverage | Lean owner or remaining obligation |
| --- | --- | --- |
| C1 | Lean for finite directed graphs | `existsUnique_directed_orbit_weights` derives the unique nonnegative weight per orbit from edge locality, the real coordinate terms and invariance under signed cochain pushforwards. Its generic form applies to a declared subgroup. [GS real source][gsreal] · [DirectedCoordinateAdditivity][gsdirected] |
| C2, C3 | Terms | The finite edge-and-coordinate functions and the weighted tally are `edgeL1` and `edgeWeightedL1Total`. Edge locality is a supplied equality of the actual global gauge to a sum. [GS real source][gsreal] |
| C4 | Lean | `basis_eq_of_permutation_invariance` derives real basis equality using a coordinate swap. `axiomsOfPermutations` passes the resulting equality to the gauge theorem. [SignedCoordinateGauge][signed] · [RealCoordinateAdditivity][gsorbit] |
| C5, C7 | Terms | Real `disjoint_add` and `coord_hom` are fields of `CoordRealL1Axioms`. [GS real source][gsreal] |
| C6 | Lean for finite directed graphs | `directedAutomorphisms` preserves source and target separately. `edgeL1_transport` proves the fiber isometry and `push_singleEdgeCochain` computes transport of an individual probe. The undirected incidence construction remains available separately. [DirectedCoordinateAdditivity][gsdirected] · [RealCoordinateAdditivity][gsorbit] |
| C8 | Lean | `coord_real_l1_weighted_sum` gives the real decomposition and `coord_real_l1_norm_scalar_positive_succ` gives positivity under normhood. `edge_sum_is_weighted` derives the weighted sum over edges. [GS real source][gsreal] · [RealCoordinateAdditivity][gsorbit] |
| C9, C10 | Lean | `orbit_weight_pos_of_faithful` and `orbit_tally_faithful_of_positive` identify faithfulness with strictly positive weights. `orbit_weights_uniform_of_transitive` gives a single weight under transitivity. `edgeWeightedL1Total_empty` gives zero for the empty edge set. [DirectedCoordinateAdditivity][gsdirected] · [OrbitWeights][orbits] |
| C11 | Lean | `orbit_weighted_replay` gives weighted 13 and unweighted 10. [CoordinateWiseGauge][coord] |
| C12a | Lean for real CE4, partial for CE1–CE3 | `directed_path_unequal_weights` checks CE4 on the real directed path, where the weights 1 and 2 are invariant under all directed automorphisms and signed fiber reindexings. The real Euclidean, unequal-coordinate and cancellation counterexamples with all retained hypotheses remain written. [DirectedCoordinateAdditivity][gsdirected] · [CoordinateWiseGauge][coord] |
| C12b | Lean for the weakened gauge terms | For every $0<p<1$, `powerGauge` on real coordinates is nonnegative, zero at zero, permutation-invariant, disjoint-additive and subadditive. `not_abs_homogeneous` gives the factor-two basis witness on every nonempty coordinate set. [PowerGauge][powergauge] |
| C13, C17 | Open | Cross-graph LGGR and PCC returning-obstruction implications require the declared real graph transport and a separate prediction or transition model. |
| C14 | Lean for finite totals | Under a fixed profile, equality of all local diagnostics implies equality of the weighted total by `fixed_profile_factors` and `fixed_profile_weighted_total_factors` for Nat and real totals, respectively. [CoordinateWiseGauge][coord] · [RealCoordinateAdditivity][gsorbit] |
| C15, §3.5 total-only descent | Lean | `weighted_total_factors_iff_uniform` characterizes real factorization through the unweighted score on nonempty edge and coordinate sets. `weighted_total_obstruction` exhibits the two unit-edge probes when the weights differ. The integer (13,17) pair is a concrete obstruction certificate. [DirectedCoordinateAdditivity][gsdirected] · [CoordinateWiseGauge][coord] |
| C16 | Lean, integer specialization | `l1_and_l2sq_same_zero` and `equal_zero_kernel_different_geometry` give the zero-kernel control for an integer pair. The scores differ at $(1,1)$. [SignedCoordinateGauge][signed] |
| GS-000 | Terms | Paper identifier used for packaging. |
| §3.1 and Remark 3.2 | Partial | `weighted_coarea` proves the natural-valued threshold sum with natural weights and counting multiplicity. The existing `finite_coarea` extracts an unweighted real-potential cut with small boundary-to-cardinality ratio. The real layer-cake identity, constrained binary-minimizer conclusion, graph-flow duality and coordinatewise real corollary remain separate. [WeightedDiscreteCoarea][coarea] · [FiniteCoarea][realcoarea] |
| §§3.2–3.6 additional interpretations | Terms and written results | Finite counting-measure $L^1$ identification, Kakutani analogy, max-flow/min-cut background and the $SO(k)$ route carry the paper's distinct analytic or imported premises. |

### Descent and observer completion crosswalk

These statements use the discovery sources at
[a2c2f1b4](https://github.com/dbccpage/omega_codex/tree/a2c2f1b4a79d8e17366a97be9cce8bcc37ae1ebd/fm/lean/Aleph/Discovery)
and the canonical LLR implementation at
[aa129acd](https://github.com/dbccpage/omega_codex/tree/aa129acdffe5ef221a889f12daa186d6a3e129ab/fm/lean/Aleph).
The two campaigns share the obstruction and factorization owners in Aleph.
`quotientStep` uses `InstitutionalReasoning.Image`, and
`word_behavior_iff` identifies that campaign's behavioral equivalence with
`Wd2.RInfinity` on evaluation by finite words of admitted updates.

| Paper surface | Checked declaration | Remaining bridge |
| --- | --- | --- |
| §2.1–2.2, retraction and projected composition | `adequate_iff_quotient`, `quotientStep_unique`, `projected_commutes` and `projected_comp`. The latter needs adequacy only for the outer transition. `representative_counterexample` gives composition at every depth on the diagonal section and a one-step fiber obstruction. [TransformationDescent][transformationdescent] · [ProjectedEvolution][evolution] | Instantiate the supplied maps by density states, partial traces, the product section and a Hamiltonian semigroup. |
| §3.1–3.4, affine criterion and residuals | `nonconstant_fderiv_obstructs_affine_on_open` and `tangent_projection_of_left_inverse` are analytic checks on their stated carriers. `projected_comp` proves the algebraic composition implication. [LocalDifferentiableRetraction][localretraction] · [TransformationDescent][transformationdescent] | Identify the kernel and image of the derivative of the product retraction on the physical carrier and connect the tangent and normal components to the finite-time defects. |
| §7.5, phase-fiber readouts | `O_blocks_factors` is the general inference from a witnessed collision. `phase_average_dephases` computes a finite Gaussian-integer group average under its phase hypotheses. [Aleph obstruction][obstructionroot] · [ShadowPhaseBlindDescent][phaseblind] | Realize equal-population complex states with the required differing readouts. Prove the full phase interval and its minimax radius on the paper's phase host. |
| §7.6, Theorem 7.8 and invariant observer completion | `behavioralEquiv_coarsest` gives the coarsest stable refinement. `stabilized_eq_behavioralEquiv` and `finite_stabilization_bound` instantiate this for deterministic iterates on `Fin m`. The bound is `m - c₀` for `c₀` initial report classes. [TransformationDescent][transformationdescent] · [ObservationalAdequacy][observationaladequacy] | Set `V₀ = spanℝ {I, A₁, …, Aₘ}` and use the real-linear Heisenberg generator to form `Vₙ₊₁ = Vₙ + L* Vₙ`. Supply finite-dimensional rank growth, trace duality, the annihilator and the trace-norm/operator-norm minimax identity on actual density states. Class count and dimension are different ranks. |
| §7.10, protected histories and Bell extensions | `joint_least` gives the common refinement property. [Aleph refinement][refine] | Supply the operational history and positive Bell extension terms from the companion papers. |
| Appendix A, two-site floor | `hamiltonian_trace_defect_lower_bound` derives a bound on the supplied operator model. [ShortTimeJets][jets] | Supply the physical partial traces, incident coupling bounds, correlation jet and trace-norm Taylor remainder for $D_e(t) \ge \nu_e t-24g^2t^2$. |

`bounded_rank_stabilizes` uses a decidable stable-stage predicate and a
bounded natural rank that strictly increases at every nonstable step.
`stable_iterate_least` uses reflexivity, transitivity, inflation and
monotonicity for the universal property. For the join update
`S ↦ S ⊔ F(S)`, inflation follows from the join upper-bound law and
monotonicity follows from the monotonicity of the join and of `F`.
Use an appropriate rank or a separate ascending-chain argument for each
algebraic observation closure. The successor chain on `Nat` has no
stationary step. The three-point counterexample records why inflation
alone can select a larger fixed point. [TransformationDescent][transformationdescent]

For the partition report, `append_observations_eq_iff` recovers the literal
at any position by appending it and testing equality against the new last
position's label. Consequently, `adequate_partition_refinement_injective`
forces literal retention if the representation preserves the base partition
and admits every singleton append. This is an injectivity theorem. It has
no storage or token cost parameter. `combineChecked_spec` checks full
canonicality, including dictionary uniqueness and numbering. Its named
controls reject duplicate entries, out-of-range indices and noncanonical
numbering and accept a valid overlap. `OccurrenceSelection.select_comp`
uses typed indices and composes independently of append. [Partition append][partitionappend] · [Typed selection][typedselection]

### V6926-SIGNED-CYCLE-ONSET

**Statement** — Signs squaring to one have the same product on a tuple and
on its odd-multiplicity support. An odd vertex multiplicity gives zero.
Every distinct even-degree support partitions into graphic circuits,
represented as minimal nonempty even supports. Agreement on circuits
up to a given order gives equality of the summed moment numerators at
that order.

**Holds On (Terms)** — Natural edge and vertex indices, supplied endpoint
maps, integer magnitudes and the independent local spin difference law
with multiplicities `1, 2, 1` at `−2, 0, 2`. The supplied vertex list
covers each endpoint of every tuple. Each tuple has length bounded by
the compared order. The square phase check uses two two-bit strings for
each side, unit magnitudes and two signings.

**Discharges / Extends** — `evenDegrees_partition` constructs the
partition used by `expandedMomentNumerator_eq_of_circuit_agreement`.
For the square, `phaseMoments_match` compares the two-copy rectangle
phase moments with the ordered-edge calculation through order four.
`quarterTurnPhase_matches_contraction` checks the same rectangles
against the reduced-state contraction at $\pi/8$. The formal rational
cosine coefficient agrees below order four and differs by 32 at
order four. [Cycle partition][cyclepartition] · [Square phases][squarephase]

**Counterexamples / Excluded Scope**

countermodel: The all-positive square and the square with one sign flipped
have equal quadratic moments and a fourth-moment difference of 768.

obstructs: A decoder from the quadratic report to the quartic demand would
give the same fourth moment for both signings.

The general proof still needs the Lean equivalence between graphic-circuit
supports and vertex-simple cycles of the paper's simple graph, the
arbitrary-cut complex phase contraction, the general spin expectation
identity, and the passage to real Taylor coefficients. The first changed
order formula and its noncancellation claim depend on those steps.

**Lean / Rust / Receipt Pointers** — `#print axioms` records
`propext`, `Classical.choice` and `Quot.sound` for the partition and
its assembled moment theorem. The square phase comparisons use `propext`.
The formal rational coefficient adds `Classical.choice` and `Quot.sound`.
AuthorityEffect: None. [Moment parity][momentparity] · [Cycle partition][cyclepartition] · [Square phases][squarephase]

[obstructionroot]: ../../Aleph/0.0.0.0.3.Obstruction.lean
[phaseblind]: ../../Aleph/1.1.0.0.161.ShadowPhaseBlindDescent.lean
[transformationdescent]: ../../Aleph/Discovery/TransformationDescent.lean
[observationaladequacy]: ../../Aleph/Discovery/ObservationalAdequacy.lean
[partitionappend]: ../../Aleph/Discovery/PartitionAppendObstruction.lean
[typedselection]: ../../Aleph/0.8.1.0.6.OccurrenceSelection.lean
[cyclepartition]: ../../Aleph/0.4.2.3.2.SignedCutCyclePartition.lean
[squarephase]: ../../Aleph/0.4.2.3.3.SignedCutSquarePhase.lean

[po]: ../../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction_claim_ledger.md
[pomanuscript]: ../../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md#710-related-foundational-frameworks-protected-histories-and-bell-extensions
[gs]: ../../../../atlas/papers/003_projection_obstruction/020_coordinate_wise_additivity/coordinate_wise_additivity_claim_ledger.md
[refine]: ../../Aleph/0.0.0.0.4.Refinement.lean
[factor]: Factorization/ProjectionFactor.lean
[observers]: ../../Aleph/0.4.2.5.0.ContractiveObservers.lean
[cycle]: ../../Aleph/0.4.0.0.0.CyclePeriod.lean
[integer]: ../../Aleph/0.4.1.0.0.IntegerCochains.lean
[evolution]: ../../Aleph/0.4.2.10.0.ProjectedEvolution.lean
[visibility]: ../WitnessedDifference/ObserverVisibility.lean
[affine]: ../../Aleph/0.4.2.6.0.ChartAffine.lean
[mathbridge]: AlephMathlibBridge.lean
[papercore]: PaperCore.lean
[localretraction]: Factorization/LocalDifferentiableRetraction.lean
[orbits]: ../../Aleph/0.4.1.7.1.OrbitWeights.lean
[replica]: ../../Aleph/0.4.1.4.0.ReplicaAdditivity.lean
[signed]: ../../Aleph/0.4.1.6.0.SignedCoordinateGauge.lean
[coord]: ../../Aleph/0.4.1.3.0.CoordinateWiseGauge.lean
[projection]: ../../Aleph/0.4.1.5.0.ProjectionVisibility.lean
[quotient]: ../../Aleph/0.4.1.9.0.QuotientDistance.lean
[spectral]: ../../Aleph/0.4.2.7.0.SpectralSchatten.lean
[factors]: ../../Aleph/0.4.2.8.0.ShortTimeFactors.lean
[lipschitz]: ../../Aleph/0.4.2.4.0.LipschitzDefect.lean
[jets]: Factorization/ShortTimeJets.lean
[fiber]: Factorization/ProjectionFactor/Fibers/FiberQuotientEquivalence.lean
[descent]: Factorization/ProjectionFactor/Fibers/UniqueDescendedDynamics.lean
[su2]: Curvature/SU2Curvature.lean
[physics]: ../../Sciences/Physics/Quantum/JordanQubit/SupportedJordanCatalogue.lean
[physicsapplications]: ../../Sciences/Physics/Quantum/JordanQubit/CatalogueApplications.lean
[signs]: ../../Aleph/0.4.2.3.0.SignedCutProducts.lean
[ring]: ../../Aleph/0.4.1.8.0.AlternatingRing.lean
[ringpurity]: ../../Aleph/0.4.1.8.1.IsingRingPurity.lean
[classicalising]: ../Probability/Ising/Basic.lean
[isingbond]: Factorization/IsingBond.lean
[bondexpansion]: ../Probability/ClassicalON/BondExpansion.lean
[duhamel]: CAQD/Duhamel.lean
[gsreal]: ../Imported/CoordinateWiseAdditivity/Gs003CoordinateL1.lean
[gsorbit]: GaugeRigidity/RealCoordinateAdditivity.lean
[gsdirected]: GaugeRigidity/DirectedCoordinateAdditivity.lean
[powergauge]: GaugeRigidity/PowerGauge.lean
[coarea]: ../../Aleph/0.4.1.11.2.WeightedDiscreteCoarea.lean
[realcoarea]: ../GroupTheory/SimpleAmenable/Amenability/FiniteCoarea.lean
[affinedeposit]: ../../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/lean4/po000_l002_affine_obstruction.lean
[replicadeposit]: ../../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/lean4/po000_l001_replica_hierarchy.lean
[weighteddeposit]: ../../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/lean4/po000_l005_weighted_hierarchy.lean
[seconddeposit]: ../../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/lean4/po000_l003_second_deriv_bound.lean
[transferdeposit]: ../../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/lean4/po000_l001_projection_transfer.lean
[obsdeposit]: ../../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/lean4/po000_l004_observer_visibility.lean
[jordandeposit]: ../../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/lean4/Po000JordanLie.lean
[tracedeposit]: ../../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/lean4/Po000JordanTrace.lean
[boundsdeposit]: ../../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/lean4/ProjectionBounds.lean

[paper]: ../../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md#661-shortest-cycle-that-changes-sign
[momentparity]: ../../Aleph/0.4.2.3.1.SignedCutMomentParity.lean
