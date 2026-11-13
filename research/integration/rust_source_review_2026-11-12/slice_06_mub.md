# Slice 06_mub: review of the legacy MUB Rust sources

- Sources: `anomalon/omega_engine/crates_rs/omega_mub/src` at revision cdbd787a9f ("A" below) and `theory_of_finite_quantum_mechanics/code/rust/src/mub` at revision e45ed2e13 ("T" below).
- File list: 268 files, 125,633 lines (A: 123 files, 71,070 lines; T: 145 files, 54,563 lines).
- Files read in full: 74 of 268 (20,662 lines). A further 24 files (6,563 lines) were read completely through their twin plus the differing lines. 28 files (19,686 lines) are partial. 142 files (78,722 lines) were not read. The review is incomplete; see "Read log" and "Not read".

## How the two copies relate

123 of the 145 T files are twins of an A file (`native/` in T is `omega_native/` in A; `bin/mub_emit.rs` and `bin/mub_verify_all.rs` are `bin/omega_mub_emit.rs` and `bin/omega_mub_verify_all.rs`). A whitespace-insensitive diff shows that a T twin is usually the A file with 120 to 300 lines removed and a few lines changed. 22 T files have no twin in A.

Reading method for a twin pair: the A file was read in full, then every T line that is not in the A file (taken from `diff -w -B`) was read. The Read log marks such T files "via twin-only lines". Files not reached are listed under "Not read"; nothing is claimed for them.

Ten sub-readers were planned for this slice, but the session had no free subagent slots, so one reader did the work in priority order (shared exact arithmetic and certificate code first, then claim-bearing modules) and did not reach the end.

## Findings table

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| T:`build.rs` | Calls a governance macro at build time. | n/a | none | SKIP | Build glue. |
| T:`mod.rs` | Module list plus `verify_mub_crate_invariants`: checks 1/6 == 1/6, one Dita seed triple, and two receipts. | exact (BigRational) | none | SUSPECT | Line 25-26 compares `Ratio::new(1, d)` with d = 6 to `Ratio::new(1, 6)`: a literal against itself. Steps 2 and 3 call the Fourier-landing and rectangular-exclusion receipts, which are tautologies (see their rows). Only the Dita seed check (line 31) is a real computation. Test `test_mub_crate_invariants` asserts only `is_ok()`. |
| T:`native/mub6_rectangular_exclusion_solver.rs` | Exact rational interval arithmetic, then "excludes zero" on 32 sub-boxes of a made-up equation system. | exact (BigRational) | DER-179 (interval enclosures) for the interval type only | SUSPECT | The 618 "canonical balance equations" are generated from index arithmetic (lines 138-173: signs from the bits of the equation index, variables `eq_idx % 440` and `(eq_idx*7+3) % 440`). They are not MUB equations. Sub-box k is tested against equation k only (line 238); with the sign pattern matched to the bisection pattern the value is at least 1/64 by construction. Equations 32 to 617 are built and never evaluated. Doc line 220 says "genuine rectangular exclusion verification". `residual_floor` is the constant 1/64 (line 268). The `RationalInterval` add, mul, bisect code (lines 10-58) is correct and small; its tests check real values. |
| T:`native/mub6_fourier_landing_verifier.rs` | Checks four F6(x, y) points are exact complex Hadamard matrices, then a "cross-ratio invariant". | exact | none | SUSPECT | The cross-ratio is (1/6·1/6)/(1/6·1/6) (lines 40-42), which is 1 whatever the matrix is. The "certified gauge invariance" (lines 51-58) is the identity u0·v0·u1·v1/(u0·v1·u1·v0) = 1 on four fixed rationals. Only `f6_point_is_exact_chm` (line 30) touches a matrix. Tests assert the same constants. |
| T:`native/mub6_gluing_bridge_verifier.rs` | Returns a receipt of literals. | literal | none | SUSPECT | Line 22: `fourth_basis_excluded: true`, with `status: "PASS"`, `custom_axioms_count: 0` and two theorem names as strings. Nothing is computed. This asserts the open dimension-6 question as settled. Test asserts the literals. |
| T:`native/mub6_option_b_master_assembly.rs` | Returns a receipt of literals. | literal | none | SUSPECT | Lines 18-34: three "frontier certified" flags set to true, 52 of 52 gates, verdict string "OPTION_B_ASSEMBLY_CERTIFIED". Nothing is computed. Test asserts the literals. |
| T:`native/mub6_atlas_gluing_verifier.rs`<br>T:`native/mub6_balance_system_solver.rs`<br>T:`native/mub6_bianchi_contraction_solver.rs`<br>T:`native/mub6_chunked_reflection_engine.rs`<br>T:`native/mub6_curvature_wall_solver.rs`<br>T:`native/mub6_deltoid_cusp_collar_solver.rs`<br>T:`native/mub6_flat_moment_extractor.rs`<br>T:`native/mub6_moment_flatness_verifier.rs`<br>T:`native/mub6_nerve_homotopy_solver.rs`<br>T:`native/mub6_smale_sentry_inspector.rs` | Each returns a receipt struct filled with literals and `status: "PASS"`. | literal | none | SUSPECT | Ten files, 35 to 50 lines each, no computation in any. Examples: `d3_circ_d2_zero = true` and sigma floor 31/800 (bianchi, lines 15-16); `betti_1_nerve = 1` (nerve homotopy, line 15); 618 + 48 equations and margin "1/128" (balance system, lines 16-22); `cells_certified = 56`, `krawczyk_contractive = true` (smale inspector, lines 22-25); `terms_reduced = 1_048_576`, `memory_mb = 412` (chunked reflection, lines 16-19); gamma 12133/5000 (curvature wall, line 15); `candidate_equivalence_proved: true` (flat moment extractor, line 19); `is_flat = rank1 == rank2` on two literal 6s (moment flatness, lines 21-23). Each test asserts the same literals back. The names say "solver", "verifier", "engine". |
| T:`native/mub6_column_gauge_verifier.rs` | Builds 24 wire bindings (1 and 0) in a loop and returns "PASS". | literal | none | SUSPECT | `mu_invariance_preserved = true` is a literal (line 53). The count 24 is the loop length. No matrix is touched. |
| T:`bin/mub_collar_solver.rs`<br>T:`bin/mub_deltoid_cusp_verifier.rs`<br>T:`bin/mub_frame_potential_verifier.rs`<br>T:`bin/mub_hyper_gramian_verifier.rs`<br>T:`bin/mub_quad_incompatibility_verifier.rs` | Command-line wrappers: call one library function, print and write its JSON. | n/a | none | SKIP | CLI glue, the same 57 lines five times with a different callee and file name. |
| A:`lib.rs`<br>T:`lib.rs` | A: module list plus `AffinePlaneOrder2`, a checker that three partitions of four points into pairs meet pairwise in one point. T: module list plus the same `verify_mub_crate_invariants` as T:`mod.rs`. | exact (integers) | IMG-05 only loosely (the order-2 affine plane is the combinatorial shadow of the 3 qubit-pair MUB classes); no code match | A: REFERENCE. T: SUSPECT | A: the plane check is real and its two tests check accept and reject. A's header says the exact finite MUB constructions live in another crate (`omega_quantum_physics::mub`), not here. T drops the plane and adds the function reviewed under T:`mod.rs` (1/6 == 1/6 at lines 25-27). |
| A:`omega_native/mod.rs`<br>T:`native/mod.rs` | A: `DeclaredMubFamily::certify`, a bounds check that a declared carrier's fixed basis count fits under dimension + 1. T: re-exports only. | exact (u64) | IMG-05 (d + 1 cap is stated there in prose) | REFERENCE | Bookkeeping around the standard bound of d + 1 bases. The bound is assumed, not derived. T: 8 lines of module declarations. |
| A:`omega_native/exact/mod.rs`<br>T:`native/exact/mod.rs` | Module list, plus `ExactMarginEnvelope`: recomputes 37249/90000 − (85/9)(1/1000) = 12133/30000 and 37249/850000 in checked u64. | exact (u64, u128) | none | SUSPECT (weak) | The three inputs are typed in again as literals (lines 222-226, 245-248) and the result is compared with typed-in expected values (lines 255, 258). It is arithmetic on assumed constants (see `mub6_constants`), named "certify". The test asserts the same four numbers. T adds two module lines for the T-only Fourier and rectangular files. |
| A:`omega_native/mub6_field.rs`<br>T:`native/mub6_field.rs` | √6, 1/√6, and powers of ω3 and ω6 as elements of Q(ζ24). | exact (cyclotomic, from another crate) | none in omega_codex; closest is DER-257 (Z[ζ8] certificate) | REFERENCE | Four small helpers over `Cyc24`, which lives in `omega_number_theory::cyclotomic` (T: `engine_number_theory`), outside this slice. Tests compare with handwritten ζ sums; they check real identities. Useful only together with that cyclotomic type. |
| A:`omega_native/mub6_constants.rs`<br>T:`native/mub6_constants.rs` | Reads gap floor ε = 37249/90000, Lipschitz bound L = 85/9, step δ = 1/1000 from a JSON fixture and derives ε/L, Lδ, ε − Lδ, 6(ε − Lδ). | exact (BigRational) | none | SUSPECT (cross-cutting) | The doc comments say it plainly: ε and L are "fixture: assumed, not computed" (lines 42, 47). Every downstream "certified margin", "circulation floor Γ = 12133/5000" and cover in this crate inherits these two assumed numbers. The derived arithmetic is right; the test checks it. Nothing in the crate derives ε or L. |
| A:`omega_native/mub6_matrix6.rs`<br>T:`native/mub6_matrix6.rs` | 6×6 and 3×3 matrix product, adjoint, identity over Q(ζ24); the 225 2×2 minors' conjugate cross-ratios; test for a 24th root of unity. | exact | none | REFERENCE | Small and correct. Tests check identity neutrality and that the conjugate cross-ratio differs from the quotient on a scaled entry. Depends on external `Cyc24`. |
| A:`omega_native/mub6_matrix_residuals.rs`<br>T:`native/mub6_matrix_residuals.rs` | `compute_matrix_residual`: H·H† − 6I exactly for a supplied 6×6 matrix. The other entry points return a "MissingProofObligation" error. | exact | IMG-05 (complex Hadamard condition) | REFERENCE | Honest: three functions fail closed with a message that parameter-bound matrices and derivative enclosures are missing (lines 42, 47, 70 in T). No tests in T. The residual function is 15 lines and reusable. |
| A:`omega_native/dual_witness.rs`<br>T:`native/dual_witness.rs` | A positive semidefinite matrix stored as Σ w_k v_k v_kᵀ with w_k > 0 over Q, and its trace pairing ⟨W, M⟩ with a symmetric M. | exact (BigRational) | DER-257 and TFQ-0661 (sum-of-squares certificates) in spirit; not `po/dual_certifier.py` (that is an L1 linear-programme witness) | REFERENCE | Clean 90 lines. Positivity is by construction (positive weights), so no eigenvalue check is needed. No tests in either copy. Not a match for the Python dual certifier being ported; do not confuse the names. |
| A:`omega_native/float_check/mod.rs`<br>T:`native/float_check/mod.rs` | Module list. A adds `StabilizerPartition`, consistency checks on four supplied counts. | exact (u64) | none | SKIP | A's struct checks only inequalities between counts the caller supplies. T is module lines only. |
| A:`omega_native/census/mod.rs`<br>T:`native/census/mod.rs` | Module list. A adds `MubUpperBound`: rejects basis_count > dimension + 1. | exact | IMG-05 | REFERENCE | The d + 1 bound is encoded as a rule, not proved. Tests: 7 bases in dimension 6 accepted, 8 refused. |
| A:`omega_native/campaign/mod.rs`<br>T:`native/campaign/mod.rs` | Module list. A adds a check that four equation-block widths (108, 216, 216, 108) sum to 648. | exact | none | SKIP | Bookkeeping over constants of the balanced-table replay. |
| A:`omega_native/mub6_firewall.rs`<br>T:`native/mub6_firewall.rs` | Two strings ("stated region only; mints no authority", "None"). A adds a trial-division count showing 6 has two prime factors. | exact | IMG-05 | SKIP | The firewall string is the crate's own disclaimer that no global dimension-6 result is claimed. Compare with the T-only literal receipts above, which contradict it. |
| A:`omega_native/mub6_claim_gate.rs`<br>T:`native/mub6_claim_gate.rs` | Builds a report struct whose global flags (`mub6_equals_3`, `mub6_at_most_3`, `global_solution`) are always false; scans a JSON string for attempts to claim otherwise. | n/a | none | SKIP | Guard code. Useful as evidence of intent: the A crate forbids a global claim. The test checks that planted flags do not change the output. `artifact_tries_to_mint_global` is computed and then discarded (T line 61). |
| A:`omega_native/mub6_fixtures.rs`<br>T:`native/mub6_fixtures.rs` | Loader for JSON files of "literal", "assumed_constant" and "fixed_verdict" values. | n/a | none | SKIP | IO plumbing, but important context: A's header (lines 1-7) says these files hold "hard-coded inputs that omega_mub receipts use where no computation exists" and that a value read from them "is not evidence for any MUB(6) statement". Any module that calls `fixture_set!` and `.flag(...)` or `.rational(...)` is reading an assumed value. The JSON files are not Rust and are not in this slice. |
| A:`omega_native/d6_exact_curvature_cochain.rs`<br>T:`native/d6_exact_curvature_cochain.rs` | Builds 18 exact vectors of a product triple of bases in C⁶ (standard, X⊗Fourier₃, Y⊗chirped Fourier₃) over Q(ζ24); checks it is mutually unbiased by exact equality; for a test vector v gives overlaps ⟨e_i, v⟩, residuals ω_i = \|⟨e_i, v⟩\|² − 1/6, and per-basis sums (= ‖v‖² − 1). | exact | IMG-05 (MUB definition); DER-62 does the qubit case over Z[i]; `ch05_quantum_carriers.mub_rank1_projector_sum_identity` is a different identity | FILLS-GAP (IMG-05) | The cleanest small piece in the slice: `canonical_triple_exact` and `is_mutually_unbiased_triple_exact` are about 100 lines and give an exact dimension-6 MU triple, which IMG-05 names and omega_codex has no code for. Needs a Q(ζ24) (or Q(ζ12)) type; `Cyc24` and the "wall functional" are imported from other crates (`omega_number_theory`, `omega_functional`), outside this slice. Tests check real values (ω at e₀ is 5/6, −1/6 ×5, 0 ×12). Test at T line 267 is named "wall_functional_is_one_at_a_perfectly_unbiased_vector" but asserts the value 0 at e₀; the name is wrong, the assertion is a real computation. A's header has a scrubbed sentence that now reads "claim about MUB(6) <= 3." (A line 18) with its negation removed. "Bianchi" and "curvature" are names for Parseval and for the residual; no geometry is proved. |
| A:`omega_native/d6_exact_sos.rs`<br>T:`native/d6_exact_sos.rs` | Hermitian forms A_i with v†A_i v = \|⟨e_i, v⟩\|² − ‖v‖²/6; P(v) = Σ (v†A_i v)²; exact positive-semidefinite test over Q(ζ24) by LDLᵀ with pivot signs from rational interval enclosures of √2, √3, √6. | exact (sign by certified enclosure) | DER-257, TFQ-0661 (sum-of-squares certificates); DER-179 (enclosures) | REFERENCE | `is_psd_cyc24` is conservative: an unresolved pivot sign returns false (T lines 61-76, 114). It does not check that the input is Hermitian; the caller must. Tests are real: PSD accepted and rejected on matrices with √2 entries, and each A_i shown indefinite. Half the tests exercise `is_psd_rational` from another crate (`linear_algebra::exact_ldlt`), not this file. A's header calls this "the trust anchor of the victory program" (A line 2); no certificate for the dimension-6 problem is produced here. |
| A:`omega_native/d6_exact_sos_gram.rs`<br>T:`native/d6_exact_sos_gram.rs` | The 21×21 Hermitian Gram matrix G_P of P on degree-2 monomials v_j v_k, the Gram of ‖v‖⁴, and a test that G_P − c·G₄ is not PSD at c = 0 and c = 1. | exact | DER-257, TFQ-0661 | REFERENCE | A negative result, stated as such: the forced holomorphic Gram does not certify a bound. Tests verify m†G m = P(v) on sample vectors and Hermitian symmetry. The claim "a fortiori not at any c > 0" is tested only at c = 1 (T line 191); it follows from c = 0 failing only if G₄ is PSD, which holds (it is diagonal with positive entries). A line 28 has the dangling fragment "`MUB(6) ≤ 3` claim." |
| A:`omega_native/d6_exact_sos_real.rs`<br>T:`native/d6_exact_sos_real.rs` | Same over 12 real coordinates: the 78×78 Gram Q_P = Σ c_i c_iᵀ, the rank-1 Gram of ‖v‖⁴, and a basis (1716 elements) of symmetric matrices Δ with μᵀΔμ ≡ 0. | exact | DER-257, TFQ-0661 | REFERENCE | Sound set-up for an SOS search; no positive certificate found. Test `real_base_gram_needs_the_moment_kernel` shows Q_P − c·Q₄ is not PSD at c = 1/1000. The counts 78, 3081, 1365, 1716 are asserted against computed lengths. The kernel basis is checked to vanish on two sample points only, not as a polynomial identity (though the construction makes it one). |
| A:`omega_native/d6_exact_maurer_cartan.rs`<br>T:`native/d6_exact_maurer_cartan.rs` | Q_i(δv) = \|⟨e_i, δv⟩\|² (the second-order term of ω under v → v + δv); checks its per-basis sums agree; asks an exact linear solver whether Q lies in the image of the Jacobian. | exact | none (DER-178 concerns maps commuting with coboundaries; not this) | REFERENCE | The mathematics is Parseval plus a linear solve. "Maurer-Cartan", "Kuranishi obstruction" are labels; no deformation theory is proved. The third test re-runs the same solver call and compares the boolean with itself (T lines 134-139): it cannot fail. The doc (A lines 75-77) correctly warns image membership alone does not give an extension. |
| A:`omega_native/d6_exact_obstruction_cohomology.rs`<br>T:`native/d6_exact_obstruction_cohomology.rs` | For the complex R¹² → R¹⁸ → R² (Jacobian of ω, then differences of per-basis sums): exact ranks, a check that the composite is zero, and 16 − rank J. | exact | DER-178 and the cochain code in `code/rust/src/lib.rs` (`coboundary_d0`, `coboundary_d1`) share the d₁∘d₀ = 0 pattern only | SUSPECT (weak) | The code is right. The doc overstates: A lines 28-31 call 16 − rank J ≥ 5 "a deformation-invariant lower bound on the obstruction". It is a count: 18 equations, 2 linear relations, at most 11 independent real directions. It holds for any triple and any v, including cases where an unbiased vector exists, so it is not evidence of obstruction. The test asserts `h1_dim >= 5` (T line 119). |
| A:`omega_native/d6_exact_tangent_obstruction.rs`<br>T:`native/d6_exact_tangent_obstruction.rs` | Exact 18×12 Jacobian of the residuals ω_i in real coordinates; exact rank over Q(ζ24); check that the phase direction i·v is in the kernel; then an L1 projection of a rational target onto the image, classified as exact repair, closed residual, or closure failure. | exact | `code/python/src/po/dual_certifier.py` (`solve_projection_obstruction`, `classify_diagnostic_trichotomy`, `verify_dual_witness_certificate`); lean4/ProjectionObstruction/DualWitness; DER-216 | REFERENCE (points at PORT-NOW code outside this slice) | `solve_and_classify_tangent_complex` (T lines 248-287) is a caller, not the implementation. The three things `po/dual_certifier.py` does are imported: `solve_weighted_l1_projection` from `engine_solvers::solver_lp_exact_simplex` (A: `omega_solvers`), `Phi1FormCertificate::verify` from `engine_certifiers::phi1_certifier`, and the three-way class from `engine_policy::trichotomy::ObstructionDiagnosticClass`. Those files are the PORT-NOW candidates; whoever holds those slices should check them. The trichotomy here matches the Python one (zero residual; non-zero with d₁r = 0; d₁r ≠ 0). Tests give three hand-built targets with known answers (values 0, 3, 1): real checks of the imported solver. `rank_cyc24` (T lines 120-140) is a plain exact Gauss-Jordan rank, reusable over any field type. Test "obstruction_is_large_due_to_overdetermination" asserts rank ≤ 11 and cokernel ≥ 7, a counting fact. |
| A:`omega_native/d6_exact_lift_repair.rs`<br>T:`native/d6_exact_lift_repair.rs` | Exact solve of A·x = b over Q(ζ24) by reduced row echelon form, with the answer replayed (A·x == b) before it is returned; used to ask whether −ω(v) lies in the image of the Jacobian. | exact | none direct; same role as an exact rational solver for `po/core.py` matrices | REFERENCE | `solve_exact` (T lines 147-171) is a good pattern: returns `None` for an inconsistent system and re-checks the solution. Shape errors are typed and tested. The last test only asserts inside `if report.accepted` (T line 296), so it passes without checking anything when the repair is refused. |
| A:`omega_native/mub6_cyclotomic_enclosure.rs`<br>T:`native/mub6_cyclotomic_enclosure.rs` | Rational interval enclosures of √2, √3, √6 by bisection; real and imaginary parts of a Q(ζ24) element as q₀ + q₂√2 + q₃√3 + q₆√6; a rational lower bound of Σ ω_i² over a 12-dimensional box for the fixed triple. | exact (rational intervals) | DER-179 (lean4/FiniteToContinuum/EnclosureAlgebra.lean) for the √n enclosure; IMG-05 | FILLS-GAP (DER-179, small) | `sqrt_enclosure` (T lines 12-26) keeps lo² ≤ n ≤ hi² and is tested for it. The cos and sin coefficient tables are validated against exact field identities on 8 + 108 samples (T lines 172-200). `certify_box_excludes_mu_vector_full` is a sound per-box statement for this one triple: a positive lower bound on the box means no vector in the box is unbiased to all 18 fixed vectors. It says nothing about other triples. A's header (A lines 9-11) cites an outside result that the maximum of the wall functional is (88 + 3√6)/100 and concludes "no fourth MU vector exists" for this triple; the code here does not establish that, and A line 38 says the covering list of boxes "is the remaining work". The interval type itself is `omega_kernel::interval::Interval`, outside this slice. |
| A:`omega_native/mub6_interval_cover.rs`<br>T:`native/mub6_interval_cover.rs` | Rational lower bound of Σ ω_i² over a box using only the standard-basis residuals x_i² + y_i² − 1/6. | exact | DER-179 | REFERENCE | 20 lines of real content. Tests include the case where it must abstain (box near \|v_i\|² = 1/6). A's header opens "This is the artifact whose output IS a global statement" (A line 3) and then says the complete cover "is the remaining work" (A line 29). The second is the accurate one. |
| A:`omega_native/mub6_grand_synthesis.rs`<br>T:`native/mub6_grand_synthesis.rs` | Builds a hand-typed list of 28 boxes in six named "charts", gives each a margin taken from the assumed constants, sums their volumes, solves a trivial flow problem on a 6-cycle, counts the 35 triples of 7 bases, and returns a receipt with `no_fourth_basis: true` and `certified: true`. | exact arithmetic on assumed inputs | none | SUSPECT | The main overclaim in the slice. (1) Cell margins are not computed: `default_margin` returns `base_gap()`, `certified_margin()` or a fixture value (T lines 103-112), and `witness_type` is a string such as "SDP_Dual_Witness_Cyc" (T line 488). (2) "Volume conservation" (T lines 381-431) adds the volumes of the typed-in boxes and compares with the fixture 5001/1000; it holds by construction. (3) `verify_boundary_circulation` (T lines 762-822) puts the literal 12133 on every edge of a 6-cycle (T line 765) and reports the sum as a "circulation". (4) `no_fourth_basis` (T lines 1016-1019) is `margin > 0 && sentry_all_positive && total_triples == 35 && candidates_per_triple == 4`. The last two are C(7,3) = 35 and 7 − 3 = 4. So the flag named "no fourth basis" is true whenever the assigned margin is positive. (5) `certify_grand_synthesis` then sets `certified` from those. The receipt does carry the firewall string, but the field names assert the open result. Not usable as evidence of anything. T has no tests; A's tests were not read (see Read log). |
| A:`omega_native/mub6_cover.rs`<br>T:`native/mub6_cover.rs` | Interval enclosure of the fixed triple's 18 vectors; lower bound of Σ ω_i² over a box; branch-and-bound that splits the widest coordinate until every sub-box is certified, pruned (cannot have all \|v_k\|² = 1/6), or left uncertified at the depth limit. Optional widening of the two non-standard bases by ±δ per coordinate. | exact (rational intervals) | DER-179; IMG-05 | REFERENCE | Real and sound for what it states: a report with `uncertified` empty means no vector in the given region is unbiased to this triple (and, with widening, to any triple within δ entrywise in a fixed gauge; the scope string at T lines 85-86 says phase-rotated triples are not covered). Tests run actual covers on two small regions and check completion. This is the honest core that the "grand synthesis" does not use. |
| A:`omega_native/mub6_smale_sentry.rs`<br>T:`native/mub6_smale_sentry.rs` | Exact rational matrices, LU with pivoting, solve, inverse, determinant; quadratic polynomial systems; Smale α = β·γ at a point; Krawczyk interval contractor; the 108 residuals \|⟨v_i, u_j⟩\|² − 1/6 of a candidate basis against a triple. | exact (BigRational, rational intervals) | none direct; DER-179 for the interval side | REFERENCE | The linear algebra and the Krawczyk step are real and reusable (T lines 50-350, 660-790). Threshold 157/1000 is below the true Smale constant (about 0.15767), so it errs safe. Weak points: `scan_bisection_leaves` (T lines 822-848) only checks that the margin field of each supplied cell is positive; it does no root search, yet the grand synthesis reads its result as "smale_root_absent". `append_basis_mub_relations` and `eval_single_mub_relation` fall back to the rational coefficient `sq.a[0]` when the value is not rational (T lines 524, 563-567), which silently drops the irrational part. T has no tests in this file. |
| A:`omega_native/mub6_orbit_exhaustiveness.rs`<br>T:`native/mub6_orbit_exhaustiveness.rs` | For a 6×6 matrix over Q(ζ24): the 225 quotient cross-ratios, counts by 24th-root exponent, and a label Fourier, Tao, Haagerup or Szöllősi; runs it on 13 built-in matrices. | exact, except θ uses a rational stand-in for π from a fixture | none | SUSPECT | `classify_orbit` (T lines 263-275) returns Szöllősi for anything that fails the other three tests, so every matrix gets a label. `unassigned_residual_count` (T line 478) is `total − (sum of the four counts)`, which is always 0. `is_exhaustive` therefore only says the 13 built-in matrices got their expected labels. The name and the report field say "exhaustiveness"; the classification of order-6 complex Hadamard matrices is not established by this. The spectrum counts for the Tao and Haagerup matrices (45/93/87 and 30/75/60/60) are computed and compared, which is a real check of those two matrices. |
| A:`omega_native/mub6_global_cover.rs`<br>T:`native/mub6_global_cover.rs` | Data types for boxes, binary partition trees, patches, interfaces and loops; builds a "canonical atlas" of six patches with volumes 1/12, 1/12, 1/12, 2/12, 6/12, 1/12 and checks they sum to 1. | exact arithmetic on made-up inputs | none | SUSPECT | `build_component_partition` (T lines 1050-1085) slices an interval into equal pieces and stamps each with the assumed margin; the volumes are typed in (T lines 1097-1160). `RegionalCoverPatch::new` sets `certified: true` if the stamped margins are positive (T line 458). The six interfaces all use one cell named `dummy_iface_cell` (T line 1175). The loop "circulations" are sums of the same assumed margin. No MUB quantity is evaluated anywhere in the file. The tree and hashing types are plain plumbing. |
| A:`omega_native/mub6_global_gluing.rs`<br>T:`native/mub6_global_gluing.rs` | Five named charts with hand-chosen diagonal "gauge" matrices g_i; transition matrices g_i·g_j⁻¹; checks the cocycle identity on them; sums assumed margins round loops; returns a report with `no_complete_mub6`. | exact arithmetic on assumed inputs | none (DER-162 and TFQ-0656 are about gluing defects in a different setting) | SUSPECT | Second main overclaim. (1) The transitions are built as g_i·g_j⁻¹ (T lines 262-276), so c_ij·c_jk·c_ki = I holds for any choice of g; the "Čech cocycle verified" flag cannot fail. (2) `verify_pointwise_obstruction` is `default_margin() > 0` (T lines 707-710). (3) `dual_gap_zero = true` is a literal (T line 673). (4) `no_complete_mub6 = cech_valid && circulation_obstruction_verified && cross_section_obstructed` (T lines 773-776), where the circulation is a sum of the assumed margins compared with 6 × the same assumed margin. Nothing here depends on any property of mutually unbiased bases. The matrix helpers (`is_matrix_unitary`, `Unitary6`) are exact and fine. |
| A:`omega_native/mub6_cover_run.rs`<br>T:`native/mub6_cover_run.rs` | Runs the box cover of `mub6_cover` in chunks and in threads, with an f64 interval estimate used only to decide when to try the exact certificate. | exact decides; f64 only as a prefilter | DER-179 | REFERENCE | Sound by design: a box is counted certified only if the exact rational check passes (T lines 256-262); a test feeds lying estimates of ±1e9 and checks the exact result is not exceeded. The f64 interval code does not round outward, which is harmless here because it never certifies. The covers that matter are `#[ignore]` tests ("heavy: full 5-torus cover", T lines 599-617, 676-711): they do not run in the test suite, and no result of them is recorded in this file. The tests that do run cover one small cell (coordinates in [0.27, 0.29]). One test prints "metrics redacted" (T line 734). |
| A:`omega_native/mub6_cover_tree.rs`<br>T:`native/mub6_cover_tree.rs` | 5-dimensional rational boxes and binary split trees; checks a tree is an exact partition of a domain (splits interior, volumes add, no overlaps); JSON forms; functions that attach a certificate id and margin to a leaf. | exact | none | REFERENCE (weak SUSPECT on naming) | `check_partition_cover` (T lines 500-568) is a real exact check. `verify_cover_obstruction` then only requires each leaf to carry some id and a positive margin and sets `verified_sound: true` as a literal (T line 671). `certify_leaf_with_margin` and `certify_all_leaves_with_margin` (T lines 821-850) stamp any caller-supplied margin on leaves. So a "cover obstruction receipt" is only as good as whoever stamped the margins. No tests in T. |
| A:`omega_native/mub6_zerorel_variety.rs`<br>T:`native/mub6_zerorel_variety.rs` | Types for a basis and a triple of bases over Q(ζ24); exact validation that a triple is mutually unbiased; the 108 residuals of a candidate fourth basis; a sum-of-squared-coefficients "energy" of those residuals. | exact | IMG-05 | REFERENCE | `validate_mu_triple` (T lines 118-135) is a second exact MU checker, on whole bases. `margin_tao` and `margin_tao_chart_distance` return the literal 527/576 (T lines 141-147); `margin_dita` and `margin_szollosi` return the assumed gap constant. `eval_zerorel_residual` drops irrational parts with `sq.a[0]` (T line 217), although a test in the same file shows the authors knew `exact_norm_sq_rat` must refuse that case. `eval_artin_schreier_curvature` is the sum of squares of the rational coefficients of the residuals; it is zero exactly when all residuals vanish, but it is not a norm of anything geometric and the name is decoration. |
| A:`omega_native/mub6_f6_chart.rs`<br>T:`native/mub6_f6_chart.rs` | The two-parameter Fourier family F6(x, y) of 6×6 complex Hadamard matrices at 24th-root phases; exact check that a member is Hadamard; exact check whether two members are mutually unbiased. | exact | IMG-05 | REFERENCE | Small, correct, and honest: the test `f6_family_is_internally_non_mu_so_no_triple_inside` records that two members of the family are never unbiased to each other (they share three columns). `hadamard_for_all_params: true` is a declared field, tested at five parameter points. |
| A:`omega_native/mub6_tao_chart.rs`<br>T:`native/mub6_tao_chart.rs` | Tao's 6×6 matrix of cube roots of unity; its 225 cross-ratio exponents; a report comparing them with a supplied list. | exact | none | REFERENCE (weak SUSPECT) | `verify_local_rational_neighborhood_certificate(r)` (T lines 117-127) is the inequality 2r + r² < 1 and nothing else; the report calls the result `neighborhood_certificate_valid`. `no_submatrix_orthogonal` is an alias of `no_exponent_minus_one` (T line 138). The file never checks that the matrix is Hadamard (that is done elsewhere, in `mub6_orbit_exhaustiveness` only by spectrum). No tests in T. |
| A:`omega_native/mub6_haagerup.rs`<br>T:`native/mub6_haagerup.rs` | A 2-circulant 6×6 matrix with entries in {1, i, −1}; exact Hadamard check; its cross-ratio spectrum compared with supplied spectra; a flow sum on a 3-cycle with an assumed margin. | exact for the matrix; verdict flags from a fixture | none | SUSPECT | The Hadamard and "deltoid identity" checks are real. But `certified` is `fixtures().flag("circulation_certified")` (T line 425) and `verified` is `fixtures().flag("receipt_verified")` (T line 515): the two verdict fields of the receipts are read from a JSON file, not computed. `curvature_margin` is a fixture value. "Isolation" from the other families is "the exponent multisets differ" for one supplied matrix each (T lines 258-311), which separates two matrices, not an orbit from a family. Whether this ±1, ±i matrix is the matrix the literature calls Haagerup's is not checked in code; treat the name as a label. |
| A:`omega_native/mub6_dita_seed_cover.rs`<br>T:`native/mub6_dita_seed_cover.rs` | For six triples {standard, F6(dx, dy), Y⊗Q_a}: exact check that the triple is mutually unbiased; box covers of small regions; drivers for the full gauge-fixed region in 64 chunks; merge and checksum of chunk result files. | exact | IMG-05 | REFERENCE | The MU check (`dita_seed_triple_is_pairwise_mu`) and the small-cell covers run in tests and are real. The headline statement is a string: `full_torus_cover: "COMPLETE on disk for all 6 genuine seeds ... certified=1035821 ..."` (T line 150). The tests that back it (T lines 883-927, 984-1018) read JSON files from `tests/mub/artifacts` and assert the stored counts (1,035,821 certified, 858,895 pruned; 1,138,055 and 954,386 for the δ = 1/1000 neighbourhood). They do not recompute. `merge_on_disk_presplit6_chunks` returns a pre-merged file unchanged if one exists (T lines 706-712). If those artifacts are genuine outputs of this code, the result is: for each of these six triples, and triples within 1/1000 entrywise, no single vector is unbiased to all three bases. That is a statement about six triples, not about dimension 6. The artifact files are outside this slice. |
| A:`omega_native/mub6_quad_sdp.rs`<br>T:`native/mub6_quad_sdp.rs` | A 24×24 block matrix made from the fixed triple's Gram blocks plus Tao's matrix written into the fourth row and column; a fixed integer vector v with v†Gv < 0; exact LDLᵀ pivots; a factored PSD witness type over Q(ζ24). | exact | DER-257, TFQ-0661 (same shape of certificate: a PSD dual with negative pairing) | REFERENCE | States its own limits: `scope: "single_synthetic_block_matrix"` and `mub_nonexistence_established: false` (T lines 555-556). What it shows is that one made-up block matrix is not positive semidefinite, so it is not the Gram matrix of four bases. `ldlt_pivots_rational` (T lines 289-309) and `DualWitnessCyc` are reusable exact pieces; pivots must be rational or it errors. No tests in T. |
| A:`omega_native/mub6_flat_extension_certifier.rs`<br>T:`native/mub6_flat_extension_certifier.rs` | Exact rank of a rational matrix by row reduction; compares the ranks of two supplied matrices and labels the pair "flat extension" or "rank gap". | exact | none | REFERENCE | `compute_exact_rational_rank` is a correct 40-line routine with real tests. The report labels ("curto_fialkow_flat_extension_rank_testing", "FLAT_EXTENSION_OBSTRUCTED_RANK_GAP") name a theorem the code does not use: it never checks that the inputs are moment matrices or that one extends the other. |
| A:`omega_native/mub6_degree2_sdp.rs`<br>T:`native/mub6_degree2_sdp.rs` | Builds a 25×25 rational matrix from squared overlaps of a 24×24 block matrix; pairs it with a fixed PSD witness; reports negative pairings for two fixed inputs (fourth block zero, and fourth block Tao's matrix). | exact | DER-257, TFQ-0661 (certificate shape) | REFERENCE (weak SUSPECT on naming) | Scope string is "degree2_moment_relaxation_quadruple_sdp", but no relaxation is solved: two hand-built matrices are each refuted by a hand-chosen witness. Tests assert the computed pairings −1/2 and −9/20 (T lines 441-446), which are real computations. `complete` means "both fixed inputs refuted", not "no four bases". Uses `linear_algebra::exact_ldlt` from another crate for pivots. |
| A:`omega_native/mub6_degree4_sdp.rs`<br>T:`native/mub6_degree4_sdp.rs` | Same pattern with 17×17 and 31×31 matrices filled from block sums of squared overlaps and some fixed entries. | exact | same | SUSPECT (weak) | Entries such as `deg4_pair_cross_entry` are constants 1/36 or 0 chosen by rule (T lines 104-110), not moments of anything shown. The report text says "Degree-4 symmetry-reduced and extended moment SDP refutation certified" (T line 390). The degree-6 file, built the same way, says of itself that moment identities and positivity "are not established". The same caveat applies here but is not stated. No tests in T. |
| A:`omega_native/mub6_degree6_sdp.rs`<br>T:`native/mub6_degree6_sdp.rs` | Same pattern with 21×21 and 35×35 matrices including triple products of overlaps. | exact arithmetic; takes only the rational coefficient of non-rational values | none | REFERENCE | Honest about its status: scope "experimental_coefficient_projection_only_no_moment_soundness", `complete: false`, `moment_semantics_verified: false`, and the three "certificate" entry points return a MissingProofObligation error (T lines 581-591). `cyc_real_constant_coefficient` keeps only `a[0]` of a Q(ζ24) value, so the matrices are not the real parts they resemble. Not usable as a certificate, and it says so. |
| A:`omega_native/gtfoc_float_wall.rs`<br>T:`native/gtfoc_float_wall.rs` | f64 helpers: qubit bases, tensor product, inner product, a seeded pseudo-random unit vector, projected gradient of Σ p². | float | none | SKIP | Support code for the float cross-check below. No exactness is claimed. |
| A:`omega_native/d6_gtfoc_wall_cross_validation.rs`<br>T:`native/d6_gtfoc_wall_cross_validation.rs` | Rebuilds the fixed triple in f64, runs 128 seeded gradient searches for the vector closest to unbiased, and compares the best value with the cited number (88 + 3√6)/100 to 1e-9. | float | none | REFERENCE | Labelled correctly inside: `has_exact_certificate: false`, `has_global_upper_bound_certificate: false`, and the boundary text says the two-sided proof is an outside result "not reproduced in this tree". The function name `certified_wall_w` and field `wall_value_certified` call a cited constant "certified"; nothing here certifies it. A local optimiser matching a cited maximum is evidence for the lower side only. |
| A:`omega_native/basis_gluing_gate.rs`<br>T:`native/basis_gluing_gate.rs`<br>A:`omega_native/char_two_parametric_gate.rs`<br>T:`native/char_two_parametric_gate.rs` | Checklists: take a struct of booleans, list which are true and which are false, return "complete" only if all are true. | n/a | none | SKIP | No mathematics. Useful as a statement of what the authors knew was missing: the "current" inputs set `exhaustive_triple_cover: false`, `gluing_theorem_present: false` (basis gluing, T lines 150-160), and all ten family obligations false (characteristic two, T lines 46-58). These contradict the `no_fourth_basis` and `no_complete_mub6` flags produced elsewhere in the same crate. T: subsets of A. |
| A:`omega_native/operator_ladder.rs`<br>T:`native/operator_ladder.rs`<br>A:`omega_native/gtor_gttc_gate.rs`<br>T:`native/gtor_gttc_gate.rs` | Status ledgers: lists of named "attempts" with a disposition, an obstruction label and missing obligations as strings; a checklist gate with a union-find connectivity check on supplied edges. | n/a | none | SKIP | No mathematics is computed. The ledger records that every route to a full dimension-6 result is "LiveButBlocked" or "Discarded" (T `operator_ladder.rs` lines 58-175), which again contradicts the positive flags elsewhere. It also carries numbers as strings, e.g. "W10 critical value reproduced at dps=460 with stationarity residual 4.6721e-462" (T line 207): a claim in text, not a computation in this file. T: subsets of A. |
| A:`omega_native/mub6_basis_cover.rs`<br>T:`native/mub6_basis_cover.rs` | Lower bound of the summed residuals over a box of six candidate vectors (a candidate fourth basis); the same with the fixed triple widened by ±δ; closed bisection of boxes. | exact (rational intervals) | DER-179; IMG-05 | REFERENCE | Sound and small. The basis-level bound is the sum of six vector-level bounds; a test checks that identity. Tests exclude one hand-built box (first column near e₀). No orthonormality constraint on the candidate basis is used, which only makes the certificate weaker, not wrong. |
| A:`omega_native/mub6_f6_external_b3.rs`<br>T:`native/mub6_f6_external_b3.rs` | Builds product and chirp bases of C⁶ exactly; tests which are complex Hadamard and which are mutually unbiased to members F6(dx, dy) of the Fourier family on grids of 24th-root phases; finds six triples {standard, F6(dx, dy), Y⊗Q_a} that are exactly mutually unbiased and not the product triple. | exact | IMG-05 | FILLS-GAP (IMG-05) | The most substantial honest computation read. `basis_is_exact_chm` and `bases_are_mutually_unbiased` (T lines 155-170) are exact equality checks. Tests assert real outcomes: the (0,8), (8,0), (16,16) seeds with Y⊗Q₁ are MU triples; other grid points fail, with the first failing column recorded; on the 12×12 even grid the MU set equals the listed seeds. The full 24×24 census is an `#[ignore]` test (T line 1232), so the "locked seeds" lists (T lines 356-362) are checked in the default test run only on the even sub-grid. Firewall strings say "finite Cyc24 corpus only ... miss is OpenResidual not no-go". With `d6_exact_curvature_cochain` this is the code to take if omega_codex wants exact dimension-6 triples for IMG-05. |
| A:`runtime_adapter.rs`<br>T:`runtime_adapter.rs` | Maps a request ("fixed triple, cover discharged yes or no") to one of three hand-typed 3-row rational cochain examples and passes it to an external exact evaluator. | exact (toy data) | `po/dual_certifier.py` and the cochain code in `code/rust/src/lib.rs`, through the imported types only | SUSPECT (weak) | The "exact evidence" (T lines 146-181) is three literal cases on a complex with d₀ = (1, 1, 0)ᵀ; it has no connection to MUB data. For "cover discharged" the residual is typed in as zero. The evaluator, `ExactPhi1Certificate` and `ExactCochainComplexQ` come from `engine_functional` and `tfqm_wdp::coda` (A: `omega_functional`, `omega_wdp`), outside this slice; those are where a Rust version of the Python dual certifier lives. The one test checks the third toy case routes to "open obstruction". Floats are refused at the door (T line 290), which is right. |
| A:`python.rs`<br>T:`python.rs` | PyO3 wrappers that return the crate reports as Python dicts. | n/a | none | SKIP | Binding glue. It says of itself "Thin PyO3 adapter only; no Python math core". Not needed if omega_codex drops Python. |

## Cross-cutting notes

- **Boilerplate in A.** Almost every A file carries the same block of about 130 lines: a `BoundaryRecord<8 hex>` struct with `try_admit`, an error enum, and a test module that asserts 3 ≤ 8 and 9 > 8, plus "Mutation Accounting: killed=6, survived=0" comments. It was read once (in `mub6_field.rs` and `mub6_constants.rs`) and matched mechanically elsewhere. It has nothing to do with the mathematics of each file and its "mutation" counts are not evidence about that file. SKIP wherever it appears.
- **Fixtures.** Modules that call `fixture_set!` read "literal", "assumed_constant" or "fixed_verdict" values from JSON. The gap floor 37249/90000 and Lipschitz bound 85/9 are assumed. Any margin, circulation, or "certified" flag built from them is conditional on numbers nobody derived in this crate.
- **Outside dependencies.** The exact field `Cyc24`, the rational `Interval`, the exact LDLᵀ, the L1 projection solver, the Φ₁ certificate and the three-way diagnostic class are imported from other crates (`omega_number_theory`, `omega_kernel`, `linear_algebra`, `omega_solvers`, `omega_certifiers`, `omega_policy`, `omega_functional`; in T the `engine_*` names). They are not in this slice. Nothing in this slice can be taken without them or a replacement.
- **Scrubbed sentences in A.** Several A headers contain fragments such as "claim about MUB(6) <= 3." or "`MUB(6) ≤ 3` claim." where the start of the sentence (most likely a negation) has been removed. Read literally they look like claims. They are editing damage, not results.
- **Open problem.** Whether dimension 6 admits four mutually unbiased bases is open. Nothing read here changes that. The honest computations concern fixed triples and boxes; the flags that say otherwise are listed under Top findings.

## Read log

Counts: 268 files, 125,633 lines in the list.

- Read in full: 74 files, 20,662 lines (69 T files and 5 A files).
- T read through its A twin (A read in full, then every T line not in A): 5 files, 352 lines.
- A read through its T twin (T read in full, then the A-only lines apart from the shared boilerplate block, blank lines, and, for the `d6_exact_*`, `mub6_cyclotomic_enclosure` and `mub6_interval_cover` files, A-only `use` lines and origin markers): 19 files, 6,211 lines.
- Partial: 28 A files, 19,686 lines. Their T twin was read in full, but the A-only lines (header comments, and tests that T dropped) were not read. Table rows for these describe the T text; the A path is listed because the shared code is the same, but A-only tests and comments are unreviewed.
- Not read: 142 files, 78,722 lines (71 T files and their 71 A twins).

So 98 of 268 files are covered completely, 28 more in part, and 142 not at all.

### Covered completely

- `A:lib.rs` (154): full
- `A:omega_native/campaign/mod.rs` (180): via T twin (read in full) plus A-only lines
- `A:omega_native/census/mod.rs` (164): via T twin (read in full) plus A-only lines
- `A:omega_native/d6_exact_curvature_cochain.rs` (471): via T twin (read in full) plus A-only lines
- `A:omega_native/d6_exact_lift_repair.rs` (360): via T twin (read in full) plus A-only lines
- `A:omega_native/d6_exact_maurer_cartan.rs` (332): via T twin (read in full) plus A-only lines
- `A:omega_native/d6_exact_obstruction_cohomology.rs` (333): via T twin (read in full) plus A-only lines
- `A:omega_native/d6_exact_sos.rs` (437): via T twin (read in full) plus A-only lines
- `A:omega_native/d6_exact_sos_gram.rs` (353): via T twin (read in full) plus A-only lines
- `A:omega_native/d6_exact_sos_real.rs` (569): via T twin (read in full) plus A-only lines
- `A:omega_native/d6_exact_tangent_obstruction.rs` (693): via T twin (read in full) plus A-only lines
- `A:omega_native/dual_witness.rs` (215): via T twin (read in full) plus A-only lines
- `A:omega_native/exact/mod.rs` (299): full
- `A:omega_native/float_check/mod.rs` (107): via T twin (read in full) plus A-only lines
- `A:omega_native/mod.rs` (132): full
- `A:omega_native/mub6_claim_gate.rs` (251): via T twin (read in full) plus A-only lines
- `A:omega_native/mub6_constants.rs` (224): full
- `A:omega_native/mub6_cyclotomic_enclosure.rs` (442): via T twin (read in full) plus A-only lines
- `A:omega_native/mub6_field.rs` (170): full
- `A:omega_native/mub6_firewall.rs` (151): via T twin (read in full) plus A-only lines
- `A:omega_native/mub6_fixtures.rs` (394): via T twin (read in full) plus A-only lines
- `A:omega_native/mub6_interval_cover.rs` (277): via T twin (read in full) plus A-only lines
- `A:omega_native/mub6_matrix6.rs` (280): via T twin (read in full) plus A-only lines
- `A:omega_native/mub6_matrix_residuals.rs` (202): via T twin (read in full) plus A-only lines
- `T:bin/mub_collar_solver.rs` (59): full
- `T:bin/mub_deltoid_cusp_verifier.rs` (58): full
- `T:bin/mub_frame_potential_verifier.rs` (58): full
- `T:bin/mub_hyper_gramian_verifier.rs` (58): full
- `T:bin/mub_quad_incompatibility_verifier.rs` (59): full
- `T:build.rs` (6): full
- `T:lib.rs` (70): via twin-only lines (A twin read in full)
- `T:mod.rs` (69): full
- `T:native/basis_gluing_gate.rs` (230): full
- `T:native/campaign/mod.rs` (10): full
- `T:native/census/mod.rs` (6): full
- `T:native/char_two_parametric_gate.rs` (251): full
- `T:native/d6_exact_curvature_cochain.rs` (277): full
- `T:native/d6_exact_lift_repair.rs` (310): full
- `T:native/d6_exact_maurer_cartan.rs` (142): full
- `T:native/d6_exact_obstruction_cohomology.rs` (139): full
- `T:native/d6_exact_sos.rs` (276): full
- `T:native/d6_exact_sos_gram.rs` (195): full
- `T:native/d6_exact_sos_real.rs` (389): full
- `T:native/d6_exact_tangent_obstruction.rs` (500): full
- `T:native/d6_gtfoc_wall_cross_validation.rs` (320): full
- `T:native/dual_witness.rs` (93): full
- `T:native/exact/mod.rs` (170): via twin-only lines (A twin read in full)
- `T:native/float_check/mod.rs` (12): full
- `T:native/gtfoc_float_wall.rs` (108): full
- `T:native/gtor_gttc_gate.rs` (310): full
- `T:native/mod.rs` (8): via twin-only lines (A twin read in full)
- `T:native/mub6_atlas_gluing_verifier.rs` (40): full
- `T:native/mub6_balance_system_solver.rs` (49): full
- `T:native/mub6_basis_cover.rs` (386): full
- `T:native/mub6_bianchi_contraction_solver.rs` (42): full
- `T:native/mub6_chunked_reflection_engine.rs` (47): full
- `T:native/mub6_claim_gate.rs` (117): full
- `T:native/mub6_column_gauge_verifier.rs` (77): full
- `T:native/mub6_constants.rs` (63): via twin-only lines (A twin read in full)
- `T:native/mub6_cover.rs` (314): full
- `T:native/mub6_cover_run.rs` (740): full
- `T:native/mub6_cover_tree.rs` (855): full
- `T:native/mub6_curvature_wall_solver.rs` (40): full
- `T:native/mub6_cyclotomic_enclosure.rs` (254): full
- `T:native/mub6_degree2_sdp.rs` (473): full
- `T:native/mub6_degree4_sdp.rs` (412): full
- `T:native/mub6_degree6_sdp.rs` (593): full
- `T:native/mub6_deltoid_cusp_collar_solver.rs` (45): full
- `T:native/mub6_dita_seed_cover.rs` (1117): full
- `T:native/mub6_f6_chart.rs` (152): full
- `T:native/mub6_f6_external_b3.rs` (1272): full
- `T:native/mub6_field.rs` (41): via twin-only lines (A twin read in full)
- `T:native/mub6_firewall.rs` (4): full
- `T:native/mub6_fixtures.rs` (230): full
- `T:native/mub6_flat_extension_certifier.rs` (173): full
- `T:native/mub6_flat_moment_extractor.rs` (36): full
- `T:native/mub6_fourier_landing_verifier.rs` (109): full
- `T:native/mub6_global_cover.rs` (1238): full
- `T:native/mub6_global_gluing.rs` (836): full
- `T:native/mub6_gluing_bridge_verifier.rs` (43): full
- `T:native/mub6_grand_synthesis.rs` (1185): full
- `T:native/mub6_haagerup.rs` (519): full
- `T:native/mub6_interval_cover.rs` (105): full
- `T:native/mub6_matrix6.rs` (145): full
- `T:native/mub6_matrix_residuals.rs` (72): full
- `T:native/mub6_moment_flatness_verifier.rs` (51): full
- `T:native/mub6_nerve_homotopy_solver.rs` (42): full
- `T:native/mub6_option_b_master_assembly.rs` (51): full
- `T:native/mub6_orbit_exhaustiveness.rs` (498): full
- `T:native/mub6_quad_sdp.rs` (630): full
- `T:native/mub6_rectangular_exclusion_solver.rs` (348): full
- `T:native/mub6_smale_sentry.rs` (897): full
- `T:native/mub6_smale_sentry_inspector.rs` (50): full
- `T:native/mub6_tao_chart.rs` (159): full
- `T:native/mub6_zerorel_variety.rs` (327): full
- `T:native/operator_ladder.rs` (461): full
- `T:python.rs` (196): full
- `T:runtime_adapter.rs` (318): full

### Partial (T twin read; A-only lines not read)

- `A:omega_native/basis_gluing_gate.rs` (360)
- `A:omega_native/char_two_parametric_gate.rs` (376)
- `A:omega_native/d6_gtfoc_wall_cross_validation.rs` (541)
- `A:omega_native/gtfoc_float_wall.rs` (232)
- `A:omega_native/gtor_gttc_gate.rs` (434)
- `A:omega_native/mub6_basis_cover.rs` (644)
- `A:omega_native/mub6_cover.rs` (413)
- `A:omega_native/mub6_cover_run.rs` (1039)
- `A:omega_native/mub6_cover_tree.rs` (981)
- `A:omega_native/mub6_degree2_sdp.rs` (543)
- `A:omega_native/mub6_degree4_sdp.rs` (553)
- `A:omega_native/mub6_degree6_sdp.rs` (750)
- `A:omega_native/mub6_dita_seed_cover.rs` (1398)
- `A:omega_native/mub6_f6_chart.rs` (331)
- `A:omega_native/mub6_f6_external_b3.rs` (1605)
- `A:omega_native/mub6_flat_extension_certifier.rs` (309)
- `A:omega_native/mub6_global_cover.rs` (1393)
- `A:omega_native/mub6_global_gluing.rs` (1034)
- `A:omega_native/mub6_grand_synthesis.rs` (1372)
- `A:omega_native/mub6_haagerup.rs` (624)
- `A:omega_native/mub6_orbit_exhaustiveness.rs` (727)
- `A:omega_native/mub6_quad_sdp.rs` (812)
- `A:omega_native/mub6_smale_sentry.rs` (1093)
- `A:omega_native/mub6_tao_chart.rs` (277)
- `A:omega_native/mub6_zerorel_variety.rs` (530)
- `A:omega_native/operator_ladder.rs` (584)
- `A:python.rs` (415)
- `A:runtime_adapter.rs` (316)

## Not read

Reason: the slice is about 125,000 lines. The plan was to split it over ten readers; the session had no free subagent slots, so one reader worked through it in priority order and stopped when its working room ran out. No verdict is given for any file below. They need another pass.

Leads from a text search only (not a review), to help order that pass. Paths are T-relative; the A twins are the same files under `omega_native/`.
- `fixtures().flag(` (a verdict read from JSON) occurs in: `bin/mub_verify_all.rs`, `native/d6_exact_second_basepoint_probe.rs`, `native/mub6_collar_boundary.rs` (4 times), `native/mub6_continuous_chaining/anchor.rs`, `native/mub6_continuous_manifold_residue.rs`, `native/mub6_deltoid_cusp.rs`, `native/mub6_g1_variety.rs`, `native/mub6_gap_propagation.rs`, `native/mub6_karlsson_volume_cover.rs`, `native/mub6_manifold_integration.rs`, `native/mub6_szollosi_deltoid_cover.rs` (2 times).
- Field names of the kind `no_fourth…`, `no_complete_mub…`, `mub_nonexistence…` occur in: `bin/mub_verify_all.rs`, `native/mub6_basis_extension_packet.rs`, `native/mub6_frame_potential.rs`, `native/mub6_hyper_gramian.rs`, `native/mub6_manifold_integration.rs`, `primitive_map.rs`.
- `native/d6_sos_float_sdp.rs` uses f64 throughout (158 mentions); the `d10_*` files are in the `float_check` group.
- `native/extension.rs`, `native/global_atlas.rs`, `native/local_transport.rs`, `primitive_map.rs` and `deep_run/` are the modules outside the `mub6_` family still unread. `native/mub6_basis_extension_packet.rs` is called by `runtime_adapter.rs` to "discharge" the fixed triple and should be read first.

- `A:bin/mub6_conj2_verifier.rs` (398)
- `A:bin/mub6_gap_solver.rs` (676)
- `A:bin/mub6_prompt05_campaign_checks.rs` (156)
- `A:bin/mub6_smale_sentry.rs` (241)
- `A:bin/mub_continuous_manifold_residue.rs` (338)
- `A:bin/mub_deep_run.rs` (86)
- `A:bin/mub_dita_seed_cover.rs` (370)
- `A:bin/mub_grand_unified_verifier.rs` (390)
- `A:bin/mub_haagerup_cover.rs` (348)
- `A:bin/mub_karlsson_volume_cover.rs` (304)
- `A:bin/mub_quadratic_lift.rs` (172)
- `A:bin/mub_szollosi_deltoid_cover.rs` (298)
- `A:bin/mub_szollosi_triad_search.rs` (200)
- `A:bin/mub_tao_confluence_verifier.rs` (297)
- `A:bin/mub_tao_cover.rs` (390)
- `A:bin/omega_mub_emit.rs` (191)
- `A:bin/omega_mub_verify_all.rs` (1036)
- `A:deep_run/mod.rs` (610)
- `A:deep_run/tests.rs` (1167)
- `A:omega_native/d10_gtfoc_cross_validation.rs` (1465)
- `A:omega_native/d10_wall_status.rs` (548)
- `A:omega_native/d6_exact_deformation_invariance_probe.rs` (776)
- `A:omega_native/d6_exact_deformation_invariance_probe_b.rs` (1010)
- `A:omega_native/d6_exact_path_b_gate_candidates.rs` (548)
- `A:omega_native/d6_exact_second_basepoint_probe.rs` (445)
- `A:omega_native/d6_sos_float_sdp.rs` (1438)
- `A:omega_native/extension.rs` (542)
- `A:omega_native/global_atlas.rs` (576)
- `A:omega_native/local_transport.rs` (498)
- `A:omega_native/mub6_atlas_c2.rs` (592)
- `A:omega_native/mub6_balanced_table_replay.rs` (1005)
- `A:omega_native/mub6_basis_extension_packet.rs` (875)
- `A:omega_native/mub6_chm_registry.rs` (645)
- `A:omega_native/mub6_collar_boundary.rs` (1121)
- `A:omega_native/mub6_collar_cover.rs` (475)
- `A:omega_native/mub6_collar_solver.rs` (261)
- `A:omega_native/mub6_continuous_chaining/anchor.rs` (1058)
- `A:omega_native/mub6_continuous_chaining/curve.rs` (617)
- `A:omega_native/mub6_continuous_chaining/mod.rs` (112)
- `A:omega_native/mub6_continuous_homotopy_solver.rs` (408)
- `A:omega_native/mub6_continuous_manifold_residue.rs` (1514)
- `A:omega_native/mub6_degree8_sdp.rs` (828)
- `A:omega_native/mub6_deltoid_cusp.rs` (694)
- `A:omega_native/mub6_deltoid_cusp_asymptotics.rs` (232)
- `A:omega_native/mub6_frame_potential.rs` (478)
- `A:omega_native/mub6_g1_variety.rs` (1060)
- `A:omega_native/mub6_gap_propagation.rs` (401)
- `A:omega_native/mub6_groebner_slice_solver.rs` (570)
- `A:omega_native/mub6_haagerup_cover.rs` (496)
- `A:omega_native/mub6_hyper_gramian.rs` (686)
- `A:omega_native/mub6_karlsson_volume_cover.rs` (1096)
- `A:omega_native/mub6_manifold_integration.rs` (660)
- `A:omega_native/mub6_matolcsi_weiner_conj2.rs` (846)
- `A:omega_native/mub6_moduli_atlas.rs` (476)
- `A:omega_native/mub6_moment_ledger.rs` (804)
- `A:omega_native/mub6_multi_chart_cocycle.rs` (384)
- `A:omega_native/mub6_nerve_chaining.rs` (757)
- `A:omega_native/mub6_normalized_triples.rs` (306)
- `A:omega_native/mub6_prompt05_campaign_checks.rs` (777)
- `A:omega_native/mub6_quadratic_lift.rs` (711)
- `A:omega_native/mub6_r1_parametric_cover.rs` (289)
- `A:omega_native/mub6_r7_positivstellensatz_solver.rs` (644)
- `A:omega_native/mub6_sporadic_chm_solver.rs` (434)
- `A:omega_native/mub6_szollosi_deltoid_cover.rs` (1201)
- `A:omega_native/mub6_szollosi_executable.rs` (1447)
- `A:omega_native/mub6_szollosi_t5_cover.rs` (1116)
- `A:omega_native/mub6_tao_confluence.rs` (296)
- `A:omega_native/mub6_tao_cover.rs` (559)
- `A:omega_native/mub6_tao_obstruction_solver.rs` (383)
- `A:omega_native/szollosi_triad_solver.rs` (764)
- `A:primitive_map.rs` (602)
- `T:bin/mub6_conj2_verifier.rs` (240)
- `T:bin/mub6_gap_solver.rs` (528)
- `T:bin/mub6_prompt05_campaign_checks.rs` (34)
- `T:bin/mub6_smale_sentry.rs` (188)
- `T:bin/mub_continuous_manifold_residue.rs` (146)
- `T:bin/mub_deep_run.rs` (26)
- `T:bin/mub_dita_seed_cover.rs` (336)
- `T:bin/mub_emit.rs` (153)
- `T:bin/mub_grand_unified_verifier.rs` (286)
- `T:bin/mub_haagerup_cover.rs` (195)
- `T:bin/mub_karlsson_volume_cover.rs` (155)
- `T:bin/mub_quadratic_lift.rs` (45)
- `T:bin/mub_szollosi_deltoid_cover.rs` (151)
- `T:bin/mub_szollosi_triad_search.rs` (50)
- `T:bin/mub_tao_confluence_verifier.rs` (117)
- `T:bin/mub_tao_cover.rs` (179)
- `T:bin/mub_verify_all.rs` (1026)
- `T:deep_run/mod.rs` (481)
- `T:deep_run/tests.rs` (1040)
- `T:native/d10_gtfoc_cross_validation.rs` (1257)
- `T:native/d10_wall_status.rs` (371)
- `T:native/d6_exact_deformation_invariance_probe.rs` (503)
- `T:native/d6_exact_deformation_invariance_probe_b.rs` (723)
- `T:native/d6_exact_path_b_gate_candidates.rs` (387)
- `T:native/d6_exact_second_basepoint_probe.rs` (294)
- `T:native/d6_sos_float_sdp.rs` (1333)
- `T:native/extension.rs` (415)
- `T:native/global_atlas.rs` (446)
- `T:native/local_transport.rs` (375)
- `T:native/mub6_atlas_c2.rs` (414)
- `T:native/mub6_balanced_table_replay.rs` (931)
- `T:native/mub6_basis_extension_packet.rs` (673)
- `T:native/mub6_chm_registry.rs` (496)
- `T:native/mub6_collar_boundary.rs` (1037)
- `T:native/mub6_collar_cover.rs` (388)
- `T:native/mub6_collar_solver.rs` (112)
- `T:native/mub6_continuous_chaining/anchor.rs` (876)
- `T:native/mub6_continuous_chaining/curve.rs` (554)
- `T:native/mub6_continuous_chaining/mod.rs` (7)
- `T:native/mub6_continuous_homotopy_solver.rs` (348)
- `T:native/mub6_continuous_manifold_residue.rs` (1241)
- `T:native/mub6_degree8_sdp.rs` (660)
- `T:native/mub6_deltoid_cusp.rs` (622)
- `T:native/mub6_deltoid_cusp_asymptotics.rs` (82)
- `T:native/mub6_frame_potential.rs` (350)
- `T:native/mub6_g1_variety.rs` (854)
- `T:native/mub6_gap_propagation.rs` (349)
- `T:native/mub6_groebner_slice_solver.rs` (408)
- `T:native/mub6_haagerup_cover.rs` (346)
- `T:native/mub6_hyper_gramian.rs` (523)
- `T:native/mub6_karlsson_volume_cover.rs` (859)
- `T:native/mub6_manifold_integration.rs` (572)
- `T:native/mub6_matolcsi_weiner_conj2.rs` (663)
- `T:native/mub6_moduli_atlas.rs` (281)
- `T:native/mub6_moment_ledger.rs` (659)
- `T:native/mub6_multi_chart_cocycle.rs` (227)
- `T:native/mub6_nerve_chaining.rs` (668)
- `T:native/mub6_normalized_triples.rs` (168)
- `T:native/mub6_prompt05_campaign_checks.rs` (817)
- `T:native/mub6_quadratic_lift.rs` (729)
- `T:native/mub6_r1_parametric_cover.rs` (154)
- `T:native/mub6_r7_positivstellensatz_solver.rs` (488)
- `T:native/mub6_sporadic_chm_solver.rs` (300)
- `T:native/mub6_szollosi_deltoid_cover.rs` (889)
- `T:native/mub6_szollosi_executable.rs` (1464)
- `T:native/mub6_szollosi_t5_cover.rs` (1036)
- `T:native/mub6_tao_confluence.rs` (176)
- `T:native/mub6_tao_cover.rs` (348)
- `T:native/mub6_tao_obstruction_solver.rs` (237)
- `T:native/szollosi_triad_solver.rs` (569)
- `T:primitive_map.rs` (473)

## Top findings

These rest on the 126 files covered completely or in part. 142 files were not read.

1. **No PORT-NOW in this slice.** Nothing read implements `code/python/src` directly. The nearest is `d6_exact_tangent_obstruction.rs` and `runtime_adapter.rs`, which call an exact L1 projection solver, a Φ₁ dual certificate and a three-way diagnostic class that match `po/dual_certifier.py`. The implementations are in other crates (`omega_solvers::solver_lp_exact_simplex`, `omega_certifiers::phi1_certifier`, `omega_policy::trichotomy`, `omega_functional::phi1`; `engine_*` in T). Whoever reviews those crates has the PORT-NOW candidates.
2. **FILLS-GAP (IMG-05): `d6_exact_curvature_cochain.rs`.** About 100 lines build an exact mutually unbiased triple in C⁶ over Q(ζ24) and check it by exact equality. IMG-05 names dimension-6 MUBs and has no artifact.
3. **FILLS-GAP (IMG-05): `mub6_f6_external_b3.rs`.** Exact search over the Fourier family at 24th-root phases; finds six further exact MU triples and records which candidates fail and where. Honest about being a finite search.
4. **FILLS-GAP (DER-179, small): `mub6_cyclotomic_enclosure.rs`.** Rational bisection enclosures of √2, √3, √6 and of real and imaginary parts of Q(ζ24) elements, validated against exact identities. With `mub6_cover.rs` and `mub6_basis_cover.rs` it gives sound per-box exclusion certificates for one fixed triple.
5. **Reusable exact linear algebra (REFERENCE):** `solve_exact` with replay in `d6_exact_lift_repair.rs`; `rank_cyc24` in `d6_exact_tangent_obstruction.rs`; LU, inverse and Krawczyk contractor in `mub6_smale_sentry.rs`; `compute_exact_rational_rank` in `mub6_flat_extension_certifier.rs`; `DualWitnessRational` in `dual_witness.rs`; `is_psd_cyc24` in `d6_exact_sos.rs`.
6. **SUSPECT: `mub6_grand_synthesis.rs` sets `no_fourth_basis: true` and `certified: true`** from hand-typed boxes, margins taken from assumed constants, and the counts C(7,3) = 35 and 7 − 3 = 4 (T lines 1016-1019).
7. **SUSPECT: `mub6_global_gluing.rs` sets `no_complete_mub6`** from a cocycle that is a coboundary by construction, a literal `dual_gap_zero = true`, and "margin > 0" on assumed margins (T lines 262-276, 673, 707-710, 773-776).
8. **SUSPECT: the T-only receipt files are literals.** `mub6_gluing_bridge_verifier.rs` returns `fourth_basis_excluded: true`; `mub6_option_b_master_assembly.rs` returns "OPTION_B_ASSEMBLY_CERTIFIED" with 52 of 52 gates; ten more return fixed "PASS" receipts. None computes anything. These exist only in the theory_of_finite_quantum_mechanics copy.
9. **SUSPECT: `mub6_rectangular_exclusion_solver.rs` (T only)** runs real interval arithmetic on equations generated from index arithmetic, tests box k against equation k only, and never evaluates 586 of its 618 equations. The T top-level `verify_mub_crate_invariants` relies on it and on a check that 1/6 equals 1/6.
10. **SUSPECT: `mub6_constants.rs`.** The gap floor and Lipschitz bound behind every "certified margin" are marked in the source as assumed, not computed.
11. **SUSPECT: `mub6_haagerup.rs`** reads its two verdict fields, `certified` and `verified`, from a fixture file (T lines 425, 515).
12. **SUSPECT: `mub6_orbit_exhaustiveness.rs`** reports `is_exhaustive` for a classifier whose last case catches everything, on 13 built-in matrices.
13. **SUSPECT: `mub6_global_cover.rs`** builds its "atlas" from typed-in volumes and a `dummy_iface_cell`, and marks patches `certified: true` on construction.
14. **Weaker than stated:** `d6_exact_obstruction_cohomology.rs` calls the count 16 − rank J ≥ 5 a "deformation-invariant lower bound on the obstruction"; `mub6_degree4_sdp.rs` says "refutation certified" for matrices its degree-6 sibling admits have no moment soundness; `mub6_dita_seed_cover.rs` states the full covers are "COMPLETE on disk" and its tests assert counts read back from stored JSON rather than recomputing.
15. **Coverage.** 142 of 268 files were not read. The unread set includes `bin/mub_verify_all.rs`, `deep_run/`, `primitive_map.rs`, `extension.rs`, `mub6_basis_extension_packet.rs`, the float SDP and dimension-10 files, and most of the named covers. This slice is not finished.
