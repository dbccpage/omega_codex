//! Statement mutations of CertificateCountermodels that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports DualWitness.GeneralCertificate, so LEAN_PATH points at the built
//! library (the library must be built before this test is run).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("lean4/ProjectionObstruction/DualWitness/CertificateCountermodels.lean", "CertificateCountermodelsMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_filled_better_gauge_value",
        "filledSystem.primalObjective (vec3 (-3) (-2) 0) = 0 ∧",
        "filledSystem.primalObjective (vec3 (-3) (-2) 0) = 1 ∧",
    ),
    (
        "M2_filled_claims_change",
        "curvatureK := vec3 1 2 3\n",
        "curvatureK := vec3 1 2 4\n",
    ),
    (
        "M3_zero_gap_unbalanced_is_cocycle",
        "    ¬ (∀ g : Fin 3 -> Int, dotProduct (vec3 1 0 0) (triangleSystem.applyM g) = 0) := by",
        "    (∀ g : Fin 3 -> Int, dotProduct (vec3 1 0 0) (triangleSystem.applyM g) = 0) := by",
    ),
    (
        "M4_integrality_claim_even",
        "  curvatureK := fun _ => 1\n  weights := fun _ => 1\n\n/-- The same system",
        "  curvatureK := fun _ => 2\n  weights := fun _ => 1\n\n/-- The same system",
    ),
    (
        "M5_integrality_bound_two",
        "theorem integrality_primal_ge_one (g : Fin 1 -> Int) : 1 ≤",
        "theorem integrality_primal_ge_one (g : Fin 1 -> Int) : 2 ≤",
    ),
    (
        "M6_doubled_defect_not_exact",
        "intSys2.primalObjective (fun _ => 1) = 0",
        "intSys2.primalObjective (fun _ => 1) = 1",
    ),
    (
        "M7_lower_bound_too_large",
        "    a + b + c ≤ (triSys a b c).primalObjective g := by",
        "    a + b + c + 1 ≤ (triSys a b c).primalObjective g := by",
    ),
    (
        "M7b_value_at_zero_drops_nonneg",
        "theorem triSys_value_at_zero (a b c : Int) (ha : 0 ≤ a) (hb",
        "theorem triSys_value_at_zero (a b c : Int) (hb",
    ),
    (
        "M8_value_at_zero_off_by_one",
        "    (triSys a b c).primalObjective triangleGammaStar = a + b + c := by\n  have h2",
        "    (triSys a b c).primalObjective triangleGammaStar = a + b + c + 1 := by\n  have h2",
    ),
    (
        "M9_coboundary_literal",
        "vec3 1 1 (-2) i = triangleCoboundary (vec3 0 1 2) i",
        "vec3 1 1 (-1) i = triangleCoboundary (vec3 0 1 2) i",
    ),
    (
        "M10_diamond_potential",
        "def diamondGammaStar : Fin 4 -> Int := vec4 0 (-3) (-3) (-2)",
        "def diamondGammaStar : Fin 4 -> Int := vec4 0 (-3) (-3) (-1)",
    ),
    (
        "M11_diamond_dual_not_circulation",
        "def diamondY : Fin 5 -> Int := vec5 1 2 2 (-1) (-1)",
        "def diamondY : Fin 5 -> Int := vec5 1 2 2 (-1) 0",
    ),
    (
        "M12_chord_value",
        "diamondSystem.primalObjective diamondChordGauge = 26 ∧",
        "diamondSystem.primalObjective diamondChordGauge = 25 ∧",
    ),
    (
        "M13_diamond_weights_unit",
        "weights := fun i => Int.natAbs (diamondClaims i)",
        "weights := fun _ => 1",
    ),
    (
        "M14_overlap_sum_literal",
        "      Int.natAbs (overlapSystem.dualObjective overlapC2) = 2 := by",
        "      Int.natAbs (overlapSystem.dualObjective overlapC2) = 3 := by",
    ),
    (
        "M15_overlap_claim_changes",
        "curvatureK := vec5 0 0 1 0 0",
        "curvatureK := vec5 0 0 2 0 0",
    ),
    (
        "M16_211_residual_annihilates",
        "((triSys 2 1 1).applyM (vec3 1 0 0)) ≠ 0",
        "((triSys 2 1 1).applyM (vec3 1 0 0)) = 0",
    ),
    (
        "M18_only_gap_witness_nonzero",
        "(∀ i : Fin 3, Int.natAbs (vec3 0 0 0 i) ≤ triangleSystem.weights i) ∧\n    (∀ g : Fin 3 -> Int, dotProduct (vec3 0 0 0)",
        "(∀ i : Fin 3, Int.natAbs (vec3 0 0 0 i) ≤ triangleSystem.weights i) ∧\n    (∀ g : Fin 3 -> Int, dotProduct (vec3 1 0 0)",
    ),
    (
        "M19_300_edge2_nonzero_residual",
        "(triSys 3 0 0).curvatureK ⟨2, by decide⟩ = 0)",
        "(triSys 3 0 0).curvatureK ⟨2, by decide⟩ = 1)",
    ),
    (
        "M20_300_value",
        "(triSys 3 0 0).primalObjective triangleGammaStar = 3 ∧",
        "(triSys 3 0 0).primalObjective triangleGammaStar = 4 ∧",
    ),
    (
        "M21_overlap_optimum_two",
        "(∀ g : Fin 4 -> Int, 1 ≤ overlapSystem.primalObjective g) ∧",
        "(∀ g : Fin 4 -> Int, 2 ≤ overlapSystem.primalObjective g) ∧",
    ),
    (
        "M22_normalised_bound_strict",
        "(Int.natAbs (overlapSystem.dualObjective overlapC2) : Int) ≤ overlapSystem.primalObjective g := by",
        "(Int.natAbs (overlapSystem.dualObjective overlapC2) : Int) < overlapSystem.primalObjective g := by",
    ),
    (
        "M23_111_optimum_four",
        "(∀ g : Fin 3 -> Int, 3 ≤ (triSys 1 1 1).primalObjective g) ∧",
        "(∀ g : Fin 3 -> Int, 4 ≤ (triSys 1 1 1).primalObjective g) ∧",
    ),
    (
        "M24_exact_claims_nonzero",
        "(triSys 1 1 (-2)).primalObjective (vec3 0 1 2) = 0",
        "(triSys 1 1 (-2)).primalObjective (vec3 0 1 2) = 1",
    ),
    (
        "M25_repair_cost",
        "(triSys 1 1 1).primalObjective (vec3 0 1 2) = 3 := by",
        "(triSys 1 1 1).primalObjective (vec3 0 1 2) = 2 := by",
    ),
    (
        "M26_needs_nonneg_flipped",
        "(triSys 1 (-1) 0).primalObjective triangleGammaStar ≠ 1 + (-1) + 0",
        "(triSys 1 (-1) 0).primalObjective triangleGammaStar = 1 + (-1) + 0",
    ),
    (
        "M17_box_fixture_unit_weights",
        "  weights := fun _ => 0\n\n/-- Fixture failing only the box",
        "  weights := fun _ => 1\n\n/-- Fixture failing only the box",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    HARNESS.assert_table_well_formed(MUTATIONS);
}

#[test]
fn original_compiles() {
    HARNESS.assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    HARNESS.assert_mutations_fail(MUTATIONS);
}
