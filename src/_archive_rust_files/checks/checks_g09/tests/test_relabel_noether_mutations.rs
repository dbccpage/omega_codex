//! Statement mutations of RelabelNoether (DER-348) that must fail to compile.
//!
//! The 14 mutations below each make a definition or a theorem statement false: label, text
//! to replace, replacement. A mutant that still compiles means the theorem did not carry the
//! content claimed for it. None removes a hypothesis by name, so none is rejected only because
//! an identifier is missing. They cover the definitions (M01, M02), the action of a path and
//! the inverse (M03, M04), the Noether statements (M05 to M08), the quadratic fixture (M09 to
//! M12) and the countermodel (M13, M14).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness =
    Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/RelabelNoether.lean", "RelabelNoetherMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M01_charge_measured_from_the_unmoved_end",
        "(u v : V) : Int := L u (s v) - L u (t v)",
        "(u v : V) : Int := L u (s v) - L u v",
    ),
    (
        "M02_stationary_compared_with_the_unmoved_middle",
        "  twoStepCost L x0 (s x) x2 = twoStepCost L x0 (t x) x2\n",
        "  twoStepCost L x0 (s x) x2 = twoStepCost L x0 x x2\n",
    ),
    (
        "M03_action_kept_with_every_step_reversed",
        "      duration (fun {x y} (_ : Full V x y) => L x y) p :=",
        "      duration (fun {x y} (_ : Full V x y) => L y x) p :=",
    ),
    (
        "M04_inverse_applied_to_one_end_only",
        "    L (t x) (t y) = L x y := by",
        "    L (t x) y = L x y := by",
    ),
    (
        "M05_odd_variation_as_a_sum_of_charges",
        "      charge L s t x0 x - charge L s t x x2 := by",
        "      charge L s t x0 x + charge L s t x x2 := by",
    ),
    (
        "M06_stationary_iff_charge_to_the_far_end",
        "    StationaryAt L s t x0 x x2 ↔ charge L s t x0 x = charge L s t x x2 := by",
        "    StationaryAt L s t x0 x x2 ↔ charge L s t x0 x = charge L s t x0 x2 := by",
    ),
    (
        "M07_conserved_one_step_past_the_stationary_part",
        "    ∀ i, i ≤ n → charge L s t (p i) (p (i + 1)) = charge L s t (p 0) (p 1) := by",
        "    ∀ i, i ≤ n + 1 → charge L s t (p i) (p (i + 1)) = charge L s t (p 0) (p 1) := by",
    ),
    (
        "M08_involution_carries_one_unit",
        "    charge L s s u v = 0 := by",
        "    charge L s s u v = 1 := by",
    ),
    (
        "M09_quadratic_cost_with_a_sum_for_one_factor",
        "def quad (a : Int) (x y : Int) : Int := a * ((y - x) * (y - x))",
        "def quad (a : Int) (x y : Int) : Int := a * ((y - x) * (y + x))",
    ),
    (
        "M10_shift_with_the_wrong_inverse",
        "theorem shift_symmetry (a : Int) : Symmetry (quad a) (fun x => x + 1) (fun x => x - 1) where",
        "theorem shift_symmetry (a : Int) : Symmetry (quad a) (fun x => x + 1) (fun x => x - 2) where",
    ),
    (
        "M11_quadratic_charge_twice_the_step",
        "      (a * (v - u) + a * (v - u)) + (a * (v - u) + a * (v - u)) := by",
        "      (a * (v - u) + a * (v - u)) := by",
    ),
    (
        "M12_stationary_path_with_steps_reversed",
        "    ∀ i, i ≤ n → p (i + 1) - p i = p 1 - p 0 := by",
        "    ∀ i, i ≤ n → p (i + 1) - p i = p 0 - p 1 := by",
    ),
    (
        "M13_countermodel_at_a_configuration_not_stationary",
        "(fun x => x - 1) 1 5 (-1) ∧",
        "(fun x => x - 1) 1 5 (-2) ∧",
    ),
    (
        "M14_countermodel_with_equal_charges",
        "(fun x => x - 1) 1 5 ≠",
        "(fun x => x - 1) 1 5 =",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(MUTATIONS.len(), 14);
    HARNESS.assert_table_well_formed(MUTATIONS);
}

#[test]
fn original_compiles() {
    HARNESS.assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    HARNESS.assert_mutations_fail_parallel(MUTATIONS);
}
