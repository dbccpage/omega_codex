//! Statement mutations of QuadraticPathSum (DER-347) that must fail to compile.
//!
//! The 15 mutations below each make a definition or a theorem statement false: label, text
//! to replace, replacement. A mutant that still compiles means the theorem did not carry the
//! content claimed for it. None removes a hypothesis by name, so none is rejected only because
//! an identifier is missing. They cover the integer phase (M01, M02), the shift of a sum (M03,
//! M04), the general law and its two cases (M05 to M09) and the fixtures (M10 to M15).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness =
    Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/QuadraticPathSum.lean", "QuadraticPathSumMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M01_any_added_integer_is_a_full_turn",
        "    iph C z n (k + (n : Int) * t) = iph C z n k := by",
        "    iph C z n (k + t) = iph C z n k := by",
    ),
    (
        "M02_phase_of_a_product_of_exponents",
        "    iph C z n (j + k) = C.mul (iph C z n j) (iph C z n k) := by",
        "    iph C z n (j * k) = C.mul (iph C z n j) (iph C z n k) := by",
    ),
    (
        "M03_shift_by_one_loses_a_residue",
        "      sum C (List.range (n + 1)) f := by",
        "      sum C (List.range n) f := by",
    ),
    (
        "M04_sum_unchanged_under_scaling",
        "    sum C (List.range n) (fun x => g ((x : Int) + c)) =",
        "    sum C (List.range n) (fun x => g ((x : Int) * c)) =",
    ),
    (
        "M05_general_law_with_the_divisibility_off_by_a",
        "    (hv : a * ((v + v - 1) + (v + v - 1)) = (n : Int) * t) :",
        "    (hv : a * ((v + v - 1) + (v + v - 1)) = (n : Int) * t + a) :",
    ),
    (
        "M06_general_law_front_constant_one_short",
        "          (a * ((v * v + v * v - (v + v) + 1) * ((x2 - x0) * (x2 - x0)))))\n        (sum C (List.range n) (fun y =>",
        "          (a * ((v * v + v * v - (v + v)) * ((x2 - x0) * (x2 - x0)))))\n        (sum C (List.range n) (fun y =>",
    ),
    (
        "M07_odd_law_with_h_for_the_inverse_of_two",
        "(a * (((h : Int) + 1) * ((x2 - x0) * (x2 - x0)))))\n        (sum C (List.range (h + h + 1)) (fun y =>",
        "(a * ((h : Int) * ((x2 - x0) * (x2 - x0)))))\n        (sum C (List.range (h + h + 1)) (fun y =>",
    ),
    (
        "M08_two_units_front_phase_one_unit_ahead",
        "      C.mul (iph C.toPhaseCarrier z 2 (a * ((x2 - x0) * (x2 - x0))))",
        "      C.mul (iph C.toPhaseCarrier z 2 (a * ((x2 - x0) * (x2 - x0)) + 1))",
    ),
    (
        "M09_period_of_the_square_with_no_remainder",
        "      a * (y * y + y * y) + n * (a * (y + y + n) + a * (y + y + n)) := by",
        "      a * (y * y + y * y) := by",
    ),
    (
        "M10_no_shift_at_two_units_either",
        "    ¬ ∃ v t : Int, 1 * ((v + v - 1) + (v + v - 1)) = ((4 : Nat) : Int) * t := by",
        "    ¬ ∃ v t : Int, 1 * ((v + v - 1) + (v + v - 1)) = ((2 : Nat) : Int) * t := by",
    ),
    (
        "M11_four_units_middle_sum_always_zero",
        "(fun x => gauss.pow gi (sq x 0 + sq x2 x)) = (0, 4)) := by",
        "(fun x => gauss.pow gi (sq x 0 + sq x2 x)) = (0, 0)) := by",
    ),
    (
        "M12_four_units_zero_for_an_odd_difference",
        "    (∀ x2 ∈ [0, 2], sum gauss",
        "    (∀ x2 ∈ [0, 1], sum gauss",
    ),
    (
        "M13_gaussian_product_with_the_wrong_sign",
        "  mul := fun p q => (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)\n",
        "  mul := fun p q => (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)\n",
    ),
    (
        "M14_three_units_factor_is_zero",
        "      (-1, -2) := by decide",
        "      (0, 0) := by decide",
    ),
    (
        "M15_two_units_to_the_eisenstein_turn",
        "theorem ew_turn : eisenstein.pow ew (1 + 1 + 1) = eisenstein.one := by decide",
        "theorem ew_turn : eisenstein.pow ew (1 + 1) = eisenstein.one := by decide",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(MUTATIONS.len(), 15);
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
