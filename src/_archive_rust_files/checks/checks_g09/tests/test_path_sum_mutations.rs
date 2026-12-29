//! Statement mutations of PathSum (DER-344) that must fail to compile.
//!
//! The 14 mutations below each make a definition or a theorem statement false: label, text
//! to replace, replacement. A mutant that still compiles means the theorem did not carry the
//! content claimed for it. None removes a hypothesis by name, so none is rejected only because
//! an identifier is missing. They cover the sum laws (M01 to M03), the composition law (M04 to
//! M07), the sum over paths (M08 to M11) and the sign fixtures (M12 to M14).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/PathSum.lean", "PathSumMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M01_sum_over_a_joined_list_forgets_the_second",
        "    sum C (xs ++ ys) f = C.add (sum C xs f) (sum C ys f) := by",
        "    sum C (xs ++ ys) f = sum C xs f := by",
    ),
    (
        "M02_factor_lost_inside_the_sum",
        "    C.mul c (sum C xs f) = sum C xs (fun x => C.mul c (f x)) := by",
        "    C.mul c (sum C xs f) = sum C xs (fun x => f x) := by",
    ),
    (
        "M03_right_factor_moved_to_the_left",
        "    C.mul (sum C xs f) c = sum C xs (fun x => C.mul (f x) c) := by",
        "    C.mul (sum C xs f) c = sum C xs (fun x => C.mul c (f x)) := by",
    ),
    (
        "M04_amplitude_base_case_reversed",
        "  | 0, a, b => K a b",
        "  | 0, a, b => K b a",
    ),
    (
        "M05_composition_with_one_middle_configuration_missing",
        "    amp C K cfg (m + n + 1) a b =\n      sum C cfg (fun x => C.mul (amp C K cfg m a x) (amp C K cfg n x b)) := by",
        "    amp C K cfg (m + n) a b =\n      sum C cfg (fun x => C.mul (amp C K cfg m a x) (amp C K cfg n x b)) := by",
    ),
    (
        "M06_composition_keeps_the_first_half_only",
        "      sum C cfg (fun x => C.mul (amp C K cfg m a x) (amp C K cfg n x b)) := by",
        "      sum C cfg (fun x => amp C K cfg m a x) := by",
    ),
    (
        "M07_composition_with_the_second_half_reversed",
        "(amp C K cfg m a x) (amp C K cfg n x b)) := by",
        "(amp C K cfg m a x) (amp C K cfg n b x)) := by",
    ),
    (
        "M08_path_weight_skips_a_step",
        "  | a, _, @FinitePath.cons _ _ _ x _ _ t => C.mul (K a x) (pathWeight K t)",
        "  | _, _, @FinitePath.cons _ _ _ _ _ _ t => pathWeight K t",
    ),
    (
        "M09_no_path_with_no_middle_configuration",
        "  | 0 => [[]]",
        "  | 0 => []",
    ),
    (
        "M10_sum_over_paths_one_configuration_too_long",
        "      sum C (words cfg n) (fun w => pathWeight C K (through a w b)) := by",
        "      sum C (words cfg (n + 1)) (fun w => pathWeight C K (through a w b)) := by",
    ),
    (
        "M11_weight_is_the_phase_of_the_reversed_cost",
        "      pathPhase C.toPhaseCarrier z (fun {x y} _ => cost x y) p := by",
        "      pathPhase C.toPhaseCarrier z (fun {x y} _ => cost y x) p := by",
    ),
    (
        "M12_sign_middle_sum_is_the_direct_step",
        "      amp intAmps signK [0, 1] 1 a b = 2 * signK a b := by decide",
        "      amp intAmps signK [0, 1] 1 a b = signK a b := by decide",
    ),
    (
        "M13_single_quadratic_sign_sum_is_two",
        "    sum intAmps [0, 1] (fun y => intPhases.pow (-1) (y * y)) = 0 := by decide",
        "    sum intAmps [0, 1] (fun y => intPhases.pow (-1) (y * y)) = 2 := by decide",
    ),
    (
        "M14_linear_sign_sum_over_three_cancels",
        "    sum intAmps [0, 1] (fun y => intPhases.pow (-1) y) = 0 := by decide",
        "    sum intAmps [0, 1, 2] (fun y => intPhases.pow (-1) y) = 0 := by decide",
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
