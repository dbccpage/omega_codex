//! Statement mutations of `PhaseKernels.PlaceCostP5` (DER-11505) that must fail to compile.
//!
//! Each row makes a definition, a term or a headline statement false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_sigma_affine",
        "  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | _ => 0",
        "  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 0",
    ),
    (
        "M02_mixed_constant",
        "(W 1 ((y + 1) % 5) + 10 - W 1 y - W 0 ((y + 1) % 5) + W 0 y) % 5)\n      = [2, 4, 2, 1, 1]",
        "(W 1 ((y + 1) % 5) + 10 - W 1 y - W 0 ((y + 1) % 5) + W 0 y) % 5)\n      = [2, 2, 2, 2, 2]",
    ),
    (
        "M03_family_mixed_sign",
        "      = -2 * a := by",
        "      = 2 * a := by",
    ),
    (
        "M04_gauss_one_for_gauss_two",
        "def gaussTwoCounts : List Nat := [1, 0, 2, 2, 0]",
        "def gaussTwoCounts : List Nat := [1, 2, 0, 0, 2]",
    ),
    (
        "M05_gauss_two_flat",
        "gaussTwoCounts.all (fun n => n == gaussTwoCounts.headD 0) = false",
        "gaussTwoCounts.all (fun n => n == gaussTwoCounts.headD 0) = true",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/PhaseKernels/PlaceCostP5.lean", "PlaceCostP5Mutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 5);
    harness().assert_table_well_formed(TABLE);
}

#[test]
fn originals_compile() {
    harness().assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    harness().assert_mutations_fail_parallel(TABLE);
}
