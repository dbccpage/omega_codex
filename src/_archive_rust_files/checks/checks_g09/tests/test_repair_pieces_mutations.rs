//! Statement mutations of `WitnessedDifference.RepairPieces` (DER-11030) that must fail to
//! compile.
//!
//! Each row makes a definition, a headline statement or a fixture count false: label, text to
//! replace, replacement. A mutant that still compiles means the theorem did not carry the
//! content claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_three_to_the_k_sign_lists",
        "theorem signs_length (k : Nat) : (signs k).length = 2 ^ k := by",
        "theorem signs_length (k : Nat) : (signs k).length = 3 ^ k := by",
    ),
    (
        "M02_every_piece_is_strictly_below_the_sum",
        "theorem dot_le_sumAbs : ∀ (s h : List Int), IsSign s → dot s h ≤ sumAbs h",
        "theorem dot_le_sumAbs : ∀ (s h : List Int), IsSign s → dot s h < sumAbs h",
    ),
    (
        "M03_the_other_pieces_only_weakly_below",
        "    dot s s = k ∧ ∀ t, t ∈ signs k → t ≠ s → dot t s < dot s s := by",
        "    dot s s = k ∧ ∀ t, t ∈ signs k → dot t s < dot s s := by",
    ),
    (
        "M04_sign_lists_may_hold_zero",
        "  | x :: xs => (x = 1 ∨ x = -1) ∧ IsSign xs",
        "  | x :: xs => (x = 1 ∨ x = -1 ∨ x = 0) ∧ IsSign xs",
    ),
    (
        "M05_k4_has_sixteen_pieces",
        "theorem k4_pieces : (pieces 4 k4Edges k4Cycles).length = 14 := by decide",
        "theorem k4_pieces : (pieces 4 k4Edges k4Cycles).length = 16 := by decide",
    ),
    (
        "M06_no_cycle_is_excluded_from_the_zero_edges",
        "def diamondCycles : List (List Nat) := [[0, 1, 2], [0, 3, 4], [1, 2, 3, 4]]",
        "def diamondCycles : List (List Nat) := []",
    ),
    (
        // Reversing an edge does not change a count, so the labels are mutated instead.
        "M07_label_two_in_place_of_zero",
        "  | k + 1 => (tern k).map (fun s => -1 :: s) ++ (tern k).map (fun s => 0 :: s) ++",
        "  | k + 1 => (tern k).map (fun s => -1 :: s) ++ (tern k).map (fun s => 2 :: s) ++",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("fm/lean/Math/WitnessedDifference/RepairPieces.lean", "RepairPiecesMutant.lean")
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 7);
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
