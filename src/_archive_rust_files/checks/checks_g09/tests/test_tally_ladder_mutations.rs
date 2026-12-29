//! Statement mutations of `WitnessedDifference.TallyLadder` (DER-11100) that must fail to
//! compile.
//!
//! Each row makes a definition or a headline statement false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_two_run_cap_at_the_quantum_value",
        "      ↔ p*p + 4*(p*d) ≤ 3*(d*d) := by\n  constructor",
        "      ↔ 2*(p*p) ≤ d*d := by\n  constructor",
    ),
    (
        "M02_two_run_cap_atoms_tightened",
        "    Y + 4 * Z ≤ 3 * X := by",
        "    Y + 5 * Z ≤ 3 * X := by",
    ),
    (
        "M03_three_run_cap_tightened_below_one_half",
        "    p*p*p + 3*(d*d*p) ≤ 2*(d*d*d) := by",
        "    p*p*p + 3*(d*d*p) ≤ d*d*d := by",
    ),
    (
        "M04_two_run_certificate_without_the_zero_count",
        "  (if a = 0 ∧ b = 0 then 0 else 2) - k.2.2 * a * b",
        "  (if a = 0 ∧ b = 0 then 0 else 1) - k.2.2 * a * b",
    ),
    (
        "M05_majority_certificate_overweighted",
        "def K3 (k : Nat × Nat × Int) (a b : Int) : Int := 1 - 2 * k.2.2 * sgn a * sgn b",
        "def K3 (k : Nat × Nat × Int) (a b : Int) : Int := 1 - 3 * k.2.2 * sgn a * sgn b",
    ),
    (
        "M06_family_a_wrong_pair_weight",
        "  else if z ∈ orbPair then (8, -24, 0)",
        "  else if z ∈ orbPair then (8, -16, 0)",
    ),
    (
        "M07_two_run_table_wrong_zero_cell",
        "  if a = 0 ∧ b = 0 then (64, 64, 0)\n  else if a = 0 ∨ b = 0 then (32, -32, 0)",
        "  if a = 0 ∧ b = 0 then (64, 32, 0)\n  else if a = 0 ∨ b = 0 then (32, -32, 0)",
    ),
    (
        "M08_three_fifths_glues_at_three_runs",
        "theorem fixture_three_fifths_refused_at_three : ¬ ((3:Int)*3*3 + 3*(5*5*3) ≤ 2*(5*5*5)) := by",
        "theorem fixture_three_fifths_refused_at_three : ((3:Int)*3*3 + 3*(5*5*3) ≤ 2*(5*5*5)) := by",
    ),
    (
        "M09_three_run_iff_loosened",
        "      ↔ p*p*p + 3*(d*d*p) ≤ 2*(d*d*d) := by\n  constructor",
        "      ↔ p*p*p + 2*(d*d*p) ≤ 2*(d*d*d) := by\n  constructor",
    ),
    (
        "M10_low_family_wrong_weight",
        "(famLowO9, (11, -16, 10, -20))",
        "(famLowO9, (11, -16, 10, -21))",
    ),
    (
        "M11_high_family_wrong_weight",
        "(famHighO8, (16, 60, -72, 40))",
        "(famHighO8, (16, 60, -72, 41))",
    ),
    (
        "M12_all_runs_cap_at_one_over_root_three",
        "    2 * (p * p) < d * d := by",
        "    3 * (p * p) < d * d := by",
    ),
    (
        "M13_square_root_of_one_is_irrational",
        "d.natAbs ≤ m → d * d = p * p + p * p → d = 0",
        "d.natAbs ≤ m → d * d = p * p → d = 0",
    ),
    (
        "M14_all_runs_cap_at_zero_runs",
        "theorem all_runs_cap (n : Nat) (hn : 0 < n) (d p : Int)",
        "theorem all_runs_cap (n : Nat) (hn : 0 ≤ n) (d p : Int)",
    ),
    (
        "M15_cross_moment_ignores_the_sign",
        "theorem pp_ra (n : Nat) (d p s : Int) : d * PP n d p s = s * (p * RA n d p s) := by",
        "theorem pp_ra (n : Nat) (d p s : Int) : d * PP n d p s = p * RA n d p s := by",
    ),
    (
        "M16_n_run_table_off_by_scale",
        "    16 * tabN 2 d p k A B = tab2 (d*d) (p*p) (p*d) k A B := by",
        "    8 * tabN 2 d p k A B = tab2 (d*d) (p*p) (p*d) k A B := by",
    ),
    (
        "M17_two_run_iff_in_the_n_run_form_at_the_quantum_value",
        "      ↔ p*p + 4*(p*d) ≤ 3*(d*d) := by\n  have hodd",
        "      ↔ 2*(p*p) ≤ d*d := by\n  have hodd",
    ),
    (
        "M18_wrong_parity_read_as_residue_mod_three",
        "    (h : (A + n) % 2 ≠ 0 ∨ (B + n) % 2 ≠ 0) : tabN n d p k A B = 0 := by",
        "    (h : (A + n) % 3 ≠ 0 ∨ (B + n) % 3 ≠ 0) : tabN n d p k A B = 0 := by",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/TallyLadder.lean", "TallyLadderMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 18);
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
