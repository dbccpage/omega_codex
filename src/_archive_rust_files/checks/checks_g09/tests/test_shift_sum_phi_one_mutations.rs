//! Statement mutations of `WitnessedDifference.ShiftSumPhiOne` (DER-11300) that must fail to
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
        "M01_antisymmetric_without_the_factor_two",
        "    shiftSum G g = 2 * phi1 G.n (excess G) g := by",
        "    shiftSum G g = phi1 G.n (excess G) g := by",
    ),
    (
        "M02_doubled_without_the_loops",
        "    shiftSum G g = loopSum G + phi1 G.n (excess G) g +",
        "    shiftSum G g = phi1 G.n (excess G) g +",
    ),
    (
        "M03_coboundary_with_the_wrong_sign",
        "  upper n (fun x y => (H x y - (T y - T x)).natAbs)",
        "  upper n (fun x y => (H x y - (T x - T y)).natAbs)",
    ),
    (
        "M04_two_way_part_as_a_difference",
        "def twoWaySum (G : St) : Nat := upper G.n (fun x y => (excess G x y + excess G y x).natAbs)",
        "def twoWaySum (G : St) : Nat := upper G.n (fun x y => (excess G x y - excess G y x).natAbs)",
    ),
    (
        "M05_complete_graph_floor_raised",
        "theorem phi1_K3_least : (∀ T, 1 ≤ phi1 3 tri T)",
        "theorem phi1_K3_least : (∀ T, 2 ≤ phi1 3 tri T)",
    ),
    (
        "M06_path_not_repaired",
        "    phiPath (fun x => if x = 0 then 0 else 1) = 0 ∧",
        "    phiPath (fun x => if x = 0 then 0 else 1) = 1 ∧",
    ),
    (
        "M07_three_term_state_costs_only_its_terms",
        "theorem tri_cost : Cost3 triState (3 + 2 * 1) := by",
        "theorem tri_cost : Cost3 triState (3 + 2 * 0) := by",
    ),
    (
        "M08_swap_table_repaired_where_phi1_is_least",
        "    (∀ g, 2 ≤ shiftSum swapState g) ∧ shiftSum swapState (fun _ => 0) = 2 ∧",
        "    (∀ g, 2 ≤ shiftSum swapState g) ∧ shiftSum swapState (fun x => (x : Int)) = 0 ∧",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/ShiftSumPhiOne.lean", "ShiftSumPhiOneMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 8);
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
