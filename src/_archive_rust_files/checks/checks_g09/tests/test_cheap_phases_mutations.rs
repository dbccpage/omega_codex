//! Statement mutations of the cheap-phases modules (DER-9820 to DER-9824) that must fail to
//! compile.
//!
//! One or two mutations per module make a headline count or identity false: label, text to
//! replace, replacement. A mutant that still compiles means the theorem did not carry the
//! content claimed for it. The modules are known results (the Clifford group, `Sp(4, F2)`,
//! Gottesman–Knill weights, the `T` boundary, qutrit Wigner positivity) recovered from the
//! ledger's booked phases.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// module source, label, text to replace, replacement
const TABLE: &[(&str, Mutation)] = &[
    (
        "CliffordFromBookedPhases",
        (
            "M01_clifford_has_23_classes",
            "theorem clifford_card : clifford.length = 24 := by decide +kernel",
            "theorem clifford_card : clifford.length = 23 := by decide +kernel",
        ),
    ),
    (
        "CliffordFromBookedPhases",
        (
            "M02_pvp_with_the_half_turn",
            "theorem pvp_eq_zeta8_hadamard : pGate * halfStep1 * pGate = zeta8H := by decide +kernel",
            "theorem pvp_eq_zeta8_hadamard : zGate * halfStep1 * zGate = zeta8H := by decide +kernel",
        ),
    ),
    (
        "SymplecticPresentation",
        (
            "M03_sp4_has_719_elements",
            "theorem sp4_card : sp4Count = 720 := by decide +kernel",
            "theorem sp4_card : sp4Count = 719 := by decide +kernel",
        ),
    ),
    (
        "SymplecticPresentation",
        (
            "M04_controlled_sign_image_drops_a_column",
            "def symCZ : Nat := ofCols 9 6 4 8",
            "def symCZ : Nat := ofCols 9 2 4 8",
        ),
    ),
    (
        "WeightsFromTable",
        (
            "M05_two_registers_have_59_states",
            "theorem two_states_card : two_states.length = 60 := by decide +kernel",
            "theorem two_states_card : two_states.length = 59 := by decide +kernel",
        ),
    ),
    (
        "WeightsFromTable",
        (
            "M06_support_size_three_allowed_only",
            "uniform 16 v && [1, 2, 4].contains (supp v)",
            "uniform 16 v && [1, 2, 3].contains (supp v)",
        ),
    ),
    (
        "EighthTurnBoundary",
        (
            "M07_t_squared_is_the_half_turn",
            "theorem t_sq_eq_p : tG * tG = pG := by decide",
            "theorem t_sq_eq_p : tG * tG = zG8 := by decide",
        ),
    ),
    (
        "EighthTurnBoundary",
        (
            "M08_hp_in_place_of_ht",
            "  | k + 1 => powM k * mT",
            "  | k + 1 => powM k * mP",
        ),
    ),
    (
        "QutritWigner",
        (
            "M09_qutrit_has_13_states",
            "theorem qutrit_states_card : qutritStates.length = 12 := by decide +kernel",
            "theorem qutrit_states_card : qutritStates.length = 13 := by decide +kernel",
        ),
    ),
    (
        "QutritWigner",
        (
            "M10_strange_state_nonnegative",
            "wigNum strange 0 0 = (-2, 0)",
            "wigNum strange 0 0 = (2, 0)",
        ),
    ),
];

const SOURCES: [&str; 5] = [
    "fm/lean/Math/CheapPhases/CliffordFromBookedPhases.lean",
    "fm/lean/Math/CheapPhases/SymplecticPresentation.lean",
    "fm/lean/Math/CheapPhases/WeightsFromTable.lean",
    "fm/lean/Math/CheapPhases/EighthTurnBoundary.lean",
    "fm/lean/Math/CheapPhases/QutritWigner.lean",
];

fn harness(i: usize) -> Harness {
    let source = SOURCES
        .iter()
        .find(|s| s.ends_with(&format!("/{}.lean", TABLE[i].0)))
        .expect("module listed in SOURCES");
    Harness { timeout: true, ..Harness::new(source, "CheapPhasesMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 10);
    for i in 0..TABLE.len() {
        harness(i).assert_table_well_formed(&[TABLE[i].1]);
    }
}

#[test]
fn originals_compile() {
    // One compile per source module, not one per mutation row.
    let mut done: Vec<&str> = Vec::new();
    for i in 0..TABLE.len() {
        if !done.contains(&TABLE[i].0) {
            done.push(TABLE[i].0);
            harness(i).assert_original_compiles();
        }
    }
    assert_eq!(done.len(), 5);
}

#[test]
fn mutations_fail_to_compile() {
    for i in 0..TABLE.len() {
        harness(i).assert_mutations_fail_parallel(&[TABLE[i].1]);
    }
}
