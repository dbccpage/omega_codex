//! Statement mutations of Computation.TagColouring that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false or its proof no longer applies. A mutation that still
//! compiles means the theorem did not carry the content it claims. Gated like the other
//! real-Lean mutation tests. The module imports WitnessedDifference.SignedGraphBalance,
//! resolved through LEAN_PATH, so the library build must exist first.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness { timeout: true, ..Harness::new("lean4/Computation/TagColouring.lean", "TagColouringMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_tag_palette_one_too_many",
        "    Tagged n b es ↔ Colourable n (2 ^ b) es :=",
        "    Tagged n b es ↔ Colourable n (2 ^ b + 1) es :=",
    ),
    (
        "M2_apex_palette_off_by_one",
        "    Colourable n k es ↔ Colourable (n + 1) (k + 1) (apex n es) :=",
        "    Colourable n k es ↔ Colourable (n + 1) (k + 2) (apex n es) :=",
    ),
    (
        "M3_apex_attached_to_wrong_vertex",
        "  es ++ (List.range n).map (fun v => (n, v))",
        "  es ++ (List.range n).map (fun v => (n + 1, v))",
    ),
    (
        "M4_apex_reverse_palette_shrunk",
        "    Colourable (n + 1) (k + 1) (apex n es) → Colourable n k es := by",
        "    Colourable (n + 1) (k + 1) (apex n es) → Colourable n (k - 1) es := by",
    ),
    (
        "M5_even_closed_for_two_bits",
        "    Tagged n 1 es ↔ EvenClosed (negSign es) := by",
        "    Tagged n 2 es ↔ EvenClosed (negSign es) := by",
    ),
    (
        "M6_negSign_all_positive",
        "  es.map (fun e => { u := e.1, v := e.2, c := true })",
        "  es.map (fun e => { u := e.1, v := e.2, c := false })",
    ),
    (
        "M7_frustration_identity_shifted",
        "    frustration n (negSign es) = es.length - maxCut n es := by",
        "    frustration n (negSign es) = es.length - maxCut n es + 1 := by",
    ),
    (
        "M8_gauge_iff_one_negative",
        "    Gauge sg s ↔ negCount sg s = 0 := by",
        "    Gauge sg s ↔ negCount sg s = 1 := by",
    ),
    (
        "M9_triangle_one_bit_claimed_for_two_bits",
        "theorem tri_no_one_bit : ¬ Tagged 3 1 tri := by",
        "theorem tri_no_one_bit : ¬ Tagged 3 2 tri := by",
    ),
    (
        "M10_triangle_frustration_zero",
        "theorem tri_frustration : frustration 3 (negSign tri) = 1 := by decide",
        "theorem tri_frustration : frustration 3 (negSign tri) = 0 := by decide",
    ),
    (
        "M11_k4_maxcut_five",
        "theorem k4_maxCut : maxCut 4 k4 = 4 := by decide",
        "theorem k4_maxCut : maxCut 4 k4 = 5 := by decide",
    ),
    (
        "M12_k4_frustration_one",
        "theorem k4_frustration : frustration 4 (negSign k4) = 2 := by decide",
        "theorem k4_frustration : frustration 4 (negSign k4) = 1 := by decide",
    ),
    (
        "M13_c4_replaced_by_triangle",
        "theorem c4_one_bit : Tagged 4 1 c4 :=",
        "theorem c4_one_bit : Tagged 4 1 tri :=",
    ),
    (
        "M14_twoColB_tests_equal_ends",
        "  es.all (fun e => sw a e.1 != sw a e.2)",
        "  es.all (fun e => sw a e.1 == sw a e.2)",
    ),
    (
        "M15_gauge_link_one_positive_edge",
        "theorem tri_negSign : negSign tri = triOdd := rfl",
        "theorem tri_negSign : negSign tri = triRunning := rfl",
    ),
    (
        "M16_maxCut_ge_all_strict",
        "    ∀ s : Nat → Bool, cutSize es s ≤ maxCut n es := by",
        "    ∀ s : Nat → Bool, cutSize es s < maxCut n es := by",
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
