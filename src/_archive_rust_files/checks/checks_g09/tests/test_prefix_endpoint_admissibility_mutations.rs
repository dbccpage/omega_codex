//! Statement mutations of PrefixEndpointAdmissibility that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports ComponentReports; LEAN_PATH points at the library build.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("fm/lean/Math/WitnessedDifference/PrefixEndpointAdmissibility.lean", "PrefixEndpointAdmissibilityMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_strictness_budget_two",
        "EndpointBounded 1 [0, 1, 2, 1] ∧ ¬ PrefixBounded 1 [0, 1, 2, 1]",
        "EndpointBounded 1 [0, 1, 2, 1] ∧ ¬ PrefixBounded 2 [0, 1, 2, 1]",
    ),
    (
        "M2_endpoint_implies_prefix",
        "∀ H : List Int, PrefixBounded B H → EndpointBounded B H",
        "∀ H : List Int, EndpointBounded B H → PrefixBounded B H",
    ),
    (
        "M3_breach_persists_drops_breach",
        "(H H' : List Int) (hv : ¬ PrefixBounded B H) :",
        "(H H' : List Int) :",
    ),
    (
        "M4_endpoint_breach_fixture_in_budget",
        "¬ EndpointBounded 1 [0, 2] ∧",
        "¬ EndpointBounded 1 [0, 1] ∧",
    ),
    (
        "M5_steps_bound_one_step_short",
        "≤ (xs.length : Int) * B\n",
        "≤ ((xs.length : Int) - 1) * B\n",
    ),
    (
        "M6_steps_fixture_endpoint_in_budget",
        "StepsBounded 1 [0, 1, 2] ∧ ¬ EndpointBounded 1 [0, 1, 2] ∧",
        "StepsBounded 1 [0, 1, 1] ∧ ¬ EndpointBounded 1 [0, 1, 1] ∧",
    ),
    (
        "M7_splice_budget_max",
        "EndpointBounded (B1 + B2) (x0 :: (xs ++ ys))",
        "EndpointBounded (max B1 B2) (x0 :: (xs ++ ys))",
    ),
    (
        "M8_unsigned_fixture_wrong_history",
        "unsignedReport [0, 1, 0] = [1, 1]",
        "unsignedReport [0, 1, 1] = [1, 1]",
    ),
    (
        "M9_unsigned_report_signed",
        "x, y :: ys => qabs (y - x) :: unsignedSteps y ys",
        "x, y :: ys => (y - x) :: unsignedSteps y ys",
    ),
    (
        "M10_signed_report_drops_nonneg_budget",
        "(B : Int) (hB : 0 ≤ B) :\n    FiberConstant signedReport",
        "(B : Int) :\n    FiberConstant signedReport",
    ),
    (
        "M11_coarsened_audit_checks_interior",
        "CheckpointBounded 2 [0, 1, 3, 1] [1, 3]",
        "CheckpointBounded 2 [0, 1, 3, 1] [1, 2, 3]",
    ),
    (
        "M12_checkpoint_drops_cover",
        "(hcover : ∀ i, i < H.length → i ∈ idx) (h : CheckpointBounded B H idx)",
        "(h : CheckpointBounded B H idx)",
    ),
    (
        "M13_triangle_circulation_sign",
        "TriExact h ↔ h.1 + h.2.1 = h.2.2",
        "TriExact h ↔ h.1 - h.2.1 = h.2.2",
    ),
    (
        "M14_chord_drop_keeps_chord",
        "def chordDrop (h : Int × Int × Int) : Int × Int := (h.1, h.2.1)",
        "def chordDrop (h : Int × Int × Int) : Int × Int := (h.1, h.2.2)",
    ),
    (
        "M15_regrouping_left_prefix_passes",
        "¬ CheckpointBounded 2 [0, 2, 4, 2] [1, 2, 3]",
        "¬ CheckpointBounded 2 [0, 2, 4, 2] [1, 3]",
    ),
    (
        "M16_every_prefix_uses_suffixes",
        "∀ k : Nat, EndpointBounded B (x0 :: xs.take k)",
        "∀ k : Nat, EndpointBounded B (x0 :: xs.drop k)",
    ),
    (
        "M17_telescoping_sign",
        "sumInt (signedSteps x0 xs) = endpoint (x0 :: xs) - x0\n",
        "sumInt (signedSteps x0 xs) = endpoint (x0 :: xs) + x0\n",
    ),
    (
        "M18_negative_budget_fixture_zero",
        "endpointQuery (-1) [0] = false",
        "endpointQuery 0 [0] = false",
    ),
    (
        "M19_chord_drop_section_denied",
        "¬ ∃ G : Int × Int → Int × Int × Int, ∀ h, G (chordDrop h) = h",
        "¬ ∃ G : Int × Int → Int × Int × Int, ∀ h, chordDrop (G (chordDrop h)) = chordDrop h",
    ),
    (
        "M20_checkpoint_implies_prefix",
        "(h : PrefixBounded B H) : CheckpointBounded B H idx := by",
        "(h : CheckpointBounded B H idx) : PrefixBounded B H := by",
    ),
    (
        "M21_splice_breach_budget_four",
        "¬ EndpointBounded 3 [0, 2, 4]",
        "¬ EndpointBounded 4 [0, 2, 4]",
    ),
    (
        "M22_ramp_drift_off_by_one",
        "qabs (endpoint (0 :: rampTail 1 n) - 0) = (n : Int) := by",
        "qabs (endpoint (0 :: rampTail 1 n) - 0) = (n : Int) + 1 := by",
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
