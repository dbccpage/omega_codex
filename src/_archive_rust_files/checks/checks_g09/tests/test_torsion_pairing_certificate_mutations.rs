//! Statement mutations of TorsionPairingCertificate that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports WdpBatch2; LEAN_PATH points at the library build.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("fm/lean/Math/WitnessedDifference/TorsionPairingCertificate.lean", "TorsionPairingCertificateMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_certificate_drops_boundary_condition",
        "    (hbd : ∀ e, e < c → boundary r D u e % m = 0)\n    (hpair : pairing r u g % m ≠ 0) : ¬ IsIntCoboundary r c D g := by",
        "    (hpair : pairing r u g % m ≠ 0) : ¬ IsIntCoboundary r c D g := by",
    ),
    (
        "M2_certificate_pairing_zero",
        "    (hpair : pairing r u g % m ≠ 0) : ¬ IsIntCoboundary r c D g := by",
        "    (hpair : pairing r u g % m = 0) : ¬ IsIntCoboundary r c D g := by",
    ),
    (
        "M3_repair_table_entry_flipped",
        "[1, 1, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, -1, 0, 0]",
        "[0, 1, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, -1, 0, 0]",
    ),
    (
        "M4_iff_odd_total",
        "IsIntCoboundary 10 15 rp2D g ↔ sumBelow 10 g % 2 = 0 := by",
        "IsIntCoboundary 10 15 rp2D g ↔ sumBelow 10 g % 2 = 1 := by",
    ),
    (
        "M5_allOnes_boundary_mod_four",
        "∀ e, e < 15 → boundary 10 rp2D allOnes e % 2 = 0 := by",
        "∀ e, e < 15 → boundary 10 rp2D allOnes e % 4 = 0 := by",
    ),
    (
        "M6_indicator_range_eleven",
        "∀ t0, t0 < 10 → ¬ IsIntCoboundary",
        "∀ t0, t0 < 11 → ¬ IsIntCoboundary",
    ),
    (
        "M7_single_indicator_claimed_coboundary",
        "IsIntCoboundary 10 15 rp2D (fun t => 2 * indicator 0 t) :=\n  ⟨rp2P, rp2_double_indicator_spec⟩",
        "IsIntCoboundary 10 15 rp2D (fun t => indicator 0 t) :=\n  ⟨rp2P, rp2_double_indicator_spec⟩",
    ),
    (
        "M8_exact_certificate_drops_pairing",
        "    (hpair : pairing r u g ≠ 0) : ¬ IsIntCoboundary r c D g :=",
        "    : ¬ IsIntCoboundary r c D g :=",
    ),
    (
        "M9_invariance_drops_boundary_condition",
        "(m : Int)\n    (hbd : ∀ e, e < c → boundary r D u e % m = 0) (g h : Nat → Int) :",
        "(m : Int)\n    (g h : Nat → Int) :",
    ),
    (
        "M10_transposed_certificate_drops_cocycle_condition",
        "    (hcob : ∀ t, t < r → coboundary c D f t % m = 0)\n",
        "",
    ),
    (
        "M11_boundary_uses_transposed_entry",
        "  sumBelow r (fun t => u t * D t e)",
        "  sumBelow r (fun t => u t * D e t)",
    ),
    (
        "M12_three_times_coboundary",
        "IsIntCoboundary 10 15 rp2D (fun t => 2 * g t) := by",
        "IsIntCoboundary 10 15 rp2D (fun t => 3 * g t) := by",
    ),
    (
        "M13_needs_boundary_wrong_edge",
        "boundary 10 rp2D (indicator 0) 0 % 2 ≠ 0",
        "boundary 10 rp2D (indicator 0) 2 % 2 ≠ 0",
    ),
    (
        "M14_repair_spec_sign",
        "= indicator j t - indicator 0 t := by",
        "= indicator j t + indicator 0 t := by",
    ),
    (
        "M15_sum_shifted_index",
        "  | n + 1, f => sumBelow n f + f n",
        "  | n + 1, f => sumBelow n f + f (n + 1)",
    ),
    (
        "M16_odd_total_mod_three",
        "(hodd : sumBelow 10 g % 2 ≠ 0)",
        "(hodd : sumBelow 10 g % 3 ≠ 0)",
    ),
    (
        "M17_out_of_range_indicator_nine",
        "IsIntCoboundary 10 15 rp2D (indicator 10) :=",
        "IsIntCoboundary 10 15 rp2D (indicator 9) :=",
    ),
    (
        "M18_double_indicator_value_one",
        "∀ t, t < 10 → coboundary 15 rp2D rp2P t = 2 * indicator 0 t := by",
        "∀ t, t < 10 → coboundary 15 rp2D rp2P t = indicator 0 t := by",
    ),
    (
        "M19_transposed_pairing_zero",
        "    (hpair : sumBelow c (fun e => f e * z e) % m ≠ 0) : ¬ IsIntBoundary",
        "    (hpair : sumBelow c (fun e => f e * z e) % m = 0) : ¬ IsIntBoundary",
    ),
    (
        "M20_invariance_without_modulus",
        "pairing r u (fun t => g t + coboundary c D h t) % m = pairing r u g % m := by",
        "pairing r u (fun t => g t + coboundary c D h t) = pairing r u g := by",
    ),
    (
        "M21_adjoint_off_by_one",
        "pairing r u (coboundary c D h) = sumBelow c (fun e => boundary r D u e * h e) := by",
        "pairing r u (coboundary c D h) = sumBelow c (fun e => boundary r D u e * h e) + 1 := by",
    ),
    (
        "M22_needs_pairing_odd_residue",
        "    pairing 10 allOnes (fun t => 2 * indicator 0 t) % 2 = 0 ∧",
        "    pairing 10 allOnes (fun t => 2 * indicator 0 t) % 2 = 1 ∧",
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
