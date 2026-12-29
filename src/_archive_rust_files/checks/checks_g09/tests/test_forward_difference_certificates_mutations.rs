//! Statement mutations of ForwardDifferenceCertificates that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports FiniteHermitianization; LEAN_PATH points at the library build.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("fm/lean/Math/WitnessedDifference/ForwardDifferenceCertificates.lean", "ForwardDifferenceCertificatesMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_third_rate_constant_halved",
        "1 / 3 - (2 / 3) / natQ n ≤ (natQ n + 2) / (3 * natQ n) ∧\n    (natQ n + 2) / (3 * natQ n) ≤ 1 / 3 + (2 / 3) / natQ n := by",
        "1 / 3 - (2 / 3) / natQ n ≤ (natQ n + 2) / (3 * natQ n) ∧\n    (natQ n + 2) / (3 * natQ n) ≤ 1 / 3 + (1 / 3) / natQ n := by",
    ),
    (
        "M2_third_rate_wrong_limit",
        "1 / 3 - (2 / 3) / natQ n ≤ (natQ n + 2) / (3 * natQ n) ∧\n    (natQ n + 2) / (3 * natQ n) ≤ 1 / 3 + (2 / 3) / natQ n := by",
        "1 / 2 - (2 / 3) / natQ n ≤ (natQ n + 2) / (3 * natQ n) ∧\n    (natQ n + 2) / (3 * natQ n) ≤ 1 / 2 + (2 / 3) / natQ n := by",
    ),
    (
        "M3_third_rate_from_zero",
        "theorem third_rate : ∀ n, 1 ≤ n →",
        "theorem third_rate : ∀ n, 0 ≤ n →",
    ),
    (
        "M4_eval_diff_step_two",
        "theorem eval_diff (p : Poly) (x : Q) : eval (diff p) x = eval p (x + 1) - eval p x := by",
        "theorem eval_diff (p : Poly) (x : Q) : eval (diff p) x = eval p (x + 2) - eval p x := by",
    ),
    (
        "M5_nonneg_from_drops_constant_check",
        "(p : Poly), constAfter d p = true →\n    startsNonneg",
        "(p : Poly),\n    startsNonneg",
    ),
    (
        "M6_rated_limit_drops_positive_start",
        "(n0 dD dU dW : Nat) (hn0 : 0 < n0)",
        "(n0 dD dU dW : Nat)",
    ),
    (
        "M7_strict_start_made_weak",
        "decide (0 < eval p (natQ n0)) && startsNonneg n0 d (diff p)",
        "decide (0 ≤ eval p (natQ n0)) && startsNonneg n0 d (diff p)",
    ),
    (
        "M8_halving_without_reciprocal",
        "∀ k, k0 ≤ k → 0 ≤ c - eval g (natQ (2 ^ k))⁻¹ ∧ 0 ≤ c + eval g (natQ (2 ^ k))⁻¹ := by",
        "∀ k, k0 ≤ k → 0 ≤ c - eval g (natQ (2 ^ k)) ∧ 0 ≤ c + eval g (natQ (2 ^ k)) := by",
    ),
    (
        "M9_halving_identity_from_depth_zero",
        "theorem halving_identity : ∀ k, 1 ≤ k →",
        "theorem halving_identity : ∀ k, 0 ≤ k →",
    ),
    (
        "M10_reverse_power_off_by_one",
        "∀ p : Poly, eval p.reverse x * x = qpow x p.length * eval p x⁻¹",
        "∀ p : Poly, eval p.reverse x * x = qpow x (p.length + 1) * eval p x⁻¹",
    ),
    (
        "M11_lt_trans_reversed",
        "(hab : a < b) (hbc : b < c) : a < c := by",
        "(hab : a < b) (hbc : b < c) : c < a := by",
    ),
    (
        "M12_needs_const_fixture_flipped",
        "startsNonneg 0 0 [1, -1] = true ∧ constAfter 0 [1, -1] = false ∧\n      ¬ (0 ≤ eval [1, -1] (natQ 2))",
        "startsNonneg 0 0 [1, -1] = true ∧ constAfter 0 [1, -1] = false ∧\n      ¬ (0 ≤ eval [1, -1] (natQ 1))",
    ),
    (
        "M13_sharpness_fixture_with_true_constant",
        "¬ ((natQ 1 + 2) / (3 * natQ 1) ≤ 1 / 3 + (1 / 3) / natQ 1)",
        "¬ ((natQ 1 + 2) / (3 * natQ 1) ≤ 1 / 3 + (2 / 3) / natQ 1)",
    ),
    (
        "M14_eval_reverse_drops_nonzero",
        "theorem eval_reverse {x : Q} (hx : x ≠ 0) (c : Q)",
        "theorem eval_reverse {x : Q} (c : Q)",
    ),
    (
        "M15_qpow_pos_drops_positivity",
        "theorem qpow_pos {x : Q} (hx : 0 < x) : ∀ n : Nat, 0 < qpow x n",
        "theorem qpow_pos {x : Q} : ∀ n : Nat, 0 < qpow x n",
    ),
    (
        "M16_rated_limit_drops_positive_den",
        "(hDs : startsPositive n0 dD D = true)\n",
        "",
    ),
    (
        "M17_lt_irrefl_negated",
        "theorem lt_irrefl (a : Q) : ¬ a < a := by",
        "theorem lt_irrefl (a : Q) : a ≤ a → a < a := by",
    ),
    (
        "M18_rated_limit_upper_shifted_index",
        "      eval P (natQ n) / eval D (natQ n) ≤ L + C / natQ n := by",
        "      eval P (natQ n) / eval D (natQ n) ≤ L + C / (natQ n + 1) := by",
    ),
    (
        "M19_eval_rateUpper_sign_flipped",
        "eval (rateUpper P D L C) x = L * (x * eval D x) + (C * eval D x + -(x * eval P x)) := by",
        "eval (rateUpper P D L C) x = L * (x * eval D x) + (C * eval D x + x * eval P x) := by",
    ),
    (
        "M20_nonneg_step_strict_conclusion",
        "(hs : ∀ n, n0 ≤ n → 0 ≤ f (n + 1) - f n) : ∀ n, n0 ≤ n → 0 ≤ f n := by",
        "(hs : ∀ n, n0 ≤ n → 0 ≤ f (n + 1) - f n) : ∀ n, n0 ≤ n → 0 < f n := by",
    ),
    (
        "M21_positive_den_countermodel_unnegated",
        "      ¬ (0 - (-1) / natQ 1 ≤ eval [0] (natQ 1) / eval [-1] (natQ 1)) :=",
        "      (0 - (-1) / natQ 1 ≤ eval [0] (natQ 1) / eval [-1] (natQ 1)) :=",
    ),
    (
        "M22_least_constant_raised",
        "(h : ∀ n, 1 ≤ n → (natQ n + 2) / (3 * natQ n) ≤ 1 / 3 + C / natQ n) : 2 / 3 ≤ C := by",
        "(h : ∀ n, 1 ≤ n → (natQ n + 2) / (3 * natQ n) ≤ 1 / 3 + C / natQ n) : 1 ≤ C := by",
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
