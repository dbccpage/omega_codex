//! Statement mutations of ObserverCoverage that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports nothing beyond Lean core, so the mutants compile with plain
//! `lean` and no library build is needed first.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("fm/lean/Math/WitnessedDifference/ObserverCoverage.lean", "ObserverCoverageMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_adequacy_dropped",
        "    (hadeq : JointlyAdequate b m) (hadm : BundleAdmissible b c c') :\n    ∀ k, k < m → ∀ v, c'[k]? = some v →\n      ∃ o, o ∈ b ∧ ∃ w, o.weights[k]? = some w ∧ 0 < w ∧",
        "    (hadm : BundleAdmissible b c c') :\n    ∀ k, k < m → ∀ v, c'[k]? = some v →\n      ∃ o, o ∈ b ∧ ∃ w, o.weights[k]? = some w ∧ 0 < w ∧",
    ),
    (
        "M2_weight_positivity_dropped",
        "  ∀ k, k < m → ∃ o, o ∈ b ∧ ∃ w, o.weights[k]? = some w ∧ 0 < w",
        "  ∀ k, k < m → ∃ o, o ∈ b ∧ ∃ w, o.weights[k]? = some w",
    ),
    (
        "M3_adequate_third_tol_five",
        "def O3 : Observer := ⟨[0, 0, 1], 0⟩",
        "def O3 : Observer := ⟨[0, 0, 1], 5⟩",
    ),
    (
        "M4_unit_bound_strict",
        "      ∃ o, o ∈ b ∧ v.natAbs ≤ wnorm o.weights c + o.tol := by",
        "      ∃ o, o ∈ b ∧ v.natAbs < wnorm o.weights c + o.tol := by",
    ),
    (
        "M5_blind_bundle_gains_observer",
        "def blindBundle : Bundle := [O1, O2]",
        "def blindBundle : Bundle := [O1, O2, O3]",
    ),
    (
        "M6_blind_source_changed",
        "BundleAdmissible blindBundle [1, 1, 0] [0, 0, (K : Int)]",
        "BundleAdmissible blindBundle [1, 1, 0] [2, 0, (K : Int)]",
    ),
    (
        "M7_adequate_rejects_K_zero",
        "(K : Nat) (hK : 1 ≤ K) :",
        "(K : Nat) :",
    ),
    (
        "M8_third_observer_weight_zero",
        "def O3 : Observer := ⟨[0, 0, 1], 0⟩",
        "def O3 : Observer := ⟨[0, 0, 0], 0⟩",
    ),
    (
        "M9_max_bound_strict",
        "    (hc : worstPhi b c' ≤ M) (ho : o ∈ b) : wnorm o.weights c' ≤ M :=",
        "    (hc : worstPhi b c' ≤ M) (ho : o ∈ b) : wnorm o.weights c' < M :=",
    ),
    (
        "M10_worst_is_min",
        "  | o :: os, c => max (wnorm o.weights c) (worstPhi os c)",
        "  | o :: os, c => min (wnorm o.weights c) (worstPhi os c)",
    ),
    (
        "M11_empty_adequate_at_zero_dropped",
        "theorem empty_not_jointly_adequate (m : Nat) (hm : 0 < m) :",
        "theorem empty_not_jointly_adequate (m : Nat) :",
    ),
    (
        "M12_coboundary_wrong_sign",
        "def d0 (p : Int × Int) : Int := p.2 - p.1",
        "def d0 (p : Int × Int) : Int := p.1 - p.2",
    ),
    (
        "M13_raw_reject_needs_positive",
        "(t : Int) (ht : 1 ≤ t) :\n    ¬ BundleAdmissible [rawObs]",
        "(t : Int) (ht : 0 ≤ t) :\n    ¬ BundleAdmissible [rawObs]",
    ),
    (
        "M14_truncation_literal",
        "wnorm [1, 5] [3] = 3",
        "wnorm [1, 5] [3] = 8",
    ),
    (
        "M16_weight_tie_shifted",
        "      ∃ o, o ∈ b ∧ ∃ w, o.weights[k]? = some w ∧ 0 < w ∧",
        "      ∃ o, o ∈ b ∧ ∃ w, o.weights[k]? = some (w + 1) ∧ 0 < w ∧",
    ),
    (
        "M17_blind_bound_fails_K1",
        "(K : Nat) (hK : 2 ≤ K) :",
        "(K : Nat) (hK : 1 ≤ K) :",
    ),
    (
        "M15_excess_direction",
        "(hex : wnorm o.weights c + o.tol < w * v.natAbs)",
        "(hex : wnorm o.weights c + o.tol ≤ w * v.natAbs)",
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
