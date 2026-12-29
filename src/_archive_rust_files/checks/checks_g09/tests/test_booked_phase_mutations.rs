//! Statement mutations of the booked-phase modules (DER-9800 to DER-9818) that must fail to
//! compile.
//!
//! One mutation per module makes its headline statement false (the last one, for the checked wrappers, says a well-formed input is refused): label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it. The modules are known results (linear rank or strength booking, slice-rank
//! lower bounds, the stabilizer/Choi equivalence test); the mutations check only that each
//! registered statement is the one its proof closes.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// module source, label, text to replace, replacement
const TABLE: &[(&str, Mutation)] = &[
    (
        "Kernel",
        (
            "M01_branch_decomposition_over_one_extra_booked_bit",
            "amp P = gsum (allVecs k) (fun s => amp (restrict k m s P)) := by",
            "amp P = gsum (allVecs (k + 1)) (fun s => amp (restrict k m s P)) := by",
        ),
    ),
    (
        "AQEval",
        (
            "M02_step_bound_without_the_extra_round",
            "theorem steps_le : ∀ (n : Nat) (A : AQ), steps n A ≤ (n + 1) * (size A + n + 1)",
            "theorem steps_le : ∀ (n : Nat) (A : AQ), steps n A ≤ n * (size A + n + 1)",
        ),
    ),
    (
        "Clifford",
        (
            "M03_clifford_amplitude_off_by_a_phase",
            "    run C (zeroState q) x = eval (compile q C).h (toAQ (compile q C) x) := by",
            "    run C (zeroState q) x = gmul (0, 1) (eval (compile q C).h (toAQ (compile q C) x)) := by",
        ),
    ),
    (
        "Compare",
        (
            "M04_booking_hits_an_index_one_past_the_prefix",
            "∃ i, i ∈ t.2 ∧ i < k := by",
            "∃ i, i ∈ t.2 ∧ i < k + 1 := by",
        ),
    ),
    (
        "AffineBook",
        (
            "M05_affine_booking_on_one_more_variable",
            "bookedEvalCQ n C = cqAmp n C := by",
            "bookedEvalCQ n C = cqAmp (n + 1) C := by",
        ),
    ),
    (
        "CCZCompiler",
        (
            "M06_one_booking_more_than_the_ccz_count",
            "(toCQ (compile q C) x).book.length = cczCount C := by",
            "(toCQ (compile q C) x).book.length = cczCount C + 1 := by",
        ),
    ),
    (
        "SupportAware",
        (
            "M07_reduction_changes_the_variable_count",
            "cqAmp n (reduce C hints) = cqAmp n C := by",
            "cqAmp (n + 1) (reduce C hints) = cqAmp n C := by",
        ),
    ),
    (
        "Round6",
        ("M08_e3_amplitude_halved", "amp e3 = (8, 0) := by decide", "amp e3 = (4, 0) := by decide"),
    ),
    (
        "LowerBound",
        (
            "M09_third_difference_divisible_by_eight",
            "(hc : fixes C.book c = true) : (4 : Int) ∣ D3 Q x a b c :=",
            "(hc : fixes C.book c = true) : (8 : Int) ∣ D3 Q x a b c :=",
        ),
    ),
    (
        "MinTwoCCZ",
        (
            "M10_two_bookings_excluded",
            "(∀ C : CQ, C.book.length ≤ 1 →",
            "(∀ C : CQ, C.book.length ≤ 2 →",
        ),
    ),
    (
        "Invariance",
        (
            "M11_invariance_without_the_invariance_hypothesis",
            "(hinv : ∀ x, Q (evalM M (evalM M' x)) % 4 = Q x % 4) (k : Nat) :",
            "(k : Nat) :",
        ),
    ),
    (
        "Equiv",
        (
            "M12_equivalence_from_one_agreeing_point",
            "equivAQ n A B = true ↔ ∀ x, x ∈ allVecs n → aterm A x = aterm B x := by",
            "equivAQ n A B = true ↔ ∃ x, x ∈ allVecs n ∧ aterm A x = aterm B x := by",
        ),
    ),
    (
        "CircEquiv",
        (
            "M13_circuit_equivalence_from_one_agreeing_amplitude",
            "∀ x, x ∈ allVecs q → run C1 (zeroState q) x = run C2 (zeroState q) x := by",
            "∃ x, x ∈ allVecs q ∧ run C1 (zeroState q) x = run C2 (zeroState q) x := by",
        ),
    ),
    (
        "Choi",
        (
            "M14_choi_inner_product_with_the_circuits_swapped",
            "(hC2 : C2.all (gateOK q) = true) : choiEval q C1 C2 = choiSum q C1 C2 := by",
            "(hC2 : C2.all (gateOK q) = true) : choiEval q C1 C2 = choiSum q C2 C1 := by",
        ),
    ),
    (
        "ProjEquiv",
        (
            "M15_cauchy_schwarz_equality_with_a_sum",
            "gn (ip L f g) = nrm L f * nrm L g ↔",
            "gn (ip L f g) = nrm L f + nrm L g ↔",
        ),
    ),
    (
        "Normalised",
        (
            "M16_normalised_scalars_ignore_the_second_circuit",
            "gn a * 2 ^ hCount C1 = gn b * 2 ^ hCount C2 := by",
            "gn a * 2 ^ hCount C1 = gn b * 2 ^ hCount C1 := by",
        ),
    ),
    (
        "ChoiCCZ",
        (
            "M17_ccz_normalised_scalars_ignore_the_second_circuit",
            "gn a * 2 ^ hCount2 C1 = gn b * 2 ^ hCount2 C2 := by",
            "gn a * 2 ^ hCount2 C1 = gn b * 2 ^ hCount2 C1 := by",
        ),
    ),
    (
        "Unitarity",
        (
            "M18_norm_scaled_by_one_extra_factor_two",
            "nsum q (CCZCompiler.run C ψ) = 2 ^ hCount2 C * nsum q ψ",
            "nsum q (CCZCompiler.run C ψ) = 2 ^ (hCount2 C + 1) * nsum q ψ",
        ),
    ),
    (
        "Checked",
        (
            "M19_checked_verdict_invalid_on_well_formed_circuits",
            "checkedEquivOne q C1 C2 = .invalid ↔ okCCZ q C1 C2 = false :=",
            "checkedEquivOne q C1 C2 = .invalid ↔ okCCZ q C1 C2 = true :=",
        ),
    ),
];

const SOURCES: [&str; 19] = [
    "fm/lean/Math/BookedPhase/Kernel.lean",
    "fm/lean/Math/BookedPhase/AQEval.lean",
    "fm/lean/Math/BookedPhase/Clifford.lean",
    "fm/lean/Math/BookedPhase/Compare.lean",
    "fm/lean/Math/BookedPhase/AffineBook.lean",
    "fm/lean/Math/BookedPhase/CCZCompiler.lean",
    "fm/lean/Math/BookedPhase/SupportAware.lean",
    "fm/lean/Math/BookedPhase/Round6.lean",
    "fm/lean/Math/BookedPhase/LowerBound.lean",
    "fm/lean/Math/BookedPhase/MinTwoCCZ.lean",
    "fm/lean/Math/BookedPhase/Invariance.lean",
    "fm/lean/Math/BookedPhase/Equiv.lean",
    "fm/lean/Math/BookedPhase/CircEquiv.lean",
    "fm/lean/Math/BookedPhase/Choi.lean",
    "fm/lean/Math/BookedPhase/ProjEquiv.lean",
    "fm/lean/Math/BookedPhase/Normalised.lean",
    "fm/lean/Math/BookedPhase/ChoiCCZ.lean",
    "fm/lean/Math/BookedPhase/Unitarity.lean",
    "fm/lean/Math/BookedPhase/Checked.lean",
];

fn harness(i: usize) -> Harness {
    assert!(SOURCES[i].ends_with(&format!("/{}.lean", TABLE[i].0)));
    Harness { timeout: true, ..Harness::new(SOURCES[i], "BookedPhaseMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 19);
    for i in 0..TABLE.len() {
        harness(i).assert_table_well_formed(&[TABLE[i].1]);
    }
}

#[test]
fn originals_compile() {
    for i in 0..TABLE.len() {
        harness(i).assert_original_compiles();
    }
}

#[test]
fn mutations_fail_to_compile() {
    for i in 0..TABLE.len() {
        harness(i).assert_mutations_fail_parallel(&[TABLE[i].1]);
    }
}
