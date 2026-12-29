//! Statement mutations on `fm/lean/BlackHoles/HappyThreeReadings.lean` (`DER-15040..15042`)
//! that must fail to compile under `OMEGA_TEST_LEAN_MUTATIONS=1`:
//! - `M01`: dropping `Y^T = -Y` phase sign on Bell contraction (`Y_0 X_1 ⊗ Y_2 X_3`)
//! - `M02`: conflating missing `Z`-probe domain (`dim E = 0, M_partner = 0`) with `S_QM = 1`
//! - `M03`: swapping `d_0_B` vs `0/1` tie asymmetry (`(0, 10, 6)` vs `(0, 10, 15)`) in witness summary
//! - `M04`: off-by-one dihedral reflection `(19 - s) % 20` claiming deficit preservation on `(17, 8)`
//! - `M05`: claiming nontrivial cohomology witness on `star_6` (`H^1(star_6; F_2) != 0`)
//! - `M06`: claiming `380` instead of `410` minimizing `(interval, mask)` pairs in baseline summary

use checks_g09::lean_mutation::{Harness, Mutation};

const TABLE: &[Mutation] = &[
    (
        "M01_y_transpose_omitted_still_matches",
        "    bellYTransposeSignOk true = true ∧\n    bellYTransposeSignOk false = false := by",
        "    bellYTransposeSignOk true = true ∧\n    bellYTransposeSignOk false = true := by",
    ),
    (
        "M02_missing_domain_conflated_with_s_qm",
        "    symplecticLossAuditRow.dimE = 0 ∧\n    symplecticLossAuditRow.dimKerF = 0 ∧\n    symplecticLossAuditRow.mPartner = 0 := by",
        "    symplecticLossAuditRow.dimE = 0 ∧\n    symplecticLossAuditRow.dimKerF = 0 ∧\n    symplecticLossAuditRow.mPartner = 1 := by",
    ),
    (
        "M03_d0_b_tie_asymmetry_swapped",
        "     s.tieMPartnerDiff, s.tieDimEDiff, s.pair0106D0B, s.pair01015D0B)) =\n      some (16, true, true, 8, 8, 0, 0, 8, 8, true, 6, true, false, false, 1, 0) := by",
        "     s.tieMPartnerDiff, s.tieDimEDiff, s.pair0106D0B, s.pair01015D0B)) =\n      some (16, true, true, 8, 8, 0, 0, 8, 8, true, 6, true, false, false, 0, 1) := by",
    ),
    (
        "M04_reflection_off_by_one_preserves_deficit",
        "    intervalEntropy sGood lGood + 1 = intervalMincut sGood lGood ∧\n    intervalEntropy sBad lBad = intervalMincut sBad lBad := by",
        "    intervalEntropy sGood lGood + 1 = intervalMincut sGood lGood ∧\n    intervalEntropy sBad lBad + 1 = intervalMincut sBad lBad := by",
    ),
    (
        "M05_star6_claims_nontrivial_cohomology",
        "    ((allBoolVecs 5).all fun z => (allBoolVecs 5).all fun w => !checkCohomologyWitness star6Complex z w) = true ∧",
        "    ((allBoolVecs 5).all fun z => (allBoolVecs 5).all fun w => !checkCohomologyWitness star6Complex z w) = false ∧",
    ),
    (
        "M06_minimizer_pair_count_380_instead_of_410",
        "    computeHappyBaselineSummary.totalPairs = 410 := by",
        "    computeHappyBaselineSummary.totalPairs = 380 := by",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new(
            "fm/lean/BlackHoles/HappyThreeReadings.lean",
            "HappyThreeReadingsMutant.lean",
        )
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 6);
    harness().assert_table_well_formed(TABLE);
}

#[test]
fn originals_compile() {
    harness().assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    harness().assert_mutations_fail(TABLE);
}
