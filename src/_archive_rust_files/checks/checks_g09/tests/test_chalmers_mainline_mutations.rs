//! Statement mutations of the 6 Chalmers Unification mainline Lean modules
//! (`ValidTimelikeJunction`, `MetricInducedReggeHolonomy`, `ChalmersCoreBridge`,
//! `CechToHolonomyBridge`, `DyadicEncounterHandover`, `ReggeRenormalizationGate`).
//!
//! Each mutation makes a theorem statement false or drops an essential hypothesis;
//! all 12 must fail to compile when `OMEGA_TEST_LEAN_MUTATIONS=1` is set.
//! `mutation_anchors_occur_exactly_once` runs offline without Lean.

use checks_g09::lean_mutation::{Harness, Mutation};

const H_JUNCTION: Harness = Harness {
    timeout: true,
    ..Harness::new(
        "fm/lean/WitnessedDifference/ValidTimelikeJunction.lean",
        "ValidTimelikeJunctionMutant.lean",
    )
};

const H_METRIC: Harness = Harness {
    timeout: true,
    ..Harness::new(
        "fm/lean/Math/WitnessedDifference/MetricInducedReggeHolonomy.lean",
        "MetricInducedReggeHolonomyMutant.lean",
    )
};

const H_CORE: Harness = Harness {
    timeout: true,
    ..Harness::new(
        "fm/lean/WitnessedDifference/ChalmersCoreBridge.lean",
        "ChalmersCoreBridgeMutant.lean",
    )
};

const H_CECH: Harness = Harness {
    timeout: true,
    ..Harness::new(
        "fm/lean/WitnessedDifference/CechToHolonomyBridge.lean",
        "CechToHolonomyBridgeMutant.lean",
    )
};

const H_DYADIC: Harness = Harness {
    timeout: true,
    ..Harness::new(
        "fm/lean/WitnessedDifference/DyadicEncounterHandover.lean",
        "DyadicEncounterHandoverMutant.lean",
    )
};

const H_RENORM: Harness = Harness {
    timeout: true,
    ..Harness::new(
        "fm/lean/WitnessedDifference/ReggeRenormalizationGate.lean",
        "ReggeRenormalizationGateMutant.lean",
    )
};

const MUT_JUNCTION: &[Mutation] = &[
    (
        "J01_drop_tidal_plaquette_connection",
        "def piTidalD : TimelikeInterferometerPi :=\n  { piFlatD with conn := ⟨.s12, .s01, .s12, .s01⟩ }",
        "def piTidalD : TimelikeInterferometerPi :=\n  { piFlatD with conn := ⟨.e, .e, .e, .e⟩ }",
    ),
    (
        "J02_wrong_tidal_p_plus_num4",
        "closedLoopPPlusNum4 piFlatD = 4 ∧ closedLoopPPlusNum4 piFlatB = 4 ∧\n    closedLoopPPlusNum4 piTidalD = 2 := by",
        "closedLoopPPlusNum4 piFlatD = 4 ∧ closedLoopPPlusNum4 piFlatB = 4 ∧\n    closedLoopPPlusNum4 piTidalD = 4 := by",
    ),
];

const MUT_METRIC: &[Mutation] = &[
    (
        "M01_wrong_clock_calibration_p_plus",
        "    flatMisCalibratedClockLoop.recombPhase = .negOne ∧\n    inducedPPlusNum4 flatMisCalibratedClockLoop = 0 := by",
        "    flatMisCalibratedClockLoop.recombPhase = .negOne ∧\n    inducedPPlusNum4 flatMisCalibratedClockLoop = 4 := by",
    ),
    (
        "M02_wrong_flipped_orientation_consistency",
        "theorem hostile_drop_hinge_orientation_gluing :\n    curvedFlippedOrientLoop.starsConsistentB = false ∧",
        "theorem hostile_drop_hinge_orientation_gluing :\n    curvedFlippedOrientLoop.starsConsistentB = true ∧",
    ),
    (
        "M03_accept_ungluable_five_asymmetric_sectors",
        "theorem ungluable_five_asymmetric_sectors_rejected :\n    sectorsMetricCompatibleB ungluableFiveAsymSectors = false ∧",
        "theorem ungluable_five_asymmetric_sectors_rejected :\n    sectorsMetricCompatibleB ungluableFiveAsymSectors = true ∧",
    ),
];

const MUT_CORE: &[Mutation] = &[
    (
        "C01_wrong_s3_commutator_identity",
        "    commS3 .s01 .s12 = .c021 ∧\n    commS3 .s01 .s12 ≠ .e ∧",
        "    commS3 .s01 .s12 = .e ∧\n    commS3 .s01 .s12 ≠ .e ∧",
    ),
    (
        "C02_drop_dark_copy_obstruction",
        "theorem chalmers_core_bridge_obstruction_witness :\n    ¬ FactorsThrough coreObstructionT coreObstructionReadout ∧",
        "theorem chalmers_core_bridge_obstruction_witness :\n    FactorsThrough coreObstructionT coreObstructionReadout ∧",
    ),
];

const MUT_CECH: &[Mutation] = &[
    (
        "H01_corrupt_ch07_l1_constant_term",
        "theorem ch07_19_sector_triangle_bounds :\n    ch07SectorTableScaled64.length = 19 ∧\n    ch07TotalWeight64 = 64 ∧\n    ch07TotalL1Scaled64 = ⟨16, 48⟩ ∧",
        "theorem ch07_19_sector_triangle_bounds :\n    ch07SectorTableScaled64.length = 19 ∧\n    ch07TotalWeight64 = 64 ∧\n    ch07TotalL1Scaled64 = ⟨0, 48⟩ ∧",
    ),
    (
        "H02_wrong_gr_holonomy_tidal_p_plus",
        "theorem hostile_drop_grHolonomyTerms_collapses_tidal_detector :\n    projectGR { fullShadowTerms with grHolonomyTerms := false } piStarFlat =\n      projectGR { fullShadowTerms with grHolonomyTerms := false } piStarTidal ∧\n    piStarFlat.closedLoopPPlusNum4 = 4 ∧\n    piStarTidal.closedLoopPPlusNum4 = 2 :=",
        "theorem hostile_drop_grHolonomyTerms_collapses_tidal_detector :\n    projectGR { fullShadowTerms with grHolonomyTerms := false } piStarFlat =\n      projectGR { fullShadowTerms with grHolonomyTerms := false } piStarTidal ∧\n    piStarFlat.closedLoopPPlusNum4 = 4 ∧\n    piStarTidal.closedLoopPPlusNum4 = 4 :=",
    ),
];

const MUT_DYADIC: &[Mutation] = &[
    (
        "D01_claim_sealed_recovers_dark_stalk",
        "    (∀ st eA eB,\n      q_sealed S_A S_B P (withDark st eA eB) =\n        q_sealed S_A S_B P (withDark st false false)) ∧\n    (¬ ∃ dec : SealedHandoverView → Bool × Bool,\n      ∀ st, dec (q_sealed S_A S_B P st) = O_stalk st) := by",
        "    (∀ st eA eB,\n      q_sealed S_A S_B P (withDark st eA eB) =\n        q_sealed S_A S_B P (withDark st false false)) ∧\n    (∃ dec : SealedHandoverView → Bool × Bool,\n      ∀ st, dec (q_sealed S_A S_B P st) = O_stalk st) := by",
    ),
    (
        "D02_equate_dark_twin_stalk",
        "theorem hostile_drop_verdict_certificate_dark_twin :\n    q_sealed canonicalSheet canonicalSheet coinTable (dyadicTrialState ⟨0, by decide⟩ false true) =\n      q_sealed canonicalSheet canonicalSheet coinTable (dyadicTrialState ⟨0, by decide⟩ true true) ∧\n    O_coord canonicalSheet canonicalSheet (dyadicTrialState ⟨0, by decide⟩ false true) =\n      O_coord canonicalSheet canonicalSheet (dyadicTrialState ⟨0, by decide⟩ true true) ∧\n    O_stalk (dyadicTrialState ⟨0, by decide⟩ false true) ≠\n      O_stalk (dyadicTrialState ⟨0, by decide⟩ true true) := by",
        "theorem hostile_drop_verdict_certificate_dark_twin :\n    q_sealed canonicalSheet canonicalSheet coinTable (dyadicTrialState ⟨0, by decide⟩ false true) =\n      q_sealed canonicalSheet canonicalSheet coinTable (dyadicTrialState ⟨0, by decide⟩ true true) ∧\n    O_coord canonicalSheet canonicalSheet (dyadicTrialState ⟨0, by decide⟩ false true) =\n      O_coord canonicalSheet canonicalSheet (dyadicTrialState ⟨0, by decide⟩ true true) ∧\n    O_stalk (dyadicTrialState ⟨0, by decide⟩ false true) =\n      O_stalk (dyadicTrialState ⟨0, by decide⟩ true true) := by",
    ),
];

const MUT_RENORM: &[Mutation] = &[
    (
        "R01_claim_regge_area_factors_through_cut",
        "theorem hostile_drop_triSqLinks_and_f02_shadow_gate (nBox : Nat) :\n    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.totalAreaSq ∧",
        "theorem hostile_drop_triSqLinks_and_f02_shadow_gate (nBox : Nat) :\n    FactorsThrough reggeToCutTranslation ReggeSqLinkPres.totalAreaSq ∧",
    ),
    (
        "R02_wrong_volume_denominator_scaling",
        "    0 < sqAreaSubdivisionDefect (1 / 2) 4 ∧\n    8 * volumeDenominator nBox = volumeDenominator (nBox + 1) ∧",
        "    0 < sqAreaSubdivisionDefect (1 / 2) 4 ∧\n    4 * volumeDenominator nBox = volumeDenominator (nBox + 1) ∧",
    ),
];

fn harness_tables() -> [(&'static Harness, &'static [Mutation]); 6] {
    [
        (&H_JUNCTION, MUT_JUNCTION),
        (&H_METRIC, MUT_METRIC),
        (&H_CORE, MUT_CORE),
        (&H_CECH, MUT_CECH),
        (&H_DYADIC, MUT_DYADIC),
        (&H_RENORM, MUT_RENORM),
    ]
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    let tables = harness_tables();
    let total: usize = tables.iter().map(|(_, m)| m.len()).sum();
    assert_eq!(total, 13);
    for (h, m) in tables {
        h.assert_table_well_formed(m);
    }
}

#[test]
fn original_compiles() {
    for (h, _) in harness_tables() {
        h.assert_original_compiles();
    }
}

#[test]
fn mutations_fail_to_compile() {
    for (h, m) in harness_tables() {
        h.assert_mutations_fail_parallel(m);
    }
}
