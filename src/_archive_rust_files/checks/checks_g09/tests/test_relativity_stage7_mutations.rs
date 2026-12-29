//! Statement mutations across the four Stage 7 Lean modules (`DER-14700`, `DER-14701`,
//! `DER-14702`, `DER-14703`) that must fail to compile:
//! - `fm/lean/Math/WitnessedDifference/ConeIntervalCalibration.lean`
//! - `fm/lean/Math/WitnessedDifference/NonabelianCurvatureShadow.lean`
//! - `fm/lean/Math/WitnessedDifference/ScalarWalkStepCohomology.lean`
//! - `fm/lean/DyadicThreadTopologyPrices.lean`
//!
//! Each mutation drops a required hypothesis or alters a theorem conclusion so that the
//! mutated statement becomes false. All four unmutated modules are compiled first as
//! controls, and all twelve mutants (`3` per module) are compiled sequentially under
//! `OMEGA_TEST_LEAN_MUTATIONS=1`.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const CONE_INTERVAL_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/ConeIntervalCalibration.lean",
    "ConeIntervalCalibrationMutant.lean",
);

const NONABELIAN_SHADOW_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/NonabelianCurvatureShadow.lean",
    "NonabelianCurvatureShadowMutant.lean",
);

const SCALAR_SPINOR_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/ScalarWalkStepCohomology.lean",
    "ScalarWalkStepCohomologyMutant.lean",
);

const DYADIC_THREAD_HARNESS: Harness = Harness::new(
    "fm/lean/DyadicThreadTopologyPrices.lean",
    "DyadicThreadTopologyPricesMutant.lean",
);

const CONE_INTERVAL_MUTATIONS: &[Mutation] = &[
    (
        "M01_cic_null_keeping_linear_drops_nondeg_hyp",
        "theorem null_keeping_linear_iff (a b c d : Q) :\n    (∀ t x : Q, NullCone (lin2 a b c d t x).1 (lin2 a b c d t x).2 ↔ NullCone t x) ↔\n      (a * a ≠ b * b ∧ ((d = a ∧ c = b) ∨ (d = -a ∧ c = -b))) := by",
        "theorem null_keeping_linear_iff (a b c d : Q) :\n    (∀ t x : Q, NullCone (lin2 a b c d t x).1 (lin2 a b c d t x).2 ↔ NullCone t x) ↔\n      ((d = a ∧ c = b) ∨ (d = -a ∧ c = -b)) := by",
    ),
    (
        "M02_cic_quad11_calibrated_drops_clock_hyp",
        "theorem quad11_calibrated_eq_squaredInterval {A B C : Q}\n    (h1 : quad11 A B C 1 1 = 0) (h2 : quad11 A B C 1 (-1) = 0)\n    (hclock : quad11 A B C 1 0 = 1) (t x : Q) :\n    quad11 A B C t x = squaredInterval t x := by",
        "theorem quad11_calibrated_eq_squaredInterval {A B C : Q}\n    (h1 : quad11 A B C 1 1 = 0) (h2 : quad11 A B C 1 (-1) = 0)\n    (t x : Q) :\n    quad11 A B C t x = squaredInterval t x := by",
    ),
    (
        "M03_cic_quarticConeReadout_claims_boost_invariant",
        "    quarticConeReadout (boost (5 / 3) (4 / 3) 1 0).1 (boost (5 / 3) (4 / 3) 1 0).2 = 369 / 81 ∧\n    quarticConeReadout (boost (5 / 3) (4 / 3) 1 0).1 (boost (5 / 3) (4 / 3) 1 0).2 ≠\n      quarticConeReadout 1 0 := by",
        "    quarticConeReadout (boost (5 / 3) (4 / 3) 1 0).1 (boost (5 / 3) (4 / 3) 1 0).2 = 369 / 81 ∧\n    quarticConeReadout (boost (5 / 3) (4 / 3) 1 0).1 (boost (5 / 3) (4 / 3) 1 0).2 =\n      quarticConeReadout 1 0 := by",
    ),
];

const NONABELIAN_SHADOW_MUTATIONS: &[Mutation] = &[
    (
        "M04_ncs_abelianShadow_claims_nonzero_on_commutator",
        "theorem abelianShadow_vanishes_on_commutator {X : Type}\n    (S : AbelianIntShadow X) (K L : Bij X X) :\n    S.eval (commutatorBij K L) = 0 := by",
        "theorem abelianShadow_vanishes_on_commutator {X : Type}\n    (S : AbelianIntShadow X) (K L : Bij X X) :\n    S.eval (commutatorBij K L) = 1 := by",
    ),
    (
        "M05_ncs_z5_commutator_claims_trivial_identity",
        "    commutatorBij swap01Bij z5WitnessBij ≠ Bij.rfl' (Fin 5) ∧",
        "    commutatorBij swap01Bij z5WitnessBij = Bij.rfl' (Fin 5) ∧",
    ),
    (
        "M06_ncs_shared_end_relabel_drops_hq_nonzero_hyp",
        "theorem shared_end_relabel_cannot_trivialize_z5Witness\n    (σ : Fin 5 → Fin 5) (f h : Fin 5 → Int) (e k q : Int)\n    (hq : q % 5 ≠ 0) :",
        "theorem shared_end_relabel_cannot_trivialize_z5Witness\n    (σ : Fin 5 → Fin 5) (f h : Fin 5 → Int) (e k q : Int) :",
    ),
];

const SCALAR_SPINOR_MUTATIONS: &[Mutation] = &[
    (
        "M07_sws_detShiftGraph_compCount_claims_single_component",
        "theorem detShiftGraph_compCount (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) :\n    compCount (detShiftGraph p hp T d) = p := by",
        "theorem detShiftGraph_compCount (p : Nat) (hp : 0 < p) (T : Nat) (d : Int) :\n    compCount (detShiftGraph p hp T d) = 1 := by",
    ),
    (
        "M08_sws_spinorWalk_nontrivial_mixing_claims_zero_branch",
        "    (spinorWalk (deltaSpinor p) 1).1 ≠ gzero ∧",
        "    (spinorWalk (deltaSpinor p) 1).1 = gzero ∧",
    ),
    (
        "M09_sws_spinorDiamond_claims_zero_h1_class",
        "    classOf spinorDiamondGraph spinorDiamondChordTally ≠ zeroClass spinorDiamondGraph := by",
        "    classOf spinorDiamondGraph spinorDiamondChordTally = zeroClass spinorDiamondGraph := by",
    ),
];

const DYADIC_THREAD_MUTATIONS: &[Mutation] = &[
    (
        "M10_dtt_not_isIntegerThread_thirdThread_flipped_positive",
        "theorem not_isIntegerThread_thirdThread : ¬ IsIntegerThread thirdThread := by",
        "theorem not_isIntegerThread_thirdThread : IsIntegerThread thirdThread := by",
    ),
    (
        "M11_dtt_twoAdicContinuous_mod3_drops_continuity_hyp",
        "theorem twoAdicContinuous_mod3_trivial (χ : ModChar 3)\n    (hcont : TwoAdicContinuous χ) :\n    ∀ m : Int, (χ.val m).val = 0 := by",
        "theorem twoAdicContinuous_mod3_trivial (χ : ModChar 3) :\n    ∀ m : Int, (χ.val m).val = 0 := by",
    ),
    (
        "M12_dtt_mod3Generator_claims_twoAdicContinuous",
        "theorem not_twoAdicContinuous_mod3Generator :\n    DiscreteContinuous mod3Generator ∧\n    (mod3Generator.val 1).val = 1 ∧\n    ¬ TwoAdicContinuous mod3Generator := by",
        "theorem not_twoAdicContinuous_mod3Generator :\n    DiscreteContinuous mod3Generator ∧\n    (mod3Generator.val 1).val = 1 ∧\n    TwoAdicContinuous mod3Generator := by",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    CONE_INTERVAL_HARNESS.assert_table_well_formed(CONE_INTERVAL_MUTATIONS);
    NONABELIAN_SHADOW_HARNESS.assert_table_well_formed(NONABELIAN_SHADOW_MUTATIONS);
    SCALAR_SPINOR_HARNESS.assert_table_well_formed(SCALAR_SPINOR_MUTATIONS);
    DYADIC_THREAD_HARNESS.assert_table_well_formed(DYADIC_THREAD_MUTATIONS);
}

#[test]
fn originals_compile_and_mutations_fail_to_compile() {
    if !gate_on("originals_compile_and_mutations_fail_to_compile") {
        return;
    }
    let suites: [(&Harness, &[Mutation]); 4] = [
        (&CONE_INTERVAL_HARNESS, CONE_INTERVAL_MUTATIONS),
        (&NONABELIAN_SHADOW_HARNESS, NONABELIAN_SHADOW_MUTATIONS),
        (&SCALAR_SPINOR_HARNESS, SCALAR_SPINOR_MUTATIONS),
        (&DYADIC_THREAD_HARNESS, DYADIC_THREAD_MUTATIONS),
    ];

    let mut faults = Vec::new();
    for (harness, mutations) in suites {
        let original = harness.original();
        let control = harness.compile(&original);
        if !control.ok() {
            faults.push(format!(
                "{} does not compile (code {:?})\n{}",
                harness.source, control.code, control.out
            ));
            continue;
        }
        for (label, old, new) in mutations {
            let count = original.matches(old).count();
            if count != 1 {
                faults.push(format!(
                    "{label}: anchor occurs {count} times in {}",
                    harness.source
                ));
                continue;
            }
            if harness.compile(&original.replacen(old, new, 1)).ok() {
                faults.push(format!("{label} still compiles in {}", harness.source));
            }
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
