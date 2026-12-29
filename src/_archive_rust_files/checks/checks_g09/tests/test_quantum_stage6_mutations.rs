//! Statement mutations across the four Stage 6 Lean modules (`DER-14600`, `DER-14601`,
//! `DER-14602`, `DER-14603`) that must fail to compile:
//! - `fm/lean/Math/WitnessedDifference/InnerSeparabilityCountermodel.lean`
//! - `fm/lean/Math/WitnessedDifference/BornReadoutCharacterization.lean`
//! - `fm/lean/Math/WitnessedDifference/QuadraticPathHolonomy.lean`
//! - `fm/lean/Math/WitnessedDifference/ClassicalZeroClassRetract.lean`
//!
//! Each mutation drops a required hypothesis or alters a theorem conclusion so that the
//! mutated statement becomes false. All four unmutated modules are compiled first as
//! controls, and all twelve mutants (`3` per module) are compiled sequentially under
//! `OMEGA_TEST_LEAN_MUTATIONS=1`.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const INNER_SEP_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/InnerSeparabilityCountermodel.lean",
    "InnerSeparabilityCountermodelMutant.lean",
);

const BORN_CHAR_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/BornReadoutCharacterization.lean",
    "BornReadoutCharacterizationMutant.lean",
);

const QUAD_HOLONOMY_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/QuadraticPathHolonomy.lean",
    "QuadraticPathHolonomyMutant.lean",
);

const CLASSICAL_RETRACT_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/ClassicalZeroClassRetract.lean",
    "ClassicalZeroClassRetractMutant.lean",
);

const INNER_SEP_MUTATIONS: &[Mutation] = &[
    (
        "M01_isc_not_split_qCoupled_flipped_positive",
        "theorem not_split_qCoupled : ¬ Split qCoupled := by",
        "theorem not_split_qCoupled : Split qCoupled := by",
    ),
    (
        "M02_isc_countOnce_incompatible_drops_hidem_hyp",
        "theorem countOnce_incompatible_with_mixLaw (q : P → Int)\n    (hidem : ∀ z : P, q (padd z z) = q z) (hm : MixLaw q 2 1) :\n    ∀ z : P, q z = 0 := by",
        "theorem countOnce_incompatible_with_mixLaw (q : P → Int)\n    (hm : MixLaw q 2 1) :\n    ∀ z : P, q z = 0 := by",
    ),
    (
        "M03_isc_not_l1Pair_reciprocity_flipped_positive",
        "theorem not_l1Pair_reciprocity : ¬ l1PairComparison.Reciprocity := by",
        "theorem not_l1Pair_reciprocity : l1PairComparison.Reciprocity := by",
    ),
];

const BORN_CHAR_MUTATIONS: &[Mutation] = &[
    (
        "M04_brc_born_slot_characterization_drops_split_pillar",
        "theorem born_slot_characterization_iff (q : P → Int) :\n    (q (0, 0) = 0 ∧ (∀ z : P, 0 ≤ q z) ∧ Split q ∧ MixLaw q 2 1 ∧ CoprimeCount q) ↔\n      (∀ z : P, q z = UnitCalibration.E z) := by",
        "theorem born_slot_characterization_iff (q : P → Int) :\n    (q (0, 0) = 0 ∧ (∀ z : P, 0 ≤ q z) ∧ MixLaw q 2 1 ∧ CoprimeCount q) ↔\n      (∀ z : P, q z = UnitCalibration.E z) := by",
    ),
    (
        "M05_brc_born_readout_characterization_drops_coprime_pillar",
        "theorem born_readout_characterization_iff (q : P → Int) :\n    (q (0, 0) = 0 ∧ (∀ z : P, 0 ≤ q z) ∧ Split q ∧ MixLaw q 2 1 ∧ CoprimeCount q) ↔\n      (∀ (n : Nat) (ψ : Fin n → GaussInt),\n        slotReadout n q ψ = bornTrace (pureDensity ψ)) := by",
        "theorem born_readout_characterization_iff (q : P → Int) :\n    (q (0, 0) = 0 ∧ (∀ z : P, 0 ≤ q z) ∧ Split q ∧ MixLaw q 2 1) ↔\n      (∀ (n : Nat) (ψ : Fin n → GaussInt),\n        slotReadout n q ψ = bornTrace (pureDensity ψ)) := by",
    ),
    (
        "M06_brc_quadRe_allOnes_claims_cexp_equal",
        "    quadRe (pureDensity twoSlotPlus) (allOnes 2) = 4 ∧\n    quadRe (cexp (pureDensity twoSlotPlus)) (allOnes 2) = 2 ∧",
        "    quadRe (pureDensity twoSlotPlus) (allOnes 2) = 4 ∧\n    quadRe (cexp (pureDensity twoSlotPlus)) (allOnes 2) = 4 ∧",
    ),
];

const QUAD_HOLONOMY_MUTATIONS: &[Mutation] = &[
    (
        "M07_qph_walkPhase_exact_indep_drops_zeroClass_hyp",
        "theorem walkPhase_exact_indep {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)\n    (G : WalkHolonomy.Graph V E) (hcls : classOf G G.w = zeroClass G)\n    {u v : Fin V} (γ1 γ2 : WalkHolonomy.Walk G u v) :\n    walkPhase C z turnLen G γ1 = walkPhase C z turnLen G γ2 := by",
        "theorem walkPhase_exact_indep {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)\n    (G : WalkHolonomy.Graph V E)\n    {u v : Fin V} (γ1 γ2 : WalkHolonomy.Walk G u v) :\n    walkPhase C z turnLen G γ1 = walkPhase C z turnLen G γ2 := by",
    ),
    (
        "M08_qph_quadDiamond_h1_nonzero_drops_ha_hyp",
        "theorem quadDiamond_h1_nonzero (a : Int) (ha : a ≠ 0) :\n    classOf (quadDiamondGraph a) (quadDiamondGraph a).w ≠ zeroClass (quadDiamondGraph a) := by",
        "theorem quadDiamond_h1_nonzero (a : Int) :\n    classOf (quadDiamondGraph a) (quadDiamondGraph a).w ≠ zeroClass (quadDiamondGraph a) := by",
    ),
    (
        "M09_qph_quadMiddleGraph_sum_drops_shift_hyp",
        "theorem quadMiddleGraph_sum_eq_quadratic_middle_sum_general {A : Type g}\n    (C : AmpCarrier A) (z : A) (m : Nat) (pos : 0 < m)\n    (turn : C.pow z m = C.one) (a x0 x2 v t : Int)\n    (hv : a * ((v + v - 1) + (v + v - 1)) = (m : Int) * t) :",
        "theorem quadMiddleGraph_sum_eq_quadratic_middle_sum_general {A : Type g}\n    (C : AmpCarrier A) (z : A) (m : Nat) (pos : 0 < m)\n    (turn : C.pow z m = C.one) (a x0 x2 v t : Int) :",
    ),
];

const CLASSICAL_RETRACT_MUTATIONS: &[Mutation] = &[
    (
        "M10_czr_retractTarget_eq_self_claims_all_targets_fixed",
        "theorem retractTarget_eq_self_iff_class_zero {sys : Z2CochainSystem} (R : ClassicalRetraction sys)\n    (t : Fin sys.numCtxs → Bool) :\n    R.retractTarget t = t ↔ classZ2 sys t = zeroClassZ2 sys := by",
        "theorem retractTarget_eq_self_iff_class_zero {sys : Z2CochainSystem} (R : ClassicalRetraction sys)\n    (t : Fin sys.numCtxs → Bool) :\n    R.retractTarget t = t ↔ True := by",
    ),
    (
        "M11_czr_classZ2_contextualDefect_collapses_to_zeroClass",
        "theorem classZ2_contextualDefect_eq {sys : Z2CochainSystem} (R : ClassicalRetraction sys)\n    (t : Fin sys.numCtxs → Bool) :\n    classZ2 sys (R.contextualDefect t) = classZ2 sys t := by",
        "theorem classZ2_contextualDefect_eq {sys : Z2CochainSystem} (R : ClassicalRetraction sys)\n    (t : Fin sys.numCtxs → Bool) :\n    classZ2 sys (R.contextualDefect t) = zeroClassZ2 sys := by",
    ),
    (
        "M12_czr_mpRetraction_claims_zero_defect_on_mpTarget",
        "theorem mpRetraction_defect_and_control :\n    (∀ j : Fin 6, mpRetraction.contextualDefect mpTarget j = (j.val == 5)) ∧",
        "theorem mpRetraction_defect_and_control :\n    (∀ j : Fin 6, mpRetraction.contextualDefect mpTarget j = false) ∧",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    INNER_SEP_HARNESS.assert_table_well_formed(INNER_SEP_MUTATIONS);
    BORN_CHAR_HARNESS.assert_table_well_formed(BORN_CHAR_MUTATIONS);
    QUAD_HOLONOMY_HARNESS.assert_table_well_formed(QUAD_HOLONOMY_MUTATIONS);
    CLASSICAL_RETRACT_HARNESS.assert_table_well_formed(CLASSICAL_RETRACT_MUTATIONS);
}

#[test]
fn originals_compile_and_mutations_fail_to_compile() {
    if !gate_on("originals_compile_and_mutations_fail_to_compile") {
        return;
    }
    let suites: [(&Harness, &[Mutation]); 4] = [
        (&INNER_SEP_HARNESS, INNER_SEP_MUTATIONS),
        (&BORN_CHAR_HARNESS, BORN_CHAR_MUTATIONS),
        (&QUAD_HOLONOMY_HARNESS, QUAD_HOLONOMY_MUTATIONS),
        (&CLASSICAL_RETRACT_HARNESS, CLASSICAL_RETRACT_MUTATIONS),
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
