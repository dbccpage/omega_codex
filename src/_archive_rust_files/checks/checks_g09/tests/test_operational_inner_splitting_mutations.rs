//! Statement mutations of `WitnessedDifference.OperationalInnerSplitting` (`DER-12308`)
//! that must fail to compile.

use checks_g09::lean_mutation::{Harness, Mutation};

const TABLE: &[Mutation] = &[
    (
        "M01_disjoint_iff_split_drops_zero_at_origin",
        "theorem inner_disjoint_additive_iff_split (q : G → Rat) :\n    InnerDisjointAdditive q ↔ (q zg = 0 ∧ IntrinsicSplit q) :=",
        "theorem inner_disjoint_additive_iff_split (q : G → Rat) :\n    InnerDisjointAdditive q ↔ IntrinsicSplit q :=",
    ),
    (
        "M02_der11040_incompatibility_claims_nonzero_at_unit",
        "    (hm : Mix (fun s : L => q s.1 + q s.2) (some c)) :\n    ∀ z : G, q z = 0 := by",
        "    (hm : Mix (fun s : L => q s.1 + q s.2) (some c)) :\n    ∀ z : G, q z = 1 := by",
    ),
    (
        "M03_par1_polar_identity_drops_factor_two",
        "theorem par1_unit_split_polar_identity {q : G → Rat} (hp : Par1 q) :\n    2 * (q (1, 1) - (q (1, 0) + q (0, 1))) = PolarPair q (1, 0) (0, 1) := by",
        "theorem par1_unit_split_polar_identity {q : G → Rat} (hp : Par1 q) :\n    q (1, 1) - (q (1, 0) + q (0, 1)) = PolarPair q (1, 0) (0, 1) := by",
    ),
    (
        "M04_probe_indep_claims_equal_diagonal",
        "theorem qForm_probeIndep_iff_bilin_zero {A B C : Rat} (hpsd : psd2 A B C) (u v : G) :\n    ProbeIndep (qForm A B C) u v ↔ qBilin A B C u v = 0 := by",
        "theorem qForm_probeIndep_iff_bilin_zero {A B C : Rat} (hpsd : psd2 A B C) (u v : G) :\n    ProbeIndep (qForm A B C) u v ↔ A = C := by",
    ),
    (
        "M05_five_way_equivalence_claims_isotropic_from_split_alone",
        "    (ProbeIndep (qForm A B C) (1, 0) (0, 1) ↔ B = 0) := by",
        "    (ProbeIndep (qForm A B C) (1, 0) (0, 1) ↔ Isotropic A B C) := by",
    ),
    (
        "M06_qstar_upstream_countermodel_claims_unit_split_holds",
        "    ¬ ProbeIndep qStar (0, 1) (1, 0) ∧\n    qStar (1, 1) ≠ qStar (1, 0) + qStar (0, 1) := by",
        "    ¬ ProbeIndep qStar (0, 1) (1, 0) ∧\n    qStar (1, 1) = qStar (1, 0) + qStar (0, 1) := by",
    ),
    (
        "M07_inner_swap_alone_claimed_isotropic",
        "    qPlus (1, 1) ≠ qPlus (1, 0) + qPlus (0, 1) ∧\n    ¬ Isotropic 1 1 1 := by",
        "    qPlus (1, 1) ≠ qPlus (1, 0) + qPlus (0, 1) ∧\n    Isotropic 1 1 1 := by",
    ),
    (
        "M08_phase_mix_orientation_swaps_sectors",
        "    (normSqG (mixPhasePos s0).1, normSqG (mixPhasePos s0).2) = (0, 4) ∧",
        "    (normSqG (mixPhasePos s0).1, normSqG (mixPhasePos s0).2) = (4, 0) ∧",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new(
            "fm/lean/Math/WitnessedDifference/OperationalInnerSplitting.lean",
            "OperationalInnerSplittingMutant.lean",
        )
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 8);
    harness().assert_table_well_formed(TABLE);
}

#[test]
fn originals_compile() {
    harness().assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    harness().assert_mutations_fail_parallel(TABLE);
}
