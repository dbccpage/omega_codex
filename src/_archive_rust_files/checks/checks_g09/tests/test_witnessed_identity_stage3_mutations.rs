//! Statement mutations across the three Stage 3 Lean modules (`DER-14300`, `DER-14301`,
//! `DER-14302`) that must fail to compile:
//! - `fm/lean/Math/WitnessedDifference/WitnessedIdentityGroupoid.lean`
//! - `fm/lean/Math/WitnessedDifference/ReadoutPathDescent.lean`
//! - `fm/lean/Math/WitnessedDifference/WitnessedUnivalencePrice.lean`
//!
//! Each mutation drops a required hypothesis or alters a theorem conclusion so that the
//! mutated statement becomes false or ill-typed. All three unmutated modules are compiled
//! first as controls, and all twelve mutants are compiled sequentially under
//! `OMEGA_TEST_LEAN_MUTATIONS=1`.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const GROUPOID_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/WitnessedIdentityGroupoid.lean",
    "WitnessedIdentityGroupoidMutant.lean",
);

const DESCENT_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/ReadoutPathDescent.lean",
    "ReadoutPathDescentMutant.lean",
);

const UNIVALENCE_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/WitnessedUnivalencePrice.lean",
    "WitnessedUnivalencePriceMutant.lean",
);

const GROUPOID_MUTATIONS: &[Mutation] = &[
    (
        "M01_wig_bwd_car_htpy_drops_wpath2_witness",
        "theorem bwd_car_htpy {A B : Pres} {K L : WPath A B} (α : WPath2 K L) (y : B.X) :\n    K.car.bwd y = L.car.bwd y := by",
        "theorem bwd_car_htpy {A B : Pres} {K L : WPath A B} (y : B.X) :\n    K.car.bwd y = L.car.bwd y := by",
    ),
    (
        "M02_wig_interchange_collapses_to_refl2",
        "theorem interchange {A B C : Pres}\n    {K1 K2 K3 : WPath A B} {L1 L2 L3 : WPath B C}\n    (α1 : WPath2 K1 K2) (α2 : WPath2 K2 K3)\n    (β1 : WPath2 L1 L2) (β2 : WPath2 L2 L3) :\n    trans2 (hcomp2 α1 β1) (hcomp2 α2 β2) =\n      hcomp2 (trans2 α1 α2) (trans2 β1 β2) :=\n  wpath2_subsingleton _ _",
        "theorem interchange {A B C : Pres}\n    {K1 K2 K3 : WPath A B} {L1 L2 L3 : WPath B C}\n    (α1 : WPath2 K1 K2) (α2 : WPath2 K2 K3)\n    (β1 : WPath2 L1 L2) (β2 : WPath2 L2 L3) :\n    trans2 (hcomp2 α1 β1) (hcomp2 α2 β2) =\n      refl2 (compPath K1 L1) :=\n  wpath2_subsingleton _ _",
    ),
    (
        "M03_wig_compPath_inv_claims_target_idPath",
        "theorem compPath_inv {A B : Pres} (K : WPath A B) :\n    compPath K (invPath K) = idPath A :=\n  WitnessedDifference.PresentationIdentity.PresIso.trans_symm K",
        "theorem compPath_inv {A B : Pres} (K : WPath A B) :\n    compPath K (invPath K) = idPath B :=\n  WitnessedDifference.PresentationIdentity.PresIso.trans_symm K",
    ),
    (
        "M04_wig_offImagePres_claims_nonempty_wpath2",
        "theorem offImagePres_same_pairs_no_wpath2 :\n    (∀ u : NonZeroPair offImagePres.obs,\n      offImageSwapPath.mapPair u = (idPath offImagePres).mapPair u) ∧\n    offImageSwapPath ≠ idPath offImagePres ∧\n    (WPath2 offImageSwapPath (idPath offImagePres) → False) :=",
        "theorem offImagePres_same_pairs_no_wpath2 :\n    (∀ u : NonZeroPair offImagePres.obs,\n      offImageSwapPath.mapPair u = (idPath offImagePres).mapPair u) ∧\n    offImageSwapPath ≠ idPath offImagePres ∧\n    Nonempty (WPath2 offImageSwapPath (idPath offImagePres)) :=",
    ),
];

const DESCENT_MUTATIONS: &[Mutation] = &[
    (
        "M05_rpd_transportCarrier_wpath2_drops_homotopy",
        "theorem transportCarrier_wpath2 {A B : Pres} {Val : Type}\n    {K L : WPath A B} (α : WPath2 K L) (a : A.X → Val) :\n    transportCarrierReadout K a = transportCarrierReadout L a := by",
        "theorem transportCarrier_wpath2 {A B : Pres} {Val : Type}\n    {K L : WPath A B} (a : A.X → Val) :\n    transportCarrierReadout K a = transportCarrierReadout L a := by",
    ),
    (
        "M06_rpd_heterogeneous_crossing_claims_asym_equal",
        "    transportCarrierReadout boolToFin2Path (fun b : Bool => if b then (1 : Int) else 0) ⟨0, by decide⟩ ≠\n      transportCarrierReadout boolFlipToFin2Path (fun b : Bool => if b then (1 : Int) else 0) ⟨0, by decide⟩ ∧",
        "    transportCarrierReadout boolToFin2Path (fun b : Bool => if b then (1 : Int) else 0) ⟨0, by decide⟩ =\n      transportCarrierReadout boolFlipToFin2Path (fun b : Bool => if b then (1 : Int) else 0) ⟨0, by decide⟩ ∧",
    ),
    (
        "M07_rpd_selfPathInvariant_iff_descends_drops_orbit_hypothesis",
        "theorem selfPathInvariant_iff_reportDescends {n : Nat} {R K : Type} [DecidableEq K]\n    (P : DiffObs (Fin n) R) (q : Fin n → K) (hq : IsOrbitReport P q) (a : Fin n → Int) :\n    SelfPathInvariant P a ↔ Descends q a :=",
        "theorem selfPathInvariant_iff_reportDescends {n : Nat} {R K : Type} [DecidableEq K]\n    (P : DiffObs (Fin n) R) (q : Fin n → K) (a : Fin n → Int) :\n    SelfPathInvariant P a ↔ Descends q a :=",
    ),
    (
        "M08_rpd_fin2AsymReadout_claims_report_descends",
        "theorem fin2AsymReadout_not_invariant_and_not_descends :\n    ¬ SelfPathInvariant fin2XorObs fin2AsymReadout ∧\n    ¬ Descends fin2XorOrbitReport fin2AsymReadout := by",
        "theorem fin2AsymReadout_not_invariant_and_not_descends :\n    ¬ SelfPathInvariant fin2XorObs fin2AsymReadout ∧\n    Descends fin2XorOrbitReport fin2AsymReadout := by",
    ),
];

const UNIVALENCE_MUTATIONS: &[Mutation] = &[
    (
        "M09_wup_not_isSetPres_xorPres_flipped_positive",
        "theorem not_isSetPres_xorPres : ¬ IsSetPres xorPres := by",
        "theorem not_isSetPres_xorPres : IsSetPres xorPres := by",
    ),
    (
        "M10_wup_xorPres_wpath_drops_negPath_branch",
        "theorem xorPres_wpath_two_elements :\n    xorNegPath ≠ idPath xorPres ∧\n    ∀ K : WPath xorPres xorPres, K = idPath xorPres ∨ K = xorNegPath := by",
        "theorem xorPres_wpath_two_elements :\n    xorNegPath ≠ idPath xorPres ∧\n    ∀ K : WPath xorPres xorPres, K = idPath xorPres := by",
    ),
    (
        "M11_wup_bundledOfEq_surjective_self_negates_isSetPres",
        "theorem bundledOfEq_surjective_self_iff_isSetPres (A : Pres) :\n    HostEqUnivalentAt A A ↔ IsSetPres A := by",
        "theorem bundledOfEq_surjective_self_iff_isSetPres (A : Pres) :\n    HostEqUnivalentAt A A ↔ ¬ IsSetPres A := by",
    ),
    (
        "M12_wup_not_global_hostEqUnivalence_claims_global",
        "theorem not_global_hostEqUnivalence :\n    ¬ HostEqUnivalenceOnClass (fun _ => True) := by",
        "theorem not_global_hostEqUnivalence :\n    HostEqUnivalenceOnClass (fun _ => True) := by",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    GROUPOID_HARNESS.assert_table_well_formed(GROUPOID_MUTATIONS);
    DESCENT_HARNESS.assert_table_well_formed(DESCENT_MUTATIONS);
    UNIVALENCE_HARNESS.assert_table_well_formed(UNIVALENCE_MUTATIONS);
}

#[test]
fn originals_compile_and_mutations_fail_to_compile() {
    if !gate_on("originals_compile_and_mutations_fail_to_compile") {
        return;
    }
    let suites: [(&Harness, &[Mutation]); 3] = [
        (&GROUPOID_HARNESS, GROUPOID_MUTATIONS),
        (&DESCENT_HARNESS, DESCENT_MUTATIONS),
        (&UNIVALENCE_HARNESS, UNIVALENCE_MUTATIONS),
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
