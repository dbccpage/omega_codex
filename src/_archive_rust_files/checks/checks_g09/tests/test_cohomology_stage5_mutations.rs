//! Statement mutations across the four Stage 5 Lean modules (`DER-14500`, `DER-14501`,
//! `DER-14502`, `DER-14503`) that must fail to compile:
//! - `fm/lean/Math/WitnessedDifference/GraphTallyCohomology.lean`
//! - `fm/lean/Math/WitnessedDifference/CechContextCohomology.lean`
//! - `fm/lean/WitnessedDifference/LocalGlobalObstructionSchema.lean`
//! - `fm/lean/Math/WitnessedDifference/SimplicialCochainComplexSlice.lean`
//!
//! Each mutation drops a required hypothesis or alters a theorem conclusion so that the
//! mutated statement becomes false. All four unmutated modules are compiled first as
//! controls, and all twelve mutants (`3` per module) are compiled sequentially under
//! `OMEGA_TEST_LEAN_MUTATIONS=1`.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const GRAPH_COHOM_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/GraphTallyCohomology.lean",
    "GraphTallyCohomologyMutant.lean",
);

const CECH_COHOM_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/CechContextCohomology.lean",
    "CechContextCohomologyMutant.lean",
);

const OBSTRUCTION_SCHEMA_HARNESS: Harness = Harness::new(
    "fm/lean/WitnessedDifference/LocalGlobalObstructionSchema.lean",
    "LocalGlobalObstructionSchemaMutant.lean",
);

const SIMPLICIAL_SLICE_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/SimplicialCochainComplexSlice.lean",
    "SimplicialCochainComplexSliceMutant.lean",
);

const GRAPH_COHOM_MUTATIONS: &[Mutation] = &[
    (
        "M01_gtc_h0_ker_drops_walk_connectivity_hyp",
        "theorem h0_ker_iff_walk_constant {n m : Nat} (G : Graph n m) (φ : Cochain0 n) :\n    (∀ e : Fin m, coboundary0 G φ e = 0) ↔\n      (∀ u v : Fin n, Nonempty (Walk G u v) → φ u = φ v) := by",
        "theorem h0_ker_iff_walk_constant {n m : Nat} (G : Graph n m) (φ : Cochain0 n) :\n    (∀ e : Fin m, coboundary0 G φ e = 0) ↔\n      (∀ u v : Fin n, φ u = φ v) := by",
    ),
    (
        "M02_gtc_classOfChords_chordTallies_collapses_to_zeroClass",
        "theorem classOfChords_chordTallies {n m c k : Nat} {G : Graph n m}\n    (F : SpanningForestData G c k) (cls : H1Class G) :\n    classOfChords F (chordTallies F cls) = cls := by",
        "theorem classOfChords_chordTallies {n m c k : Nat} {G : Graph n m}\n    (F : SpanningForestData G c k) (cls : H1Class G) :\n    classOfChords F (chordTallies F cls) = zeroClass G := by",
    ),
    (
        "M03_gtc_reunion_class_nonzero_flipped_zero",
        "theorem reunion_class_nonzero :\n    classOf reunion reunion.w ≠ zeroClass reunion := by",
        "theorem reunion_class_nonzero :\n    classOf reunion reunion.w = zeroClass reunion := by",
    ),
];

const CECH_COHOM_MUTATIONS: &[Mutation] = &[
    (
        "M04_ccc_parityFunctional_obstruction_drops_htarget_hyp",
        "theorem parityFunctional_vanishes_on_coboundary (S : Z2CochainSystem)\n    (mask : Fin S.numCtxs → Bool)\n    (hvanish : ∀ x : Fin S.numVars → Bool, parityEval mask (S.d0Mod2 x) = false)\n    (target : Fin S.numCtxs → Bool)\n    (htarget : parityEval mask target = true) :\n    classZ2 S target ≠ zeroClassZ2 S ∧ ¬ (∃ x : Fin S.numVars → Bool, S.d0Mod2 x = target) := by",
        "theorem parityFunctional_vanishes_on_coboundary (S : Z2CochainSystem)\n    (mask : Fin S.numCtxs → Bool)\n    (hvanish : ∀ x : Fin S.numVars → Bool, parityEval mask (S.d0Mod2 x) = false)\n    (target : Fin S.numCtxs → Bool) :\n    classZ2 S target ≠ zeroClassZ2 S ∧ ¬ (∃ x : Fin S.numVars → Bool, S.d0Mod2 x = target) := by",
    ),
    (
        "M05_ccc_merminPeres_no_global_section_flipped_positive",
        "theorem merminPeres_no_global_section :\n    ¬ ∃ x : Fin 9 → Bool, mpSys.d0Mod2 x = mpTarget :=",
        "theorem merminPeres_no_global_section :\n    ∃ x : Fin 9 → Bool, mpSys.d0Mod2 x = mpTarget :=",
    ),
    (
        "M06_ccc_allEven_odd_no_bool_valuation_drops_odd_hyp",
        "theorem allEven_odd_no_bool_valuation (cs : List (List Nat))\n    (he : AllEven cs) (ho : cs.length % 2 = 1) :\n    ¬ ∃ b : Nat → Bool, ∀ c ∈ cs, listXorMap b c = true := by",
        "theorem allEven_odd_no_bool_valuation (cs : List (List Nat))\n    (he : AllEven cs) :\n    ¬ ∃ b : Nat → Bool, ∀ c ∈ cs, listXorMap b c = true := by",
    ),
];

const OBSTRUCTION_SCHEMA_MUTATIONS: &[Mutation] = &[
    (
        "M07_lgos_routed_gluing_drops_localLoopPairs_hyp",
        "theorem routed_gluing_constructive (D : HFamily) (R : ComponentRoutes D)\n    (hloc : LocalLoopPairs D) :\n    ∃ s : HSec D, HIsNatural D s := by",
        "theorem routed_gluing_constructive (D : HFamily) (R : ComponentRoutes D) :\n    ∃ s : HSec D, HIsNatural D s := by",
    ),
    (
        "M08_lgos_signFamilies_strengthened_to_full_lem",
        "theorem unrestrictedGluing_on_signFamilies_iff_wlem :\n    (∀ p : Prop, LocalLoopPairs (SignPropFamily p) →\n      ∃ s : HSec (SignPropFamily p), HIsNatural (SignPropFamily p) s) ↔\n    (∀ p : Prop, ¬ p ∨ ¬¬ p) := by",
        "theorem unrestrictedGluing_on_signFamilies_iff_wlem :\n    (∀ p : Prop, LocalLoopPairs (SignPropFamily p) →\n      ∃ s : HSec (SignPropFamily p), HIsNatural (SignPropFamily p) s) ↔\n    (∀ p : Prop, p ∨ ¬ p) := by",
    ),
    (
        "M09_lgos_fork5_claims_wlem_reaches_top",
        "    fork5Wlem 1 = 3 ∧\n    fork5Wlem 1 ≠ 4 := by",
        "    fork5Wlem 1 = 3 ∧\n    fork5Wlem 1 = 4 := by",
    ),
];

const SIMPLICIAL_SLICE_MUTATIONS: &[Mutation] = &[
    (
        "M10_sccs_deleteSlot_comm_drops_order_hyp",
        "theorem deleteSlot_comm {V : Type} {k : Nat} (j i : Fin (k + 2)) (hji : j.val ≤ i.val)\n    (σ : Fin (k + 3) → V) :\n    deleteSlot j (deleteSlot (liftUpper i) σ) = deleteSlot i (deleteSlot (castLower j) σ) := by",
        "theorem deleteSlot_comm {V : Type} {k : Nat} (j i : Fin (k + 2))\n    (σ : Fin (k + 3) → V) :\n    deleteSlot j (deleteSlot (liftUpper i) σ) = deleteSlot i (deleteSlot (castLower j) σ) := by",
    ),
    (
        "M11_sccs_sCoboundary_comp_zero_mutates_rhs_to_one",
        "theorem sCoboundary_comp_zero {V : Type} (k : Nat) (c : SCochain V k)\n    (σ : Fin (k + 3) → V) :\n    sCoboundary (k + 1) (sCoboundary k c) σ = 0 := by",
        "theorem sCoboundary_comp_zero {V : Type} (k : Nat) (c : SCochain V k)\n    (σ : Fin (k + 3) → V) :\n    sCoboundary (k + 1) (sCoboundary k c) σ = 1 := by",
    ),
    (
        "M12_sccs_hollow_tet_monopole_flipped_exact",
        "theorem hollow_tet_monopole_not_sCoboundary1 :\n    ¬ ∃ c : SCochain (Fin 4) 1, tet2OfSCochain (sCoboundary 1 c) = ⟨1, 0, 0, 0⟩ := by",
        "theorem hollow_tet_monopole_not_sCoboundary1 :\n    ∃ c : SCochain (Fin 4) 1, tet2OfSCochain (sCoboundary 1 c) = ⟨1, 0, 0, 0⟩ := by",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    GRAPH_COHOM_HARNESS.assert_table_well_formed(GRAPH_COHOM_MUTATIONS);
    CECH_COHOM_HARNESS.assert_table_well_formed(CECH_COHOM_MUTATIONS);
    OBSTRUCTION_SCHEMA_HARNESS.assert_table_well_formed(OBSTRUCTION_SCHEMA_MUTATIONS);
    SIMPLICIAL_SLICE_HARNESS.assert_table_well_formed(SIMPLICIAL_SLICE_MUTATIONS);
}

#[test]
fn originals_compile_and_mutations_fail_to_compile() {
    if !gate_on("originals_compile_and_mutations_fail_to_compile") {
        return;
    }
    let suites: [(&Harness, &[Mutation]); 4] = [
        (&GRAPH_COHOM_HARNESS, GRAPH_COHOM_MUTATIONS),
        (&CECH_COHOM_HARNESS, CECH_COHOM_MUTATIONS),
        (&OBSTRUCTION_SCHEMA_HARNESS, OBSTRUCTION_SCHEMA_MUTATIONS),
        (&SIMPLICIAL_SLICE_HARNESS, SIMPLICIAL_SLICE_MUTATIONS),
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
