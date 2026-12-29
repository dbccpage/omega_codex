//! Statement mutations across the three Stage 2 Lean modules (`DER-14200`, `DER-14201`,
//! `DER-14202`) that must fail to compile:
//! - `fm/lean/Math/WitnessedDifference/CodeUniverse.lean`
//! - `fm/lean/Math/WitnessedDifference/WCodeSuccession.lean`
//! - `fm/lean/WitnessedDifference/SuccessionTranslationTotals.lean`
//!
//! Each mutation drops a required hypothesis or alters a theorem conclusion so that the
//! mutated statement becomes false. All three unmutated modules are compiled first as controls,
//! and all twelve mutants are compiled sequentially under `OMEGA_TEST_LEAN_MUTATIONS=1`.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const UNIVERSE_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/CodeUniverse.lean",
    "CodeUniverseMutant.lean",
);

const SUCCESSION_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/WCodeSuccession.lean",
    "WCodeSuccessionMutant.lean",
);

const TOTALS_HARNESS: Harness = Harness::new(
    "fm/lean/WitnessedDifference/SuccessionTranslationTotals.lean",
    "SuccessionTranslationTotalsMutant.lean",
);

const UNIVERSE_MUTATIONS: &[Mutation] = &[
    (
        "M01_cu_drop_fibreNoFloor_hypothesis",
        "theorem fibreNoFloor_atMostOne {F : Type} {c : U F} (hf : FibreNoFloor c) :\n    AtMostOne (El c) := by",
        "theorem fibreNoFloor_atMostOne {F : Type} {c : U F} :\n    AtMostOne (El c) := by",
    ),
    (
        "M02_cu_noFloor_allows_bool_embeds",
        "theorem noFloor_no_bool_embeds {F : Type} {c : U F} (hn : NoFloor c) :\n    ¬ BoolEmbeds (El c) := by",
        "theorem noFloor_no_bool_embeds {F : Type} {c : U F} (hn : NoFloor c) :\n    BoolEmbeds (El c) := by",
    ),
    (
        "M03_cu_universe_two_reversed_to_atMostOne",
        "theorem universe_two_iff_floor_two {F : Type} (hTri : AtMostOne F ∨ Two F) :\n    (∃ c : U F, Two (El c)) ↔ Two F := by",
        "theorem universe_two_iff_floor_two {F : Type} :\n    (∃ c : U F, Two (El c)) ↔ AtMostOne F := by",
    ),
    (
        "M04_cu_inactive_floor_creates_twoness",
        "theorem inactive_floor_positions_stay_atMostOne (F : Type) :\n    AtMostOne (El (U.pi (U.floor : U F) (fun _ => U.unit))) ∧\n    AtMostOne (El (U.wType (U.unit : U F) (fun _ => U.floor))) :=",
        "theorem inactive_floor_positions_stay_atMostOne (F : Type) :\n    Two (El (U.pi (U.floor : U F) (fun _ => U.unit))) ∧\n    AtMostOne (El (U.wType (U.unit : U F) (fun _ => U.floor))) :=",
    ),
];

const SUCCESSION_MUTATIONS: &[Mutation] = &[
    (
        "M05_wcs_stepRec_succ_ignores_accumulator",
        "theorem stepRec_succ {C : Type} (z : C) (s : NCode → C → C) (n : NCode) :\n    stepRec z s (succC n) = s n (stepRec z s n) :=\n  rfl",
        "theorem stepRec_succ {C : Type} (z : C) (s : NCode → C → C) (n : NCode) :\n    stepRec z s (succC n) = z :=\n  rfl",
    ),
    (
        "M06_wcs_addC_succ_right_drops_outer_succ",
        "theorem addC_succ_right (m n : NCode) : addC m (succC n) = succC (addC m n) :=\n  rfl",
        "theorem addC_succ_right (m n : NCode) : addC m (succC n) = addC m n :=\n  rfl",
    ),
    (
        "M07_wcs_z2_swap_drop_non_involutive_guard",
        "theorem z2_swap_no_stepRec {C : Type} (c0 : C) (stepF : C → C)\n    (hne : stepF (stepF c0) ≠ c0) :\n    ¬ ∃ h : Bool → C, h false = c0 ∧ ∀ b : Bool, h (!b) = stepF (h b) := by",
        "theorem z2_swap_no_stepRec {C : Type} (c0 : C) (stepF : C → C) :\n    ¬ ∃ h : Bool → C, h false = c0 ∧ ∀ b : Bool, h (!b) = stepF (h b) := by",
    ),
    (
        "M08_wcs_z2_swap_claims_type_step_elim",
        "theorem z2_swap_no_hom_to_ncode :\n    ¬ (∃ h : Bool → NCode, h false = zeroC ∧ ∀ b : Bool, h (!b) = succC (h b)) ∧\n    ¬ HasTypeStepElim z2SwapPointed := by",
        "theorem z2_swap_no_hom_to_ncode :\n    ¬ (∃ h : Bool → NCode, h false = zeroC ∧ ∀ b : Bool, h (!b) = succC (h b)) ∧\n    HasTypeStepElim z2SwapPointed := by",
    ),
];

const TOTALS_MUTATIONS: &[Mutation] = &[
    (
        "M09_stt_branchHost_claims_equal_trace_lengths",
        "theorem owe34_fixed_enc_branchHost_nonunique :\n    branchSimShort.enc = branchSimLong.enc ∧\n    branchSimShort.tr false () ≠ branchSimLong.tr false () ∧\n    (branchSimShort.tr false ()).length ≠ (branchSimLong.tr false ()).length ∧",
        "theorem owe34_fixed_enc_branchHost_nonunique :\n    branchSimShort.enc = branchSimLong.enc ∧\n    branchSimShort.tr false () ≠ branchSimLong.tr false () ∧\n    (branchSimShort.tr false ()).length = (branchSimLong.tr false ()).length ∧",
    ),
    (
        "M10_stt_sim_tr_unique_without_runInjective",
        "theorem sim_tr_unique_of_runInjective {S E σ ε : Type} {g : S → E → S} {f : σ → ε → σ}\n    (m1 m2 : Sim g f) (hinj : RunInjectiveOnImage f m1.enc) (henc : m1.enc = m2.enc) :\n    m1.tr = m2.tr := by",
        "theorem sim_tr_unique_of_runInjective {S E σ ε : Type} {g : S → E → S} {f : σ → ε → σ}\n    (m1 m2 : Sim g f) (henc : m1.enc = m2.enc) :\n    m1.tr = m2.tr := by",
    ),
    (
        "M11_stt_totals_potential_drops_leftover_weight",
        "theorem totals_potential (x : RSt) :\n    potential (totals x) = x.potential := by",
        "theorem totals_potential (x : RSt) :\n    potential (totals x) = x.st.size := by",
    ),
    (
        "M12_stt_oneTerm_identify_claims_step16_lift",
        "theorem totals_step_oneTerm_identify_gap :\n    Reach16 empty16 oneTerm16 1 ∧\n    Step (totals oneTerm16) (totals empty16) ∧\n    ¬ ∃ y : RSt, Step16 oneTerm16 y ∧ totals y = totals empty16 := by",
        "theorem totals_step_oneTerm_identify_gap :\n    Reach16 empty16 oneTerm16 1 ∧\n    Step (totals oneTerm16) (totals empty16) ∧\n    ∃ y : RSt, Step16 oneTerm16 y ∧ totals y = totals empty16 := by",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    UNIVERSE_HARNESS.assert_table_well_formed(UNIVERSE_MUTATIONS);
    SUCCESSION_HARNESS.assert_table_well_formed(SUCCESSION_MUTATIONS);
    TOTALS_HARNESS.assert_table_well_formed(TOTALS_MUTATIONS);
}

#[test]
fn originals_compile_and_mutations_fail_to_compile() {
    if !gate_on("originals_compile_and_mutations_fail_to_compile") {
        return;
    }
    let suites: [(&Harness, &[Mutation]); 3] = [
        (&UNIVERSE_HARNESS, UNIVERSE_MUTATIONS),
        (&SUCCESSION_HARNESS, SUCCESSION_MUTATIONS),
        (&TOTALS_HARNESS, TOTALS_MUTATIONS),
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
