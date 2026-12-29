//! Statement mutations across the three Stage 8 Lean modules (`DER-14800`, `DER-14801`,
//! `DER-14802`) that must fail to compile:
//! - `fm/lean/WitnessedDifference/EngineReasoningGates.lean`
//! - `fm/lean/WitnessedDifference/TranscriptEvaluatorConverse.lean`
//! - `fm/lean/WitnessedDifference/UnaryCheckConverse.lean`
//!
//! Each mutation drops a required hypothesis or alters a theorem conclusion so that the
//! mutated statement becomes false. All three unmutated modules are compiled first as
//! controls, and all twelve mutants (`4` per module) are compiled sequentially under
//! `OMEGA_TEST_LEAN_MUTATIONS=1`.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const ENGINE_REASONING_GATES_HARNESS: Harness = Harness::new(
    "fm/lean/WitnessedDifference/EngineReasoningGates.lean",
    "EngineReasoningGatesMutant.lean",
);

const TRANSCRIPT_CONVERSE_HARNESS: Harness = Harness::new(
    "fm/lean/WitnessedDifference/TranscriptEvaluatorConverse.lean",
    "TranscriptEvaluatorConverseMutant.lean",
);

const UNARY_CONVERSE_HARNESS: Harness = Harness::new(
    "fm/lean/WitnessedDifference/UnaryCheckConverse.lean",
    "UnaryCheckConverseMutant.lean",
);

const ENGINE_REASONING_GATES_MUTATIONS: &[Mutation] = &[
    (
        "M01_erg_evalDescentGate_iff_flips_acceptance_polarity",
        "theorem evalDescentGate_iff_descends {n m : Nat} (claimId checkerId : Nat) (holdsOn : List Nat)\n    (q : Fin n → Fin m) (a : Fin n → Int) :\n    (evalDescentGate claimId checkerId holdsOn q a).isAccepted = true ↔\n      ReportDescent.Descends q a := by",
        "theorem evalDescentGate_iff_descends {n m : Nat} (claimId checkerId : Nat) (holdsOn : List Nat)\n    (q : Fin n → Fin m) (a : Fin n → Int) :\n    (evalDescentGate claimId checkerId holdsOn q a).isAccepted = false ↔\n      ReportDescent.Descends q a := by",
    ),
    (
        "M02_erg_copy_protocol_claims_slot1_closes_alone",
        "    (evalClosureGate 10 20 [100] (fun _ : Fin 1 => copySlot1) copyRelReadout).refusal? =\n      some (mkRefusalReceipt .closure .closureResidue 10 20 [100]\n        ⟨⟨0, by decide⟩, ⟨1, by decide⟩, [⟨0, by decide⟩], 1, 2⟩) ∧",
        "    (evalClosureGate 10 20 [100] (fun _ : Fin 1 => copySlot1) copyRelReadout).refusal? =\n      none ∧",
    ),
    (
        "M03_erg_reunion_scream_claims_zero_closed_walk_tally",
        "    (evalHolonomyGate 20 30 [100] (triangleGraph 1 1 40) ⟨0, by decide⟩\n      (triangleRootWalks 1 1 40)).refusal? =\n      some (mkRefusalReceipt .holonomy .nonzeroWalkTally 20 30 [100]\n        ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, 40, 38⟩) ∧",
        "    (evalHolonomyGate 20 30 [100] (triangleGraph 1 1 40) ⟨0, by decide⟩\n      (triangleRootWalks 1 1 40)).refusal? =\n      some (mkRefusalReceipt .holonomy .nonzeroWalkTally 20 30 [100]\n        ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, 40, 0⟩) ∧",
    ),
    (
        "M04_erg_adversarial_suite_claims_nonzero_false_passes",
        "    falsePassCount canonicalAdversarialSuite = 0 ∧\n    validRefusalCount canonicalAdversarialSuite = 6 := by",
        "    falsePassCount canonicalAdversarialSuite = 1 ∧\n    validRefusalCount canonicalAdversarialSuite = 6 := by",
    ),
];

const TRANSCRIPT_CONVERSE_MUTATIONS: &[Mutation] = &[
    (
        "M05_tec_consistent_cls_drops_consistent_hyp",
        "theorem consistent_cls_of_consistent {T : Tr} {p : Nat → Nat} (hp : Consistent T p) :\n    Consistent T (cls T) := by",
        "theorem consistent_cls_of_consistent {T : Tr} :\n    Consistent T (cls T) := by",
    ),
    (
        "M06_tec_fixes_implies_closureEval_drops_fixes_hyp",
        "theorem fixes_implies_closureEval_acquires (n : Nat) (T : Tr) (hfix : Fixes n T) :\n    ∀ p : Nat → Nat, Consistent T p → Sharp n (closureEval T) p := by",
        "theorem fixes_implies_closureEval_acquires (n : Nat) (T : Tr) :\n    ∀ p : Nat → Nat, Consistent T p → Sharp n (closureEval T) p := by",
    ),
    (
        "M07_tec_chain_transcript_claims_sameT_sharp",
        "    sameT chainTranscript3 0 2 = false ∧\n    ¬ Sharp 3 (sameT chainTranscript3) (fun _ => 0) := by",
        "    sameT chainTranscript3 0 2 = false ∧\n    Sharp 3 (sameT chainTranscript3) (fun _ => 0) := by",
    ),
    (
        "M08_tec_bridge_transcript_claims_restricted_closure_sharp",
        "    restrictedClosureEval 2 bridgeTranscript2 0 1 = false ∧\n    ¬ Sharp 2 (restrictedClosureEval 2 bridgeTranscript2) (fun _ => 0) := by",
        "    restrictedClosureEval 2 bridgeTranscript2 0 1 = false ∧\n    Sharp 2 (restrictedClosureEval 2 bridgeTranscript2) (fun _ => 0) := by",
    ),
];

const UNARY_CONVERSE_MUTATIONS: &[Mutation] = &[
    (
        "M09_ucc_unarySeparatedBool_iff_drops_allUnary_hyp",
        "theorem unarySeparatedBool_iff_separable {r : RungRegime} (hwf : wf r) (hu : AllUnaryForms r)\n    (i j : Nat) :\n    unarySeparatedBool r i j = true ↔ separable r i j :=",
        "theorem unarySeparatedBool_iff_separable {r : RungRegime} (hwf : wf r)\n    (i j : Nat) :\n    unarySeparatedBool r i j = true ↔ separable r i j :=",
    ),
    (
        "M10_ucc_not_unarySeparatedBool_iff_drops_wf_hyp",
        "theorem not_unarySeparatedBool_iff_collapsed {r : RungRegime} (hwf : wf r)\n    (hu : AllUnaryForms r) (i j : Nat) :\n    (!unarySeparatedBool r i j) = true ↔ collapsed r i j := by",
        "theorem not_unarySeparatedBool_iff_collapsed {r : RungRegime}\n    (hu : AllUnaryForms r) (i j : Nat) :\n    (!unarySeparatedBool r i j) = true ↔ collapsed r i j := by",
    ),
    (
        "M11_ucc_hasDemandBool_iff_drops_symmetric_stake_hyp",
        "theorem hasDemandBool_iff_hasDemand_of_symmetric {r : RungRegime} (hwf : wf r)\n    (hu : AllUnaryForms r) {S : Stake} (hsym : SymmetricStake S) :\n    hasDemandBool S r = true ↔ HasDemand S r := by",
        "theorem hasDemandBool_iff_hasDemand_of_symmetric {r : RungRegime} (hwf : wf r)\n    (hu : AllUnaryForms r) {S : Stake} :\n    hasDemandBool S r = true ↔ HasDemand S r := by",
    ),
    (
        "M12_ucc_binary_form_data3_claims_zero_divergences",
        "theorem binary_form_data3_census_512 :\n    binaryData3Outer 16 0 (0, 0, 0) = (512, 16, 496) := by",
        "theorem binary_form_data3_census_512 :\n    binaryData3Outer 16 0 (0, 0, 0) = (512, 512, 0) := by",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(ENGINE_REASONING_GATES_MUTATIONS.len(), 4);
    assert_eq!(TRANSCRIPT_CONVERSE_MUTATIONS.len(), 4);
    assert_eq!(UNARY_CONVERSE_MUTATIONS.len(), 4);
    ENGINE_REASONING_GATES_HARNESS.assert_table_well_formed(ENGINE_REASONING_GATES_MUTATIONS);
    TRANSCRIPT_CONVERSE_HARNESS.assert_table_well_formed(TRANSCRIPT_CONVERSE_MUTATIONS);
    UNARY_CONVERSE_HARNESS.assert_table_well_formed(UNARY_CONVERSE_MUTATIONS);
}

#[test]
fn originals_compile_and_mutations_fail_to_compile() {
    if !gate_on("originals_compile_and_mutations_fail_to_compile") {
        return;
    }
    let suites: [(&Harness, &[Mutation]); 3] = [
        (&ENGINE_REASONING_GATES_HARNESS, ENGINE_REASONING_GATES_MUTATIONS),
        (&TRANSCRIPT_CONVERSE_HARNESS, TRANSCRIPT_CONVERSE_MUTATIONS),
        (&UNARY_CONVERSE_HARNESS, UNARY_CONVERSE_MUTATIONS),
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
