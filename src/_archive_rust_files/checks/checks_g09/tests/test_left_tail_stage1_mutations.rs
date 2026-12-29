//! Statement mutations across the three Stage 1 Lean modules (`DER-14100`, `DER-14101`,
//! `DER-14102`) that must fail to compile:
//! - `fm/lean/WitnessedDifference/LeftTailMinimality.lean`
//! - `fm/lean/Math/WitnessedDifference/FormerTwonessBoundary.lean`
//! - `fm/lean/Math/WitnessedDifference/ChoicePrinciplePrices.lean`
//!
//! Each mutation drops a required term/hypothesis or alters a theorem conclusion so that the
//! mutated statement becomes false. All three unmutated modules are compiled first as controls,
//! and all twelve mutants are compiled sequentially under `OMEGA_TEST_LEAN_MUTATIONS=1`.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const MINIMALITY_HARNESS: Harness = Harness::new(
    "fm/lean/WitnessedDifference/LeftTailMinimality.lean",
    "LeftTailMinimalityMutant.lean",
);

const FORMERS_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/FormerTwonessBoundary.lean",
    "FormerTwonessBoundaryMutant.lean",
);

const CHOICE_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/ChoicePrinciplePrices.lean",
    "ChoicePrinciplePricesMutant.lean",
);

const MINIMALITY_MUTATIONS: &[Mutation] = &[
    (
        "M01_ltm_w0Prop_without_tight",
        "theorem w0Prop_iff_ends_with_tight (X : Type) :\n    Nonempty (Ends X) ↔ ∃ W : W0Prop X, TypeTight W.toTypeApart :=",
        "theorem w0Prop_iff_ends_with_tight (X : Type) :\n    Nonempty (Ends X) ↔ Nonempty (W0Prop X) :=",
    ),
    (
        "M02_ltm_w0Type_gives_binary_selection",
        "theorem w0Type_on_u0_implies_uniqueChoiceBool\n    (h : ∀ p : U0, Nonempty (W0Type p.H)) : UniqueChoiceBool := by",
        "theorem w0Type_on_u0_implies_uniqueChoiceBool\n    (h : ∀ p : U0, Nonempty (W0Type p.H)) : Unnamed.BinarySelection := by",
    ),
    (
        "M03_ltm_cycle3_odd_holonomy_gives_ends",
        "theorem cycle3_sections_ends_iff_even_holonomy (f0 f1 f2 : Bool) :\n    Nonempty (Ends (GlobalSection (cycle3Bundle f0 f1 f2))) ↔\n      xor (xor f0 f1) f2 = false := by",
        "theorem cycle3_sections_ends_iff_even_holonomy (f0 f1 f2 : Bool) :\n    Nonempty (Ends (GlobalSection (cycle3Bundle f0 f1 f2))) ↔\n      xor (xor f0 f1) f2 = true := by",
    ),
    (
        "M04_ltm_partner_rel_interprets_u0",
        "theorem interpretsU0_iff (c : LeftTailCandidate) (hc : c ≠ .cand2PartnerUnique) :\n    interpretsU0 c ↔ c.verdict = .constructivelyInterprets := by",
        "theorem interpretsU0_iff (c : LeftTailCandidate) (hc : c ≠ .cand2PartnerUnique) :\n    interpretsU0 c ↔ (c.verdict = .constructivelyInterprets ∨ c = .cand2PartnerRel) := by",
    ),
];

const FORMERS_MUTATIONS: &[Mutation] = &[
    (
        "M05_ftb_oneClosed_allows_bool_embeds",
        "theorem oneClosed_no_bool_embeds {A : Type} (hc : OneClosed A) :\n    ¬ BoolEmbeds A := by",
        "theorem oneClosed_no_bool_embeds {A : Type} (hc : OneClosed A) :\n    BoolEmbeds A := by",
    ),
    (
        "M06_ftb_subcarrierEnds_without_decidableEq",
        "theorem subcarrierEnds_iff_offDiagonal {A : Type} [DecidableEq A] :\n    SubcarrierEnds A ↔ OffDiagonalPair A := by",
        "theorem subcarrierEnds_iff_offDiagonal {A : Type} :\n    SubcarrierEnds A ↔ OffDiagonalPair A := by",
    ),
    (
        "M07_ftb_bool_inside_oneClosed",
        "theorem entry_carriers_outside_oneClosed :\n    ¬ OneClosed Bool ∧",
        "theorem entry_carriers_outside_oneClosed :\n    OneClosed Bool ∧",
    ),
    (
        "M08_ftb_not_atMostOne_priced_at_wlem",
        "theorem not_atMostOne_to_offDiagonal_iff_dne :\n    (∀ A : Type, ¬ AtMostOne A → OffDiagonalPair A) ↔ DNE := by",
        "theorem not_atMostOne_to_offDiagonal_iff_dne :\n    (∀ A : Type, ¬ AtMostOne A → OffDiagonalPair A) ↔ WitnessedDifference.ApartnessSchemaPrices.WLEM := by",
    ),
];

const CHOICE_MUTATIONS: &[Mutation] = &[
    (
        "M09_cpp_binarySelection_iff_uniqueChoiceBool",
        "theorem binarySelection_iff_u0FamilySection :\n    BinarySelection ↔ U0FamilySection :=",
        "theorem binarySelection_iff_u0FamilySection :\n    BinarySelection ↔ UniqueChoiceBool :=",
    ),
    (
        "M10_cpp_pointed_initial_unconditional",
        "theorem pointed_initial_iff_decidableEq (p : U0) (a : p.H) :\n    Initial (orient p a) ↔ Nonempty (DecidableEq p.H) :=",
        "theorem pointed_initial_iff_decidableEq (p : U0) (a : p.H) :\n    Initial (orient p a) ↔ True :=",
    ),
    (
        "M11_cpp_undone_totality_iff_wlem",
        "theorem undone_totality_schema_iff_em :\n    (∀ (S : Type) (step equiv : S → S → Prop) (g h : S),\n      RelUndone step equiv g h ∨ ¬ RelUndone step equiv g h) ↔ EM := by",
        "theorem undone_totality_schema_iff_em :\n    (∀ (S : Type) (step equiv : S → S → Prop) (g h : S),\n      RelUndone step equiv g h ∨ ¬ RelUndone step equiv g h) ↔ WLEM := by",
    ),
    (
        "M12_cpp_z2_flip_has_global_selector",
        "theorem z2_flip_no_global_selector :\n    RelInv (trivAct Unit) flipAct fullRel ∧\n      (∀ i : Unit, ∃ a b : Bool, a ≠ b ∧ ∀ y : Bool, fullRel i y ↔ y = a ∨ y = b) ∧\n      ¬ ∃ f : Unit → Bool, SelectsEquivariant (trivAct Unit) flipAct fullRel f := by",
        "theorem z2_flip_no_global_selector :\n    RelInv (trivAct Unit) flipAct fullRel ∧\n      (∀ i : Unit, ∃ a b : Bool, a ≠ b ∧ ∀ y : Bool, fullRel i y ↔ y = a ∨ y = b) ∧\n      ∃ f : Unit → Bool, SelectsEquivariant (trivAct Unit) flipAct fullRel f := by",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    MINIMALITY_HARNESS.assert_table_well_formed(MINIMALITY_MUTATIONS);
    FORMERS_HARNESS.assert_table_well_formed(FORMERS_MUTATIONS);
    CHOICE_HARNESS.assert_table_well_formed(CHOICE_MUTATIONS);
}

#[test]
fn originals_compile_and_mutations_fail_to_compile() {
    if !gate_on("originals_compile_and_mutations_fail_to_compile") {
        return;
    }
    let suites: [(&Harness, &[Mutation]); 3] = [
        (&MINIMALITY_HARNESS, MINIMALITY_MUTATIONS),
        (&FORMERS_HARNESS, FORMERS_MUTATIONS),
        (&CHOICE_HARNESS, CHOICE_MUTATIONS),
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
                faults.push(format!("{label}: anchor occurs {count} times in {}", harness.source));
                continue;
            }
            if harness.compile(&original.replacen(old, new, 1)).ok() {
                faults.push(format!("{label} still compiles in {}", harness.source));
            }
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
