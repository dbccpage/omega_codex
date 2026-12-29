//! Statement mutations of FamilyEmbedding that must fail to compile.
//!
//! Each mutation changes one theorem statement, one definition or one fixture so that a stated
//! fact becomes false. Gated like the other real-Lean mutation tests. The module imports
//! WitnessedDifference.FamilyClosureNaturality, so the mutants compile with plain `lean` against
//! the built library (`LEAN_PATH=.lake/build/lib/lean`).
//!
//! Ported from `tests/test_family_embedding_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/FamilyEmbedding.lean"],
    mutant_file: "FamilyEmbeddingMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_one_object_not_fixed",
            source: 0,
            old: "      ∃ u : NonZeroPair O, K.mapPair u = u :=\n",
            new: "      ∃ u : NonZeroPair O, K.mapPair u ≠ u :=\n",
        },
        Mutation {
            label: "M2_obstructed_loops_identity",
            source: 0,
            old: "def obstructed : Family Bool Bool := twoFamily negIso\n",
            new: "def obstructed : Family Bool Bool := twoFamily (PresIso.refl boolEqObs)\n",
        },
        Mutation {
            label: "M3_clean_loops_negation",
            source: 0,
            old: "def clean : Family Bool Bool := twoFamily (PresIso.refl boolEqObs)\n",
            new: "def clean : Family Bool Bool := twoFamily negIso\n",
        },
        Mutation {
            label: "M4_loops_and_crossings_swapped",
            source: 0,
            old: "  iso p := if p.1 = p.2 then L else PresIso.refl boolEqObs\n",
            new: "  iso p := if p.1 ≠ p.2 then L else PresIso.refl boolEqObs\n",
        },
        Mutation {
            label: "M5_hom_endpoints_swapped",
            source: 0,
            old: "  Hom a b := { f : F.Arr // F.src f = a ∧ F.tgt f = b }\n",
            new: "  Hom a b := { f : F.Arr // F.src f = b ∧ F.tgt f = a }\n",
        },
        Mutation {
            label: "M6_iff_right_side_fixed_to_obstructed",
            source: 0,
            old: "    (∃ s : Sec F, IsNatural F s) ↔ (∃ s : HSec (H F), HIsNatural (H F) s) :=\n",
            new: "    (∃ s : Sec F, IsNatural F s) ↔ (∃ s : HSec (H obstructed), HIsNatural (H obstructed) s) :=\n",
        },
        Mutation {
            label: "M13_iff_right_side_negated",
            source: 0,
            old: "    (∃ s : Sec F, IsNatural F s) ↔ (∃ s : HSec (H F), HIsNatural (H F) s) :=\n",
            new: "    (∃ s : Sec F, IsNatural F s) ↔ ¬ (∃ s : HSec (H F), HIsNatural (H F) s) :=\n",
        },
        Mutation {
            label: "M7_transport_value_wrong",
            source: 0,
            old: "    ((recast h h' K).mapPair v).val = (K.mapPair u).val := by\n",
            new: "    ((recast h h' K).mapPair v).val = v.val := by\n",
        },
        Mutation {
            label: "M8_obstructed_H_has_section",
            source: 0,
            old: "theorem obstructed_H_no_section : ¬ ∃ s : HSec (H obstructed), HIsNatural (H obstructed) s :=\n",
            new: "theorem obstructed_H_no_section : ∃ s : HSec (H obstructed), HIsNatural (H obstructed) s :=\n",
        },
        Mutation {
            label: "M9_clean_H_fixture_swapped",
            source: 0,
            old: "theorem clean_H_has_section : ∃ s : HSec (H clean), HIsNatural (H clean) s :=\n",
            new: "theorem clean_H_has_section : ∃ s : HSec (H obstructed), HIsNatural (H obstructed) s :=\n",
        },
        Mutation {
            label: "M10_hom_cell_empty",
            source: 0,
            old: "    Nonempty ((H (twoFamily L)).Hom x y) :=\n",
            new: "    ((H (twoFamily L)).Hom x y) → False :=\n",
        },
        Mutation {
            label: "M11_hnatural_without_hypothesis",
            source: 0,
            old: "theorem hnatural_of_natural (F : Family X R) (s : Sec F) (hs : IsNatural F s) :\n",
            new: "theorem hnatural_of_natural (F : Family X R) (s : Sec F) :\n",
        },
        Mutation {
            label: "M12_natural_of_hnatural_without_hypothesis",
            source: 0,
            old: "theorem natural_of_hnatural (F : Family X R) (s : HSec (H F)) (hs : HIsNatural (H F) s) :\n",
            new: "theorem natural_of_hnatural (F : Family X R) (s : HSec (H F)) :\n",
        },
    ],
};

#[test]
fn anchors_are_unique() {
    mutations::assert_anchors(&SUITE);
}

#[test]
fn original_compiles() {
    mutations::assert_originals_compile(&SUITE);
}

#[test]
fn mutations_fail_to_compile() {
    mutations::assert_mutations_fail(&SUITE);
}
