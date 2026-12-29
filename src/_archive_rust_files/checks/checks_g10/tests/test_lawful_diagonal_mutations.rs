//! Statement mutations of LawfulDiagonal that must fail to compile.
//!
//! Each mutation changes one definition, one theorem statement or one fixture so that a stated fact
//! becomes false. Gated like the other real-Lean mutation tests. The module imports
//! InternalMetatheory, so the mutants compile with plain `lean` against the built library
//! (`LEAN_PATH=.lake/build/lib/lean`).
//!
//! Ported from `tests/test_lawful_diagonal_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/WitnessedDifference/LawfulDiagonal.lean"],
    mutant_file: "LawfulDiagonalMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_opdiag_appends_nothing",
            source: 0,
            old: "  | some c => { ev c w e with data := (ev c w e).data ++ [0] }\n",
            new: "  | some c => { ev c w e with data := (ev c w e).data ++ [] }\n",
        },
        Mutation {
            label: "M2_lawful_against_wrong_target",
            source: 0,
            old: "  ∀ w e, supp (f w e) = supp (step w e)\n",
            new: "  ∀ w e, supp (f w e) = supp w\n",
        },
        Mutation {
            label: "M3_diag_agrees_at_wrong_event",
            source: 0,
            old: "    supp (diagEvent cs ev genesis (.note 0)) = supp (step genesis (.note 0)) := rfl\n",
            new: "    supp (diagEvent cs ev genesis (.note 0)) = supp (step genesis (.admitTok 0)) := rfl\n",
        },
        Mutation {
            label: "M4_escape_iff_right_side_equal",
            source: 0,
            old: "      (∀ c ∈ cs, ∃ w e, supp (ev c w e) ≠ supp (step w e)) := by\n",
            new: "      (∀ c ∈ cs, ∃ w e, supp (ev c w e) = supp (step w e)) := by\n",
        },
        Mutation {
            label: "M5_no_escape_drops_lawful_code",
            source: 0,
            old: "    {c0 : C} (hc : c0 ∈ cs) (hcode : Lawful (ev c0)) (f : World -> Event -> World)\n",
            new: "    {c0 : C} (hc : c0 ∈ cs) (f : World -> Event -> World)\n",
        },
        Mutation {
            label: "M6_opdiag_claimed_step_unlawful",
            source: 0,
            old: "    ¬ Lawful (opDiag cs ev) := by\n",
            new: "    ¬ Lawful step := by\n",
        },
        Mutation {
            label: "M7_index_world_length_off_by_one",
            source: 0,
            old: "(indexWorld i).data.length = i :=\n",
            new: "(indexWorld i).data.length = i + 1 :=\n",
        },
        Mutation {
            label: "M8_fixture_wrong_event_for_escape",
            source: 0,
            old: "    exact ⟨genesis, .admitTok 0, by decide⟩\n",
            new: "    exact ⟨genesis, .note 0, by decide⟩\n",
        },
        Mutation {
            label: "M9_fixture_opdiag_claimed_lawful",
            source: 0,
            old: "    ¬ Lawful (opDiag [()] (fun _ => step)) :=\n",
            new: "    Lawful (opDiag [()] (fun _ => step)) :=\n",
        },
        Mutation {
            label: "M10_operational_tower_every_function",
            source: 0,
            old: "    ∃ f : World -> Event -> World, ∀ c ∈ cs, ∃ w e, supp (f w e) ≠ supp (ev c w e) :=\n",
            new: "    ∀ f : World -> Event -> World, ∀ c ∈ cs, ∃ w e, supp (f w e) ≠ supp (ev c w e) :=\n",
        },
        Mutation {
            label: "M11_length_helper_plus_two",
            source: 0,
            old: "(ev c w e).data.length + 1 := by\n",
            new: "(ev c w e).data.length + 2 := by\n",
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
