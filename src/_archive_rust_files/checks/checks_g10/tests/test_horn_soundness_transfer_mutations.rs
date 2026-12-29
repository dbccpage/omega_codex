//! Statement mutations of HornSoundnessTransfer that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement or a fixture so that it
//! becomes false. A mutation that still compiles means the theorem did not carry the
//! content it claims. Gated like the other real-Lean mutation tests. The module imports
//! PrimitiveDifference, so LEAN_PATH points at the built library.
//!
//! Ported from `tests/test_horn_soundness_transfer_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/Logic/HornSoundnessTransfer.lean"],
    mutant_file: "HornSoundnessTransferMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_transfers_iff_no_falsum",
            source: 0,
            old: "    Transfers phi ↔ HasFalsumClause phi := by\n",
            new: "    Transfers phi ↔ ¬ HasFalsumClause phi := by\n",
        },
        Mutation {
            label: "M2_transfer_fixture_empty_set_transfers",
            source: 0,
            old: "    ¬ Transfers [] ∧\n",
            new: "    Transfers [] ∧\n",
        },
        Mutation {
            label: "M3_countermodel_transfers_all_types",
            source: 0,
            old: "    ¬ Transfers [forcesSingleton] :=\n",
            new: "    Transfers [forcesSingleton] :=\n",
        },
        Mutation {
            label: "M4_forces_singleton_head_is_xy",
            source: 0,
            old: "def forcesSingleton : Clause := ⟨[.xx], .atom .ident⟩",
            new: "def forcesSingleton : Clause := ⟨[.xx], .atom .xy⟩",
        },
        Mutation {
            label: "M5_pure_fixture_atom_set_transfers",
            source: 0,
            old: "¬ TransfersAbovePoint [⟨[.xy], .atom .yx⟩] ∧\n",
            new: "TransfersAbovePoint [⟨[.xy], .atom .yx⟩] ∧\n",
        },
        Mutation {
            label: "M6_irrefl_clause_head_is_atom",
            source: 0,
            old: "def irreflClause : Clause := ⟨[.xx], .falsum⟩",
            new: "def irreflClause : Clause := ⟨[.xx], .atom .xx⟩",
        },
        Mutation {
            label: "M7_above_point_needs_no_two_points",
            source: 0,
            old: "    (∃ u v : α, u ≠ v) → Holds r phi → r a b → a ≠ b\n",
            new: "    Holds r phi → r a b → a ≠ b\n",
        },
        Mutation {
            label: "M8_mixed_set_fixture_not_transfer",
            source: 0,
            old: "    Transfers [⟨[], .atom .xy⟩, irreflClause] ∧\n",
            new: "    ¬ Transfers [⟨[], .atom .xy⟩, irreflClause] ∧\n",
        },
        Mutation {
            label: "M9_eval_ident_atom_flipped",
            source: 0,
            old: "  | .ident => x = y\n",
            new: "  | .ident => x ≠ y\n",
        },
        Mutation {
            label: "M10_pure_hypothesis_dropped_in_above_point",
            source: 0,
            old: "theorem pure_above_point_iff_has_falsum (phi : ClauseSet) (hp : Pure phi) :",
            new: "theorem pure_above_point_iff_has_falsum (phi : ClauseSet) (hp : True) :",
        },
        Mutation {
            label: "M11_pure_def_forbids_xx_instead",
            source: 0,
            old: "  c.head ≠ .atom .ident ∧ Atom.ident ∉ c.body\n",
            new: "  c.head ≠ .atom .ident ∧ Atom.xx ∉ c.body\n",
        },
        Mutation {
            label: "M12_decidable_extent_conjunction",
            source: 0,
            old: "    ClauseHolds r forcesSingleton ↔ ((∃ u v : α, u ≠ v) → Irrefl r) := by\n",
            new: "    ClauseHolds r forcesSingleton ↔ ((∃ u v : α, u ≠ v) ∧ Irrefl r) := by\n",
        },
        Mutation {
            label: "M13_converse_conclusion_irrefl_clause",
            source: 0,
            old: "    (r : α → α → Prop) (hphi : Holds r phi) : ClauseHolds r forcesSingleton :=\n",
            new: "    (r : α → α → Prop) (hphi : Holds r phi) : ClauseHolds r irreflClause :=\n",
        },
        Mutation {
            label: "M14_bool_fixture_wrong_target",
            source: 0,
            old: "    (h : Holds r [irreflClause]) : ClauseHolds r forcesSingleton :=\n",
            new: "    (h : Holds r []) : ClauseHolds r forcesSingleton :=\n",
        },
        Mutation {
            label: "M15_full_models_pure_only_one_disjunct_swapped",
            source: 0,
            old: "    (hid : (∀ c ∈ phi, c.head ≠ .atom .ident) ∨ Subsingleton α) :\n",
            new: "    (hid : (∀ c ∈ phi, c.head ≠ .atom .xx) ∨ Subsingleton α) :\n",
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
