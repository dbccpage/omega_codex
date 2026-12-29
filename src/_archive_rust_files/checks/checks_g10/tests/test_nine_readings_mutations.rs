//! Statement mutations of NineReadings that must fail to compile.
//!
//! Each mutation changes a reading definition, a relation table, a theorem statement,
//! a status-table entry or a tally so that the stated mathematics becomes false.  A
//! mutation that still compiles means the theorem did not carry the content it claims.
//! Gated like the other real-Lean mutation tests.  The module imports
//! WitnessedDifference.ApartnessSchemaPrices, built in `.lake/build/lib/lean`.
//!
//! Ported from `tests/test_nine_readings_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/WitnessedDifference/NineReadings.lean"],
    mutant_file: "NineReadingsMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_edge_loop",
            source: 0,
            old: "def d2r : Fin 2 → Fin 2 → Prop := fun x y => x = 0 ∧ y = 1\n",
            new: "def d2r : Fin 2 → Fin 2 → Prop := fun x y => x = 0 ∧ y = 0\n",
        },
        Mutation {
            label: "M2_tri_made_cotransitive",
            source: 0,
            old: "def triR : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 1\n",
            new: "def triR : Fin 3 → Fin 3 → Prop := fun x y => x ≠ y\n",
        },
        Mutation {
            label: "M3_a_implies_d_from_w",
            source: 0,
            old: "theorem imp_a_d : ∀ S : Setting, A S → D S := fun S h =>\n",
            new: "theorem imp_a_d : ∀ S : Setting, W S → D S := fun S h =>\n",
        },
        Mutation {
            label: "M4_d_endpoint_collapsed",
            source: 0,
            old: "  ¬ ∃ p : Unit → S.X, p () = S.a ∧ p () = S.b\n",
            new: "  ¬ ∃ p : Unit → S.X, p () = S.a ∧ p () = S.a\n",
        },
        Mutation {
            label: "M5_f_drops_protection",
            source: 0,
            old: "def F (S : Setting) : Prop := A S ∧ S.ret S.a S.b ∧ S.prot S.a S.b\n",
            new: "def F (S : Setting) : Prop := A S ∧ S.ret S.a S.b ∧ S.ret S.a S.b\n",
        },
        Mutation {
            label: "M6_merger_not_constant",
            source: 0,
            old: "def constZero : Fin 2 → Fin 2 := fun _ => 0\n",
            new: "def constZero : Fin 2 → Fin 2 := fun x => x\n",
        },
        Mutation {
            label: "M7_open_cell_called_implication",
            source: 0,
            old: "  | .a, .bl => .open_\n",
            new: "  | .a, .bl => .imp\n",
        },
        Mutation {
            label: "M8_countermodel_cell_called_implication",
            source: 0,
            old: "  | .bs, .bc => .counter\n",
            new: "  | .bs, .bc => .imp\n",
        },
        Mutation {
            label: "M9_tally_off_by_one",
            source: 0,
            old: "tally .imp = 17 ∧",
            new: "tally .imp = 18 ∧",
        },
        Mutation {
            label: "M10_bl_iff_wrong_reading",
            source: 0,
            old: "    Bl S ↔ A S :=\n",
            new: "    Bl S ↔ W S :=\n",
        },
        Mutation {
            label: "M11_open_cell_decidable_target_changed",
            source: 0,
            old: "∃ _ : (∀ x y, Decidable (S.r x y)), A S ∧ ¬ Bl S := by",
            new: "∃ _ : (∀ x y, Decidable (S.r x y)), A S ∧ ¬ Bc S := by",
        },
        Mutation {
            label: "M12_factorization_iff_ne",
            source: 0,
            old: "    (∃ p : Unit → α, p () = a ∧ p () = b) ↔ a = b := by\n",
            new: "    (∃ p : Unit → α, p () = a ∧ p () = b) ↔ a ≠ b := by\n",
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
