//! Statement mutations of DiagonalFlip that must fail to compile.
//!
//! Each mutation changes the diagonal definition, the flip, a theorem statement, or a negative
//! fixture so that the statement becomes false. A mutation that still compiles means the
//! theorem did not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports nothing beyond Lean core, so plain `lean` compiles the mutants.
//!
//! Ported from `tests/test_diagonal_flip_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/DiagonalFlip.lean"],
    mutant_file: "DiagonalFlipMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_diagonal_without_flip",
            source: 0,
            old: "  fun i => flip (F i i)\n",
            new: "  fun i => F i i\n",
        },
        Mutation {
            label: "M2_flip_fixes_zero",
            source: 0,
            old: "  if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩\n",
            new: "  if x.val = 0 then ⟨0, by omega⟩ else ⟨0, by omega⟩\n",
        },
        Mutation {
            label: "M3_bool_instance_identity_flip",
            source: 0,
            old: "  no_onto_family (fun b => !b) not_fixed_point_free F\n",
            new: "  no_onto_family (fun b => b) not_fixed_point_free F\n",
        },
        Mutation {
            label: "M4_not_fixed_point_free_false",
            source: 0,
            old: "theorem not_fixed_point_free : ∀ b : Bool, (!b) ≠ b := by decide\n",
            new: "theorem not_fixed_point_free : ∀ b : Bool, (!b) = b := by decide\n",
        },
        Mutation {
            label: "M5_fin_bound_weakened",
            source: 0,
            old: "theorem fin_family_not_onto (c : Nat) (hc : 2 ≤ c) (S : Nat -> Nat -> Fin c) :\n",
            new: "theorem fin_family_not_onto (c : Nat) (hc : 1 ≤ c) (S : Nat -> Nat -> Fin c) :\n",
        },
        Mutation {
            label: "M6_unit_fixture_not_onto",
            source: 0,
            old: "    ∀ g : Nat -> Unit, ∃ n, (fun (_ _ : Nat) => ()) n = g :=\n",
            new: "    ∀ g : Nat -> Unit, ∃ n, (fun (_ _ : Nat) => ()) n ≠ g :=\n",
        },
        Mutation {
            label: "M7_fin_one_fixture_two",
            source: 0,
            old: "    ∀ g : Nat -> Fin 1, ∃ n, (fun (_ _ : Nat) => (0 : Fin 1)) n = g := by\n",
            new: "    ∀ g : Nat -> Fin 2, ∃ n, (fun (_ _ : Nat) => (0 : Fin 2)) n = g := by\n",
        },
        Mutation {
            label: "M8_self_hosting_dropped_negation",
            source: 0,
            old: "    ¬ ∃ code : Nat, ∀ n : Nat, eval code n = !(eval n n) := by\n",
            new: "    ¬ ∃ code : Nat, ∀ n : Nat, eval code n = (eval n n) := by\n",
        },
        Mutation {
            label: "M10_instance_dropped_negation",
            source: 0,
            old: "    ¬ ∃ c0 : Code, ∀ x : Code, eval c0 x = !(eval x x) := by\n",
            new: "    ¬ ∃ c0 : Code, ∀ x : Code, eval c0 x = (eval x x) := by\n",
        },
        Mutation {
            label: "M11_seq_witness_row_equal",
            source: 0,
            old: "    ∃ d : Nat -> Fin c, ∀ n, S n ≠ d :=\n",
            new: "    ∃ d : Nat -> Fin c, ∀ n, S n = d :=\n",
        },
        Mutation {
            label: "M9_identity_flip_fixture_ne",
            source: 0,
            old: "    ∃ i : Nat, (fun (_ _ : Nat) => true) i = diagFlip (fun b : Bool => b) (fun (_ _ : Nat) => true) :=\n",
            new: "    ∃ i : Nat, (fun (_ _ : Nat) => true) i = diagFlip (fun b : Bool => !b) (fun (_ _ : Nat) => true) :=\n",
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
