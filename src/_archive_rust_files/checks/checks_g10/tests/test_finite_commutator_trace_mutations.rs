//! Statement mutations of FiniteCommutatorTrace that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports nothing beyond Lean core, so the mutants compile with plain
//! `lean` and no library build is needed first.
//!
//! Ported from `tests/test_finite_commutator_trace_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/FiniteCommutatorTrace.lean"],
    mutant_file: "FiniteCommutatorTraceMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_trace_scalar_off_by_one",
            source: 0,
            old: "theorem trace_scalar (n : Nat) (c : Int) : trace (scalarId n c) = (n : Int) * c := by\n",
            new: "theorem trace_scalar (n : Nat) (c : Int) : trace (scalarId n c) = ((n : Int) + 1) * c := by\n",
        },
        Mutation {
            label: "M2_matrix_entry_changed",
            source: 0,
            old: "def mA : Mat 2 := fun i j => [[1, 2], [3, 4]][i.val]![j.val]!\n",
            new: "def mA : Mat 2 := fun i j => [[1, 2], [3, 5]][i.val]![j.val]!\n",
        },
        Mutation {
            label: "M3_no_ccr_drops_dimension_hypothesis",
            source: 0,
            old: "theorem no_ccr {n : Nat} (hn : 0 < n) {c : Int} (hc : c ≠ 0) (Q P : Mat n) :\n",
            new: "theorem no_ccr {n : Nat} {c : Int} (hc : c ≠ 0) (Q P : Mat n) :\n",
        },
        Mutation {
            label: "M4_commutator_trace_one",
            source: 0,
            old: "theorem trace_commutator {n : Nat} (A B : Mat n) : trace (comm A B) = 0 := by\n",
            new: "theorem trace_commutator {n : Nat} (A B : Mat n) : trace (comm A B) = 1 := by\n",
        },
        Mutation {
            label: "M5_product_transposed",
            source: 0,
            old: "def mul {n : Nat} (A B : Mat n) : Mat n := fun i j => fsum n (fun k => A i k * B k j)\n",
            new: "def mul {n : Nat} (A B : Mat n) : Mat n := fun i j => fsum n (fun k => A i k * B j k)\n",
        },
        Mutation {
            label: "M6_commuting_fixture_wrong_scalar",
            source: 0,
            old: "theorem ccr_c_zero (n : Nat) (Q : Mat n) : IsCCR 0 Q Q := by\n",
            new: "theorem ccr_c_zero (n : Nat) (Q : Mat n) : IsCCR 1 Q Q := by\n",
        },
        Mutation {
            label: "M7_scalar_matrix_off_diagonal",
            source: 0,
            old: "def scalarId (n : Nat) (c : Int) : Mat n := fun i j => if i = j then c else 0\n",
            new: "def scalarId (n : Nat) (c : Int) : Mat n := fun i j => if i = j then c else 1\n",
        },
        Mutation {
            label: "M8_commutator_fixture_sign",
            source: 0,
            old: "comm mE mF 0 0 = 1 ∧ comm mE mF 1 1 = -1 ∧",
            new: "comm mE mF 0 0 = 1 ∧ comm mE mF 1 1 = 1 ∧",
        },
        Mutation {
            label: "M9_trace_swap_wrong_product",
            source: 0,
            old: "theorem trace_mul_comm {n : Nat} (A B : Mat n) : trace (mul A B) = trace (mul B A) := by\n",
            new: "theorem trace_mul_comm {n : Nat} (A B : Mat n) : trace (mul A B) = trace (mul A A) := by\n",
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
