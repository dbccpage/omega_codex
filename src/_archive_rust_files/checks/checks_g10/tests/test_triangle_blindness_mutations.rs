//! Statement mutations of TriangleBlindness that must fail to compile.
//!
//! Each mutation changes a theorem statement, a fixture table entry or a definition so that
//! the statement becomes false. A mutation that still compiles means the theorem
//! did not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports nothing beyond Lean core, so the mutants compile with plain
//! `lean` and no library build is needed first.
//!
//! Ported from `tests/test_triangle_blindness_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/TriangleBlindness.lean"],
    mutant_file: "TriangleBlindnessMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_three_total_nonzero",
            source: 0,
            old: "(around e 0 1 2 = 0 ∧ twoWay e 0 1 + twoWay e 1 2 + twoWay e 0 2 = 0) := by\n",
            new: "(around e 0 1 2 = 0 ∧ twoWay e 0 1 + twoWay e 1 2 + twoWay e 0 2 = 1) := by\n",
        },
        Mutation {
            label: "M2_blind_three_entry",
            source: 0,
            old: "  | 0, 2 => 1\n",
            new: "  | 0, 2 => 2\n",
        },
        Mutation {
            label: "M3_four_total_one",
            source: 0,
            old: "      twoWay e 0 1 + twoWay e 0 2 + twoWay e 0 3 = 0 := by\n",
            new: "      twoWay e 0 1 + twoWay e 0 2 + twoWay e 0 3 = 1 := by\n",
        },
        Mutation {
            label: "M4_five_bound_four",
            source: 0,
            old: "theorem blind_five {n : Nat} {e : Nat → Nat → Int} (hn : 5 ≤ n)",
            new: "theorem blind_five {n : Nat} {e : Nat → Nat → Int} (hn : 4 ≤ n)",
        },
        Mutation {
            label: "M5_two_triples_two_way",
            source: 0,
            old: "  | 3, 2 => -1\n",
            new: "  | 3, 2 => 1\n",
        },
        Mutation {
            label: "M6_arc_around_zero",
            source: 0,
            old: "around arcTbl 0 1 2 = 1 ∧\n",
            new: "around arcTbl 0 1 2 = 0 ∧\n",
        },
        Mutation {
            label: "M7_loop_table_zero",
            source: 0,
            old: "def loopTbl (x y : Nat) : Int := if x = y then 1 else 0",
            new: "def loopTbl (x y : Nat) : Int := if x = y then 0 else 0",
        },
        Mutation {
            label: "M8_blind_four_entry",
            source: 0,
            old: "  | 3, 1 => -1\n",
            new: "  | 3, 1 => 1\n",
        },
        Mutation {
            label: "M9_third_triple_vanishes",
            source: 0,
            old: "      around twoTriples 0 2 3 = 1 ∧ ¬ Nothing 4 twoTriples := by",
            new: "      around twoTriples 0 2 3 = 0 ∧ ¬ Nothing 4 twoTriples := by",
        },
        Mutation {
            label: "M10_nothing_drops_loops",
            source: 0,
            old: "  (∀ x, x < n → e x x = 0) ∧ (∀ x, x < n → ∀ y, y < n → twoWay e x y = 0) ∧",
            new: "  (∀ x, x < n → e x x = e x x) ∧ (∀ x, x < n → ∀ y, y < n → twoWay e x y = 0) ∧",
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
