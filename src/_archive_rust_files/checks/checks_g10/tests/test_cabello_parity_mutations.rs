//! Statement mutations of CabelloParity that must fail to compile.
//!
//! Each mutation changes the shared ray or context table, the slot count, a theorem
//! statement, or a negative fixture. A mutation that still compiles means the theorem
//! did not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports nothing beyond Lean core, so the mutants compile with plain
//! `lean` and no library build is needed first.
//!
//! Ported from `tests/test_cabello_parity_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/CabelloParity.lean"],
    mutant_file: "CabelloParityMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_degree_three",
            source: 0,
            old: "theorem all_rays_degree_two : ∀ i : Fin 18, degree context i = 2 := by decide\n",
            new: "theorem all_rays_degree_two : ∀ i : Fin 18, degree context i = 3 := by decide\n",
        },
        Mutation {
            label: "M2_context_nonorthogonal",
            source: 0,
            old: "  | 8 => ⟨6, 12, 15, 17⟩\n",
            new: "  | 8 => ⟨6, 12, 15, 16⟩\n",
        },
        Mutation {
            label: "M3_ray_perturbed",
            source: 0,
            old: "  [⟨1, 1, 1, 1⟩,\n",
            new: "  [⟨1, 1, 1, 0⟩,\n",
        },
        Mutation {
            label: "M4_hits_drops_slot",
            source: 0,
            old: "  (if t.a = i then 1 else 0) + (if t.b = i then 1 else 0) +\n",
            new: "  (if t.b = i then 1 else 0) + (if t.b = i then 1 else 0) +\n",
        },
        Mutation {
            label: "M5_total_thrice",
            source: 0,
            old: "theorem total_eq_twice_ray_sum (v : Fin 18 → Nat) : totalSum context v = 2 * raySum v := by\n",
            new: "theorem total_eq_twice_ray_sum (v : Fin 18 → Nat) : totalSum context v = 3 * raySum v := by\n",
        },
        Mutation {
            label: "M6_obstruction_even_target",
            source: 0,
            old: "    ¬ ∃ v : Fin 18 → Nat, ∀ k : Fin 9, (context k).sum v = 1 := by\n",
            new: "    ¬ ∃ v : Fin 18 → Nat, ∀ k : Fin 9, (context k).sum v = 2 := by\n",
        },
        Mutation {
            label: "M7_dropped_wrong_ray",
            source: 0,
            old: "    degree droppedContext 6 = 1 ∧ ¬ ∀ i : Fin 18, degree droppedContext i = 2 := by decide\n",
            new: "    degree droppedContext 7 = 1 ∧ ¬ ∀ i : Fin 18, degree droppedContext i = 2 := by decide\n",
        },
        Mutation {
            label: "M8_dropped_witness_short",
            source: 0,
            old: "  if i = 9 ∨ i = 10 ∨ i = 15 ∨ i = 16 ∨ i = 17 then 1 else 0\n",
            new: "  if i = 9 ∨ i = 10 ∨ i = 15 ∨ i = 16 then 1 else 0\n",
        },
        Mutation {
            label: "M9_h020_index_swapped",
            source: 0,
            old: "  [10, 17, 16, 8, 9, 5, 1, 6, 14, 7, 15, 2, 4, 3, 11, 12, 0, 13]\n",
            new: "  [17, 10, 16, 8, 9, 5, 1, 6, 14, 7, 15, 2, 4, 3, 11, 12, 0, 13]\n",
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
