//! Statement mutations of ObserverRedundancy that must fail to compile.
//!
//! Each mutation changes a threshold, a count definition, a theorem statement or a
//! negative fixture so that the statement becomes false. A mutation that still compiles
//! means the theorem did not carry the content it claims. Gated like the other real-Lean
//! mutation tests. The module imports nothing beyond Lean core, so the mutants compile
//! with plain `lean`.
//!
//! Ported from `tests/test_observer_redundancy_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/ObserverRedundancy.lean"],
    mutant_file: "ObserverRedundancyMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_replacement_threshold_k",
            source: 0,
            old: "      ∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → k + 1 ≤ redundancy Q x y := by\n  constructor\n  · intro h x hx y hy hne\n    by_cases hle : k + 1 ≤ redundancy Q x y\n    · exact hle\n    · exfalso\n      have hk := h (blunt",
            new: "      ∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → k + 2 ≤ redundancy Q x y := by\n  constructor\n  · intro h x hx y hy hne\n    by_cases hle : k + 1 ≤ redundancy Q x y\n    · exact hle\n    · exfalso\n      have hk := h (blunt",
        },
        Mutation {
            label: "M2_deletion_threshold_k",
            source: 0,
            old: "theorem deletion_robust_iff (D : List Nat) (Q : List Pres) (q : Pres) (k : Nat) :\n    (∀ K, Del k Q K → Knows D K q) ↔\n      ∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → k + 1 ≤ redundancy Q x y := by\n",
            new: "theorem deletion_robust_iff (D : List Nat) (Q : List Pres) (q : Pres) (k : Nat) :\n    (∀ K, Del k Q K → Knows D K q) ↔\n      ∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → k ≤ redundancy Q x y := by\n",
        },
        Mutation {
            label: "M3_knows_needs_two_seats",
            source: 0,
            old: "q x ≠ q y → 0 < redundancy Q x y := by\n  constructor\n  · intro h x hx y hy hne\n    exact (redundancy_pos_iff_not_sigEq",
            new: "q x ≠ q y → 1 < redundancy Q x y := by\n  constructor\n  · intro h x hx y hy hne\n    exact (redundancy_pos_iff_not_sigEq",
        },
        Mutation {
            label: "M4_sepcount_weight_two",
            source: 0,
            old: "def sepCount (m : Pres) (x y : Nat) : Nat := if m x = m y then 0 else 1\n",
            new: "def sepCount (m : Pres) (x y : Nat) : Nat := if m x = m y then 0 else 2\n",
        },
        Mutation {
            label: "M5_removal_not_strict",
            source: 0,
            old: "        redundancy R x y < redundancy (K ++ R) x y := by\n",
            new: "        redundancy R x y ≤ redundancy (K ++ R) x y := by\n",
        },
        Mutation {
            label: "M6_extension_fixture_harmless_point",
            source: 0,
            old: "Knows [0, 2] [half] parity ∧ ¬ Knows ([0, 2] ++ [1]) [half] parity := by\n",
            new: "Knows [0, 2] [half] parity ∧ ¬ Knows ([0, 2] ++ [4]) [half] parity := by\n",
        },
        Mutation {
            label: "M7_swap02_not_involution",
            source: 0,
            old: "def swap02 (x : Nat) : Nat := if x = 0 then 2 else if x = 2 then 0 else x\n",
            new: "def swap02 (x : Nat) : Nat := if x = 0 then 3 else if x = 2 then 0 else x\n",
        },
        Mutation {
            label: "M8_duplicated_family_threshold",
            source: 0,
            old: "    (∀ Q', Repl 1 [parity, half, parity, half] Q' → Knows [0, 1, 2, 3] Q' (fun x => x)) ∧\n",
            new: "    (∀ Q', Repl 2 [parity, half, parity, half] Q' → Knows [0, 1, 2, 3] Q' (fun x => x)) ∧\n",
        },
        Mutation {
            label: "M9_break_witness_not_breaking",
            source: 0,
            old: "    ¬ Knows [0, 1, 2, 3] [fun _ => 0, half] (fun x => x) := by\n",
            new: "    ¬ Knows [0, 1, 2, 3] [parity, half] (fun x => x) := by\n",
        },
        Mutation {
            label: "M11_swap12_replaced_by_swap02",
            source: 0,
            old: "    ¬ Knows [0, 1, 2, 3] [fun x => parity (swap12 x), half] (fun x => x) := by\n  refine",
            new: "    ¬ Knows [0, 1, 2, 3] [fun x => parity (swap02 x), half] (fun x => x) := by\n  refine",
        },
        Mutation {
            label: "M10_removal_count_fixture",
            source: 0,
            old: "    Knows [0, 1] [fun x => x] (fun x => x) ∧\n    ¬ (∀ x, x ∈ [0, 1]",
            new: "    Knows [0, 1] [fun _ => 0] (fun x => x) ∧\n    ¬ (∀ x, x ∈ [0, 1]",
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
