//! Statement mutations of PrefixThreads that must fail to compile.
//!
//! Each mutation changes one theorem statement, one definition or one fixture so that a
//! stated fact becomes false. A mutation that still compiles means the module did not carry
//! the content it claims. Gated like the other real-Lean mutation tests. The module imports
//! WitnessedDifference.ObserverResolution, so the mutants compile with plain `lean` against
//! the built library (`LEAN_PATH=.lake/build/lib/lean`).
//!
//! Ported from `tests/test_prefix_threads_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/PrefixThreads.lean"],
    mutant_file: "PrefixThreadsMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_eventual_family_reads_one_at_scale_two",
            source: 0,
            old: "  fun _ => if n = 1 then 1 else 0\n",
            new: "  fun _ => if n = 2 then 1 else 0\n",
        },
        Mutation {
            label: "M2_orbit_bound_strict",
            source: 0,
            old: "    ∃ i k, 0 < k ∧ i + k ≤ n ∧ ∀ t, orbit g x (i + k + t) = orbit g x (i + t) := by\n",
            new: "    ∃ i k, 0 < k ∧ i + k < n ∧ ∀ t, orbit g x (i + k + t) = orbit g x (i + t) := by\n",
        },
        Mutation {
            label: "M3_cycle_lower_bound_off_by_one",
            source: 0,
            old: "    (h : ∀ t, orbit (cyc n) 0 (i + k + t) = orbit (cyc n) 0 (i + t)) : n ≤ i + k := by\n",
            new: "    (h : ∀ t, orbit (cyc n) 0 (i + k + t) = orbit (cyc n) 0 (i + t)) : n + 1 ≤ i + k := by\n",
        },
        Mutation {
            label: "M4_cycle_wraps_to_one",
            source: 0,
            old: "def cyc (n y : Nat) : Nat := if y + 1 = n then 0 else y + 1\n",
            new: "def cyc (n y : Nat) : Nat := if y + 1 = n then 1 else y + 1\n",
        },
        Mutation {
            label: "M5_twin_fixture_hi_tail_one",
            source: 0,
            old: "(twinHi 2 0 (fun _ => 0) 0 (by decide) 2 = 0) ∧\n",
            new: "(twinHi 2 0 (fun _ => 0) 0 (by decide) 2 = 1) ∧\n",
        },
        Mutation {
            label: "M6_valuation_fixture_hi_off_by_one",
            source: 0,
            old: "    dval 2 (twinHi 2 0 (fun _ => 0) 0 (by decide)) 3 = 4 := by\n",
            new: "    dval 2 (twinHi 2 0 (fun _ => 0) 0 (by decide)) 3 = 5 := by\n",
        },
        Mutation {
            label: "M7_valuation_difference_two",
            source: 0,
            old: "    dval c (twinHi c p w a ha) (p + 1 + k) = dval c (twinLo c p w a ha) (p + 1 + k) + 1 := by\n",
            new: "    dval c (twinHi c p w a ha) (p + 1 + k) = dval c (twinLo c p w a ha) (p + 1 + k) + 2 := by\n",
        },
        Mutation {
            label: "M8_upper_twin_not_incremented",
            source: 0,
            old: "else if i = p then ⟨a + 1, ha⟩ else",
            new: "else if i = p then ⟨a, by omega⟩ else",
        },
        Mutation {
            label: "M9_shift_window_three_prefix_collapsed",
            source: 0,
            old: "    ∃ φ : List Nat → List Nat, ∀ t : List Nat, (t.drop 1).take 2 = φ (t.take 3) :=\n",
            new: "    ∃ φ : List Nat → List Nat, ∀ t : List Nat, (t.drop 1).take 2 = φ (t.take 1) :=\n",
        },
        Mutation {
            label: "M10_shift_prefix_unshifted",
            source: 0,
            old: "  fun i => toSeq t (i.1 + 1)\n",
            new: "  fun i => toSeq t i.1\n",
        },
        Mutation {
            label: "M11_succ_orbit_off_by_one",
            source: 0,
            old: "theorem orbit_succ (t : Nat) : orbit (fun y => y + 1) 0 t = t := by\n",
            new: "theorem orbit_succ (t : Nat) : orbit (fun y => y + 1) 0 t = t + 1 := by\n",
        },
        Mutation {
            label: "M12_step_applied_twice",
            source: 0,
            old: "  fun i => F (w i)\n",
            new: "  fun i => F (F (w i))\n",
        },
        Mutation {
            label: "M13_toSeq_reads_entry_zero",
            source: 0,
            old: "  t.1 (i + 1) ⟨i, Nat.lt_succ_self i⟩\n",
            new: "  t.1 (i + 1) ⟨0, Nat.zero_lt_succ i⟩\n",
        },
        Mutation {
            label: "M14_list_shift_window_three",
            source: 0,
            old: "    ¬ ∃ φ : List Nat → List Nat, ∀ t : List Nat, (t.drop 1).take 2 = φ (t.take 2) := by\n",
            new: "    ¬ ∃ φ : List Nat → List Nat, ∀ t : List Nat, (t.drop 1).take 2 = φ (t.take 3) := by\n",
        },
        Mutation {
            label: "M15_restrict_even_reads_odd_scale",
            source: 0,
            old: "  ⟨fun m => t.1 (2 * m), fun m => by\n",
            new: "  ⟨fun m => t.1 (2 * m + 1), fun m => by\n",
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
