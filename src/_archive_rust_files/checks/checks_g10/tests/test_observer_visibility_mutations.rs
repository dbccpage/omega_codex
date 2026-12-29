//! Statement mutations of ObserverVisibility that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement or a negative fixture so the
//! statement becomes false. A mutation that still compiles means the theorem did not
//! carry the content it claims. Gated like the other real-Lean mutation tests. The
//! module imports nothing beyond Lean core, so plain `lean` compiles the mutants.
//!
//! Ported from `tests/test_observer_visibility_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/ObserverVisibility.lean"],
    mutant_file: "ObserverVisibilityMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_edge_list_perturbed",
            source: 0,
            old: "  [(3, 0), (3, 1), (4, 1), (4, 2), (5, 2), (5, 0)]\n",
            new: "  [(3, 0), (3, 1), (4, 1), (4, 2), (5, 2), (5, 5)]\n",
        },
        Mutation {
            label: "M2_three_patch_mass_seven",
            source: 0,
            old: "    sumNu vGauge (patch3_edges.map (cob patch3_s)) = 6 := by\n",
            new: "    sumNu vGauge (patch3_edges.map (cob patch3_s)) = 7 := by\n",
        },
        Mutation {
            label: "M3_scaled_mass_seven_lam",
            source: 0,
            old: "    sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) = 6 * lam.natAbs := by\n",
            new: "    sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) = 7 * lam.natAbs := by\n",
        },
        Mutation {
            label: "M4_scaled_leaks_first_coordinate",
            source: 0,
            old: "  | _ => (0, lam)\n",
            new: "  | _ => (lam, 0)\n",
        },
        Mutation {
            label: "M5_unbounded_gap_reversed",
            source: 0,
            old: "      B < sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) := by\n",
            new: "      sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) < B := by\n",
        },
        Mutation {
            label: "M6_gauge_drops_second_coordinate",
            source: 0,
            old: "def vnu (p : V) : Nat := p.1.natAbs + p.2.natAbs\n",
            new: "def vnu (p : V) : Nat := p.1.natAbs\n",
        },
        Mutation {
            label: "M7_gap_split_wrong_term",
            source: 0,
            old: "    I - maxJ = (I - obs) + (obs - maxJ) := by\n",
            new: "    I - maxJ = (I - obs) + (maxJ - obs) := by\n",
        },
        Mutation {
            label: "M8_disjoint_fragment_max",
            source: 0,
            old: "    j1 + j2 - max j1 j2 = min j1 j2 := by\n",
            new: "    j1 + j2 - max j1 j2 = max j1 j2 := by\n",
        },
        Mutation {
            label: "M9_fixture_unwatched_mass",
            source: 0,
            old: "    sumNu vGauge [((3 : Int), (4 : Int)), (1, 1)] = 9 := by\n",
            new: "    sumNu vGauge [((3 : Int), (4 : Int)), (1, 1)] = 8 := by\n",
        },
        Mutation {
            label: "M11_no_recovery_reversed",
            source: 0,
            old: "      f (Jwatch coord (patch3_edges.map (cob (scaled_s lam)))) <\n        sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) := by\n",
            new: "      sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) <\n        f (Jwatch coord (patch3_edges.map (cob (scaled_s lam)))) := by\n",
        },
        Mutation {
            label: "M12_kernel_cover_exists",
            source: 0,
            old: "    allGreen fs xs ↔ ∀ x ∈ xs, inJointKer fs x :=\n",
            new: "    allGreen fs xs ↔ ∃ x ∈ xs, inJointKer fs x :=\n",
        },
        Mutation {
            label: "M13_trivial_kernel_mass_one",
            source: 0,
            old: "    sumNu NG xs = 0 :=\n  (sumNu_zero_iff NG xs).mpr",
            new: "    sumNu NG xs = 1 :=\n  (sumNu_zero_iff NG xs).mpr",
        },
        Mutation {
            label: "M14_noncontractive_fixture_reversed",
            source: 0,
            old: "    sumNu zGauge [(1 : Int)] < readMass zGauge (fun x : Int => 2 * x) [1] := by\n",
            new: "    readMass zGauge (fun x : Int => 2 * x) [1] < sumNu zGauge [(1 : Int)] := by\n",
        },
        Mutation {
            label: "M10_passivity_reversed",
            source: 0,
            old: "      Jobs NG NH fs xs ≤ sumNu NG xs\n  | [], _ => Nat.zero_le _\n",
            new: "      sumNu NG xs ≤ Jobs NG NH fs xs\n  | [], _ => Nat.zero_le _\n",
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
