//! Statement mutations of RungIso that must fail to compile.
//!
//! Each mutation changes one theorem statement, one definition, one table entry or one
//! fixture so that a stated fact becomes false. A mutation that still compiles means the
//! module did not carry the content it claims. Gated like the other real-Lean mutation
//! tests. The module imports WdpBatch9, WdpBatch10 and WdpBatch11, so the mutants compile
//! with plain `lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
//!
//! Ported from `tests/test_rung_iso_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/WitnessedDifference/RungIso.lean"],
    mutant_file: "RungIsoMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_iso_data_off_by_one",
            source: 0,
            old: "theorem iso_data {r s : RungRegime} (σ : Iso r s) : r.data = s.data :=\n",
            new: "theorem iso_data {r s : RungRegime} (σ : Iso r s) : r.data + 1 = s.data :=\n",
        },
        Mutation {
            label: "M2_size_iso_off_by_one",
            source: 0,
            old: "    rungElems r = rungElems s :=\n  WitnessedDifference.WdpBatch11.size_iso (components_iso hr hs σ)\n",
            new: "    rungElems r + 1 = rungElems s :=\n  WitnessedDifference.WdpBatch11.size_iso (components_iso hr hs σ)\n",
        },
        Mutation {
            label: "M3_inst_fixture_listed_once",
            source: 0,
            old: "def instTwice : RungRegime := ⟨1, [1], [(0, [0]), (0, [0])], [], []⟩\n",
            new: "def instTwice : RungRegime := ⟨1, [1], [(0, [0])], [], []⟩\n",
        },
        Mutation {
            label: "M4_iso_reqs_unsorted",
            source: 0,
            old: "  reqs_fwd : ∀ q ∈ r.reqs, sortPair (dmap q.1, dmap q.2) ∈ s.reqs\n",
            new: "  reqs_fwd : ∀ q ∈ r.reqs, (dmap q.1, dmap q.2) ∈ s.reqs\n",
        },
        Mutation {
            label: "M5_wf_arity_floor_two",
            source: 0,
            old: "  (∀ a ∈ r.forms, 1 ≤ a)\n",
            new: "  (∀ a ∈ r.forms, 2 ≤ a)\n",
        },
        Mutation {
            label: "M6_uniform_fixture_bool_flipped",
            source: 0,
            old: "    hasDemandBool indexReader12Stake swapB = false ∧\n",
            new: "    hasDemandBool indexReader12Stake swapB = true ∧\n",
        },
        Mutation {
            label: "M7_fixture_with_admitted_datum",
            source: 0,
            old: "    ¬ separable twoPoint (foldOutside.dmap 0) (foldOutside.dmap 5) ∧\n",
            new: "    ¬ separable twoPoint (foldOutside.dmap 0) (foldOutside.dmap 1) ∧\n",
        },
        Mutation {
            label: "M8_swap_table_not_bijective",
            source: 0,
            old: "  if d = 0 then 2 else if d = 2 then 0 else d\n",
            new: "  if d = 0 then 1 else if d = 2 then 0 else d\n",
        },
        Mutation {
            label: "M9_first_count_three",
            source: 0,
            old: "    IsFirstDemandIndex (DemandAt allApartStake genesisRegime isoHistoryA) 5 2 ∧\n",
            new: "    IsFirstDemandIndex (DemandAt allApartStake genesisRegime isoHistoryA) 5 3 ∧\n",
        },
        Mutation {
            label: "M10_separable_iso_wrong_image",
            source: 0,
            old: "    separable r d d' ↔ separable s (σ.dmap d) (σ.dmap d') := by\n",
            new: "    separable r d d' ↔ separable s (σ.dmap d) (σ.dmap d) := by\n",
        },
        Mutation {
            label: "M11_reqs_need_wf_reversed_inequality",
            source: 0,
            old: "    reqOnce.reqs.length < reqReversed.reqs.length :=\n",
            new: "    reqReversed.reqs.length < reqOnce.reqs.length :=\n",
        },
        Mutation {
            label: "M12_unary_reading_flipped",
            source: 0,
            old: "    wf binaryForm ∧ separable binaryForm 0 1 ∧ unarySeparatedBool binaryForm 0 1 = false ∧\n",
            new: "    wf binaryForm ∧ separable binaryForm 0 1 ∧ unarySeparatedBool binaryForm 0 1 = true ∧\n",
        },
        Mutation {
            label: "M13_matched_first_counts_equal_without_uniform",
            source: 0,
            old: "    firstDemandIndexOpt same12Stake genesisRegime lateHistoryB = some 5 ∧\n",
            new: "    firstDemandIndexOpt same12Stake genesisRegime lateHistoryB = some 6 ∧\n",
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
