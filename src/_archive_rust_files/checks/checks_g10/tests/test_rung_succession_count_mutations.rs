//! Statement mutations of RungSuccessionCount that must fail to compile.
//!
//! Each mutation changes one theorem statement, one hypothesis or one fixture so that a stated
//! fact becomes false. Gated like the other real-Lean mutation tests. The module imports
//! RungRoundCounts (and through it RungIso and the WdpBatch modules), so the mutants compile
//! with plain `lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
//!
//! Ported from `tests/test_rung_succession_count_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/WitnessedDifference/RungSuccessionCount.lean"],
    mutant_file: "RungSuccessionCountMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_size_sub_off_by_one",
            source: 0,
            old: "changes b h = rungElems r - rungElems b := by",
            new: "changes b h = rungElems r - rungElems b + 1 := by",
        },
        Mutation {
            label: "M2_genesis_count_off_by_one",
            source: 0,
            old: "changes genesisRegime h = rungElems r := by",
            new: "changes genesisRegime h = rungElems r + 1 := by",
        },
        Mutation {
            label: "M3_option_form_drops_base",
            source: 0,
            old: "some (rungElems r - rungElems b) := by",
            new: "some (rungElems r) := by",
        },
        Mutation {
            label: "M4_path_free_second_history_from_other_base",
            source: 0,
            old: "(hr' : replayRung h' b = some r) :\n    changes b h = changes b h'",
            new: "(hr' : replayRung h' genesisRegime = some r) :\n    changes b h = changes b h'",
        },
        Mutation {
            label: "M5_order_reversed",
            source: 0,
            old: "changes b h ≤ admittingCount h ∧ admittingCount h ≤ everyCount h :=",
            new: "admittingCount h ≤ changes b h ∧ admittingCount h ≤ everyCount h :=",
        },
        Mutation {
            label: "M6_every_readout_trivialised",
            source: 0,
            old: "F b r = everyCount h := by",
            new: "F b r = everyCount h - everyCount h := by",
        },
        Mutation {
            label: "M7_admitting_readout_trivialised",
            source: 0,
            old: "F b r = admittingCount h := by",
            new: "F b r = admittingCount h - admittingCount h := by",
        },
        Mutation {
            label: "M8_changing_restricted_to_genesis",
            source: 0,
            old: "replayRung h b = some r → changes b h = F r := by",
            new: "replayRung h b = some r → b = genesisRegime → changes b h = F r := by",
        },
        Mutation {
            label: "M9_no_return_drops_changing_hypothesis",
            source: 0,
            old: "(hs : stepRung b e = some b') (hch : b' ≠ b) (hr : replayRung h b' = some r) :",
            new: "(hs : stepRung b e = some b') (hr : replayRung h b' = some r) :",
        },
        Mutation {
            label: "M10_law_fixture_count_three",
            source: 0,
            old: "changes genesisRegime [.admitDatum, .admitForm 1, .supply 0] = 2 ∧",
            new: "changes genesisRegime [.admitDatum, .admitForm 1, .supply 0] = 3 ∧",
        },
        Mutation {
            label: "M11_order_fixture_not_strict",
            source: 0,
            old: "admittingCount [.admitDatum, .supply 0] < everyCount [.admitDatum, .supply 0]",
            new: "admittingCount [.admitDatum] < everyCount [.admitDatum]",
        },
        Mutation {
            label: "M13_changes_le_admitting_strict",
            source: 0,
            old: "changes b h ≤ admittingCount h := by",
            new: "changes b h < admittingCount h := by",
        },
        Mutation {
            label: "M14_no_return_rise_reversed",
            source: 0,
            old: "rungElems b < rungElems r ∧ r ≠ b := by",
            new: "rungElems r < rungElems b ∧ r ≠ b := by",
        },
        Mutation {
            label: "M15_instance_rise_reversed",
            source: 0,
            old: "rungElems genesisRegime < rungElems ⟨1, [1], [], [], []⟩ ∧",
            new: "rungElems ⟨1, [1], [], [], []⟩ < rungElems genesisRegime ∧",
        },
        Mutation {
            label: "M12_stutter_returns_elsewhere",
            source: 0,
            old: "replayRung [] baseR2L = some baseR2L := by",
            new: "replayRung [] baseR2L = some genesisRegime := by",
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
