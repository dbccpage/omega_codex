//! Statement mutations of the corrected stake-rule observable tables that must fail to compile.
//!
//! Legacy integration wave 2, slice S25. `WdpBatch9.primaryObservable` had `E7` and `E9`
//! on the wrong observables and `WdpBatch12.ruleObsCount` gave `E8` and `E9` two observables.
//! Each mutation below puts one of the old entries back, or changes one of the counts the
//! corrected tables give, and the consistency theorems must then fail. A mutation that still
//! compiles means the theorems do not pin the tables. Gated like the other real-Lean
//! mutation tests. `WdpBatch12` imports `WdpBatch11`, so run `lake build WitnessedDifference`
//! first; the mutants are compiled with plain `lean` against that build.
//!
//! Ported from `tests/test_wdp_batch9_12_observables_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/WitnessedDifference/WdpBatch9.lean", "fm/lean/WitnessedDifference/WdpBatch12.lean"],
    mutant_file: "WdpBatchObservableMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_primary_e7_back_to_class_count",
            source: 0,
            old: "  | .E7 => .profileEmptiness\n",
            new: "  | .E7 => .classCount\n",
        },
        Mutation {
            label: "M2_primary_e9_back_to_profile_equality",
            source: 0,
            old: "  | .E9 => .classCount\n",
            new: "  | .E9 => .profileEquality\n",
        },
        Mutation {
            label: "M3_e8_reads_two",
            source: 0,
            old: "  | .E8 => [.requirementPattern]\n",
            new: "  | .E8 => [.requirementPattern, .profileEquality]\n",
        },
        Mutation {
            label: "M4_e7_reads_class_count",
            source: 0,
            old: "  | .E7 => [.profileEmptiness]\n",
            new: "  | .E7 => [.classCount]\n",
        },
        Mutation {
            label: "M5_e6_reads_one",
            source: 0,
            old: "  | .E6 => [.profileSize, .pairOrbitMembership]\n",
            new: "  | .E6 => [.profileSize]\n",
        },
        Mutation {
            label: "M6_e9_reads_requirement_pattern",
            source: 0,
            old: "  | .E9 => [.classCount]\n",
            new: "  | .E9 => [.requirementPattern]\n",
        },
        Mutation {
            label: "M7_count_six_back_to_twelve",
            source: 1,
            old: "    (allEngines.filter (fun e => engineCapCount1 e == 6)).length = 16 ∧\n",
            new: "    (allEngines.filter (fun e => engineCapCount1 e == 6)).length = 12 ∧\n",
        },
        Mutation {
            label: "M8_literal_count_seven_back_to_twenty_four",
            source: 1,
            old: "    (seedLiteralEngines.filter (fun e => engineCapCount1 e == 7)).length = 32 ∧\n",
            new: "    (seedLiteralEngines.filter (fun e => engineCapCount1 e == 7)).length = 24 ∧\n",
        },
        Mutation {
            label: "M9_rule_obs_count_inflated",
            source: 1,
            old: "  (ruleObservables r).length\n",
            new: "  (ruleObservables r).length + 1\n",
        },
    ],
};

#[test]
fn anchors_are_unique() {
    mutations::assert_anchors(&SUITE);
}

#[test]
fn originals_compile() {
    mutations::assert_originals_compile(&SUITE);
}

#[test]
fn mutations_fail_to_compile() {
    mutations::assert_mutations_fail(&SUITE);
}
