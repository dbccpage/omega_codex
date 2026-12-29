//! Statement mutations of RequirementChannel that must fail to compile.
//!
//! Each mutation flips a guard, drops the success condition, or negates a
//! fixture. A mutation that still compiles means the theorem did not carry the
//! content it claims. Gated like the other real-Lean mutation tests.
//!
//! Ported from `tests/test_requirement_channel_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Studies/RequirementChannel.lean"],
    mutant_file: "RequirementChannelMutant.lean",
    lake_build: Some("InternalMetatheory"),
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_append_iff_guard_false",
            source: 0,
            old: "    (step w (.require i j)).reqs = w.reqs ++ [(i, j)] ↔ reqOkB w i j = true := by\n",
            new: "    (step w (.require i j)).reqs = w.reqs ++ [(i, j)] ↔ reqOkB w i j = false := by\n",
        },
        Mutation {
            label: "M2_replay_iff_bare_occurrence",
            source: 0,
            old: "    p ∈ (replay h genesis).reqs ↔ SuccessfulRequire h p := by\n",
            new: "    p ∈ (replay h genesis).reqs ↔ Event.require p.1 p.2 ∈ h := by\n",
        },
        Mutation {
            label: "M3_successful_drops_guard",
            source: 0,
            old: "    h = pre ++ Event.require p.1 p.2 :: post ∧\n      reqOkB (replay pre genesis) p.1 p.2 = true\n",
            new: "    h = pre ++ Event.require p.1 p.2 :: post\n",
        },
        Mutation {
            label: "M4_duplicate_guard_passes",
            source: 0,
            old: "    reqOkB fixtureWorld 0 1 = false ∧\n",
            new: "    reqOkB fixtureWorld 0 1 = true ∧\n",
        },
        Mutation {
            label: "M5_failed_occurrence_required",
            source: 0,
            old: "    (0, 1) ∉ (replay [Event.require 0 1, .admitTok 10, .admitTok 20] genesis).reqs ∧\n",
            new: "    (0, 1) ∈ (replay [Event.require 0 1, .admitTok 10, .admitTok 20] genesis).reqs ∧\n",
        },
        Mutation {
            label: "M6_growth_with_failed_guard",
            source: 0,
            old: "    e = Event.require p.1 p.2 ∧ reqOkB (replay h genesis) p.1 p.2 = true := by\n",
            new: "    e = Event.require p.1 p.2 ∧ reqOkB (replay h genesis) p.1 p.2 = false := by\n",
        },
        Mutation {
            label: "M7_failed_guard_hyp_flipped",
            source: 0,
            old: "    (hg : reqOkB w i j = false) : (step w (.require i j)).reqs = w.reqs := by\n",
            new: "    (hg : reqOkB w i j = true) : (step w (.require i j)).reqs = w.reqs := by\n",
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
