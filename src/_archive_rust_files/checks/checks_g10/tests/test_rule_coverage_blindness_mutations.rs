//! Statement mutations of RuleCoverageBlindness that must fail to compile.
//!
//! Each mutation changes the countermodel regime, a fixture, a theorem statement or a
//! Bool-level table so that the statement becomes false. Gated like the other real-Lean
//! mutation tests. The module imports MinimalSeparation, so LEAN_PATH points at the
//! built library.
//!
//! Ported from `tests/test_rule_coverage_blindness_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Studies/RuleCoverageBlindness.lean"],
    mutant_file: "RuleCoverageBlindness.lean",
    lake_build: None,
    timeout: Timeout::Fixed(600),
    mutations: &[
        Mutation {
            label: "M1_regime_without_instance",
            source: 0,
            old: "def coveredRegime : Regime4 := ⟨2, [1], [(0, [0])], []⟩\n",
            new: "def coveredRegime : Regime4 := ⟨2, [1], [], []⟩\n",
        },
        Mutation {
            label: "M2_datum_already_admitted",
            source: 0,
            old: "    ¬ derivable4 coveredRegime (plug4 holeCtx 1) := by\n",
            new: "    derivable4 coveredRegime (plug4 holeCtx 1) := by\n",
        },
        Mutation {
            label: "M3_context_without_hole",
            source: 0,
            old: "def holeCtx : Ctx4 := ⟨0, [none]⟩\n",
            new: "def holeCtx : Ctx4 := ⟨0, [some 0]⟩\n",
        },
        Mutation {
            label: "M4_fixture_rules_cover_form",
            source: 0,
            old: "      ¬ (derivableWithRules coveredRegime [1] (plug4 c 0) ↔\n          derivableWithRules coveredRegime [1] (plug4 c 1)) :=\n",
            new: "      ¬ (derivableWithRules coveredRegime [0] (plug4 c 0) ↔\n          derivableWithRules coveredRegime [0] (plug4 c 1)) :=\n",
        },
        Mutation {
            label: "M5_sealed_blind_flipped",
            source: 0,
            old: "    separatesAt sealedDerivable true bi bj = false := by\n",
            new: "    separatesAt sealedDerivable false bi bj = false := by\n",
        },
        Mutation {
            label: "M6_rival_not_separating",
            source: 0,
            old: "    separatesAt admissionOnly true true false = true := by\n",
            new: "    separatesAt admissionOnly true true false = false := by\n",
        },
        Mutation {
            label: "M7_sealed_behaviour_swapped",
            source: 0,
            old: "theorem sealed_behaviour_bool : behaviour sealedDerivable = (true, false) := by\n",
            new: "theorem sealed_behaviour_bool : behaviour sealedDerivable = (false, true) := by\n",
        },
        Mutation {
            label: "M8_sealed_reading_and",
            source: 0,
            old: "def sealedDerivable (coverage admission : Bool) : Bool := coverage || admission\n",
            new: "def sealedDerivable (coverage admission : Bool) : Bool := coverage && admission\n",
        },
        Mutation {
            label: "M9_behaviour_class_size_wrong",
            source: 0,
            old: "    (tables.filter fun t => behaviourOf t == (false, false)).length = 4 ∧\n",
            new: "    (tables.filter fun t => behaviourOf t == (false, false)).length = 3 ∧\n",
        },
        Mutation {
            label: "M10_table_enumeration_short",
            source: 0,
            old: "    [false, true].flatMap fun c => [false, true].map fun d => (a, b, c, d)\n",
            new: "    [false].flatMap fun c => [false, true].map fun d => (a, b, c, d)\n",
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
