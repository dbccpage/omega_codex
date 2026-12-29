//! Statement mutations of RungAutomorphismMeet that must fail to compile.
//!
//! Each mutation changes one theorem statement, one definition, one table entry or one
//! fixture so that a stated fact becomes false, or drops a hypothesis the statement needs. A
//! mutation that still compiles means the module did not carry the content it claims. Gated
//! like the other real-Lean mutation tests. The module imports GenesisIsoTransport, so the
//! mutants compile with plain `lean` against the built library
//! (`LEAN_PATH=.lake/build/lib/lean`).
//!
//! The compiles run only with OMEGA_TEST_LEAN_MUTATIONS=1; without it those tests print a
//! note and do nothing. The checks marked "needs no compiler" always run.

use checks_g08::lean_mutation as lm;

const SOURCE: &str = "fm/lean/WitnessedDifference/RungAutomorphismMeet.lean";
const STEM: &str = "RungAutomorphismMeet";

/// (label, original text, mutated text)
const MUTATIONS: &[(&str, &str, &str)] = &[
    (
        "M1_inst_meet_drops_new",
        "theorem inst_meet {r : RungRegime} {e : Nat × List Nat} (hnew : e ∉ r.insts)\n",
        "theorem inst_meet {r : RungRegime} {e : Nat × List Nat}\n",
    ),
    (
        "M2_rule_meet_after_drops_wf",
        concat!(
            "theorem rule_meet_after {r : RungRegime} {f : Nat}\n",
            "    (hR : ∀ f ∈ r.rules, f < r.forms.length) (hnew : f ∉ r.rules)\n",
        ),
        concat!(
            "theorem rule_meet_after {r : RungRegime} {f : Nat}\n",
            "    (hnew : f ∉ r.rules)\n",
        ),
    ),
    (
        "M3_req_meet_wrong_fixer",
        "    (h2 : q.2 < r.data) (σ : Iso r r) : Survives σ (addReq r q) ↔ ReqFixes σ q :=\n",
        "    (h2 : q.2 < r.data) (σ : Iso r r) : Survives σ (addReq r q) ↔ ReqFixes σ (q.2, q.1) :=\n",
    ),
    (
        "M4_old_inst_not_listed",
        "def oldInstR : RungRegime := ⟨2, [1], [(0, [0]), (0, [1])], [], []⟩\n",
        "def oldInstR : RungRegime := ⟨2, [1], [(0, [1])], [], []⟩\n",
    ),
    (
        "M5_rule_gain_regime_without_rule",
        "def gainRuleR : RungRegime := ⟨0, [1, 1], [], [0], []⟩\n",
        "def gainRuleR : RungRegime := ⟨0, [1, 1], [], [], []⟩\n",
    ),
    (
        "M6_ok_inst_b_survives",
        "def okInstB : Iso okInstR okInstR := mkIso id, shift56, id, id\n",
        "def okInstB : Iso okInstR okInstR := mkIso id, id, id, id\n",
    ),
    (
        "M7_req_loss_witness_fixes_new",
        "def lossReqAut : Iso lossReqR lossReqR := mkIso swap12, swap12, id, id\n",
        "def lossReqAut : Iso lossReqR lossReqR := mkIso swap01, swap01, id, id\n",
    ),
    (
        "M8_datum_step_wrong_data",
        "    stepRung liftDatumR .admitDatum = some { liftDatumR with data := 3 } ∧\n",
        "    stepRung liftDatumR .admitDatum = some { liftDatumR with data := 4 } ∧\n",
    ),
    (
        "M9_datum_lift_new_index_moved",
        concat!(
            "      τ.dmap r.data = r.data ∧ τ.dinv r.data = r.data := by\n",
            "  have hr : r' = { r with data := r.data + 1 }",
        ),
        concat!(
            "      τ.dmap r.data = r.data + 1 ∧ τ.dinv r.data = r.data := by\n",
            "  have hr : r' = { r with data := r.data + 1 }",
        ),
    ),
    (
        "M10_form_lift_new_index_zero",
        concat!(
            "      τ.fmap r.forms.length = r.forms.length ∧\n",
            "      τ.finv r.forms.length = r.forms.length := by\n",
            "  have hr : r' = { r with forms",
        ),
        concat!(
            "      τ.fmap r.forms.length = 0 ∧\n",
            "      τ.finv r.forms.length = r.forms.length := by\n",
            "  have hr : r' = { r with forms",
        ),
    ),
    (
        "M11_bad_inst_tau_identity",
        concat!(
            "  mkIso fold50, id, id, id\n",
            "\n",
            "/-- `inst_meet_after` needs `wf r`",
        ),
        concat!(
            "  mkIso id, id, id, id\n",
            "\n",
            "/-- `inst_meet_after` needs `wf r`",
        ),
    ),
    (
        "M12_supply_keeps_loses",
        "    (σ : Iso r r) : r' = r ∧ Survives σ r' := by\n",
        "    (σ : Iso r r) : r' = r ∧ ¬ Survives σ r' := by\n",
    ),
    (
        "M13_agrees_dinv_compared_to_dmap",
        "  (∀ d, d < r.data → σ.dmap d = τ.dmap d ∧ σ.dinv d = τ.dinv d) ∧\n",
        "  (∀ d, d < r.data → σ.dmap d = τ.dmap d ∧ σ.dinv d = τ.dmap d) ∧\n",
    ),
    (
        "M14_bad_req_listed_admitted",
        "def badReqR : RungRegime := ⟨2, [], [], [], [(0, 5)]⟩\n",
        "def badReqR : RungRegime := ⟨2, [], [], [], [(0, 1)]⟩\n",
    ),
    (
        "M16_inst_meet_after_survivor_direction",
        concat!(
            "    InstFixes τ e ↔ ∃ σ : Iso r r, SameMaps σ τ :=\n",
            "  ⟨fun hfix => ⟨instDesc hI",
        ),
        concat!(
            "    ¬ InstFixes τ e ↔ ∃ σ : Iso r r, SameMaps σ τ :=\n",
            "  ⟨fun hfix => ⟨instDesc hI",
        ),
    ),
    (
        "M17_req_meet_after_wrong_pair",
        concat!(
            "    ReqFixes τ q ↔ ∃ σ : Iso r r, SameMaps σ τ :=\n",
            "  ⟨fun hfix => ⟨reqDesc hQ",
        ),
        concat!(
            "    ReqFixes τ (q.2, q.1) ↔ ∃ σ : Iso r r, SameMaps σ τ :=\n",
            "  ⟨fun hfix => ⟨reqDesc hQ",
        ),
    ),
    (
        "M18_rule_meet_wrong_equation",
        "(σ : Iso r r) : Survives σ (addRule r f) ↔ RuleFixes σ f :=",
        "(σ : Iso r r) : Survives σ (addRule r f) ↔ σ.fmap f = f + 1 :=",
    ),
    (
        "M19_oneOrbit_fixer_swapped",
        concat!(
            "    (hfix : InstFixes σ e) {i j : Nat} (hij : σ.dmap i = j) :\n",
            "    WitnessedDifference.GenesisIsoTransport.OneOrbit (addInst r e) i j :=",
        ),
        concat!(
            "    (hfix : InstFixes σ e) {i j : Nat} (hij : σ.dmap i = j) :\n",
            "    WitnessedDifference.GenesisIsoTransport.OneOrbit (addInst r e) j i :=",
        ),
    ),
    (
        "M20_oneOrbit_datum_lift_shifted",
        "    WitnessedDifference.GenesisIsoTransport.OneOrbit r' i j := by",
        "    WitnessedDifference.GenesisIsoTransport.OneOrbit r' (i + 1) j := by",
    ),
    (
        "M21_inst_loss_witness_fixes_new",
        "def lossInstAut : Iso lossInstR lossInstR := mkIso swap01, swap01, id, id\n",
        "def lossInstAut : Iso lossInstR lossInstR := mkIso id, id, id, id\n",
    ),
    (
        "M22_rule_loss_witness_fixes_new",
        "def lossRuleAut : Iso lossRuleR lossRuleR := mkIso id, id, swap01, swap01\n",
        "def lossRuleAut : Iso lossRuleR lossRuleR := mkIso id, id, id, id\n",
    ),
    (
        "M23_req_gain_witness_fixes_new",
        concat!(
            "  mkIso swap02, swap02, id, id\n",
            "\n",
            "/-- Imposing `(1, 2)` gains",
        ),
        concat!(
            "  mkIso id, id, id, id\n",
            "\n",
            "/-- Imposing `(1, 2)` gains",
        ),
    ),
    (
        "M24_rule_after_listed_rule_zero",
        "def badRuleR : RungRegime := ⟨0, [1], [], [5], []⟩\n",
        "def badRuleR : RungRegime := ⟨0, [1], [], [0], []⟩\n",
    ),
    (
        "M25_form_lift_fixture_step_form",
        "    stepRung liftFormR (.admitForm 1) = some { liftFormR with forms := [1, 1] } ∧\n",
        "    stepRung liftFormR (.admitForm 1) = some { liftFormR with forms := [1, 2] } ∧\n",
    ),
    (
        "M26_old_rule_not_listed",
        "def oldRuleR : RungRegime := ⟨0, [1, 1], [], [0, 1], []⟩\n",
        "def oldRuleR : RungRegime := ⟨0, [1, 1], [], [1], []⟩\n",
    ),
    (
        "M27_ok_req_b_survives",
        "def okReqB : Iso okReqR okReqR := mkIso id, shift56, id, id\n",
        "def okReqB : Iso okReqR okReqR := mkIso id, id, id, id\n",
    ),
    (
        "M28_dq_requirement_admitted",
        "def dqR : RungRegime := ⟨2, [], [], [], [(0, 2), (0, 1)]⟩\n",
        "def dqR : RungRegime := ⟨2, [], [], [], [(0, 1)]⟩\n",
    ),
    (
        "M29_formlt_instance_in_range",
        "def fbR : RungRegime := ⟨1, [1], [(5, [])], [], []⟩\n",
        "def fbR : RungRegime := ⟨1, [1], [(0, [])], [], []⟩\n",
    ),
    (
        "M30_sorted_req_in_order",
        "def sdR : RungRegime := ⟨2, [], [], [], [(1, 0)]⟩\n",
        "def sdR : RungRegime := ⟨2, [], [], [], [(0, 1)]⟩\n",
    ),
    (
        "M31_hf_form_in_range",
        "    ¬ InstFixes hfA (5, [0]) ∧ Survives hfA",
        "    InstFixes hfA (5, [0]) ∧ Survives hfA",
    ),
    (
        "M32_sq_requirement_sorted",
        "    ¬ ReqFixes sqA (1, 0) ∧ Survives sqA",
        "    ReqFixes sqA (1, 0) ∧ Survives sqA",
    ),
    (
        "M33_arity_hyp_conclusion_false",
        concat!(
            "    ∀ p ∈ r.insts, p.1 < r.forms.length ∨ p.2 = [] := by\n",
            "  intro p hp\n",
            "  cases Decidable.em",
        ),
        concat!(
            "    ∀ p ∈ r.insts, p.1 < r.forms.length := by\n",
            "  intro p hp\n",
            "  cases Decidable.em",
        ),
    ),
    (
        "M15_inst_gain_wrong_new_instance",
        "def gainInstR : RungRegime := ⟨2, [1], [(0, [0])], [], []⟩\n",
        "def gainInstR : RungRegime := ⟨2, [1], [(0, [0]), (0, [1])], [], []⟩\n",
    ),
];

fn cfg() -> lm::Config {
    lm::Config::lean(SOURCE, STEM)
}

/// Needs no compiler: every mutation site is present exactly once in the unmutated source.
#[test]
fn mutation_sites_occur_exactly_once() {
    let sites: Vec<(&str, &str)> = MUTATIONS.iter().map(|m| (m.0, m.1)).collect();
    lm::assert_sites_unique(SOURCE, &sites);
}

#[test]
fn test_original_compiles() {
    if lm::enabled() {
        lm::assert_original_compiles(&cfg());
    }
}

#[test]
fn test_mutations_fail_to_compile() {
    if lm::enabled() {
        lm::assert_mutations_fail(&cfg(), MUTATIONS, 1);
    }
}
