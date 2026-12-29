//! Statement mutations of TuringRewriting that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports Computation.Rewriting, resolved through LEAN_PATH, so the
//! library build must exist first.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness { timeout: true, ..Harness::new("lean4/Computation/TuringRewriting.lean", "TuringRewritingMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_right_end_rule_drops_blank",
        "Rules M [.st q, .sym a, .rend] [.sym a, .st q', .sym default, .rend]",
        "Rules M [.st q, .sym a, .rend] [.sym a, .st q', .rend]",
    ),
    (
        "M2_left_end_rule_drops_marker",
        "Rules M [.lend, .st q, .sym a] [.lend, .st q', .sym default, .sym a]",
        "Rules M [.lend, .st q, .sym a] [.st q', .sym default, .sym a]",
    ),
    (
        "M3_step_move_right_forgets_cell",
        "  | some (q', .moveRight) => some ⟨q', c.right.headD default, c.head :: c.left, c.right.tail⟩",
        "  | some (q', .moveRight) => some ⟨q', c.right.headD default, c.left, c.right.tail⟩",
    ),
    (
        "M4_blank_eq_leading_blanks",
        "  ∃ n m, l ++ List.replicate n default = l' ++ List.replicate m default",
        "  ∃ n m, List.replicate n default ++ l = List.replicate m default ++ l'",
    ),
    (
        "M5_rep_unique_exact_equality",
        "    CfgEq c c' := by\n  obtain ⟨d, hd, rfl⟩ := h\n  obtain ⟨d', hd', hw⟩ := h'",
        "    c = c' := by\n  obtain ⟨d, hd, rfl⟩ := h\n  obtain ⟨d', hd', hw⟩ := h'",
    ),
    (
        "M6_step_bwd_lands_on_same_configuration",
        "    ∃ c', step M c = some c' ∧ Rep c' w' := by",
        "    ∃ c', step M c = some c' ∧ Rep c w' := by",
    ),
    (
        "M7_halts_iff_rep_trivialised",
        "theorem halts_iff {M : Machine Γ Λ} {c : Cfg Γ Λ} {w : List (Sym Γ Λ)} (hr : Rep c w) :",
        "theorem halts_iff {M : Machine Γ Λ} {c : Cfg Γ Λ} {w : List (Sym Γ Λ)} (hr : True) :",
    ),
    (
        "M8_mark_count_off_by_one",
        "    (allMarks gs qs).length = gs.length + qs.length + 2 := by",
        "    (allMarks gs qs).length = gs.length + qs.length + 1 := by",
    ),
    (
        "M9_rule_list_complete_drops_symbol_cover",
        "    (hg : ∀ a, a ∈ gs) (hq : ∀ q, q ∈ qs) {l r : List (Sym Γ Λ)} (h : Rules M l r) :",
        "    (hq : ∀ q, q ∈ qs) {l r : List (Sym Γ Λ)} (h : Rules M l r) :",
    ),
    (
        "M10_runner_word_length_off_by_one",
        "theorem runnerWord_length (n : Nat) : (cfgWord (runnerCfg n)).length = n + 4 := by",
        "theorem runnerWord_length (n : Nat) : (cfgWord (runnerCfg n)).length = n + 3 := by",
    ),
    (
        "M11_runner_bounded_claim",
        "theorem runner_not_reachBounded (L : Nat) :\n    ¬ ReachBounded",
        "theorem runner_not_reachBounded (L : Nat) :\n    ReachBounded",
    ),
    (
        "M12_write_one_wrong_target",
        "    Reach (Rules writeOne) (cfgWord ⟨false, false, [], []⟩) (cfgWord ⟨true, true, [], []⟩) ∧",
        "    Reach (Rules writeOne) (cfgWord ⟨false, false, [], []⟩) (cfgWord ⟨true, false, [], []⟩) ∧",
    ),
    (
        "M13_runner_halts_claim",
        "theorem runner_never_halts (c : Cfg Bool Unit) : ¬ Halts runner c := by",
        "theorem runner_never_halts (c : Cfg Bool Unit) : Halts runner c := by",
    ),
    (
        "M14_irreducible_iff_some",
        "    (hr : Rep c w) : Irreducible (Rules M) w ↔ step M c = none := by",
        "    (hr : Rep c w) : Irreducible (Rules M) w ↔ step M c ≠ none := by",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    HARNESS.assert_table_well_formed(MUTATIONS);
}

#[test]
fn original_compiles() {
    HARNESS.assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    HARNESS.assert_mutations_fail(MUTATIONS);
}
