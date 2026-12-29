//! Statement mutations of LeibnizianGraph that must fail to compile.
//!
//! Each mutation changes a definition, a hypothesis or a theorem statement so that a statement
//! of the module becomes false. A mutation that still compiles means the theorem did not carry
//! the content it claims. The unmutated source is compiled first as a control: without it a
//! broken build would reject every mutant. Gated like the other real-Lean mutation tests. The
//! module imports nothing, so no library build is needed.
//!
//! Variants that are deliberately absent because the changed statement is still true or is not
//! known to be false:
//! - dropping `Connected` from asymmetric_leibnizian. The finite check finds no graph on up to
//!   6 vertices, connected or not, where "told apart" and "no symmetry" disagree, and a written
//!   argument (extend a marked isomorphism of two parts by the identity or by the swap) says
//!   the statement holds for every finite graph. The proof here uses connectedness; the
//!   statement without it is owed, not false;
//! - replacing `right` of IsAut by a second copy of `left`: on a finite set a map with a left
//!   inverse has a right inverse, so the changed definition names the same maps;
//! - any statement about the behavioural quotient of DER-39: this module does not state one.
//!
//! Two kinds of evidence. A nonzero return code shows only that the mutant does not compile.
//! For the mutants in WITNESSES the test also shows that the mutated statement elaborates and
//! is false: it appends one `example : False` that applies the mutated theorem itself to a
//! concrete counterexample. The test then requires every error of the mutant to lie before
//! the appended block. The other mutants change a definition inside longer statements; for
//! them the evidence is the failed compile only.
//!
//! The compiles run only with OMEGA_TEST_LEAN_MUTATIONS=1; without it those tests print a
//! note and do nothing. The checks marked "needs no compiler" always run.

use checks_g08::lean_mutation as lm;

const SOURCE: &str = "fm/lean/Math/WitnessedDifference/LeibnizianGraph.lean";
const STEM: &str = "LeibnizianGraph";

/// (label, original text, mutated text)
const MUTATIONS: &[(&str, &str, &str)] = &[
    (
        "M1_isomorphism_gives_symmetry_without_covering",
        "    (hi : Covers G m i) (hj : Covers G m j) (h : NbhdIso G m i j) :\n",
        "    (h : NbhdIso G m i j) :\n",
    ),
    ("M2_isomorphism_ignores_the_mark", "  mark : f i = j\n", "  mark : f i = f i\n"),
    (
        "M3_variety_strictly_below_n",
        "    (harm (List.ofFn r)).1 ≤ n * (harm (List.ofFn r)).2 ∧ 1 ≤ (harm (List.ofFn r)).2 := by\n",
        "    (harm (List.ofFn r)).1 < n * (harm (List.ofFn r)).2 ∧ 1 ≤ (harm (List.ofFn r)).2 := by\n",
    ),
    (
        "M4_sum_of_reciprocals_keeps_denominator_one",
        "  | r :: rs => ((harm rs).1 * r + (harm rs).2, (harm rs).2 * r)\n",
        "  | r :: rs => ((harm rs).1 * r + (harm rs).2, (harm rs).2)\n",
    ),
    (
        "M5_told_apart_at_every_step",
        "def Leibnizian (G : Graph n) : Prop := ∀ i j, i ≠ j → ∃ m, ¬ NbhdIso G m i j\n",
        "def Leibnizian (G : Graph n) : Prop := ∀ i j, i ≠ j → ∀ m, ¬ NbhdIso G m i j\n",
    ),
    (
        "M6_within_means_exactly_m_steps",
        "  | m + 1, i, v => Within G m i v ∨ ∃ u, Within G m i u ∧ G.adj u v = true\n",
        "  | m + 1, i, v => ∃ u, Within G m i u ∧ G.adj u v = true\n",
    ),
    (
        "M7_indifference_without_minimality",
        "  ¬ NbhdIso G k i j ∧ ∀ m, m < k → NbhdIso G m i j\n",
        "  ¬ NbhdIso G k i j ∧ ∀ m, k < m → NbhdIso G m i j\n",
    ),
    (
        "M8_connected_means_one_step",
        "theorem connected_covers {G : Graph n} (hc : Connected G) : ∃ d, ∀ a, Covers G d a := by\n",
        "theorem connected_covers {G : Graph n} (hc : Connected G) : ∀ a, Covers G 1 a := by\n",
    ),
    (
        "M9_indifference_at_least_two",
        "theorem isK_pos {G : Graph n} {i j : Fin n} {k : Nat} (h : IsK G i j k) : 1 ≤ k := by\n",
        "theorem isK_pos {G : Graph n} {i j : Fin n} {k : Nat} (h : IsK G i j k) : 2 ≤ k := by\n",
    ),
    // Review of 2026-11-12: the absolute indifference without the clause that every other
    // vertex has a relative indifference. The path 0 - 1 - 2 then gives the end 0 the value 1.
    (
        "M10_absolute_indifference_without_totality",
        "  (∀ j, j ≠ i → ∃ k, IsK G i j k) ∧ (∃ j, j ≠ i ∧ IsK G i j r) ∧\n",
        "  (∃ j, j ≠ i ∧ IsK G i j r) ∧\n",
    ),
    (
        "M11_absolute_indifference_on_one_vertex",
        "theorem leibnizian_isR {G : Graph n} (hL : Leibnizian G) (hn : 2 ≤ n) (i : Fin n) :\n",
        "theorem leibnizian_isR {G : Graph n} (hL : Leibnizian G) (i : Fin n) :\n",
    ),
    (
        "M12_no_map_from_the_empty_set",
        "  | 0 => [fun a => absurd a.isLt (Nat.not_lt_zero _)]\n",
        "  | 0 => []\n",
    ),
];

// The graphs with no vertices and with one vertex, used by the counterexamples. The path
// 0 - 1 - 2 (path3) is defined in the module itself.
/// Opens the appended witness block.
const WITNESS_HEADER: &str = concat!(
    "\n",
    "-- witness block\n",
    "namespace WitnessedDifference.LeibnizianGraph\n",
    "def single1 : Graph 1 where\n",
    "  adj _ _ := false\n",
    "  symm _ _ := rfl\n",
    "  irrefl _ := rfl\n",
    "def empty0 : Graph 0 where\n",
    "  adj a _ := a.elim0\n",
    "  symm a := a.elim0\n",
    "  irrefl a := a.elim0\n",
);

// Counterexamples, checked inside the mutant against the mutated theorem itself.
/// (label, term of type False that applies the mutated theorem to a counterexample)
const WITNESSES: &[(&str, &str)] = &[
    // Zero-step neighbourhoods of the end and the middle of the path are isomorphic, but a
    // symmetry sending the end 0 to the middle 1 must send 2 to a vertex not joined to 1,
    // which is 1 again, so two vertices would share an image.
    (
        "M1_isomorphism_gives_symmetry_without_covering",
        concat!(
            "match nbhdIso_gives_aut (nbhdIso_zero path3 0 1) with\n",
            "  | ⟨σ, τ, h, e⟩ =>\n",
            "    have far : ∀ x : Fin 3, path3.adj 1 x = false → x = 1 := by decide\n",
            "    have a02 : path3.adj (σ 0) (σ 2) = false := h.adj 0 2\n",
            "    have e2 : σ 2 = 1 := far (σ 2) (e ▸ a02)\n",
            "    have t : τ (σ 2) = τ (σ 0) := by rw [e2, e]\n",
            "    absurd ((h.left 2).symm.trans (t.trans (h.left 0))) (by decide)",
        ),
    ),
    (
        "M3_variety_strictly_below_n",
        "absurd (variety_le (G := empty0) (fun i => i.elim0) (fun i => i.elim0)).1 (by decide)",
    ),
    ("M4_sum_of_reciprocals_keeps_denominator_one", "absurd (harm_le [2, 2] (by decide)).1 (by decide)"),
    // Without totality the end 0 of the path would have absolute indifference 1: the only
    // relative indifference it has is K_01 = 1, since 0 and 2 are never told apart.
    (
        "M10_absolute_indifference_without_totality",
        concat!(
            "(path3_end_no_R 1).1 ⟨⟨1, by decide, path3_K01⟩, fun j k hj hk => by\n",
            "    have cases2 : ∀ j : Fin 3, j ≠ 0 → j = 1 ∨ j = 2 := by decide\n",
            "    cases cases2 j hj with\n",
            "    | inl e => rw [e] at hk; exact Nat.le_of_eq (isK_unique hk path3_K01)\n",
            "    | inr e => rw [e] at hk; exact absurd (path3_ends_iso k).1 hk.1⟩",
        ),
    ),
    // One vertex: every pair is told apart, vacuously, but there is no other vertex.
    (
        "M11_absolute_indifference_on_one_vertex",
        concat!(
            "(leibnizian_isR (G := single1) (fun i j h => absurd (Fin.ext (by omega)) h) 0).elim\n",
            "    fun _ h => h.2.1.elim fun j hj => hj.1 (Fin.ext (by omega))",
        ),
    ),
];

const CLOSING: &str = "end WitnessedDifference.LeibnizianGraph";

fn cfg() -> lm::Config {
    lm::Config::lean_core_only(SOURCE, STEM)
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

/// Needs no compiler: every witness label names a mutation.
#[test]
fn test_witness_labels_name_mutations() {
    for (label, _) in WITNESSES {
        assert!(MUTATIONS.iter().any(|m| m.0 == *label), "{label}");
    }
}

/// The two example graphs are well formed; only the witness terms may fail.
#[test]
fn test_witness_block_compiles_on_the_original() {
    if lm::enabled() {
        let text = format!("{}{WITNESS_HEADER}{CLOSING}\n", cfg().original());
        let result = cfg().compile(&text).expect("compile timed out");
        assert!(result.ok(), "{}", result.out);
    }
}

#[test]
fn test_witnessed_mutants_are_false_statements() {
    if lm::enabled() {
        lm::assert_witnessed_false(&cfg(), MUTATIONS, WITNESSES, WITNESS_HEADER, CLOSING, false);
    }
}
