//! Statement mutations of DiscreteFisher that must fail to compile.
//!
//! Each mutation changes a definition, a hypothesis or a theorem statement so that a statement
//! of the module becomes false. A mutation that still compiles means the theorem did not carry
//! the content it claims. The unmutated source is compiled first as a control: without it a
//! broken build would reject every mutant. Gated like the other real-Lean mutation tests. The
//! module imports nothing, so no library build is needed.
//!
//! Variants that are deliberately absent because the changed statement is still true:
//! - weakening `amp_step_min_strict` to `<=`: that is `amp_step_min`;
//! - swapping the two entries in `mid_exact` or `mean_split`: both are symmetric in `a, b`;
//! - replacing `i + 1 < n` in `energy_bump` by `i + 2 <= n`: the same hypothesis;
//! - swapping `d1` and `d2` in the conclusion of `density_coeff_unique`;
//! - writing `2 * c = p + q` for `p + q = 2 * c` in `density_coeff_zero_iff`.
//!
//! M1 to M9 are the mutants of the former Python suite; M10 to M15, one for each
//! density-coefficient theorem, were added with PR 76 (first written in a standalone crate,
//! `code/rust/src/checks/discrete_fisher`, now folded in here).
//!
//! Two kinds of evidence. A nonzero return code shows only that the mutant does not compile.
//! For the mutants in WITNESSES the test also shows that the mutated statement elaborates and
//! is false: it appends one `example : False` that applies the mutated theorem itself to
//! concrete integers. The test then requires every error of the mutant to lie before the
//! appended block. The remaining mutant changes a definition used in longer statements; for it
//! the evidence is the failed compile only.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};
use checks_g09::textscan::located_errors;

const HARNESS: Harness = Harness { lean_path: false, ..Harness::new("fm/lean/Math/WitnessedDifference/DiscreteFisher.lean", "DiscreteFisherMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_second_order_term_halved",
        "      pair p c + pair c q + e * (2 * (2 * c - p - q)) + 2 * (e * e) := by\n",
        "      pair p c + pair c q + e * (2 * (2 * c - p - q)) + 1 * (e * e) := by\n",
    ),
    (
        "M2_first_order_term_with_the_other_sign",
        "      pair p c + pair c q + e * (2 * (2 * c - p - q)) + 2 * (e * e) := by\n",
        "      pair p c + pair c q + e * (2 * (p + q - 2 * c)) + 2 * (e * e) := by\n",
    ),
    (
        "M3_flat_means_sum_equals_middle",
        "theorem first_order_zero_iff (p c q : Int) : 2 * (2 * c - p - q) = 0 ↔ p + q = 2 * c := by\n",
        "theorem first_order_zero_iff (p c q : Int) : 2 * (2 * c - p - q) = 0 ↔ p + q = c := by\n",
    ),
    (
        "M4_least_value_without_the_flat_condition",
        "theorem amp_step_min (p c q e : Int) (h : p + q = 2 * c) :\n",
        "theorem amp_step_min (p c q e : Int) :\n",
    ),
    (
        "M5_mid_form_with_the_difference_of_roots",
        "    (b * b - a * a) * (b * b - a * a) = pair a b * ((a + b) * (a + b)) := by\n",
        "    (b * b - a * a) * (b * b - a * a) = pair a b * ((a - b) * (a - b)) := by\n",
    ),
    (
        "M6_forward_remainder_with_two_a",
        "      4 * (pair a b * (a * a)) + (b - a) * (b - a) * (b - a) * (b + 3 * a) := by\n",
        "      4 * (pair a b * (a * a)) + (b - a) * (b - a) * (b - a) * (b + 2 * a) := by\n",
    ),
    (
        "M7_mean_form_at_least_four_pair",
        "    2 * ((b * b - a * a) * (b * b - a * a)) ≤ 4 * (pair a b * (a * a + b * b)) := by\n",
        "    2 * ((b * b - a * a) * (b * b - a * a)) ≥ 4 * (pair a b * (a * a + b * b)) := by\n",
    ),
    (
        "M8_chain_step_at_an_end_entry",
        "theorem energy_bump (a : Nat → Int) (i n : Nat) (e : Int) (h : i + 1 < n) :\n",
        "theorem energy_bump (a : Nat → Int) (i n : Nat) (e : Int) (h : i < n) :\n",
    ),
    (
        "M9_energy_pairs_an_entry_with_itself",
        "  | n + 1 => energy a n + pair (a n) (a (n + 1))\n",
        "  | n + 1 => energy a n + pair (a n) (a n)\n",
    ),
    // M10 to M15: one mutant for each density-coefficient theorem (PR 76).
    (
        "M10_cross_without_the_factor_two",
        "    d * (2 * c) = 2 * (2 * c - p - q) ↔ d * c + (p + q - 2 * c) = 0 := by\n",
        "    d * c = 2 * (2 * c - p - q) ↔ d * c + (p + q - 2 * c) = 0 := by\n",
    ),
    (
        "M11_density_change_without_the_factor_two_c",
        "    (∀ e : Int, e * (2 * (2 * c - p - q)) = d * (e * (2 * c))) ↔\n",
        "    (∀ e : Int, e * (2 * (2 * c - p - q)) = d * (e * c)) ↔\n",
    ),
    (
        "M12_unique_without_a_nonzero_amplitude",
        "theorem density_coeff_unique (p c q d1 d2 : Int) (hc : c ≠ 0)\n",
        "theorem density_coeff_unique (p c q d1 d2 : Int)\n",
    ),
    (
        "M13_zero_coefficient_means_sum_equals_middle",
        "    (h : d * c + (p + q - 2 * c) = 0) : d = 0 ↔ p + q = 2 * c := by\n",
        "    (h : d * c + (p + q - 2 * c) = 0) : d = 0 ↔ p + q = c := by\n",
    ),
    (
        "M14_uniqueness_holds_at_a_zero_amplitude",
        "    ¬ ∀ p c q d1 d2 : Int, d1 * c + (p + q - 2 * c) = 0 → d2 * c + (p + q - 2 * c) = 0 →\n",
        "    ∀ p c q d1 d2 : Int, d1 * c + (p + q - 2 * c) = 0 → d2 * c + (p + q - 2 * c) = 0 →\n",
    ),
    (
        "M15_no_integer_coefficient_for_an_even_difference",
        "    ¬ ∃ d : Int, d * 2 + (0 + 1 - 2 * 2) = 0 := by\n",
        "    ¬ ∃ d : Int, d * 2 + (0 + 2 - 2 * 2) = 0 := by\n",
    ),
];

const WITNESS_HEADER: &str = "\n-- witness block\nnamespace WitnessedDifference.DiscreteFisher\n";
const WITNESS_FOOTER: &str = "end WitnessedDifference.DiscreteFisher\n";

/// Counterexamples, checked in the mutant file against the mutated theorem itself.
const WITNESSES: &[(&str, &str)] = &[
    // 0, 0, 0 with the middle moved by 1: the two terms go from 0 to 2, not to 1.
    ("M1_second_order_term_halved", "absurd (amp_step 0 0 0 1) (by decide)"),
    // 0, 1, 0 with the middle moved by 1: the two terms go from 2 to 8, not to 0.
    ("M2_first_order_term_with_the_other_sign", "absurd (amp_step 0 1 0 1) (by decide)"),
    // 1, 1, 1 is flat and 1 + 1 is not 1.
    ("M3_flat_means_sum_equals_middle", "absurd ((first_order_zero_iff 1 1 1).1 (by decide)) (by decide)"),
    // 0, 0, 2 with the middle moved by 1: the two terms go down from 4 to 2.
    ("M4_least_value_without_the_flat_condition", "absurd (amp_step_min 0 0 2 1) (by decide)"),
    // a = 1, b = 2: 9 on the left, 1 on the right.
    ("M5_mid_form_with_the_difference_of_roots", "absurd (mid_exact 1 2) (by decide)"),
    // a = 1, b = 2: 9 on the left, 8 on the right.
    ("M6_forward_remainder_with_two_a", "absurd (forward_split 1 2) (by decide)"),
    // a = 1, b = 2: 18 is not at least 20.
    ("M7_mean_form_at_least_four_pair", "absurd (mean_le 1 2) (by decide)"),
    // The zero table on two entries, the last one moved by 1: the sum goes from 0 to 1, not 2.
    ("M8_chain_step_at_an_end_entry", "absurd (energy_bump (fun _ => 0) 0 1 1 (by decide)) (by decide)"),
    // p = 0, c = 1, q = 0, d = 2 satisfies 2 * 1 + (0 - 2) = 0, and 2 * 1 is not 4.
    ("M10_cross_without_the_factor_two", "absurd ((density_coeff_cross 0 1 0 2).2 (by decide)) (by decide)"),
    // The same entries and the move 1: 4 on the left, 2 on the right.
    ("M11_density_change_without_the_factor_two_c", "absurd ((density_coeff_all_moves 0 1 0 2).2 (by decide) 1) (by decide)"),
    // c = p = q = 0: d = 0 and d = 1 both satisfy the equation.
    ("M12_unique_without_a_nonzero_amplitude", "absurd (density_coeff_unique 0 0 0 0 1 (by decide) (by decide)) (by decide)"),
    // 1, 1, 1 with d = 0: the coefficient is zero and 1 + 1 is not 1.
    ("M13_zero_coefficient_means_sum_equals_middle", "absurd ((density_coeff_zero_iff 1 1 1 0 (by decide) (by decide)).1 rfl) (by decide)"),
    // The witness of M12, now against the unnegated statement.
    ("M14_uniqueness_holds_at_a_zero_amplitude", "absurd (density_coeff_unique_needs_nonzero 0 0 0 0 1 (by decide) (by decide)) (by decide)"),
    // d = 1 solves d * 2 = 2.
    ("M15_no_integer_coefficient_for_an_even_difference", "density_coeff_not_integral ⟨1, by decide⟩"),
];

/// Each witness of M10 to M15, appended to the unmutated source, must fail: it refutes only
/// its mutant, not the original statement.
const NEW_WITNESS_LABELS: &[&str] = &[
    "M10_cross_without_the_factor_two",
    "M11_density_change_without_the_factor_two_c",
    "M12_unique_without_a_nonzero_amplitude",
    "M13_zero_coefficient_means_sum_equals_middle",
    "M14_uniqueness_holds_at_a_zero_amplitude",
    "M15_no_integer_coefficient_for_an_even_difference",
];

#[test]
fn table_counts() {
    assert_eq!(MUTATIONS.len(), 15);
    assert_eq!(WITNESSES.len(), 14);
    for l in NEW_WITNESS_LABELS {
        assert!(WITNESSES.iter().any(|w| w.0 == *l), "{l}");
    }
}

#[test]
fn new_witnesses_fail_on_the_original() {
    if !gate_on("new_witnesses_fail_on_the_original") {
        return;
    }
    let original = HARNESS.original();
    let mut faults = Vec::new();
    for label in NEW_WITNESS_LABELS {
        let term = WITNESSES.iter().find(|w| w.0 == *label).expect("witness").1;
        let r = HARNESS.compile(&format!("{original}{WITNESS_HEADER}example : False :=\n  {term}\n{WITNESS_FOOTER}"));
        if r.ok() {
            faults.push(format!("{label}: the witness proves False against the original"));
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    HARNESS.assert_table_well_formed(MUTATIONS);
}

#[test]
fn original_compiles() {
    HARNESS.assert_original_compiles();
}

/// The witness header is well formed; only the witness terms may fail.
#[test]
fn witness_block_compiles_on_the_original() {
    if !gate_on("witness_block_compiles_on_the_original") {
        return;
    }
    let r = HARNESS.compile(&format!("{}{WITNESS_HEADER}{WITNESS_FOOTER}", HARNESS.original()));
    assert!(r.ok(), "{}", r.out);
}

#[test]
fn mutations_fail_to_compile() {
    HARNESS.assert_mutations_fail(MUTATIONS);
}

#[test]
fn witness_labels_name_mutations() {
    for (label, _) in WITNESSES {
        assert!(MUTATIONS.iter().any(|m| m.0 == *label), "{label}");
    }
}

/// For each witnessed mutant: the compile fails, an error is located, and every
/// located error lies before the appended witness block. So the appended
/// `example : False` elaborated without error against the mutated theorem.
#[test]
fn witnessed_mutants_are_false_statements() {
    if !gate_on("witnessed_mutants_are_false_statements") {
        return;
    }
    let original = HARNESS.original();
    let mut faults = Vec::new();
    for (label, term) in WITNESSES {
        let (_, old, new) = MUTATIONS.iter().find(|m| m.0 == *label).expect("witness label");
        let mutant = original.replacen(old, new, 1);
        let block_start = mutant.matches('\n').count() + 2;
        let text = format!("{mutant}{WITNESS_HEADER}example : False :=\n  {term}\n{WITNESS_FOOTER}");
        let r = HARNESS.compile(&text);
        let lines = located_errors(&r.out, "DiscreteFisherMutant.lean");
        if r.ok() {
            faults.push(format!("{label} still compiles"));
        } else if lines.is_empty() {
            faults.push(format!("{label}: no located error\n{}", r.out));
        } else if lines.iter().max().is_some_and(|m| *m >= block_start) {
            faults.push(format!(
                "{label}: the witness does not refute the mutated statement (inconclusive)\n{}",
                r.out
            ));
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
