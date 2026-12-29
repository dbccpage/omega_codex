//! Statement mutations of SmithCertificate that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports WdpBatch2; LEAN_PATH points at the library build, and the mutated
//! copy is compiled on its own with `lean`.
//!
//! The compiles run only with OMEGA_TEST_LEAN_MUTATIONS=1; without it those tests print a
//! note and do nothing. The checks marked "needs no compiler" always run.

use checks_g08::lean_mutation as lm;

const SOURCE: &str = "fm/lean/Math/WitnessedDifference/SmithCertificate.lean";
const STEM: &str = "SmithCertificate";

// label: (target declaration, original text, mutated text). Every mutant is a false
// statement. A dropped hypothesis is weakened to `P ∨ True` under the same name, so the
// mutant is refuted inside its own declaration rather than failing on a missing name.
/// (label, original text, mutated text, target declaration). Every mutant is a false
/// statement. A dropped hypothesis is weakened to `P ∨ True` under the same name, so the
/// mutant is refuted inside its own declaration rather than failing on a missing name.
const MUTATIONS: &[(&str, &str, &str, &str)] = &[
    (
        "M1_witness_annihilation_weakened",
        concat!(
            "    (d : Int) (hann : ∀ j, j < n → d ∣ sumTo m (fun i => u i * A i j))\n",
            "    (hsep : ¬ d ∣ sumTo m (fun i => u i * z i)) : ¬ InImageMod m n A d z := by",
        ),
        concat!(
            "    (d : Int) (hann : ∀ j, j < n → d ∣ sumTo m (fun i => u i * A i j) ∨ True)\n",
            "    (hsep : ¬ d ∣ sumTo m (fun i => u i * z i)) : ¬ InImageMod m n A d z := by",
        ),
        "not_in_image_mod_of_witness",
    ),
    (
        "M2_certificate_left_inverse_weakened",
        "  left : ∀ i, i < m → ∀ j, j < m → mul m L U i j = idm i j\n",
        "  left : ∀ i, i < m → ∀ j, j < m → mul m L U i j = idm i j ∨ True\n",
        "image_iff_diag_image",
    ),
    (
        "M3_diag_rows_past_last_column",
        "InImage m n D c ↔ ∀ i, i < m → dval n D i ∣ c i := by",
        "InImage m n D c ↔ ∀ i, i < m → D i i ∣ c i := by",
        "diag_image_iff",
    ),
    (
        "M4_rp2_last_factor_one",
        "(∀ i, i < 9 → dval 15 (tbl rp2D) i = 1) ∧ dval 15 (tbl rp2D) 9 = 2 := by decide",
        "(∀ i, i < 9 → dval 15 (tbl rp2D) i = 1) ∧ dval 15 (tbl rp2D) 9 = 1 := by decide",
        "rp2_invariant_factors",
    ),
    (
        "M5_rp2_smith_form_without_torsion",
        "[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] ]",
        "[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ]",
        "rp2_snf_cert",
    ),
    (
        "M6_rp2_h2_wrong_row",
        "InImage 10 15 (tbl rp2Delta1Table) z ↔ 2 ∣ mv 10 (tbl rp2U) z 9 := by",
        "InImage 10 15 (tbl rp2Delta1Table) z ↔ 2 ∣ mv 10 (tbl rp2U) z 8 := by",
        "rp2_h2_criterion",
    ),
    (
        "M7_z4_bockstein_nonzero",
        "bock 1 (tr (tbl moore4D2)) (fun _ => 1) 0 = 0 := by decide",
        "bock 1 (tr (tbl moore4D2)) (fun _ => 1) 0 = 1 := by decide",
        "cell_bockstein_values",
    ),
    (
        "M8_klein_h1_drops_free_row",
        "InImage 2 1 (tbl kleinCellD2) z ↔ z 0 = 0 ∧ 2 ∣ z 1 := by",
        "InImage 2 1 (tbl kleinCellD2) z ↔ 2 ∣ z 1 := by",
        "klein_cell_h1",
    ),
    (
        "M9_klein_z4_count",
        "flatCount 4 2 1 kleinCellD2 = 8",
        "flatCount 4 2 1 kleinCellD2 = 4",
        "flat_class_counts",
    ),
    (
        "M10_bockstein_shift_nilpotence_weakened",
        "    (hcx : ∀ f, f < F → ∀ v, v < V → mul E δ1 δ0 f v = 0)\n",
        "    (hcx : ∀ f, f < F → ∀ v, v < V → mul E δ1 δ0 f v = 0 ∨ True)\n",
        "bockstein_representative_shift",
    ),
    (
        "M11_rank_split_drops_scale",
        "    ∀ i, i < r → ∀ j, j < r → mul n (mul m L M) R i j = a * b * idm i j := by",
        "    ∀ i, i < r → ∀ j, j < r → mul n (mul m L M) R i j = a * idm i j := by",
        "rank_split_identity",
    ),
    (
        "M12_odd_weight_column_parity_weakened",
        "    (hcol : ∀ e, e < E → 2 ∣ sumTo F (fun f => δ f e))\n",
        "    (hcol : ∀ e, e < E → 2 ∣ sumTo F (fun f => δ f e) ∨ True)\n",
        "odd_weight_not_coboundary_mod2",
    ),
    (
        "M13_moore3_table_replaced_by_degree_4",
        "(∀ c : Int, 2 ∣ mv 1 (tr (tbl moore3D2)) (fun _ => c) 0 → 2 ∣ c)",
        "(∀ c : Int, 2 ∣ mv 1 (tr (tbl moore4D2)) (fun _ => c) 0 → 2 ∣ c)",
        "moore3_invisible_mod2",
    ),
    (
        "M14_rp2_h1_thrice_boundary",
        "InImage 15 10 (tr (tbl rp2Delta1Table)) (fun e => 2 * loop013 e)",
        "InImage 15 10 (tr (tbl rp2Delta1Table)) (fun e => 3 * loop013 e)",
        "rp2_h1_torsion_witness",
    ),
    (
        "M15_row_annihilates_right_inverse_weakened",
        concat!(
            "    (hright : ∀ i, i < n → ∀ j, j < n → mul n V R i j = idm i j)\n",
            "    (hd : Diag m n D) (i : Nat) (hi : i < m) (j : Nat) (hj : j < n) :",
        ),
        concat!(
            "    (hright : ∀ i, i < n → ∀ j, j < n → mul n V R i j = idm i j ∨ True)\n",
            "    (hd : Diag m n D) (i : Nat) (hi : i < m) (j : Nat) (hj : j < n) :",
        ),
        "row_annihilates",
    ),
    (
        "M16_rp2_cocycle_edge_removed",
        "e = 6 ∨ e = 7 ∨ e = 10 ∨ e = 11 ∨ e = 13",
        "e = 6 ∨ e = 7 ∨ e = 10 ∨ e = 11",
        "rp2_bockstein_nonzero",
    ),
    (
        "M17_loop_not_a_cycle",
        "else if e = 2 then -1 else 0",
        "else if e = 2 then 1 else 0",
        "rp2_h1_torsion_witness",
    ),
    (
        "M18_rp2_cell_bockstein_zero",
        "bock 1 (tr (tbl rp2CellD2)) (fun _ => 1) 0 = 1",
        "bock 1 (tr (tbl rp2CellD2)) (fun _ => 1) 0 = 0",
        "cell_bockstein_values",
    ),
    (
        "M19_witness_hypothesis_negated",
        concat!(
            "    (hd : Diag m n D) (z : Nat → Int) (i : Nat) (hi : i < m)\n",
            "    (hsep : ¬ dval n D i ∣ mv m U z i) : ¬ InImage m n A z :=",
        ),
        concat!(
            "    (hd : Diag m n D) (z : Nat → Int) (i : Nat) (hi : i < m)\n",
            "    (hsep : dval n D i ∣ mv m U z i) : ¬ InImage m n A z :=",
        ),
        "cert_witness_not_in_image",
    ),
    (
        "M20_rp2_h2_twice_e0_not_coboundary",
        "    ¬ InImage 10 15 (tbl rp2Delta1Table) e0 ∧\n",
        "    ¬ InImage 10 15 (tbl rp2Delta1Table) (fun i => 2 * e0 i) ∧\n",
        "rp2_h2_two_classes",
    ),
    (
        "M21_divisibility_criterion_diag_weakened",
        concat!(
            "    (c : SnfCert m n A U L V R D) (hd : Diag m n D) (z : Nat → Int) :\n",
            "    InImage m n A z ↔ ∀ i, i < m → dval n D i ∣ mv m U z i := by",
        ),
        concat!(
            "    (c : SnfCert m n A U L V R D) (hd : Diag m n D ∨ True) (z : Nat → Int) :\n",
            "    InImage m n A z ↔ ∀ i, i < m → dval n D i ∣ mv m U z i := by",
        ),
        "image_iff_divisibility",
    ),
    (
        "M22_transpose_swaps_transforms",
        "SnfCert n m (tr A) (tr V) (tr R) (tr U) (tr L) (tr D) where",
        "SnfCert n m (tr A) (tr U) (tr R) (tr V) (tr L) (tr D) where",
        "cert_transpose",
    ),
    (
        "M23_rank_split_left_retraction_weakened",
        "    (hL : ∀ i, i < r → ∀ j, j < r → mul m L U i j = a * idm i j)\n",
        "    (hL : ∀ i, i < r → ∀ j, j < r → mul m L U i j = a * idm i j ∨ True)\n",
        "rank_split_identity",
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

const KEYWORDS: &[&str] = &["theorem", "def", "abbrev", "instance", "structure"];
const NAME_ERRORS: &[&str] = &["unknown identifier", "unknown constant", "invalid field", "unknown declaration"];

/// Line number and text of the first error reported by Lean.
fn first_error(output: &str) -> Option<(usize, String)> {
    for l in lm::located(output, "error") {
        let mut rest = l.after;
        if let Some(r) = rest.strip_prefix('(') {
            match r.find(')') {
                Some(close) => rest = &r[close + 1..],
                None => continue,
            }
        }
        if let Some(msg) = rest.strip_prefix(':') {
            return Some((l.line, msg.strip_prefix(' ').unwrap_or(msg).to_string()));
        }
    }
    None
}

/// Name of the declaration whose header is the last one at or before `line`; a header with
/// no name counts under its keyword. An optional leading `private` is skipped.
fn declaration_at(text: &str, line: usize) -> Option<String> {
    let mut name = None;
    for (k, row) in text.lines().enumerate() {
        if k + 1 > line {
            break;
        }
        let row = match row.strip_prefix("private") {
            Some(r) if r.starts_with(char::is_whitespace) => r.trim_start(),
            _ => row,
        };
        if let Some((kw, rest)) = lm::header(row, KEYWORDS) {
            let token = lm::first_token(rest, &['(', ':']);
            name = Some(if token.is_empty() { kw.to_string() } else { token.to_string() });
        }
    }
    name
}

/// Needs no compiler: the two helpers on fixed text.
#[test]
fn helpers_read_lean_output() {
    assert_eq!(first_error("a.lean:3:2: error(lean.x): bad thing\n"), Some((3, "bad thing".to_string())));
    assert_eq!(first_error("a.lean:3:2: warning: w\nb.lean:7:0: error: e\n"), Some((7, "e".to_string())));
    assert_eq!(first_error("no position"), None);
    let text = "private theorem a : True := trivial\ninstance : Inhabited Nat := \u{27e8}0\u{27e9}\ndef f(x : Nat) := x\n";
    assert_eq!(declaration_at(text, 1).as_deref(), Some("a"));
    assert_eq!(declaration_at(text, 2).as_deref(), Some("instance"));
    assert_eq!(declaration_at(text, 3).as_deref(), Some("f"));
}

/// Each mutant must fail to compile, with its first error inside the target declaration and
/// not a name-resolution error.
#[test]
fn test_mutations_fail_to_compile() {
    if !lm::enabled() {
        return;
    }
    let original = cfg().original();
    let mut failures = Vec::new();
    for (label, old, new, target) in MUTATIONS {
        let text = lm::mutate(&original, label, old, new);
        let result = cfg().compile(&text).expect("compile timed out");
        if result.ok() {
            failures.push(format!("{label} still compiles"));
            continue;
        }
        let Some((line, message)) = first_error(&result.out) else {
            failures.push(format!("{label}: no located error"));
            continue;
        };
        let at = declaration_at(&text, line);
        if at.as_deref() != Some(*target) {
            failures.push(format!("{label}: first error in {at:?}, expected {target}: {message}"));
        } else if NAME_ERRORS.iter().any(|n| message.to_lowercase().contains(n)) {
            failures.push(format!("{label}: fails on a name: {message}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
