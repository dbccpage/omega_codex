//! Statement mutations of GammaReconciliation that must fail to compile
//! (port of tests/test_gamma_reconciliation_mutations.py; the table is
//! data/gamma_reconciliation_mutations.json).
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. The module imports
//! ProjectionObstruction.DualWitness.GeneralCertificate and
//! WitnessedDifference.ComponentRepair; each copy is compiled with `lake env lean` in a
//! temporary directory, so the module itself need not be a build root and the repository
//! source is never written.
//!
//! Every mutation names the declaration where the first compile error must land, and how
//! its falsity is shown ("decide" or "refute"; see the library module). Hypothesis drops
//! are refute mutations: the refutation shows the hypothesis is needed.
//!
//! The three tests that run Lean are gated by OMEGA_TEST_LEAN_MUTATIONS=1, like the other
//! real-Lean mutation tests. The table checks (pairing, anchors, marker, no placeholder in
//! the refutations) read files only and always run.

use checks_g06::gate_mutation_controls::statement_mutations::{lean_mutations_enabled, MutationSet};
use checks_g06::gate_mutation_controls::support::{count_occurrences, find_bounded_word};

const SKIP: &str = "skipped: set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations";

fn table() -> MutationSet {
    MutationSet::gamma_reconciliation()
}

#[test]
fn test_table_is_the_python_table() {
    let t = table();
    assert_eq!(t.source, "fm/lean/Math/WitnessedDifference/GammaReconciliation.lean");
    assert_eq!(t.end_marker, "end WitnessedDifference.GammaReconciliation");
    assert_eq!(t.mutant_file, "GammaReconciliationMutant.lean");
    assert_eq!(
        t.declaration_prefixes,
        ["theorem", "def", "abbrev", "example", "instance", "structure", "@[reducible] def"]
    );
    assert_eq!(t.mutations.len(), 41);
    assert_eq!(t.mutations.iter().filter(|m| m.kind == "decide").count(), 7);
    assert_eq!(t.refutations.len(), 34);
    assert_eq!(t.mutations[0].label, "M1_sufficiency_strict");
    assert_eq!(t.mutations[40].label, "M41_floor_drops_column_mass");
    assert!(t.mutations.iter().all(|m| m.old != m.new));
}

#[test]
fn test_every_refute_mutation_has_a_refutation() {
    let errors = table().pairing_errors();
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn test_anchors_and_marker_occur_once() {
    let t = table();
    let original = t.original().unwrap();
    assert_eq!(count_occurrences(&original, &t.end_marker), 1);
    let errors = t.anchor_errors(&original);
    assert!(errors.is_empty(), "{errors:?}");
    // Every mutant differs from the original.
    assert!(t.mutants(&original).iter().all(|(_, text)| *text != original));
}

#[test]
fn test_refutations_hold_no_placeholder() {
    let block = table().refutation_block();
    for word in ["sorry", "admit", "native_decide"] {
        assert_eq!(find_bounded_word(&block, word, 0), None, "{word}");
    }
}

#[test]
fn test_original_compiles() {
    if !lean_mutations_enabled() {
        eprintln!("{SKIP}");
        return;
    }
    let t = table();
    let result = t.compile(&t.original().unwrap()).unwrap();
    assert_eq!(result.returncode, 0, "{}", result.output());
}

#[test]
fn test_refutations_compile() {
    if !lean_mutations_enabled() {
        eprintln!("{SKIP}");
        return;
    }
    let t = table();
    let text = t.with_refutations(&t.original().unwrap()).unwrap();
    let result = t.compile(&text).unwrap();
    let output = result.output();
    assert_eq!(result.returncode, 0, "{output}");
    assert!(!output.contains("sorry"), "{output}");
    assert_eq!(count_occurrences(&output, "error"), 0, "{output}");
}

#[test]
fn test_mutations_fail_at_the_mutated_statement() {
    if !lean_mutations_enabled() {
        eprintln!("{SKIP}");
        return;
    }
    let t = table();
    let faults = t.mutation_faults(&t.original().unwrap()).unwrap();
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
