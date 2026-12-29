//! Statement mutations of `BlackHoles.ReportFibre` (DER-12800) that must fail to compile.
//!
//! Each row makes a definition or a headline statement false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_read_back_after_step_without_inverse",
        "    rw [hg, U.back_step]",
        "    rw [hg]",
    ),
    (
        "M02_merge_matrix_keeps_no_mass",
        "def merge (v : Nat × Nat) : Nat × Nat := (v.1 + v.2, 0)",
        "def merge (v : Nat × Nat) : Nat × Nat := (v.1 + v.2, 1)",
    ),
    (
        "M03_mass_keeping_gives_injectivity",
        "theorem mass_keeping_not_injective :\n    ¬ ∀ f",
        "theorem mass_keeping_not_injective :\n    ∀ f",
    ),
    (
        "M04_hadamard_twice_is_identity",
        "hadamard (hadamard v) = (2 * v.1, 2 * v.2)",
        "hadamard (hadamard v) = (v.1, v.2)",
    ),
    (
        "M05_hadamard_has_an_integer_inverse",
        "    ¬ ∃ w00 w01 w10 w11 : Int, ∀ v, lin w00 w01 w10 w11 (hadamard v) = v",
        "    ∃ w00 w01 w10 w11 : Int, ∀ v, lin w00 w01 w10 w11 (hadamard v) = v",
    ),
    (
        "M06_outside_fibres_are_single",
        "    fibreCount (fun s => outside (tangle s)) false = 2 ∧",
        "    fibreCount (fun s => outside (tangle s)) false = 1 ∧",
    ),
    (
        "M07_tangle_does_not_write_the_inside_bit",
        "def tangle (s : Bool × Bool) : Bool × Bool := (s.1, xor s.2 s.1)",
        "def tangle (s : Bool × Bool) : Bool × Bool := (s.1, s.1)",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/BlackHoles/ReportFibre.lean", "ReportFibreMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 7);
    harness().assert_table_well_formed(TABLE);
}

#[test]
fn originals_compile() {
    harness().assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    harness().assert_mutations_fail_parallel(TABLE);
}
