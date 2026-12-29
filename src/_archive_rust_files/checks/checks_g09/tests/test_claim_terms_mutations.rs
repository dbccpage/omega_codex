//! Statement mutations of `Reasoning.ClaimTerms` (DER-13000) that must fail to compile.
//!
//! Each row drops one terms rule or one hypothesis, or flips one decided verdict: label,
//! text to replace, replacement. A mutant that still compiles means the rule did no work.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_derived_claim_needs_no_receipt",
        "(n.bucket != .derived || n.receipt.isSome) &&",
        "true &&",
    ),
    (
        "M02_imagined_provider_owes_a_link",
        "(fun p => p != n.id && isOwed b p)",
        "(fun p => p != n.id)",
    ),
    (
        "M03_links_checked_one_way_only",
        "def sameSet (xs ys : List Nat) : Bool := xs.all (ys.contains ·) && ys.all (xs.contains ·)",
        "def sameSet (xs ys : List Nat) : Bool := xs.all (ys.contains ·)",
    ),
    (
        "M04_locality_without_the_side_condition",
        "(hb : bookOk b = true) (hl : ∀ l ∈ ls, ∀ m ∈ b.nodes, l.dst ≠ m.id) :\n    bookOk (splice b ns ls) = ns.all",
        "(hb : bookOk b = true) :\n    bookOk (splice b ns ls) = ns.all",
    ),
    (
        "M05_any_provider_bucket_will_do",
        "| some k => n.bucket == .imagined || k == .owed",
        "| some _ => true",
    ),
    (
        "M06_unknown_terms_pass",
        "n.holdsOn.all (fun t => (provider b t).isSome) &&",
        "true &&",
    ),
    (
        "M07_link_into_base_is_harmless",
        "bookOk (splice base [claim] [⟨1, 3⟩, ⟨3, 2⟩]) = false := by decide",
        "bookOk (splice base [claim] [⟨1, 3⟩, ⟨3, 2⟩]) = true := by decide",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Reasoning/ClaimTerms.lean", "ClaimTermsMutant.lean") }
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
