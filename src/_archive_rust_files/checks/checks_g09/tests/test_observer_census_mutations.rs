//! Statement mutations of `WitnessedDifference.ObserverCensus` (DER-11021) that must fail to
//! compile.
//!
//! Each row makes a definition, a listed partition or a census number false: label, text to
//! replace, replacement. A mutant that still compiles means the theorem did not carry the
//! content claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_size_four_has_91_pairs_with_total_join",
        "theorem census4 : census parts4 = (15, 196, 90, 120, 84) := by decide",
        "theorem census4 : census parts4 = (15, 196, 91, 120, 84) := by decide",
    ),
    (
        "M02_size_three_has_no_pair_with_total_join",
        "theorem census3 : census parts3 = (5, 16, 6, 6, 6) := by decide",
        "theorem census3 : census parts3 = (5, 16, 0, 6, 6) := by decide",
    ),
    (
        "M03_join_is_one_step_only",
        "  (List.range a.length).all fun s => (List.range a.length).all fun t => link4 a b s t",
        "  (List.range a.length).all fun s => (List.range a.length).all fun t => link a b s t",
    ),
    (
        "M04_common_invariant_may_be_constant",
        "  ps.any fun r => !constant r && refines a r && refines b r",
        "  ps.any fun r => refines a r && refines b r",
    ),
    (
        "M05_a_partition_listed_twice",
        "   [0, 1, 1, 2], [0, 1, 2, 0], [0, 1, 2, 1], [0, 1, 2, 2], [0, 1, 2, 3]]",
        "   [0, 1, 1, 2], [0, 1, 2, 0], [0, 1, 2, 1], [0, 1, 2, 2], [0, 1, 2, 2]]",
    ),
    (
        "M06_the_example_pair_shares_a_block",
        "    joinTotal [0, 0, 1] [0, 1, 0] = true ∧ hasCommon parts3 [0, 0, 1] [0, 1, 0] = false := by",
        "    joinTotal [0, 0, 1] [0, 0, 1] = true ∧ hasCommon parts3 [0, 0, 1] [0, 1, 0] = false := by",
    ),
    (
        "M07_equivalence_stated_with_a_total_join",
        "  (pairs ps).all fun p => hasCommon ps p.1 p.2 == !joinTotal p.1 p.2",
        "  (pairs ps).all fun p => hasCommon ps p.1 p.2 == joinTotal p.1 p.2",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("fm/lean/Math/WitnessedDifference/ObserverCensus.lean", "ObserverCensusMutant.lean")
    }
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
