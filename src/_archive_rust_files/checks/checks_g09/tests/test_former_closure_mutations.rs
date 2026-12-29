//! Statement mutations of `WitnessedDifference.FormerClosure` (DER-12100) that must fail to
//! compile.
//!
//! Each row drops a side condition of the grammar, adds a boundary former to it, or turns a
//! headline statement false: label, text to replace, replacement. A mutant that still
//! compiles means the theorem did not carry the content claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_sigma_without_a_formed_index",
        "  | sigma {A : Type} (B : A → Type) : Formed X A → (∀ a, Formed X (B a)) →",
        "  | sigma {A : Type} (B : A → Type) : (∀ a, Formed X (B a)) →",
    ),
    (
        "M02_pi_without_formed_fibres",
        "  | pi (A : Type) (B : A → Type) : (∀ a, Formed X (B a)) → Formed X (∀ a, B a)",
        "  | pi (A : Type) (B : A → Type) : Formed X (∀ a, B a)",
    ),
    (
        "M03_wtype_without_a_formed_shape_sort",
        "  | wtype {A : Type} (B : A → Type) : Formed X A → Formed X (W A B)",
        "  | wtype {A : Type} (B : A → Type) : Formed X (W A B)",
    ),
    (
        "M04_onto_without_ontoness",
        "  | onto {A B : Type} (f : A → B) : (∀ b, ∃ a, f a = b) → Formed X A → Formed X B",
        "  | onto {A B : Type} (f : A → B) : Formed X A → Formed X B",
    ),
    (
        "M05_sum_added_to_the_grammar",
        "  | unit : Formed X Unit\n",
        "  | unit : Formed X Unit\n  | sum {A B : Type} : Formed X A → Formed X B → Formed X (A ⊕ B)\n",
    ),
    (
        "M06_prop_as_a_carrier_added",
        "  | proof (P : Prop) : Formed X (PLift P)\n",
        "  | proof (P : Prop) : Formed X (PLift P)\n  | props : Formed X Prop\n",
    ),
    (
        "M07_closure_without_the_hypothesis_on_the_sort",
        "theorem formed_atMostOne {X : Type} (h : AtMostOne X) {A : Type} (hf : Formed X A) :",
        "theorem formed_atMostOne {X : Type} {A : Type} (hf : Formed X A) :",
    ),
    (
        "M08_w_trees_without_one_shape",
        "theorem atMostOne_w {A : Type} (B : A → Type) (hA : AtMostOne A) : AtMostOne (W A B) := by",
        "theorem atMostOne_w {A : Type} (B : A → Type) : AtMostOne (W A B) := by",
    ),
    (
        "M09_sigma_index_fixture_with_one_index",
        "theorem sigma_index_needed : Two (Σ _ : Bool, Unit) :=",
        "theorem sigma_index_needed : Two (Σ _ : Unit, Unit) :=",
    ),
    (
        "M10_wtype_fixture_with_a_unary_arity",
        "theorem wtype_shape_needed : Two (W Bool fun _ => Empty) :=",
        "theorem wtype_shape_needed : Two (W Bool fun _ => Unit) :=",
    ),
    (
        "M11_prop_roles_read_as_the_same",
        "    (∀ P : Prop, Formed X (PLift P)) ∧ ¬ Formed X Prop :=",
        "    (∀ P : Prop, Formed X (PLift P)) ∧ Formed X Prop :=",
    ),
    (
        "M12_code_arrow_read_as_a_sum",
        "  | .arrow _ d => .arrow _ (code_formed X d)",
        "  | .arrow c d => .prod (code_formed X c) (code_formed X d)",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/FormerClosure.lean", "FormerClosureMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 12);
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
