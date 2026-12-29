//! Statement mutations of IdentificationObstruction that must fail to compile.
//!
//! Each mutation weakens, strengthens, or drops one hypothesis of a theorem, or
//! moves a negative fixture onto the wrong pair. A mutation that still compiles
//! means the theorem did not carry the content it claims. Gated like the other
//! real-Lean mutation tests. The module imports nothing beyond Lean core, so the
//! mutants compile with plain `lean` and no library build is needed first.
//!
//! Ported from `tests/test_identification_obstruction_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/IdentificationObstruction.lean"],
    mutant_file: "IdentificationObstructionMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_image_loop_unmerged",
            source: 0,
            old: "    (∃ w, Image q R w w) ↔ ∃ x y, R x y ∧ q x = q y :=\n",
            new: "    (∃ w, Image q R w w) ↔ ∃ x y, R x y ∧ q x ≠ q y :=\n",
        },
        Mutation {
            label: "M2_obstruction_one_orientation",
            source: 0,
            old: "    (u v : T) : (∃ w, Image (merge u v) R w w) ↔ (R u v ∨ R v u) := by\n",
            new: "    (u v : T) : (∃ w, Image (merge u v) R w w) ↔ R u v := by\n",
        },
        Mutation {
            label: "M3_obstruction_without_legal",
            source: 0,
            old: "theorem identification_obstructed_iff [DecidableEq T] {R : T → T → Prop} (h : Legal R)\n",
            new: "theorem identification_obstructed_iff [DecidableEq T] {R : T → T → Prop}\n",
        },
        Mutation {
            label: "M4_legal_image_merges",
            source: 0,
            old: "    Legal (Image q R) ↔ ∀ x y, R x y → q x ≠ q y :=\n",
            new: "    Legal (Image q R) ↔ ∀ x y, R x y → q x = q y :=\n",
        },
        Mutation {
            label: "M5_identification_legal_one_side",
            source: 0,
            old: "    (u v : T) : Legal (Image (merge u v) R) ↔ (¬ R u v ∧ ¬ R v u) := by\n",
            new: "    (u v : T) : Legal (Image (merge u v) R) ↔ ¬ R u v := by\n",
        },
        Mutation {
            label: "M6_removal_from_any_pair",
            source: 0,
            old: "theorem only_removal_restores {R R' : T → T → Prop} (hR : ∃ x, R x x) (hR' : Legal R') :\n",
            new: "theorem only_removal_restores {R R' : T → T → Prop} (hR : ∃ x y, R x y) (hR' : Legal R') :\n",
        },
        Mutation {
            label: "M7_additions_without_inclusion",
            source: 0,
            old: "theorem loop_survives_additions {R R' : T → T → Prop} (hsub : ∀ x y, R x y → R' x y)\n",
            new: "theorem loop_survives_additions {R R' : T → T → Prop}\n",
        },
        Mutation {
            label: "M8_fixtureB_merges_asserted_pair",
            source: 0,
            old: "      Legal (Image (merge 0 2) (fun x y => tableB x y = true)) := by\n",
            new: "      Legal (Image (merge 0 1) (fun x y => tableB x y = true)) := by\n",
        },
        Mutation {
            label: "M9_fixtureA_no_asserted_pair",
            source: 0,
            old: "def tableA (x y : Fin 3) : Bool := x == 0 && y == 1\n",
            new: "def tableA (x y : Fin 3) : Bool := x == 0 && y == 2\n",
        },
    ],
};

#[test]
fn anchors_are_unique() {
    mutations::assert_anchors(&SUITE);
}

#[test]
fn original_compiles() {
    mutations::assert_originals_compile(&SUITE);
}

#[test]
fn mutations_fail_to_compile() {
    mutations::assert_mutations_fail(&SUITE);
}
