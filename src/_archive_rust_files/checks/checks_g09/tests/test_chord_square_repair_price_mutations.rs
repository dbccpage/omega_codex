//! Statement mutations of ChordSquareRepairPrice that must fail to compile.
//!
//! Each mutation changes one theorem statement, one definition or one fixture so that a stated
//! fact becomes false (a dropped hypothesis, a wrong edge, a dropped disjunct, a wrong bound, a
//! wrong witness). A mutation that still compiles means the module did not carry the content it
//! claims. Gated like the other real-Lean mutation tests; the module imports
//! NaturalSectionHolonomy, so the mutants compile with plain `lean` against the built library
//! (`LEAN_PATH=.lake/build/lib/lean`).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("fm/lean/Math/WitnessedDifference/ChordSquareRepairPrice.lean", "ChordSquareRepairPriceMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_flux2_wrong_edge",
        "def flux2 (w : E5 → G) : G := P.op (P.op (w .e03) (w .e32)) (w .e20)\n",
        "def flux2 (w : E5 → G) : G := P.op (P.op (w .e03) (w .e13)) (w .e20)\n",
    ),
    (
        "M2_section_needs_only_face_one",
        "    (∃ s : HSec (family (chord P w)), HIsNatural (family (chord P w)) s) ↔\n      (flux1 P w = P.e ∧ flux2 P w = P.e) :=",
        "    (∃ s : HSec (family (chord P w)), HIsNatural (family (chord P w)) s) ↔\n      (flux1 P w = P.e) :=",
    ),
    (
        "M3_outer_blind_without_nonzero_phi",
        "theorem outer_zero_but_obstructed (Φ : G) (hΦ : Φ ≠ P.e) :",
        "theorem outer_zero_but_obstructed (Φ : G) :",
    ),
    (
        "M4_flux1_chord_not_inverted",
        "def flux1 (w : E5 → G) : G := P.op (P.op (w .e01) (w .e13)) (P.inv (w .e03))",
        "def flux1 (w : E5 → G) : G := P.op (P.op (w .e01) (w .e13)) (w .e03)",
    ),
    (
        "M5_price_one_drops_antidiagonal",
        "      (flux1 P w = P.e ∨ flux2 P w = P.e ∨ flux2 P w = P.inv (flux1 P w)) := by\n  have h0",
        "      (flux1 P w = P.e ∨ flux2 P w = P.e) := by\n  have h0",
    ),
    (
        "M6_price_two_becomes_one",
        "theorem repair_mass_le_two : ∃ θ : V4 → G, suppMass P (residual P w θ) ≤ 2 := by",
        "theorem repair_mass_le_two : ∃ θ : V4 → G, suppMass P (residual P w θ) ≤ 1 := by",
    ),
    (
        "M7_mass_ignores_chord",
        "  ind P (v .e01) + ind P (v .e13) + ind P (v .e32) + ind P (v .e20) + ind P (v .e03)\n",
        "  ind P (v .e01) + ind P (v .e13) + ind P (v .e32) + ind P (v .e20)\n",
    ),
    (
        "M8_square_section_iff_flux_nonzero",
        "(∃ s : HSec (family (square P Φ)), HIsNatural (family (square P Φ)) s) ↔ Φ = P.e := by",
        "(∃ s : HSec (family (square P Φ)), HIsNatural (family (square P Φ)) s) ↔ Φ ≠ P.e := by",
    ),
    (
        "M9_z3_price_two_on_anti_diagonal",
        "      ¬ ∃ θ : V4 → Fin 3, suppMass zmod3 (residual zmod3 (pairRep zmod3 1 1) θ) ≤ 1 :=",
        "      ¬ ∃ θ : V4 → Fin 3, suppMass zmod3 (residual zmod3 (pairRep zmod3 1 2) θ) ≤ 1 :=",
    ),
    (
        "M10_z3_price_one_at_flat_class",
        "    (¬ ∃ θ : V4 → Fin 3, suppMass zmod3 (residual zmod3 (pairRep zmod3 1 0) θ) = 0) ∧",
        "    (¬ ∃ θ : V4 → Fin 3, suppMass zmod3 (residual zmod3 (pairRep zmod3 0 0) θ) = 0) ∧",
    ),
    (
        "M11_zmod3_inverse_is_identity_map",
        "  inv x := 0 - x\n",
        "  inv x := x\n",
    ),
    (
        "M12_separating_assignment_not_inverted",
        "  | .e32 => P.inv Φ\n",
        "  | .e32 => Φ\n",
    ),
    (
        "M13_potential_wrong_at_v2",
        "  | .v2 => P.inv (w .e20)\n",
        "  | .v2 => w .e20\n",
    ),
    (
        "M14_tree_potential_misses_edge",
        "  | .v2 => P.op (P.op (w .e01) (w .e13)) (w .e32)\n",
        "  | .v2 => P.op (w .e01) (w .e13)\n",
    ),
    (
        "M16_small_residual_axes_allow_mass_two",
        "    (h : suppMass P r ≤ 1) :\n    flux1",
        "    (h : suppMass P r ≤ 2) :\n    flux1",
    ),
    (
        "M15_hop_phase_not_antisymmetric",
        "    | .v1, .v0 => P.inv (w .e01)\n",
        "    | .v1, .v0 => w .e01\n",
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
