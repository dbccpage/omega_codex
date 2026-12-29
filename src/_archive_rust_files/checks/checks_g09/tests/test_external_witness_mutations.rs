//! Statement mutations of ExternalWitness (DER-337) that must fail to compile.
//!
//! The 19 mutations below each make a definition or a theorem statement false: label, text
//! to replace, replacement. A mutant that still compiles means the theorem did not carry the
//! content claimed for it. They cover the four review points of the node: SelD apart from
//! licence existence (M05, M06), every assumption behind the three-place result (M01 to M04,
//! M10, M11, M13), symmetry apart from the external-witness requirement (M07, M14, M15), and
//! exclusion from the licensed class apart from loss of initiality (M12, M17, M18).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/ExternalWitness.lean", "ExternalWitnessMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M01_selD_halved",
        "selD : ∀ c x y, L c x y → D c x ∧ D c y",
        "selD : ∀ c x y, L c x y → D c x ∧ True",
    ),
    (
        "M02_three_places_without_irreflexivity",
        "    (hsel : ∀ c x y, L c x y → D c x ∧ D c y) (hirr : ∀ x, ¬ D x x)\n    (hpar",
        "    (hsel : ∀ c x y, L c x y → D c x ∧ D c y)\n    (hpar",
    ),
    (
        "M03_three_places_without_parallel_law",
        "    (hpar : ∀ c x y, L c x y → ¬ L c y x) {c x y : X} (h : L c x y) :\n    x ≠ y ∧ c ≠ x ∧ c ≠ y := by",
        "    {c x y : X} (h : L c x y) :\n    x ≠ y ∧ c ≠ x ∧ c ≠ y := by",
    ),
    (
        "M04_three_places_without_selD",
        "    (hsel : ∀ c x y, L c x y → D c x ∧ D c y) (hirr : ∀ x, ¬ D x x)\n    (hpar",
        "    (hirr : ∀ x, ¬ D x x)\n    (hpar",
    ),
    (
        "M05_exclusion_without_an_asserted_licence",
        "{c x y : X}\n    (h : s.L c x y) (f : X → Bool) : ¬ ∀ u v, f u = f v → u = v :=",
        "{c x y : X}\n    (f : X → Bool) : ¬ ∀ u v, f u = f v → u = v :=",
    ),
    (
        "M06_s2_asserts_licences",
        "(∀ c x y, ¬ s2Lic.L c x y) ∧",
        "(∀ c x y, s2Lic.L c x y) ∧",
    ),
    (
        "M07_s2_not_irreflexive",
        "    Irrefl s2Lic ∧ (∀ x y, s2Lic.D x y ↔ S2 x y)",
        "    ¬ Irrefl s2Lic ∧ (∀ x y, s2Lic.D x y ↔ S2 x y)",
    ),
    (
        "M08_two_nons_agree",
        "NonsGlossary s2Lic false true ∧ ¬ NonsVol s2Lic false true",
        "NonsGlossary s2Lic false true ∧ NonsVol s2Lic false true",
    ),
    (
        "M09_glossary_site_is_opposition",
        "    UncGlossary s x y ↔ Unc s x y := by",
        "    UncGlossary s x y ↔ Opp s x y := by",
    ),
    (
        "M10_two_place_licence_fixture_satisfies_selD",
        "L false false true ∧\n    ¬ (∀ c x y, L c x y → D c x ∧ D c y) := by",
        "L false false true ∧\n    (∀ c x y, L c x y → D c x ∧ D c y) := by",
    ),
    (
        "M11_one_place_ends_fixture_satisfies_parallel_law",
        "L true false false ∧ ¬ (∀ c x y, L c x y → ¬ L c y x) ∧",
        "L true false false ∧ (∀ c x y, L c x y → ¬ L c y x) ∧",
    ),
    (
        "M12_exclusion_costs_d2_initiality",
        "    Initial d2 ∧ (∀ s : Lic Bool, Irrefl s → ∀ c x y, ¬ s.L c x y) :=",
        "    ¬ Initial d2 ∧ (∀ s : Lic Bool, Irrefl s → ∀ c x y, ¬ s.L c x y) :=",
    ),
    (
        "M13_reflexive_licence_model_is_irreflexive",
        "boolFull.L false false true ∧ ¬ Irrefl boolFull",
        "boolFull.L false false true ∧ Irrefl boolFull",
    ),
    (
        "M14_directed_site_is_symmetric",
        "Unc triad x y ↔ x = .a ∧ y = .b := by",
        "Unc triad x y ↔ (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a) := by",
    ),
    (
        "M15_codex_edge_is_two_way",
        "D2 false true ∧ ¬ D2 true false) ∧",
        "D2 false true ∧ D2 true false) ∧",
    ),
    (
        "M16_initial_carrier_has_four_places",
        "  | a | b | c\n  deriving DecidableEq\n\n/-- The triad",
        "  | a | b | c | e\n  deriving DecidableEq\n\n/-- The triad",
    ),
    (
        "M17_triad_site_initial_in_der_102",
        "theorem triad_site_not_initial : ¬ Initial triadSite := by\n  intro hI",
        "theorem triad_site_not_initial : Initial triadSite := by\n  intro hI",
    ),
    (
        "M18_two_points_suffice_in_licensed_class",
        "(hi : Irrefl P.s) : ¬ Initial2 P := by\n  intro hI",
        "(hi : Irrefl P.s) : Initial2 P := by\n  intro hI",
    ),
    (
        "M19_licensed_fixture_is_cotransitive",
        "Irrefl quadLic ∧ quadLic.L .c .a .b ∧ ¬ Cotrans quadLic.D",
        "Irrefl quadLic ∧ quadLic.L .c .a .b ∧ Cotrans quadLic.D",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(MUTATIONS.len(), 19);
    HARNESS.assert_table_well_formed(MUTATIONS);
}

#[test]
fn original_compiles() {
    HARNESS.assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    HARNESS.assert_mutations_fail_parallel(MUTATIONS);
}
