//! Statement mutations of GroupoidCoordinates that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports TorsorAndOperations; each copy is compiled with `lake env lean`, so
//! the module itself need not be a build root.
//!
//! Every mutation names the declaration where the first compile error must land, and how
//! its falsity is shown:
//! * "decide": the first error is a `decide` failure in that declaration, so the kernel
//!   evaluated the mutated finite statement to false.
//! * "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
//!   with a counterexample from a fixture; all refutations are appended to the unmutated
//!   module and must compile with no `sorry`. This shows the mutated statement is false,
//!   independently of why the mutated proof script stops.
//!
//! The compiles run only with OMEGA_TEST_LEAN_MUTATIONS=1; without it those tests print a
//! note and do nothing. The checks marked "needs no compiler" always run.

use checks_g08::lean_mutation as lm;

const SOURCE: &str = "fm/lean/Math/WitnessedDifference/GroupoidCoordinates.lean";
const STEM: &str = "GroupoidCoordinates";

/// (label, original text, mutated text, declaration of the first error, kind)
const MUTATIONS: &[(&str, &str, &str, &str, &str)] = &[
    // label: (old, new, declaration of the first error, kind)
    (
        "M1_composition_order_swapped",
        "G.comp (coordinate G px py f) (coordinate G py pz g) := by",
        "G.comp (coordinate G py pz g) (coordinate G px py f) := by",
        "coordinate_composition",
        "refute",
    ),
    ("M2_s3_table_entry_wrong", "   2, 4, 0, 5, 1, 3,", "   3, 4, 0, 5, 1, 3,", "s3_laws", "decide"),
    (
        "M3_s3_abelian",
        "theorem s3_nonabelian : ∃ a b : Fin 6, s3.comp a b ≠ s3.comp b a := ⟨1, 2, by decide⟩",
        "theorem s3_nonabelian : ∀ a b : Fin 6, s3.comp a b = s3.comp b a := by decide",
        "s3_nonabelian",
        "decide",
    ),
    ("M4_hom_count_wrong", "(1 : Fin 2) = 6 ∧", "(1 : Fin 2) = 5 ∧", "s3Pair_counts", "decide"),
    (
        "M5_c3_connected_thin",
        "theorem c3_not_connectedThin : ¬ ConnectedThin (c3.toGrpd c3_laws) := by",
        "theorem c3_not_connectedThin : ConnectedThin (c3.toGrpd c3_laws) := by",
        "c3_not_connectedThin",
        "decide",
    ),
    (
        "M6_discrete_connected_thin",
        "    discrete2.RootThin (0 : Fin 2) ∧ ¬ ConnectedThin (discrete2.toGrpd discrete2_laws) := by",
        "    discrete2.RootThin (0 : Fin 2) ∧ ConnectedThin (discrete2.toGrpd discrete2_laws) := by",
        "discrete2_rootThin_not_connectedThin",
        "refute",
    ),
    (
        "M7_monoid_made_group",
        "else if b = 0 then a else 1",
        "else if b = 0 then a else 0",
        "monoidZ_refused",
        "decide",
    ),
    (
        "M8_c3_inverse_fixed",
        "{ c3 with inv := fun a => a }",
        "{ c3 with inv := fun a => fin3 (3 - a.val) }",
        "c3BadInv_refused",
        "decide",
    ),
    (
        "M9_criterion_drops_connectors",
        "theorem connectedThin_iff_root (R : G.Obj) (p : (x : G.Obj) → G.Hom R x) :",
        "theorem connectedThin_iff_root (R : G.Obj) :",
        "connectedThin_iff_root",
        "refute",
    ),
    (
        "M10_thin_drops_root_hypothesis",
        "    (h : ∀ a b : G.Hom R R, a = b) (f g : G.Hom x y) : f = g :=",
        "    (f g : G.Hom x y) : f = g :=",
        "thin_from_root",
        "refute",
    ),
    (
        "M11_inverse_law_dropped_inv",
        "coordinate G py px (G.inv f) = G.inv (coordinate G px py f) := by",
        "coordinate G py px (G.inv f) = coordinate G px py f := by",
        "coordinate_inverse",
        "refute",
    ),
    (
        "M12_coordinates_permuted",
        "[0, 1, 2, 3, 4, 5] := by decide",
        "[0, 1, 2, 3, 5, 4] := by decide",
        "s3Pair_coordinates_distinct",
        "decide",
    ),
    (
        "M13_displacement_is_identity",
        "    f.1 = c2Displacement x y :=",
        "    f.1 = C2.e :=",
        "c2Action_hom_eq_displacement",
        "refute",
    ),
    (
        "M14_table_criterion_drops_connectors",
        concat!(
            "    (p : Fin T.nObj → Fin T.nArr) (hp : T.Connectors r p) :\n",
            "    ConnectedThin",
        ),
        concat!(
            "    (p : Fin T.nObj → Fin T.nArr) :\n",
            "    ConnectedThin",
        ),
        "table_connectedThin_iff",
        "refute",
    ),
    (
        "M15_empty_hypothesis_dropped",
        "theorem not_connectedThin_of_empty (h : G.Obj → False) : ¬ ConnectedThin G := by",
        "theorem not_connectedThin_of_empty : ¬ ConnectedThin G := by",
        "not_connectedThin_of_empty",
        "refute",
    ),
    (
        "M16_inverse_uniqueness_drops_equation",
        "    (h : G.comp f g = G.id x) : g = G.inv f := by",
        "    : g = G.inv f := by",
        "inv_eq_of_comp_eq_id",
        "refute",
    ),
    (
        "M17_related_trans_drops_second",
        "theorem related_trans {x y z : G.Obj} (h : Related G x y) (k : Related G y z) :",
        "theorem related_trans {x y z : G.Obj} (h : Related G x y) :",
        "related_trans",
        "refute",
    ),
    (
        "M18_isotropy_drops_arrow_typing",
        concat!(
            "(hpy : T.src py = R ∧ T.tgt py = y) (hg : T.src g = x ∧ T.tgt g = y) :\n",
            "    T.src (T.coord",
        ),
        concat!(
            "(hpy : T.src py = R ∧ T.tgt py = y) :\n",
            "    T.src (T.coord",
        ),
        "table_coord_isotropy",
        "refute",
    ),
    (
        "M19_pair3_not_thin",
        "theorem pair3_connectedThin : ConnectedThin (pair3.toGrpd pair3_laws) := by",
        "theorem pair3_connectedThin : ¬ ConnectedThin (pair3.toGrpd pair3_laws) := by",
        "pair3_connectedThin",
        "decide",
    ),
    (
        "M20_identity_two_connectors",
        concat!(
            "theorem coordinate_identity {R x : G.Obj} (px : G.Hom R x) :\n",
            "    coordinate G px px (G.id x)",
        ),
        concat!(
            "theorem coordinate_identity {R x : G.Obj} (px py : G.Hom R x) :\n",
            "    coordinate G px py (G.id x)",
        ),
        "coordinate_identity",
        "refute",
    ),
    (
        "M21_change_connectors_inv_a",
        "      G.comp (G.comp a (coordinate G px py f)) (G.inv b) := by",
        "      G.comp (G.comp a (coordinate G px py f)) (G.inv a) := by",
        "coordinate_change_connectors",
        "refute",
    ),
    (
        "M22_reconstruct_of_inverted_coordinate",
        "(f : G.Hom x y) : reconstruct G px py (coordinate G px py f) = f := by",
        "(f : G.Hom x y) : reconstruct G px py (G.inv (coordinate G px py f)) = f := by",
        "reconstruct_coordinate",
        "refute",
    ),
    (
        "M23_coordinate_reconstruct_inverts",
        "(h : G.Hom R R) : coordinate G px py (reconstruct G px py h) = h := by",
        "(h : G.Hom R R) : coordinate G px py (reconstruct G px py h) = G.inv h := by",
        "coordinate_reconstruct",
        "refute",
    ),
    (
        "M24_admit_flipped",
        "theorem accept_isSome_iff (T : Table) : (T.accept).isSome = true ↔ T.Laws := by",
        "theorem accept_isSome_iff (T : Table) : (T.accept).isSome = false ↔ T.Laws := by",
        "accept_isSome_iff",
        "refute",
    ),
    (
        "M25_injective_drops_second_typing",
        "    (hg' : T.src g' = x ∧ T.tgt g' = y) (e : T.coord px py g = T.coord px py g') :",
        "    (e : T.coord px py g = T.coord px py g') :",
        "table_coord_injective",
        "refute",
    ),
    (
        "M26_c2_action_not_thin",
        "theorem c2Action_connectedThin : ConnectedThin c2Action := by",
        "theorem c2Action_connectedThin : ¬ ConnectedThin c2Action := by",
        "c2Action_connectedThin",
        "refute",
    ),
    (
        "M27_table_criterion_negated_root",
        "    ConnectedThin (T.toGrpd h) ↔ T.RootThin r := by",
        "    ConnectedThin (T.toGrpd h) ↔ ¬ T.RootThin r := by",
        "table_connectedThin_iff",
        "refute",
    ),
];

// Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
/// (label, `example (H : <mutated statement>) : False`, checked on the unmutated module)
const REFUTATIONS: &[(&str, &str)] = &[
    (
        "M1_composition_order_swapped",
        concat!(
            "\n",
            "example (H : ∀ (G : Grpd) {R x y z : G.Obj} (px : G.Hom R x) (py : G.Hom R y)\n",
            "    (pz : G.Hom R z) (f : G.Hom x y) (g : G.Hom y z),\n",
            "    coordinate G px pz (G.comp f g) = G.comp (coordinate G py pz g) (coordinate G px py f)) :\n",
            "    False := by\n",
            "  have := congrArg Subtype.val (H (s3.toGrpd s3_laws) (R := (0 : Fin 1)) (x := (0 : Fin 1))\n",
            "    (y := (0 : Fin 1)) (z := (0 : Fin 1))\n",
            "    ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M6_discrete_connected_thin",
        concat!(
            "\n",
            "example (H : discrete2.RootThin (0 : Fin 2) ∧ ConnectedThin (discrete2.toGrpd discrete2_laws)) :\n",
            "    False := by\n",
            "  obtain ⟨⟨f, hs, ht⟩⟩ := (H.2.2 (0 : Fin 2) (1 : Fin 2)).1\n",
            "  exact absurd (hs.symm.trans ht) (by decide)\n",
        ),
    ),
    (
        "M9_criterion_drops_connectors",
        concat!(
            "\n",
            "example (H : ∀ (G : Grpd) (R : G.Obj), ConnectedThin G ↔ ∀ a b : G.Hom R R, a = b) : False :=\n",
            "  discrete2_rootThin_not_connectedThin.2\n",
            "    ((H (discrete2.toGrpd discrete2_laws) (0 : Fin 2)).2\n",
            "      (fun a b => Subtype.ext (by\n",
            "        obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b\n",
            "        exact discrete2_rootThin_not_connectedThin.1 a b ha.1 ha.2 hb.1 hb.2)))\n",
        ),
    ),
    (
        "M10_thin_drops_root_hypothesis",
        concat!(
            "\n",
            "example (H : ∀ (G : Grpd) {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y)\n",
            "    (f g : G.Hom x y), f = g) : False := by\n",
            "  have := H (s3.toGrpd s3_laws) (R := (0 : Fin 1)) (x := (0 : Fin 1)) (y := (0 : Fin 1))\n",
            "    ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩\n",
            "  exact absurd (congrArg Subtype.val this) (by decide)\n",
        ),
    ),
    (
        "M11_inverse_law_dropped_inv",
        concat!(
            "\n",
            "example (H : ∀ (G : Grpd) {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y) (f : G.Hom x y),\n",
            "    coordinate G py px (G.inv f) = coordinate G px py f) : False := by\n",
            "  have := congrArg Subtype.val (H (c3.toGrpd c3_laws) (R := (0 : Fin 1)) (x := (0 : Fin 1))\n",
            "    (y := (0 : Fin 1)) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M13_displacement_is_identity",
        concat!(
            "\n",
            "example (H : ∀ (x y : Bool) (f : c2Action.Hom x y), f.1 = C2.e) : False := by\n",
            "  have := H false true ⟨C2.r, rfl⟩\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M14_table_criterion_drops_connectors",
        concat!(
            "\n",
            "example (H : ∀ (T : Table) (h : T.Laws) (r : Fin T.nObj) (p : Fin T.nObj → Fin T.nArr),\n",
            "    ConnectedThin (T.toGrpd h) ↔ T.RootThin r) : False :=\n",
            "  discrete2_rootThin_not_connectedThin.2\n",
            "    ((H discrete2 discrete2_laws 0 (fun x => x)).2 discrete2_rootThin_not_connectedThin.1)\n",
        ),
    ),
    (
        "M15_empty_hypothesis_dropped",
        concat!(
            "\n",
            "example (H : ∀ G : Grpd, ¬ ConnectedThin G) : False := H _ pair3_connectedThin\n",
        ),
    ),
    (
        "M16_inverse_uniqueness_drops_equation",
        concat!(
            "\n",
            "example (H : ∀ (G : Grpd) {x y : G.Obj} (f : G.Hom x y) (g : G.Hom y x), g = G.inv f) :\n",
            "    False := by\n",
            "  have := congrArg Subtype.val (H (s3.toGrpd s3_laws) (x := (0 : Fin 1)) (y := (0 : Fin 1))\n",
            "    ⟨0, by decide⟩ ⟨1, by decide⟩)\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M17_related_trans_drops_second",
        concat!(
            "\n",
            "example (H : ∀ (G : Grpd) {x y z : G.Obj}, Related G x y → Related G x z) : False := by\n",
            "  obtain ⟨⟨f, hs, ht⟩⟩ := H (discrete2.toGrpd discrete2_laws) (x := (0 : Fin 2))\n",
            "    (y := (0 : Fin 2)) (z := (1 : Fin 2)) ⟨⟨0, by decide⟩⟩\n",
            "  exact absurd (hs.symm.trans ht) (by decide)\n",
        ),
    ),
    (
        "M18_isotropy_drops_arrow_typing",
        concat!(
            "\n",
            "example (H : ∀ (T : Table) (h : T.Laws) {R x y : Fin T.nObj} (px py g : Fin T.nArr)\n",
            "    (hpx : T.src px = R ∧ T.tgt px = x) (hpy : T.src py = R ∧ T.tgt py = y),\n",
            "    T.src (T.coord px py g) = R ∧ T.tgt (T.coord px py g) = R) : False := by\n",
            "  have := (H s3Pair s3Pair_laws (R := (0 : Fin 2)) (x := (1 : Fin 2)) (y := (0 : Fin 2))\n",
            "    (fin24 6) (fin24 0) (fin24 18) (by decide) (by decide)).2\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M20_identity_two_connectors",
        concat!(
            "\n",
            "example (H : ∀ (G : Grpd) {R x : G.Obj} (px py : G.Hom R x),\n",
            "    coordinate G px py (G.id x) = G.id R) : False := by\n",
            "  have := congrArg Subtype.val (H (s3.toGrpd s3_laws) (R := (0 : Fin 1)) (x := (0 : Fin 1))\n",
            "    ⟨0, by decide⟩ ⟨1, by decide⟩)\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M21_change_connectors_inv_a",
        concat!(
            "\n",
            "example (H : ∀ (G : Grpd) {R' R x y : G.Obj} (a b : G.Hom R' R) (px : G.Hom R x)\n",
            "    (py : G.Hom R y) (f : G.Hom x y),\n",
            "    coordinate G (G.comp a px) (G.comp b py) f =\n",
            "      G.comp (G.comp a (coordinate G px py f)) (G.inv a)) : False := by\n",
            "  have := congrArg Subtype.val (H (s3.toGrpd s3_laws) (R' := (0 : Fin 1)) (R := (0 : Fin 1))\n",
            "    (x := (0 : Fin 1)) (y := (0 : Fin 1))\n",
            "    ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M22_reconstruct_of_inverted_coordinate",
        concat!(
            "\n",
            "example (H : ∀ (G : Grpd) {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y) (f : G.Hom x y),\n",
            "    reconstruct G px py (G.inv (coordinate G px py f)) = f) : False := by\n",
            "  have := congrArg Subtype.val (H (c3.toGrpd c3_laws) (R := (0 : Fin 1)) (x := (0 : Fin 1))\n",
            "    (y := (0 : Fin 1)) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M23_coordinate_reconstruct_inverts",
        concat!(
            "\n",
            "example (H : ∀ (G : Grpd) {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y) (h : G.Hom R R),\n",
            "    coordinate G px py (reconstruct G px py h) = G.inv h) : False := by\n",
            "  have := congrArg Subtype.val (H (c3.toGrpd c3_laws) (R := (0 : Fin 1)) (x := (0 : Fin 1))\n",
            "    (y := (0 : Fin 1)) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M24_admit_flipped",
        concat!(
            "\n",
            "example (H : ∀ T : Table, (T.accept).isSome = false ↔ T.Laws) : False := by\n",
            "  have h1 := (accept_isSome_iff s3).2 s3_laws\n",
            "  have h2 := (H s3).2 s3_laws\n",
            "  rw [h1] at h2\n",
            "  cases h2\n",
        ),
    ),
    (
        "M25_injective_drops_second_typing",
        concat!(
            "\n",
            "example (H : ∀ (T : Table) (h : T.Laws) {R x y : Fin T.nObj} (px py g g' : Fin T.nArr)\n",
            "    (hpx : T.src px = R ∧ T.tgt px = x) (hpy : T.src py = R ∧ T.tgt py = y)\n",
            "    (hg : T.src g = x ∧ T.tgt g = y) (e : T.coord px py g = T.coord px py g'), g = g') :\n",
            "    False := by\n",
            "  have := H s3Pair s3Pair_laws (R := (0 : Fin 2)) (x := (0 : Fin 2)) (y := (0 : Fin 2))\n",
            "    (fin24 0) (fin24 0) (fin24 0) (fin24 12) (by decide) (by decide) (by decide) (by decide)\n",
            "  exact absurd this (by decide)\n",
        ),
    ),
    (
        "M26_c2_action_not_thin",
        concat!(
            "\n",
            "example (H : ¬ ConnectedThin c2Action) : False := by\n",
            "  apply H\n",
            "  refine ⟨⟨false⟩, fun x y => ⟨⟨⟨c2Displacement x y, c2Displacement_spec x y⟩⟩, ?_⟩⟩\n",
            "  intro f g\n",
            "  apply Subtype.ext\n",
            "  exact ((c2Displacement_unique x y f.1).1 f.2).trans\n",
            "    ((c2Displacement_unique x y g.1).1 g.2).symm\n",
        ),
    ),
    (
        "M27_table_criterion_negated_root",
        concat!(
            "\n",
            "example (H : ∀ (T : Table) (h : T.Laws) (r : Fin T.nObj) (p : Fin T.nObj → Fin T.nArr)\n",
            "    (hp : T.Connectors r p), ConnectedThin (T.toGrpd h) ↔ ¬ T.RootThin r) : False :=\n",
            "  (H pair3 pair3_laws 0 pair3Conn pair3_connectors).1 pair3_connectedThin (by decide)\n",
        ),
    ),
];

const KEYWORDS: &[&str] = &["theorem", "def", "abbrev", "example", "instance", "structure", "@[reducible] def"];
const NAMESPACE_END: &str = "end WitnessedDifference.GroupoidCoordinates";

fn cfg() -> lm::Config {
    lm::Config::lake(SOURCE, STEM, Some(900))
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

/// Needs no compiler.
#[test]
fn test_every_refute_mutation_has_a_refutation() {
    lm::assert_refute_bookkeeping(MUTATIONS, REFUTATIONS);
}

#[test]
fn test_refutations_compile() {
    if lm::enabled() {
        lm::assert_refutations_compile(&cfg(), NAMESPACE_END, REFUTATIONS);
    }
}

#[test]
fn test_mutations_fail_at_the_mutated_statement() {
    if lm::enabled() {
        lm::assert_fail_at_statement(&cfg(), MUTATIONS, KEYWORDS);
    }
}
