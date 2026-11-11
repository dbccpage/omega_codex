"""Statement mutations of GroupoidCoordinates that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports TorsorAndOperations; each copy is compiled with `lake env lean`, so
the module itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with a counterexample from a fixture; all refutations are appended to the unmutated
  module and must compile with no `sorry`. This shows the mutated statement is false,
  independently of why the mutated proof script stops.
"""
from concurrent.futures import ThreadPoolExecutor
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/GroupoidCoordinates.lean"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_composition_order_swapped": (
        "G.comp (coordinate G px py f) (coordinate G py pz g) := by",
        "G.comp (coordinate G py pz g) (coordinate G px py f) := by",
        "coordinate_composition", "refute"),
    "M2_s3_table_entry_wrong": (
        "   2, 4, 0, 5, 1, 3,",
        "   3, 4, 0, 5, 1, 3,",
        "s3_laws", "decide"),
    "M3_s3_abelian": (
        "theorem s3_nonabelian : ∃ a b : Fin 6, s3.comp a b ≠ s3.comp b a := ⟨1, 2, by decide⟩",
        "theorem s3_nonabelian : ∀ a b : Fin 6, s3.comp a b = s3.comp b a := by decide",
        "s3_nonabelian", "decide"),
    "M4_hom_count_wrong": (
        "(1 : Fin 2) = 6 ∧",
        "(1 : Fin 2) = 5 ∧",
        "s3Pair_counts", "decide"),
    "M5_c3_connected_thin": (
        "theorem c3_not_connectedThin : ¬ ConnectedThin (c3.toGrpd c3_laws) := by",
        "theorem c3_not_connectedThin : ConnectedThin (c3.toGrpd c3_laws) := by",
        "c3_not_connectedThin", "decide"),
    "M6_discrete_connected_thin": (
        "    discrete2.RootThin (0 : Fin 2) ∧ ¬ ConnectedThin (discrete2.toGrpd discrete2_laws) := by",
        "    discrete2.RootThin (0 : Fin 2) ∧ ConnectedThin (discrete2.toGrpd discrete2_laws) := by",
        "discrete2_rootThin_not_connectedThin", "refute"),
    "M7_monoid_made_group": (
        "else if b = 0 then a else 1",
        "else if b = 0 then a else 0",
        "monoidZ_refused", "decide"),
    "M8_c3_inverse_fixed": (
        "{ c3 with inv := fun a => a }",
        "{ c3 with inv := fun a => fin3 (3 - a.val) }",
        "c3BadInv_refused", "decide"),
    "M9_criterion_drops_connectors": (
        "theorem connectedThin_iff_root (R : G.Obj) (p : (x : G.Obj) → G.Hom R x) :",
        "theorem connectedThin_iff_root (R : G.Obj) :",
        "connectedThin_iff_root", "refute"),
    "M10_thin_drops_root_hypothesis": (
        "    (h : ∀ a b : G.Hom R R, a = b) (f g : G.Hom x y) : f = g :=",
        "    (f g : G.Hom x y) : f = g :=",
        "thin_from_root", "refute"),
    "M11_inverse_law_dropped_inv": (
        "coordinate G py px (G.inv f) = G.inv (coordinate G px py f) := by",
        "coordinate G py px (G.inv f) = coordinate G px py f := by",
        "coordinate_inverse", "refute"),
    "M12_coordinates_permuted": (
        "[0, 1, 2, 3, 4, 5] := by decide",
        "[0, 1, 2, 3, 5, 4] := by decide",
        "s3Pair_coordinates_distinct", "decide"),
    "M13_displacement_is_identity": (
        "    f.1 = c2Displacement x y :=",
        "    f.1 = C2.e :=",
        "c2Action_hom_eq_displacement", "refute"),
    "M14_table_criterion_drops_connectors": (
        "    (p : Fin T.nObj → Fin T.nArr) (hp : T.Connectors r p) :\n    ConnectedThin",
        "    (p : Fin T.nObj → Fin T.nArr) :\n    ConnectedThin",
        "table_connectedThin_iff", "refute"),
    "M15_empty_hypothesis_dropped": (
        "theorem not_connectedThin_of_empty (h : G.Obj → False) : ¬ ConnectedThin G := by",
        "theorem not_connectedThin_of_empty : ¬ ConnectedThin G := by",
        "not_connectedThin_of_empty", "refute"),
    "M16_inverse_uniqueness_drops_equation": (
        "    (h : G.comp f g = G.id x) : g = G.inv f := by",
        "    : g = G.inv f := by",
        "inv_eq_of_comp_eq_id", "refute"),
    "M17_related_trans_drops_second": (
        "theorem related_trans {x y z : G.Obj} (h : Related G x y) (k : Related G y z) :",
        "theorem related_trans {x y z : G.Obj} (h : Related G x y) :",
        "related_trans", "refute"),
    "M18_isotropy_drops_arrow_typing": (
        "(hpy : T.src py = R ∧ T.tgt py = y) (hg : T.src g = x ∧ T.tgt g = y) :\n    T.src (T.coord",
        "(hpy : T.src py = R ∧ T.tgt py = y) :\n    T.src (T.coord",
        "table_coord_isotropy", "refute"),
    "M19_pair3_not_thin": (
        "theorem pair3_connectedThin : ConnectedThin (pair3.toGrpd pair3_laws) := by",
        "theorem pair3_connectedThin : ¬ ConnectedThin (pair3.toGrpd pair3_laws) := by",
        "pair3_connectedThin", "decide"),
    "M20_identity_two_connectors": (
        "theorem coordinate_identity {R x : G.Obj} (px : G.Hom R x) :\n    coordinate G px px (G.id x)",
        "theorem coordinate_identity {R x : G.Obj} (px py : G.Hom R x) :\n    coordinate G px py (G.id x)",
        "coordinate_identity", "refute"),
    "M21_change_connectors_inv_a": (
        "      G.comp (G.comp a (coordinate G px py f)) (G.inv b) := by",
        "      G.comp (G.comp a (coordinate G px py f)) (G.inv a) := by",
        "coordinate_change_connectors", "refute"),
    "M22_reconstruct_of_inverted_coordinate": (
        "(f : G.Hom x y) : reconstruct G px py (coordinate G px py f) = f := by",
        "(f : G.Hom x y) : reconstruct G px py (G.inv (coordinate G px py f)) = f := by",
        "reconstruct_coordinate", "refute"),
    "M23_coordinate_reconstruct_inverts": (
        "(h : G.Hom R R) : coordinate G px py (reconstruct G px py h) = h := by",
        "(h : G.Hom R R) : coordinate G px py (reconstruct G px py h) = G.inv h := by",
        "coordinate_reconstruct", "refute"),
    "M24_admit_flipped": (
        "theorem accept_isSome_iff (T : Table) : (T.accept).isSome = true ↔ T.Laws := by",
        "theorem accept_isSome_iff (T : Table) : (T.accept).isSome = false ↔ T.Laws := by",
        "accept_isSome_iff", "refute"),
    "M25_injective_drops_second_typing": (
        "    (hg' : T.src g' = x ∧ T.tgt g' = y) (e : T.coord px py g = T.coord px py g') :",
        "    (e : T.coord px py g = T.coord px py g') :",
        "table_coord_injective", "refute"),
    "M26_c2_action_not_thin": (
        "theorem c2Action_connectedThin : ConnectedThin c2Action := by",
        "theorem c2Action_connectedThin : ¬ ConnectedThin c2Action := by",
        "c2Action_connectedThin", "refute"),
    "M27_table_criterion_negated_root": (
        "    ConnectedThin (T.toGrpd h) ↔ T.RootThin r := by",
        "    ConnectedThin (T.toGrpd h) ↔ ¬ T.RootThin r := by",
        "table_connectedThin_iff", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M1_composition_order_swapped": """
example (H : ∀ (G : Grpd) {R x y z : G.Obj} (px : G.Hom R x) (py : G.Hom R y)
    (pz : G.Hom R z) (f : G.Hom x y) (g : G.Hom y z),
    coordinate G px pz (G.comp f g) = G.comp (coordinate G py pz g) (coordinate G px py f)) :
    False := by
  have := congrArg Subtype.val (H (s3.toGrpd s3_laws) (R := (0 : Fin 1)) (x := (0 : Fin 1))
    (y := (0 : Fin 1)) (z := (0 : Fin 1))
    ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)
  exact absurd this (by decide)
""",
    "M6_discrete_connected_thin": """
example (H : discrete2.RootThin (0 : Fin 2) ∧ ConnectedThin (discrete2.toGrpd discrete2_laws)) :
    False := by
  obtain ⟨⟨f, hs, ht⟩⟩ := (H.2.2 (0 : Fin 2) (1 : Fin 2)).1
  exact absurd (hs.symm.trans ht) (by decide)
""",
    "M9_criterion_drops_connectors": """
example (H : ∀ (G : Grpd) (R : G.Obj), ConnectedThin G ↔ ∀ a b : G.Hom R R, a = b) : False :=
  discrete2_rootThin_not_connectedThin.2
    ((H (discrete2.toGrpd discrete2_laws) (0 : Fin 2)).2
      (fun a b => Subtype.ext (by
        obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b
        exact discrete2_rootThin_not_connectedThin.1 a b ha.1 ha.2 hb.1 hb.2)))
""",
    "M10_thin_drops_root_hypothesis": """
example (H : ∀ (G : Grpd) {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y)
    (f g : G.Hom x y), f = g) : False := by
  have := H (s3.toGrpd s3_laws) (R := (0 : Fin 1)) (x := (0 : Fin 1)) (y := (0 : Fin 1))
    ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
  exact absurd (congrArg Subtype.val this) (by decide)
""",
    "M11_inverse_law_dropped_inv": """
example (H : ∀ (G : Grpd) {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y) (f : G.Hom x y),
    coordinate G py px (G.inv f) = coordinate G px py f) : False := by
  have := congrArg Subtype.val (H (c3.toGrpd c3_laws) (R := (0 : Fin 1)) (x := (0 : Fin 1))
    (y := (0 : Fin 1)) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
  exact absurd this (by decide)
""",
    "M13_displacement_is_identity": """
example (H : ∀ (x y : Bool) (f : c2Action.Hom x y), f.1 = C2.e) : False := by
  have := H false true ⟨C2.r, rfl⟩
  exact absurd this (by decide)
""",
    "M14_table_criterion_drops_connectors": """
example (H : ∀ (T : Table) (h : T.Laws) (r : Fin T.nObj) (p : Fin T.nObj → Fin T.nArr),
    ConnectedThin (T.toGrpd h) ↔ T.RootThin r) : False :=
  discrete2_rootThin_not_connectedThin.2
    ((H discrete2 discrete2_laws 0 (fun x => x)).2 discrete2_rootThin_not_connectedThin.1)
""",
    "M15_empty_hypothesis_dropped": """
example (H : ∀ G : Grpd, ¬ ConnectedThin G) : False := H _ pair3_connectedThin
""",
    "M16_inverse_uniqueness_drops_equation": """
example (H : ∀ (G : Grpd) {x y : G.Obj} (f : G.Hom x y) (g : G.Hom y x), g = G.inv f) :
    False := by
  have := congrArg Subtype.val (H (s3.toGrpd s3_laws) (x := (0 : Fin 1)) (y := (0 : Fin 1))
    ⟨0, by decide⟩ ⟨1, by decide⟩)
  exact absurd this (by decide)
""",
    "M17_related_trans_drops_second": """
example (H : ∀ (G : Grpd) {x y z : G.Obj}, Related G x y → Related G x z) : False := by
  obtain ⟨⟨f, hs, ht⟩⟩ := H (discrete2.toGrpd discrete2_laws) (x := (0 : Fin 2))
    (y := (0 : Fin 2)) (z := (1 : Fin 2)) ⟨⟨0, by decide⟩⟩
  exact absurd (hs.symm.trans ht) (by decide)
""",
    "M18_isotropy_drops_arrow_typing": """
example (H : ∀ (T : Table) (h : T.Laws) {R x y : Fin T.nObj} (px py g : Fin T.nArr)
    (hpx : T.src px = R ∧ T.tgt px = x) (hpy : T.src py = R ∧ T.tgt py = y),
    T.src (T.coord px py g) = R ∧ T.tgt (T.coord px py g) = R) : False := by
  have := (H s3Pair s3Pair_laws (R := (0 : Fin 2)) (x := (1 : Fin 2)) (y := (0 : Fin 2))
    (fin24 6) (fin24 0) (fin24 18) (by decide) (by decide)).2
  exact absurd this (by decide)
""",
    "M20_identity_two_connectors": """
example (H : ∀ (G : Grpd) {R x : G.Obj} (px py : G.Hom R x),
    coordinate G px py (G.id x) = G.id R) : False := by
  have := congrArg Subtype.val (H (s3.toGrpd s3_laws) (R := (0 : Fin 1)) (x := (0 : Fin 1))
    ⟨0, by decide⟩ ⟨1, by decide⟩)
  exact absurd this (by decide)
""",
    "M21_change_connectors_inv_a": """
example (H : ∀ (G : Grpd) {R' R x y : G.Obj} (a b : G.Hom R' R) (px : G.Hom R x)
    (py : G.Hom R y) (f : G.Hom x y),
    coordinate G (G.comp a px) (G.comp b py) f =
      G.comp (G.comp a (coordinate G px py f)) (G.inv a)) : False := by
  have := congrArg Subtype.val (H (s3.toGrpd s3_laws) (R' := (0 : Fin 1)) (R := (0 : Fin 1))
    (x := (0 : Fin 1)) (y := (0 : Fin 1))
    ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
  exact absurd this (by decide)
""",
    "M22_reconstruct_of_inverted_coordinate": """
example (H : ∀ (G : Grpd) {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y) (f : G.Hom x y),
    reconstruct G px py (G.inv (coordinate G px py f)) = f) : False := by
  have := congrArg Subtype.val (H (c3.toGrpd c3_laws) (R := (0 : Fin 1)) (x := (0 : Fin 1))
    (y := (0 : Fin 1)) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
  exact absurd this (by decide)
""",
    "M23_coordinate_reconstruct_inverts": """
example (H : ∀ (G : Grpd) {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y) (h : G.Hom R R),
    coordinate G px py (reconstruct G px py h) = G.inv h) : False := by
  have := congrArg Subtype.val (H (c3.toGrpd c3_laws) (R := (0 : Fin 1)) (x := (0 : Fin 1))
    (y := (0 : Fin 1)) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)
  exact absurd this (by decide)
""",
    "M24_admit_flipped": """
example (H : ∀ T : Table, (T.accept).isSome = false ↔ T.Laws) : False := by
  have h1 := (accept_isSome_iff s3).2 s3_laws
  have h2 := (H s3).2 s3_laws
  rw [h1] at h2
  cases h2
""",
    "M25_injective_drops_second_typing": """
example (H : ∀ (T : Table) (h : T.Laws) {R x y : Fin T.nObj} (px py g g' : Fin T.nArr)
    (hpx : T.src px = R ∧ T.tgt px = x) (hpy : T.src py = R ∧ T.tgt py = y)
    (hg : T.src g = x ∧ T.tgt g = y) (e : T.coord px py g = T.coord px py g'), g = g') :
    False := by
  have := H s3Pair s3Pair_laws (R := (0 : Fin 2)) (x := (0 : Fin 2)) (y := (0 : Fin 2))
    (fin24 0) (fin24 0) (fin24 0) (fin24 12) (by decide) (by decide) (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M26_c2_action_not_thin": """
example (H : ¬ ConnectedThin c2Action) : False := by
  apply H
  refine ⟨⟨false⟩, fun x y => ⟨⟨⟨c2Displacement x y, c2Displacement_spec x y⟩⟩, ?_⟩⟩
  intro f g
  apply Subtype.ext
  exact ((c2Displacement_unique x y f.1).1 f.2).trans
    ((c2Displacement_unique x y g.1).1 g.2).symm
""",
    "M27_table_criterion_negated_root": """
example (H : ∀ (T : Table) (h : T.Laws) (r : Fin T.nObj) (p : Fin T.nObj → Fin T.nArr)
    (hp : T.Connectors r p), ConnectedThin (T.toGrpd h) ↔ ¬ T.RootThin r) : False :=
  (H pair3 pair3_laws 0 pair3Conn pair3_connectors).1 pair3_connectedThin (by decide)
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|@\[reducible\] def)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")


def declaration_at(text, line_no):
    """Name of the declaration that contains 1-based line `line_no`."""
    lines = text.splitlines()
    for i in range(min(line_no, len(lines)) - 1, -1, -1):
        m = DECL_START.match(lines[i])
        if m:
            return m.group(1)
    return None


def first_error(output):
    for line in output.splitlines():
        m = ERROR_LINE.search(line)
        if m:
            return int(m.group(1)), line
    return None, None


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class GroupoidCoordinatesMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_refute_mutation_has_a_refutation(self):
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_refutations_compile(self):
        marker = "end WitnessedDifference.GroupoidCoordinates"
        self.assertEqual(self.original.count(marker), 1)
        block = "\n".join(REFUTATIONS.values())
        result = self._compile(self.original.replace(marker, block + "\n" + marker, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {label: self.original.replace(old, new, 1)
                 for label, (old, new, _decl, _kind) in MUTATIONS.items()}
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = dict(zip(texts, pool.map(self._compile, texts.values())))
        for label, result in results.items():
            _old, _new, decl, kind = MUTATIONS[label]
            with self.subTest(label=label):
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                line_no, line = first_error(result.stdout + result.stderr)
                self.assertIsNotNone(line_no, label)
                self.assertEqual(declaration_at(texts[label], line_no), decl, line)
                if kind == "decide":
                    self.assertIn("`decide` proved that the proposition", line, label)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "GroupoidCoordinatesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
