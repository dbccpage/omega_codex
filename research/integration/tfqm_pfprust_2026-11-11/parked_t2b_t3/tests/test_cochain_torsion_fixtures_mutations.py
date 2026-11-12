"""Statement mutations of CochainTorsionFixtures that must fail to compile.

Each mutation changes a theorem statement, a hypothesis or a fixture so that the statement
becomes false. A mutation that still compiles means the theorem did not carry the content it
claims. Gated like the other real-Lean mutation tests. Each copy is compiled with
`lake env lean`, so the module itself need not be a build root.

To keep the run short, a mutated copy is cut after the numbered section (`/-! ## k.`)
that contains the mutated line; later sections do not depend on earlier proofs failing.

Every mutation names the declaration where the first compile error must land, and how its
falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False` with a
  counterexample from a fixture; all refutations are appended to the unmutated module and
  must compile with no `sorry`. This shows the mutated statement is false, independently of
  why the mutated proof script stops.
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
SOURCE = ROOT / "lean4/WitnessedDifference/CochainTorsionFixtures.lean"
END = "end WitnessedDifference.CochainTorsionFixtures"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_leibniz_sign_dropped": (
        "    cob (p + q) (cup p f g) = cup (p + 1) (cob p f) g + sg p (cup p f (cob q g)) := by",
        "    cob (p + q) (cup p f g) = cup (p + 1) (cob p f) g + cup p f (cob q g) := by",
        "cob_cup", "refute"),
    "M2_f2_leibniz_wrong_split": (
        "    cob (p + q) (cup p f g) = cup (p + 1) (cob p f) g + cup p f (cob q g) := by",
        "    cob (p + q) (cup p f g) = cup p (cob p f) g + cup p f (cob q g) := by",
        "f2_cup_leibniz", "refute"),
    "M3_interior_leibniz_sign_dropped": (
        "    bint (p + q) (cup p f g) = cup (p + 1) (bint p f) g + sg p (cup p f (bint q g)) := by",
        "    bint (p + q) (cup p f g) = cup (p + 1) (bint p f) g + cup p f (bint q g) := by",
        "bint_cup", "refute"),
    "M4_cup_assoc_factors_swapped": (
        "    cup (p + q) (cup p f g) h = cup p f (cup q g h) := by",
        "    cup (p + q) (cup p f g) h = cup p f (cup q h g) := by",
        "cup_assoc", "refute"),
    "M5_curvature_commutator_sign": (
        "    covD (p + 1) A (covD p A f) = cup 2 (curv A) f + -(cup p f (curv A)) := by",
        "    covD (p + 1) A (covD p A f) = cup 2 (curv A) f + cup p f (curv A) := by",
        "covD_sq", "refute"),
    "M6_bianchi_wrong_degree": (
        "theorem bianchi (A : List Nat → R) : covD 2 A (curv A) = (AddCommGrp.zero : List Nat → R) := by",
        "theorem bianchi (A : List Nat → R) : covD 1 A (curv A) = (AddCommGrp.zero : List Nat → R) := by",
        "bianchi", "refute"),
    "M7_flat_hypothesis_dropped": (
        "theorem curv_flat_residual (F r : List Nat → R) (hF : curv F = (AddCommGrp.zero : List Nat → R)) :",
        "theorem curv_flat_residual (F r : List Nat → R) :",
        "curv_flat_residual", "refute"),
    "M8_unit_length_dropped": (
        "theorem cup_unit_right (p : Nat) (f : List Nat → R) (σ : List Nat) (h : σ.length = p + 1) :",
        "theorem cup_unit_right (p : Nat) (f : List Nat → R) (σ : List Nat) :",
        "cup_unit_right", "refute"),
    "M9_or_is_not_a_cocycle": (
        "    (∀ a b c : Bool, gd2 (fun a b => a && b) a b c = false) ∧",
        "    (∀ a b c : Bool, gd2 (fun a b => a || b) a b c = false) ∧",
        "and_cocycle", "decide"),
    "M10_abc_target_zero": (
        "    ∀ s : Bool → Bool → Bool, ¬ ∀ a b c, gd2 s a b c = (a && b && c) := by",
        "    ∀ s : Bool → Bool → Bool, ¬ ∀ a b c, gd2 s a b c = false := by",
        "and3_not_coboundary", "refute"),
    "M11_triangle_mod4_gauge": (
        "theorem zTri_mod3_gauge : ZGauge 3 zTri (fun v => (v : Int)) := by",
        "theorem zTri_mod3_gauge : ZGauge 4 zTri (fun v => (v : Int)) := by",
        "zTri_mod3_gauge", "decide"),
    "M12_torsor_occurs_dropped": (
        "    (v : Nat) (hv : ZOccurs es v) :\n    n ∣ (f v - g v) - (f (rt v) - g (rt v)) := by",
        "    (v : Nat) :\n    n ∣ (f v - g v) - (f (rt v) - g (rt v)) := by",
        "zgauge_torsor", "refute"),
    "M13_pairing_lift_dropped": (
        "    (h : LiftsCurvature N w D) : N ∣ bianchiCycleSum D := by",
        "    : N ∣ bianchiCycleSum D := by",
        "oriented_pairing_integral", "refute"),
    "M14_holonomy_mod_eight": (
        "theorem holonomy_iff_mod_four (j k : Nat) : rotPow j = rotPow k ↔ j % 4 = k % 4 := by",
        "theorem holonomy_iff_mod_four (j k : Nat) : rotPow j = rotPow k ↔ j % 8 = k % 8 := by",
        "holonomy_iff_mod_four", "refute"),
    "M15_nonsimple_count": (
        "!= 0)).length = 15 ∧",
        "!= 0)).length = 16 ∧",
        "nonsimple_pair_census", "decide"),
    "M16_closure_sign": (
        "    (((faceBV p1 p2 p3).sub (faceBV p0 p2 p3)).add (faceBV p0 p1 p3)).sub (faceBV p0 p1 p2) =",
        "    (((faceBV p1 p2 p3).sub (faceBV p0 p2 p3)).sub (faceBV p0 p1 p3)).sub (faceBV p0 p1 p2) =",
        "tet_closure", "refute"),
    "M17_lift_pairing_zero": (
        "    LiftsCurvature 4 quarterConn defLift ∧ bianchiCycleSum defLift = -4 ∧",
        "    LiftsCurvature 4 quarterConn defLift ∧ bianchiCycleSum defLift = 0 ∧",
        "integer_lift_pairing_nonzero", "decide"),
    "M18_any_bivector_sum_simple": (
        "theorem pf_wedge (u w : V4) : pf (wedge u w) = 0 := by",
        "theorem pf_wedge (u w x y : V4) : pf ((wedge u w).add (wedge x y)) = 0 := by",
        "pf_wedge", "refute"),
    "M19_closed_walk_phase_dropped": (
        "    (hon : ZOnGraph es w) (hw : zwalk a a w = true) (hne : ¬ n ∣ zphase w) :",
        "    (hon : ZOnGraph es w) (hw : zwalk a a w = true) :",
        "nonzero_closed_walk_no_gauge", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M1_leibniz_sign_dropped": """
example (H : ∀ (R : Type) [NCRing R] (p q : Nat) (f g : List Nat → R),
    cob (p + q) (cup p f g) = cup (p + 1) (cob p f) g + cup p f (cob q g)) : False := by
  have := congrFun (@H Int intRing 1 1 (zind [0, 1]) (zind [1, 3])) [0, 1, 2, 3]
  exact absurd this (by decide)
""",
    "M2_f2_leibniz_wrong_split": """
example (H : ∀ (p q : Nat) (f g : List Nat → F2),
    cob (p + q) (cup p f g) = cup p (cob p f) g + cup p f (cob q g)) : False := by
  have := congrArg F2.val (congrFun (H 0 1 (ind [0]) (ind [1, 2])) [0, 1, 2])
  exact absurd this (by decide)
""",
    "M3_interior_leibniz_sign_dropped": """
example (H : ∀ (R : Type) [NCRing R] (p q : Nat) (f g : List Nat → R),
    bint (p + q) (cup p f g) = cup (p + 1) (bint p f) g + cup p f (bint q g)) : False := by
  have := congrFun (@H Int intRing 1 1 (zind [0, 1]) (zind [1, 3])) [0, 1, 2, 3]
  exact absurd this (by decide)
""",
    "M4_cup_assoc_factors_swapped": """
example (H : ∀ (R : Type) [NCRing R] (p q : Nat) (f g h : List Nat → R),
    cup (p + q) (cup p f g) h = cup p f (cup q h g)) : False := by
  have := congrFun (@H Int intRing 1 1 (zind [0, 1]) (zind [1, 2]) (zind [2, 3])) [0, 1, 2, 3]
  exact absurd this (by decide)
""",
    "M5_curvature_commutator_sign": """
example (H : ∀ (R : Type) [NCRing R] (p : Nat) (A f : List Nat → R),
    covD (p + 1) A (covD p A f) = cup 2 (curv A) f + cup p f (curv A)) : False := by
  have := congrFun (@H Int intRing 1 (zind [1, 3]) (zind [0, 1])) [0, 1, 2, 3]
  exact absurd this (by decide)
""",
    "M6_bianchi_wrong_degree": """
example (H : ∀ (R : Type) [NCRing R] (A : List Nat → R),
    covD 1 A (curv A) = (AddCommGrp.zero : List Nat → R)) : False := by
  have := congrFun (@H Int intRing (fun t => zind [0, 2] t + zind [2, 3] t)) [0, 1, 2, 3]
  exact absurd this (by decide)
""",
    "M7_flat_hypothesis_dropped": """
example (H : ∀ (R : Type) [NCRing R] (F r : List Nat → R),
    curv (F + r) = cup 1 F r + cup 1 r F + cup 1 r r + bint 1 r) : False := by
  have := congrFun (@H Int intRing (zind [0, 2]) (fun _ => 0)) [0, 1, 2]
  exact absurd this (by decide)
""",
    "M8_unit_length_dropped": """
example (H : ∀ (R : Type) [NCRing R] (p : Nat) (f : List Nat → R) (σ : List Nat),
    cup p f (fun _ => NCRing.one) σ = f σ) : False := by
  have := @H Int intRing 0 (zind [0]) [0, 1]
  exact absurd this (by decide)
""",
    "M10_abc_target_zero": """
example (H : ∀ s : Bool → Bool → Bool, ¬ ∀ a b c, gd2 s a b c = false) : False :=
  H (fun _ _ => false) (by decide)
""",
    "M12_torsor_occurs_dropped": """
example (H : ∀ (n : Int) (es : List ZEdge) (rt : Nat → Nat) (path : Nat → List ZStep),
    ZRootPaths es rt path → ∀ (f g : Nat → Int), ZGauge n es f → ZGauge n es g →
    ∀ v : Nat, n ∣ (f v - g v) - (f (rt v) - g (rt v))) : False := by
  have := H 2 [] (fun _ => 0) (fun _ => [])
    ⟨fun e he => by simp at he, fun v hv => by obtain ⟨e, he, _⟩ := hv; simp at he⟩
    (fun v => if v = 1 then 1 else 0) (fun _ => 0)
    (fun e he => by simp at he) (fun e he => by simp at he) 1
  exact absurd this (by decide)
""",
    "M13_pairing_lift_dropped": """
example (H : ∀ (N : Int) (w : DiscreteGaussBonnet.Cochain1) (D : DiscreteGaussBonnet.Cochain2),
    N ∣ DiscreteGaussBonnet.bianchiCycleSum D) : False :=
  absurd (H 4 quarterConn ⟨1, 0, 0, 0⟩) (by decide)
""",
    "M14_holonomy_mod_eight": """
example (H : ∀ j k : Nat, rotPow j = rotPow k ↔ j % 8 = k % 8) : False :=
  absurd ((H 0 4).1 (by decide)) (by decide)
""",
    "M16_closure_sign": """
example (H : ∀ p0 p1 p2 p3 : V4,
    (((faceBV p1 p2 p3).sub (faceBV p0 p2 p3)).sub (faceBV p0 p1 p3)).sub (faceBV p0 p1 p2) =
      BV.zero) : False :=
  absurd (H (coordV 0) (coordV 1) (coordV 2) (coordV 3)) (by decide)
""",
    "M18_any_bivector_sum_simple": """
example (H : ∀ u w x y : V4, pf ((wedge u w).add (wedge x y)) = 0) : False :=
  absurd (H (coordV 1) (coordV 2) (coordV 3) (coordV 4)) (by decide)
""",
    "M19_closed_walk_phase_dropped": """
example (H : ∀ (n : Int) (es : List ZEdge) (a : Nat) (w : List ZStep),
    ZOnGraph es w → zwalk a a w = true → ¬ ∃ f, ZGauge n es f) : False :=
  H 3 zTri 0 [] (by decide) (by decide) ⟨fun v => (v : Int), zTri_mod3_gauge⟩
""",
}

DECL_START = re.compile(
    r"^(?:private )?(?:theorem|def|abbrev|example|instance|structure|class|@\[reducible\] def)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")
SECTION = re.compile(r"^/-! ## \d+\.")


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


def cut_after_section(text, new):
    """Keep the module up to the numbered section after the one holding `new`."""
    pos = text.index(new)
    line_start = text.count("\n", 0, pos)
    lines = text.splitlines(keepends=True)
    for i in range(line_start + 1, len(lines)):
        if SECTION.match(lines[i]):
            return "".join(lines[:i]) + "\n" + END + "\n"
    return text


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class CochainTorsionFixturesMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_original_and_refutations_compile(self):
        self.assertEqual(self.original.count(END), 1)
        block = "\n".join(REFUTATIONS.values())
        text = self.original.replace(END, "section Refutations\nattribute [local instance] "
                                     "intRing\nopen WitnessedDifference\n" + block +
                                     "\nend Refutations\n" + END, 1)
        result = self._compile(text)
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_every_refute_mutation_has_a_refutation(self):
        self.assertGreaterEqual(len(MUTATIONS), 6)
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {}
        for label, (old, new, _decl, _kind) in MUTATIONS.items():
            mutated = self.original.replace(old, new, 1)
            texts[label] = cut_after_section(mutated, new)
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
            path = tmp / "CochainTorsionFixturesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900, capture_output=True, text=True,
                                  encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
