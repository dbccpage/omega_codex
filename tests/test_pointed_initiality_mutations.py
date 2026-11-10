"""Statement mutations of PointedInitiality that must fail to compile.

Each mutation changes a definition, a theorem statement, or a negative fixture so that
the statement becomes false. A mutation that still compiles means the theorem did not
carry the content it claims. Gated like the other real-Lean mutation tests. The module
imports nothing beyond Lean core, so the mutants compile with plain `lean`.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/PointedInitiality.lean"

MUTATIONS = {
    "M1_d2_initial_claimed_for_s2": [
        "theorem d2_initial : Initial d2 := by\n",
        "theorem d2_initial : Initial s2 := by\n"
    ],
    "M2_s2_second_orientation_dropped": [
        "def S2 (x y : Bool) : Prop := (x = false ∧ y = true) ∨ (x = true ∧ y = false)\n",
        "def S2 (x y : Bool) : Prop := (x = false ∧ y = true) ∨ (x = true ∧ y = true)\n"
    ],
    "M3_s2_hom_direction_reversed": [
        "theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom s2 d2) := by\n",
        "theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom d2 s2) := by\n"
    ],
    "M4_third_point_case_includes_zero": [
        "theorem larger_not_initial (n : Nat) : ¬ Initial (wideObj (n + 1)) :=\n",
        "theorem larger_not_initial (n : Nat) : ¬ Initial (wideObj n) :=\n"
    ],
    "M5_wide_initial_iff_wrong_index": [
        "theorem wideObj_initial_iff (n : Nat) : Initial (wideObj n) ↔ n = 0 := by\n",
        "theorem wideObj_initial_iff (n : Nat) : Initial (wideObj n) ↔ n = 1 := by\n"
    ],
    "M6_initial_points_equal": [
        "theorem initial_a_ne_b {P : PtdRel} (hP : Initial P) : P.a ≠ P.b := by\n",
        "theorem initial_a_ne_b {P : PtdRel} (hP : Initial P) : P.a = P.b := by\n"
    ],
    "M11_s2_no_hom_to_loop": [
        "theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom s2 d2) := by\n",
        "theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom s2 loop) := by\n"
    ],
    "M12_toBool_unique_constant_false": [
        "    g = k :=\n",
        "    g = fun _ => false :=\n"
    ],
    "M7_initial_edge_reversed": [
        "    P.r x y ↔ x = P.a ∧ y = P.b := by\n",
        "    P.r x y ↔ x = P.b ∧ y = P.a := by\n"
    ],
    "M8_wide_zero_equal_at_one": [
        "theorem wideObj_zero_morphisms_equal (T : PtdRel) (h k : Hom (wideObj 0) T) : h = k :=\n",
        "theorem wideObj_zero_morphisms_equal (T : PtdRel) (h k : Hom (wideObj 1) T) : h = k :=\n"
    ],
    "M9_swap_preserves_oriented": [
        "theorem swap_preserves_s2 : ∀ x y : Bool, S2 x y → S2 (!x) (!y) := by\n",
        "theorem swap_preserves_s2 : ∀ x y : Bool, D2 x y → D2 (!x) (!y) := by\n"
    ],
    "M10_swap_fixture_is_identity": [
        "theorem swap_not_hom_s2 : ¬ ∃ h : Hom s2 s2, h.f = Bool.not := by\n",
        "theorem swap_not_hom_s2 : ¬ ∃ h : Hom s2 s2, h.f = id := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class PointedInitialityMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        for label, (old, new) in MUTATIONS.items():
            with self.subTest(label=label):
                self.assertEqual(self.original.count(old), 1, label)
                result = self._compile(self.original.replace(old, new, 1))
                self.assertNotEqual(result.returncode, 0, label + " still compiles")

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "PointedInitialityMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
