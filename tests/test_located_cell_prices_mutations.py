"""Statement mutations of LocatedCellPrices that must fail to compile.

Each mutation changes a definition, a theorem statement or a fixture so that it
becomes false. A mutation that still compiles means the theorem did not carry the
content it claims. Gated like the other real-Lean mutation tests. The module imports
PointingFloor, so LEAN_PATH points at the built library.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/LocatedCellPrices.lean"

MUTATIONS = {
    "M1_cell_a_priced_by_em_alone": [
        "theorem cell_a_bl_iff : (∀ S : Setting, A S → Bl S) ↔ BoolComp :=",
        "theorem cell_a_bl_iff : (∀ S : Setting, A S → Bl S) ↔ EM :="
    ],
    "M2_boolcomp_is_em_alone": [
        "theorem boolComp_iff : BoolComp ↔ EM ∧ UniqueChoiceBool :=",
        "theorem boolComp_iff : BoolComp ↔ EM :="
    ],
    "M3_located_schema_priced_by_em": [
        "Located (obsApart O)) ↔ WLEM ∧ UniqueChoiceBool :=\n  located_schema_iff_negBoolComp",
        "Located (obsApart O)) ↔ EM ∧ UniqueChoiceBool :=\n  located_schema_iff_negBoolComp"
    ],
    "M4_level_relation_not_oriented": [
        "Prop := ¬ lvl p u ∧ lvl p v",
        "Prop := lvl p u ∧ lvl p v"
    ],
    "M5_two_point_relation_with_loop": [
        "fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0 ∧ P)",
        "fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1 ∧ P)"
    ],
    "M6_edge_schema_on_the_diagonal": [
        "(h : ∀ (X : Type) (a b : X), a ≠ b → Located (edge a b)) : EM := by",
        "(h : ∀ (X : Type) (a b : X), a ≠ b → Located (edge a a)) : EM := by"
    ],
    "M7_negated_comprehension_doubly_negated": [
        "∃ f : X → Bool, ∀ x, ¬ p x ↔ f x = true\n",
        "∃ f : X → Bool, ∀ x, ¬ ¬ p x ↔ f x = true\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class LocatedCellPricesMutationTests(unittest.TestCase):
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
            path = tmp / "LocatedCellPricesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
