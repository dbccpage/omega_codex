"""Statement mutations of TwonessSupply that must fail to compile.

Each mutation changes a definition, a theorem statement or a fixture so that it
becomes false. A mutation that still compiles means the theorem did not carry the
content it claims. Gated like the other real-Lean mutation tests. The module imports
LocatedCellPrices, so LEAN_PATH points at the built library.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/TwonessSupply.lean"

MUTATIONS = {
    "M1_related_without_irreflexivity": [
        "    a ≠ b ↔ ∃ r : X → X → Prop, Irrefl r ∧ r a b := by",
        "    a ≠ b ↔ ∃ r : X → X → Prop, r a b := by"
    ],
    "M2_unit_code_read_as_bool": [
        "  | .unit => Unit\n",
        "  | .unit => Bool\n"
    ],
    "M3_product_has_two": [
        "theorem sum_two : Two (Unit ⊕ Unit) :=",
        "theorem sum_two : Two (Unit × Unit) :="
    ],
    "M4_forward_property_gives_equal_points": [
        "      (∃ S, Φ S) ∧ ∀ S, Φ S → S.a ≠ S.b := by",
        "      (∃ S, Φ S) ∧ ∀ S, Φ S → S.a = S.b := by"
    ],
    "M5_label_ends_without_an_occurrence": [
        "↔ (Nonempty Oc → e0 ≠ e1) := by",
        "↔ e0 ≠ e1 := by"
    ],
    "M6_prop_two_same_point": [
        "theorem prop_two : Two Prop := ⟨False, True,",
        "theorem prop_two : Two Prop := ⟨True, True,"
    ],
    "M7_separation_gives_excluded_middle": [
        "theorem boolSeparation_wlem : BoolSeparation → WLEM := by",
        "theorem boolSeparation_wlem : BoolSeparation → WitnessedDifference.LocatedCellPrices.EM := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class TwonessSupplyMutationTests(unittest.TestCase):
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
            path = tmp / "TwonessSupplyMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
