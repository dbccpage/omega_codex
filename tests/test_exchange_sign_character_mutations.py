"""Statement mutations of ExchangeSignCharacter that must fail to compile.

Each mutation changes a definition or a theorem statement so that a statement of the module
becomes false. A mutation that still compiles means the theorem did not carry the content it
claims. The unmutated source is compiled first as a control: without it a broken build would
reject every mutant. Gated like the other real-Lean mutation tests. The module imports
TorsorAndOperations, so the library build must exist under .lake/build/lib/lean.

Variants that are deliberately absent because the changed statement is still true:
- exchanging the two disjuncts of character_classification or of
  relative_label_classification (a disjunction is symmetric);
- choosing the other basepoint in sign_relative_is_label (both basepoints give a label).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ExchangeSignCharacter.lean"

MUTATIONS = {
    "M1_negative_squares_to_negative": [
        "  | .negative, .negative => .positive\n",
        "  | .negative, .negative => .negative\n",
    ],
    "M2_only_the_sign_character": [
        "    (∀ g, c.map g = trivialCharacter.map g) ∨\n"
        "      (∀ g, c.map g = signCharacter.map g) := by\n",
        "    (∀ g, c.map g = signCharacter.map g) := by\n",
    ],
    "M3_laws_force_nontrivial": [
        "    ¬ OperationalNontrivial trivialCharacter := fun h => h rfl\n",
        "    OperationalNontrivial trivialCharacter := fun h => h rfl\n",
    ],
    "M4_negative_without_nontriviality": [
        "    (h : OperationalNontrivial c) : c.map .r = .negative := by\n",
        "    : c.map .r = .negative := by\n",
    ],
    "M5_sign_unique_without_nontriviality": [
        "    (h : OperationalNontrivial c) : ∀ g, c.map g = signCharacter.map g := by\n",
        "    : ∀ g, c.map g = signCharacter.map g := by\n",
    ],
    "M6_sign_toInt_plus_one": [
        "    (h : OperationalNontrivial c) : Polarity.toInt (c.map .r) = -1 := by\n",
        "    (h : OperationalNontrivial c) : Polarity.toInt (c.map .r) = 1 := by\n",
    ],
    "M7_nontrivial_iff_not_faithful": [
        "    OperationalNontrivial c ↔ ∀ a b, c.map a = c.map b → a = b := by\n",
        "    OperationalNontrivial c ↔ ¬ ∀ a b, c.map a = c.map b → a = b := by\n",
    ],
    "M8_nontrivial_iff_labels_agree": [
        "      relativeValue c base (counterpart base) ≠ relativeValue c base base := by\n",
        "      relativeValue c base (counterpart base) = relativeValue c base base := by\n",
    ],
    "M9_sign_relative_preserved_by_counterpart": [
        "    relativeValue signCharacter base (counterpart x) =\n"
        "      Polarity.neg (relativeValue signCharacter base x) := by\n",
        "    relativeValue signCharacter base (counterpart x) =\n"
        "      relativeValue signCharacter base x := by\n",
    ],
    "M10_basepoint_flip_without_negation": [
        "    relativeValue signCharacter false x =\n"
        "      Polarity.neg (relativeValue signCharacter true x) := by\n",
        "    relativeValue signCharacter false x =\n"
        "      relativeValue signCharacter true x := by\n",
    ],
    "M11_relative_label_without_negation": [
        "  ∀ x, label (counterpart x) = Polarity.neg (label x)\n",
        "  ∀ x, label (counterpart x) = label x\n",
    ],
    "M12_label_unique_without_basepoint": [
        "    (hrel : IsRelativeLabel label) (hbase : label false = .positive) :\n",
        "    (hrel : IsRelativeLabel label) :\n",
    ],
    "M13_global_neg_without_relative_hypothesis": [
        "theorem global_neg_preserves_relative (label : Bool → Polarity)\n"
        "    (hrel : IsRelativeLabel label) :\n",
        "theorem global_neg_preserves_relative (label : Bool → Polarity)\n"
        "    :\n",
    ],
    "M14_sign_character_positive_on_exchange": [
        "      signCharacter.map .e = .positive ∧ signCharacter.map .r = .negative :=\n",
        "      signCharacter.map .e = .positive ∧ signCharacter.map .r = .positive :=\n",
    ],
    "M15_toInt_additive": [
        "theorem toInt_mul (a b : Polarity) : toInt (mul a b) = toInt a * toInt b := by\n",
        "theorem toInt_mul (a b : Polarity) : toInt (mul a b) = toInt a + toInt b := by\n",
    ],
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ExchangeSignCharacterMutationTests(unittest.TestCase):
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
            path = tmp / "ExchangeSignCharacterMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
