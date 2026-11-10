"""Statement mutations of FamilyEmbedding that must fail to compile.

Each mutation changes one theorem statement, one definition or one fixture so that a stated
fact becomes false. Gated like the other real-Lean mutation tests. The module imports
WitnessedDifference.FamilyClosureNaturality, so the mutants compile with plain `lean` against
the built library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/FamilyEmbedding.lean"

MUTATIONS = {
    "M1_one_object_not_fixed": [
        "      ∃ u : NonZeroPair O, K.mapPair u = u :=\n",
        "      ∃ u : NonZeroPair O, K.mapPair u ≠ u :=\n"
    ],
    "M2_obstructed_loops_identity": [
        "def obstructed : Family Bool Bool := twoFamily negIso\n",
        "def obstructed : Family Bool Bool := twoFamily (PresIso.refl boolEqObs)\n"
    ],
    "M3_clean_loops_negation": [
        "def clean : Family Bool Bool := twoFamily (PresIso.refl boolEqObs)\n",
        "def clean : Family Bool Bool := twoFamily negIso\n"
    ],
    "M4_loops_and_crossings_swapped": [
        "  iso p := if p.1 = p.2 then L else PresIso.refl boolEqObs\n",
        "  iso p := if p.1 ≠ p.2 then L else PresIso.refl boolEqObs\n"
    ],
    "M5_hom_endpoints_swapped": [
        "  Hom a b := { f : F.Arr // F.src f = a ∧ F.tgt f = b }\n",
        "  Hom a b := { f : F.Arr // F.src f = b ∧ F.tgt f = a }\n"
    ],
    "M6_iff_right_side_fixed_to_obstructed": [
        "    (∃ s : Sec F, IsNatural F s) ↔ (∃ s : HSec (H F), HIsNatural (H F) s) :=\n",
        "    (∃ s : Sec F, IsNatural F s) ↔ (∃ s : HSec (H obstructed), HIsNatural (H obstructed) s) :=\n"
    ],
    "M13_iff_right_side_negated": [
        "    (∃ s : Sec F, IsNatural F s) ↔ (∃ s : HSec (H F), HIsNatural (H F) s) :=\n",
        "    (∃ s : Sec F, IsNatural F s) ↔ ¬ (∃ s : HSec (H F), HIsNatural (H F) s) :=\n"
    ],
    "M7_transport_value_wrong": [
        "    ((recast h h' K).mapPair v).val = (K.mapPair u).val := by\n",
        "    ((recast h h' K).mapPair v).val = v.val := by\n"
    ],
    "M8_obstructed_H_has_section": [
        "theorem obstructed_H_no_section : ¬ ∃ s : HSec (H obstructed), HIsNatural (H obstructed) s :=\n",
        "theorem obstructed_H_no_section : ∃ s : HSec (H obstructed), HIsNatural (H obstructed) s :=\n"
    ],
    "M9_clean_H_fixture_swapped": [
        "theorem clean_H_has_section : ∃ s : HSec (H clean), HIsNatural (H clean) s :=\n",
        "theorem clean_H_has_section : ∃ s : HSec (H obstructed), HIsNatural (H obstructed) s :=\n"
    ],
    "M10_hom_cell_empty": [
        "    Nonempty ((H (twoFamily L)).Hom x y) :=\n",
        "    ((H (twoFamily L)).Hom x y) → False :=\n"
    ],
    "M11_hnatural_without_hypothesis": [
        "theorem hnatural_of_natural (F : Family X R) (s : Sec F) (hs : IsNatural F s) :\n",
        "theorem hnatural_of_natural (F : Family X R) (s : Sec F) :\n"
    ],
    "M12_natural_of_hnatural_without_hypothesis": [
        "theorem natural_of_hnatural (F : Family X R) (s : HSec (H F)) (hs : HIsNatural (H F) s) :\n",
        "theorem natural_of_hnatural (F : Family X R) (s : HSec (H F)) :\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class FamilyEmbeddingMutationTests(unittest.TestCase):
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
            path = tmp / "FamilyEmbeddingMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
