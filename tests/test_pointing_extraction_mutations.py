"""Statement mutations of PointingExtraction that must fail to compile.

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
SOURCE = ROOT / "lean4/WitnessedDifference/PointingExtraction.lean"

MUTATIONS = {
    "M1_single_edge_allows_loop": [
        "  ∃ a b : X, a ≠ b ∧ ∀ x y, r x y ↔ x = a ∧ y = b",
        "  ∃ a b : X, ∀ x y, r x y ↔ x = a ∧ y = b"
    ],
    "M2_priced_by_choice_into_bool": [
        "theorem pointingExtraction_iff_uniqueChoice : PointingExtraction ↔ UniqueChoice :=",
        "theorem pointingExtraction_iff_uniqueChoice : PointingExtraction ↔ UniqueChoiceBool :="
    ],
    "M3_option_relation_forgets_R": [
        "  fun u v => u = none ∧ ∃ y, v = some y ∧ R x y",
        "  fun u v => u = none ∧ ∃ y, v = some y"
    ],
    "M4_one_occurrence_reversed": [
        "    qRel s t x y ↔ x = s () ∧ y = t () :=",
        "    qRel s t x y ↔ x = t () ∧ y = s () :="
    ],
    "M5_search_returns_reversed_pair": [
        "firstEdge g l = some (a, b) := by",
        "firstEdge g l = some (b, a) := by"
    ],
    "M6_one_occurrence_always_single_edge": [
        "    SingleEdge (qRel s t) ↔ s () ≠ t () := by",
        "    SingleEdge (qRel s t) ↔ True := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class PointingExtractionMutationTests(unittest.TestCase):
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
            path = tmp / "PointingExtractionMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
