"""Statement mutations of TriangleBlindness that must fail to compile.

Each mutation changes a theorem statement, a fixture table entry or a definition so that
the statement becomes false. A mutation that still compiles means the theorem
did not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports nothing beyond Lean core, so the mutants compile with plain
`lean` and no library build is needed first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/TriangleBlindness.lean"


MUTATIONS = {
    "M1_three_total_nonzero": [
        "(around e 0 1 2 = 0 ∧ twoWay e 0 1 + twoWay e 1 2 + twoWay e 0 2 = 0) := by\n",
        "(around e 0 1 2 = 0 ∧ twoWay e 0 1 + twoWay e 1 2 + twoWay e 0 2 = 1) := by\n"
    ],
    "M2_blind_three_entry": [
        "  | 0, 2 => 1\n",
        "  | 0, 2 => 2\n"
    ],
    "M3_four_total_one": [
        "      twoWay e 0 1 + twoWay e 0 2 + twoWay e 0 3 = 0 := by\n",
        "      twoWay e 0 1 + twoWay e 0 2 + twoWay e 0 3 = 1 := by\n"
    ],
    "M4_five_bound_four": [
        "theorem blind_five {n : Nat} {e : Nat → Nat → Int} (hn : 5 ≤ n)",
        "theorem blind_five {n : Nat} {e : Nat → Nat → Int} (hn : 4 ≤ n)"
    ],
    "M5_two_triples_two_way": [
        "  | 3, 2 => -1\n",
        "  | 3, 2 => 1\n"
    ],
    "M6_arc_around_zero": [
        "around arcTbl 0 1 2 = 1 ∧\n",
        "around arcTbl 0 1 2 = 0 ∧\n"
    ],
    "M7_loop_table_zero": [
        "def loopTbl (x y : Nat) : Int := if x = y then 1 else 0",
        "def loopTbl (x y : Nat) : Int := if x = y then 0 else 0"
    ],
    "M8_blind_four_entry": [
        "  | 3, 1 => -1\n",
        "  | 3, 1 => 1\n"
    ],
    "M9_third_triple_vanishes": [
        "      around twoTriples 0 2 3 = 1 ∧ ¬ Nothing 4 twoTriples := by",
        "      around twoTriples 0 2 3 = 0 ∧ ¬ Nothing 4 twoTriples := by"
    ],
    "M10_nothing_drops_loops": [
        "  (∀ x, x < n → e x x = 0) ∧ (∀ x, x < n → ∀ y, y < n → twoWay e x y = 0) ∧",
        "  (∀ x, x < n → e x x = e x x) ∧ (∀ x, x < n → ∀ y, y < n → twoWay e x y = 0) ∧"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class TriangleBlindnessMutationTests(unittest.TestCase):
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
            path = tmp / "TriangleBlindnessMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

