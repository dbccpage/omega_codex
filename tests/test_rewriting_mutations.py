"""Statement mutations of Rewriting that must fail to compile.

Each mutation changes the step relation or a theorem statement of the shared rewriting base so
that the statement becomes false. A mutation that still compiles means the theorem did not carry
the content it claims. Gated like the other real-Lean mutation tests; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/Rewriting.lean"
MUTATION_TIMEOUT = int(os.environ.get("OMEGA_MUTATION_TIMEOUT", "600"))

MUTATIONS = {
    "M1_step_drops_right_context": [
        "∃ u v l r, R l r ∧ w = u ++ l ++ v ∧ w' = u ++ r ++ v",
        "∃ u v l r, R l r ∧ w = u ++ l ++ v ∧ w' = u ++ r"
    ],
    "M2_single_reversed": [
        "(h : Step R a b) :\n    Reach R a b",
        "(h : Step R a b) :\n    Reach R b a"
    ],
    "M3_trans_reversed": [
        "(h1 : Reach R a b) (h2 : Reach R b c) : Reach R a c := by",
        "(h1 : Reach R a b) (h2 : Reach R b c) : Reach R c a := by"
    ],
    "M4_head_reversed": [
        "(hs : Step R a b) (h : Reach R b c) : Reach R a c :=",
        "(hs : Step R a b) (h : Reach R b c) : Reach R c a :="
    ],
    "M5_step_context_swaps_sides": [
        "Step R (x ++ w ++ y) (x ++ w' ++ y) := by",
        "Step R (x ++ w ++ y) (y ++ w' ++ x) := by"
    ],
    "M6_reach_context_wrong_right": [
        "Reach R (x ++ w ++ y) (x ++ w' ++ y) := by",
        "Reach R (x ++ w ++ y) (x ++ w' ++ x) := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class RewritingMutationTests(unittest.TestCase):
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
            path = tmp / "RewritingMutant.lean"
            path.write_text(text, encoding="utf-8")
            try:
                return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                      capture_output=True, text=True, encoding="utf-8",
                                      timeout=MUTATION_TIMEOUT)
            except subprocess.TimeoutExpired:
                # A timeout is INCONCLUSIVE: it fails the test and is never counted as a killed mutant.
                raise AssertionError(f"INCONCLUSIVE: Lean did not finish within {MUTATION_TIMEOUT} s")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
