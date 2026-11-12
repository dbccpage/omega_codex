"""Statement mutations of HornAbovePointConverse that must fail to compile.

Each mutation changes a definition, a theorem statement or a fixture so that it
becomes false. A mutation that still compiles means the theorem did not carry the
content it claims. Gated like the other real-Lean mutation tests. The module imports
HornSoundnessTransfer, so LEAN_PATH points at the built library.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/HornAbovePointConverse.lean"

MUTATIONS = {
    "M1_conclusion_irrefl_clause": [
        "    (r : α → α → Prop) (hphi : Holds r phi) : ClauseHolds r forcesSingleton :=\n",
        "    (r : α → α → Prop) (hphi : Holds r phi) : ClauseHolds r irreflClause :=\n"
    ],
    "M2_seed_at_the_other_corner": [
        "def seed : Bool → Bool → Bool := fun u v => !u && !v",
        "def seed : Bool → Bool → Bool := fun u v => u && v"
    ],
    "M3_update_adds_nothing": [
        "  fun u v => g u v || (u == u' && v == v')",
        "  fun u v => g u v"
    ],
    "M4_below_reversed": [
        "  ∀ u v, g u v = true → r (emb x y u) (emb x y v)",
        "  ∀ u v, g u v = true → r (emb x y v) (emb x y u)"
    ],
    "M5_violation_with_true_head": [
        "  (∀ a ∈ c.body, a.eval (tbl g) u v) ∧ ¬ c.head.eval (tbl g) u v",
        "  (∀ a ∈ c.body, a.eval (tbl g) u v) ∧ c.head.eval (tbl g) u v"
    ],
    "M6_count_grows": [
        "    falseCount (upd g u' v') < falseCount g := by",
        "    falseCount g < falseCount (upd g u' v') := by"
    ],
    "M7_embedding_swapped": [
        "fun u => cond u y x",
        "fun u => cond u x y"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class HornAbovePointConverseMutationTests(unittest.TestCase):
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
            path = tmp / "HornAbovePointConverseMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
