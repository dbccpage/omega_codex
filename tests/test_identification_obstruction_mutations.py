"""Statement mutations of IdentificationObstruction that must fail to compile.

Each mutation weakens, strengthens, or drops one hypothesis of a theorem, or
moves a negative fixture onto the wrong pair. A mutation that still compiles
means the theorem did not carry the content it claims. Gated like the other
real-Lean mutation tests. The module imports nothing beyond Lean core, so the
mutants compile with plain `lean` and no library build is needed first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/IdentificationObstruction.lean"

MUTATIONS = {
    "M1_image_loop_unmerged": [
        "    (∃ w, Image q R w w) ↔ ∃ x y, R x y ∧ q x = q y :=\n",
        "    (∃ w, Image q R w w) ↔ ∃ x y, R x y ∧ q x ≠ q y :=\n"
    ],
    "M2_obstruction_one_orientation": [
        "    (u v : T) : (∃ w, Image (merge u v) R w w) ↔ (R u v ∨ R v u) := by\n",
        "    (u v : T) : (∃ w, Image (merge u v) R w w) ↔ R u v := by\n"
    ],
    "M3_obstruction_without_legal": [
        "theorem identification_obstructed_iff [DecidableEq T] {R : T → T → Prop} (h : Legal R)\n",
        "theorem identification_obstructed_iff [DecidableEq T] {R : T → T → Prop}\n"
    ],
    "M4_legal_image_merges": [
        "    Legal (Image q R) ↔ ∀ x y, R x y → q x ≠ q y :=\n",
        "    Legal (Image q R) ↔ ∀ x y, R x y → q x = q y :=\n"
    ],
    "M5_identification_legal_one_side": [
        "    (u v : T) : Legal (Image (merge u v) R) ↔ (¬ R u v ∧ ¬ R v u) := by\n",
        "    (u v : T) : Legal (Image (merge u v) R) ↔ ¬ R u v := by\n"
    ],
    "M6_removal_from_any_pair": [
        "theorem only_removal_restores {R R' : T → T → Prop} (hR : ∃ x, R x x) (hR' : Legal R') :\n",
        "theorem only_removal_restores {R R' : T → T → Prop} (hR : ∃ x y, R x y) (hR' : Legal R') :\n"
    ],
    "M7_additions_without_inclusion": [
        "theorem loop_survives_additions {R R' : T → T → Prop} (hsub : ∀ x y, R x y → R' x y)\n",
        "theorem loop_survives_additions {R R' : T → T → Prop}\n"
    ],
    "M8_fixtureB_merges_asserted_pair": [
        "      Legal (Image (merge 0 2) (fun x y => tableB x y = true)) := by\n",
        "      Legal (Image (merge 0 1) (fun x y => tableB x y = true)) := by\n"
    ],
    "M9_fixtureA_no_asserted_pair": [
        "def tableA (x y : Fin 3) : Bool := x == 0 && y == 1\n",
        "def tableA (x y : Fin 3) : Bool := x == 0 && y == 2\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class IdentificationObstructionMutationTests(unittest.TestCase):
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
            path = tmp / "IdentificationObstructionMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
