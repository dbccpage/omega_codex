"""Statement mutations of GeneralBoundaryCancellation that must fail to compile.

Each mutation changes one stated value or one sign/index of a cancellation
statement or of a negative fixture. A mutation that still compiles means the
statement did not carry the content it claims. Gated like the other real-Lean
mutation tests.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/GeneralBoundaryCancellation.lean"

MUTATIONS = {
    "M1_composite_nonzero": [
        "    coeffN τ (pushN (bdN σ)) = 0 := by\n  rw [coeff_rect]\n",
        "    coeffN τ (pushN (bdN σ)) = 1 := by\n  rw [coeff_rect]\n"
    ],
    "M2_signless_dim2_cancels": [
        "    coeffN [0] (pushNoSign (bdNoSign [0, 1, 2])) = 2 ∧\n",
        "    coeffN [0] (pushNoSign (bdNoSign [0, 1, 2])) = 0 ∧\n"
    ],
    "M3_signless_dim3_cancels": [
        "    coeffN [0, 1] (pushNoSign (bdNoSign [0, 1, 2, 3])) = 2 ∧\n",
        "    coeffN [0, 1] (pushNoSign (bdNoSign [0, 1, 2, 3])) = 0 ∧\n"
    ],
    "M4_signed_dim2_nonzero": [
        "    coeffN [1] (pushN (bdN [0, 1, 2])) = 0 ∧\n",
        "    coeffN [1] (pushN (bdN [0, 1, 2])) = 2 ∧\n"
    ],
    "M5_pseudo_cell_slot_two": [
        "    ((pushN (bdN [0, 0, 1])).filter (fun p => p.2 == [0])).length = 4 ∧\n",
        "    ((pushN (bdN [0, 0, 1])).filter (fun p => p.2 == [0])).length = 2 ∧\n"
    ],
    "M6_pseudo_cell_ascending": [
        "    ascB [0, 0, 1] = false ∧\n",
        "    ascB [0, 0, 1] = true ∧\n"
    ],
    "M7_pseudo_cell_facets_distinct": [
        "    ([0, 0, 1] : List Nat).eraseIdx 0\n      = ([0, 0, 1] : List Nat).eraseIdx 1 ∧\n",
        "    ([0, 0, 1] : List Nat).eraseIdx 0\n      = ([0, 0, 1] : List Nat).eraseIdx 2 ∧\n"
    ],
    "M8_sign_pair_same_sign": [
        "    sgn b * sgn a + sgn a * sgn (b - 1) = 0 :=\n",
        "    sgn b * sgn a - sgn a * sgn (b - 1) = 0 :=\n"
    ],
    "M9_swap_unshifted": [
        "    (l.eraseIdx b).eraseIdx a = (l.eraseIdx a).eraseIdx (b - 1) :=\n",
        "    (l.eraseIdx b).eraseIdx a = (l.eraseIdx a).eraseIdx b :=\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class GeneralBoundaryCancellationMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(["lake", "build", "WitnessedDifference.GeneralBoundaryCancellation"],
                       cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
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
            path = tmp / "GeneralBoundaryCancellationMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
