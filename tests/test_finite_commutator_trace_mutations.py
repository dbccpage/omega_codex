"""Statement mutations of FiniteCommutatorTrace that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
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
SOURCE = ROOT / "lean4/WitnessedDifference/FiniteCommutatorTrace.lean"

MUTATIONS = {
    "M1_trace_scalar_off_by_one": [
        "theorem trace_scalar (n : Nat) (c : Int) : trace (scalarId n c) = (n : Int) * c := by\n",
        "theorem trace_scalar (n : Nat) (c : Int) : trace (scalarId n c) = ((n : Int) + 1) * c := by\n"
    ],
    "M2_matrix_entry_changed": [
        "def mA : Mat 2 := fun i j => [[1, 2], [3, 4]][i.val]![j.val]!\n",
        "def mA : Mat 2 := fun i j => [[1, 2], [3, 5]][i.val]![j.val]!\n"
    ],
    "M3_no_ccr_drops_dimension_hypothesis": [
        "theorem no_ccr {n : Nat} (hn : 0 < n) {c : Int} (hc : c ≠ 0) (Q P : Mat n) :\n",
        "theorem no_ccr {n : Nat} {c : Int} (hc : c ≠ 0) (Q P : Mat n) :\n"
    ],
    "M4_commutator_trace_one": [
        "theorem trace_commutator {n : Nat} (A B : Mat n) : trace (comm A B) = 0 := by\n",
        "theorem trace_commutator {n : Nat} (A B : Mat n) : trace (comm A B) = 1 := by\n"
    ],
    "M5_product_transposed": [
        "def mul {n : Nat} (A B : Mat n) : Mat n := fun i j => fsum n (fun k => A i k * B k j)\n",
        "def mul {n : Nat} (A B : Mat n) : Mat n := fun i j => fsum n (fun k => A i k * B j k)\n"
    ],
    "M6_commuting_fixture_wrong_scalar": [
        "theorem ccr_c_zero (n : Nat) (Q : Mat n) : IsCCR 0 Q Q := by\n",
        "theorem ccr_c_zero (n : Nat) (Q : Mat n) : IsCCR 1 Q Q := by\n"
    ],
    "M7_scalar_matrix_off_diagonal": [
        "def scalarId (n : Nat) (c : Int) : Mat n := fun i j => if i = j then c else 0\n",
        "def scalarId (n : Nat) (c : Int) : Mat n := fun i j => if i = j then c else 1\n"
    ],
    "M8_commutator_fixture_sign": [
        "comm mE mF 0 0 = 1 ∧ comm mE mF 1 1 = -1 ∧",
        "comm mE mF 0 0 = 1 ∧ comm mE mF 1 1 = 1 ∧"
    ],
    "M9_trace_swap_wrong_product": [
        "theorem trace_mul_comm {n : Nat} (A B : Mat n) : trace (mul A B) = trace (mul B A) := by\n",
        "theorem trace_mul_comm {n : Nat} (A B : Mat n) : trace (mul A B) = trace (mul A A) := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class FiniteCommutatorTraceMutationTests(unittest.TestCase):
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
            path = tmp / "FiniteCommutatorTraceMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
