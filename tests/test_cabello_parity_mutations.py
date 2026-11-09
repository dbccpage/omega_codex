"""Statement mutations of CabelloParity that must fail to compile.

Each mutation changes the shared ray or context table, the slot count, a theorem
statement, or a negative fixture. A mutation that still compiles means the theorem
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
SOURCE = ROOT / "lean4/WitnessedDifference/CabelloParity.lean"

MUTATIONS = {
    "M1_degree_three": [
        "theorem all_rays_degree_two : ∀ i : Fin 18, degree context i = 2 := by decide\n",
        "theorem all_rays_degree_two : ∀ i : Fin 18, degree context i = 3 := by decide\n"
    ],
    "M2_context_nonorthogonal": [
        "  | 8 => ⟨6, 12, 15, 17⟩\n",
        "  | 8 => ⟨6, 12, 15, 16⟩\n"
    ],
    "M3_ray_perturbed": [
        "  [⟨1, 1, 1, 1⟩,\n",
        "  [⟨1, 1, 1, 0⟩,\n"
    ],
    "M4_hits_drops_slot": [
        "  (if t.a = i then 1 else 0) + (if t.b = i then 1 else 0) +\n",
        "  (if t.b = i then 1 else 0) + (if t.b = i then 1 else 0) +\n"
    ],
    "M5_total_thrice": [
        "theorem total_eq_twice_ray_sum (v : Fin 18 → Nat) : totalSum context v = 2 * raySum v := by\n",
        "theorem total_eq_twice_ray_sum (v : Fin 18 → Nat) : totalSum context v = 3 * raySum v := by\n"
    ],
    "M6_obstruction_even_target": [
        "    ¬ ∃ v : Fin 18 → Nat, ∀ k : Fin 9, (context k).sum v = 1 := by\n",
        "    ¬ ∃ v : Fin 18 → Nat, ∀ k : Fin 9, (context k).sum v = 2 := by\n"
    ],
    "M7_dropped_wrong_ray": [
        "    degree droppedContext 6 = 1 ∧ ¬ ∀ i : Fin 18, degree droppedContext i = 2 := by decide\n",
        "    degree droppedContext 7 = 1 ∧ ¬ ∀ i : Fin 18, degree droppedContext i = 2 := by decide\n"
    ],
    "M8_dropped_witness_short": [
        "  if i = 9 ∨ i = 10 ∨ i = 15 ∨ i = 16 ∨ i = 17 then 1 else 0\n",
        "  if i = 9 ∨ i = 10 ∨ i = 15 ∨ i = 16 then 1 else 0\n"
    ],
    "M9_h020_index_swapped": [
        "  [10, 17, 16, 8, 9, 5, 1, 6, 14, 7, 15, 2, 4, 3, 11, 12, 0, 13]\n",
        "  [17, 10, 16, 8, 9, 5, 1, 6, 14, 7, 15, 2, 4, 3, 11, 12, 0, 13]\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class CabelloParityMutationTests(unittest.TestCase):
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
            path = tmp / "CabelloParityMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
