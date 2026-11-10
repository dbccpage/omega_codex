"""Statement mutations of PhaseMultiplicity that must fail to compile.

Each mutation changes a definition, a bound, a theorem statement or a negative fixture so
that the statement becomes false. A mutation that still compiles means the theorem did not
carry the content it claims. Gated like the other real-Lean mutation tests. The module
imports WitnessedDifference.GaussianIntQuantumReadout, so the library build must exist
under .lake/build/lib/lean.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/PhaseMultiplicity.lean"

MUTATIONS = {
    "M1_bound_off_by_one": [
        "    (hs : Separates N r ps) : ps.length ≤ N / 2 + 1 := by\n",
        "    (hs : Separates N r ps) : ps.length ≤ N / 2 := by\n"
    ],
    "M2_realizable_threshold": [
        "(hN : 0 < N) : Realizable N k ↔ 2 * k - 2 ≤ N := by\n",
        "(hN : 0 < N) : Realizable N k ↔ 2 * k - 3 ≤ N := by\n"
    ],
    "M3_signs_carry_three": [
        "theorem signs_iff {k : Nat} : Realizable 2 k ↔ k ≤ 2 :=\n",
        "theorem signs_iff {k : Nat} : Realizable 2 k ↔ k ≤ 3 :=\n"
    ],
    "M4_three_needs_three": [
        "theorem three_needs_four {N : Nat} : Realizable N 3 ↔ 4 ≤ N := by\n",
        "theorem three_needs_four {N : Nat} : Realizable N 3 ↔ 3 ≤ N := by\n"
    ],
    "M5_orbit_fibre_is_fixed_point_only": [
        "(rep N j = rep N j' ↔ j' = j ∨ j' = neg N j)) :=\n",
        "(rep N j = rep N j' ↔ j' = j)) :=\n"
    ],
    "M6_finite_order_too_small": [
        "  ⟨2 * k + 1, by omega, (realizable_iff (by omega)).mpr (by omega)⟩\n",
        "  ⟨k + 1, by omega, (realizable_iff (by omega)).mpr (by omega)⟩\n"
    ],
    "M7_fixture_identity_invariant": [
        "    ¬ Invariant 4 (fun j => (j : Int)) ∧\n",
        "    Invariant 4 (fun j => (j : Int)) ∧\n"
    ],
    "M8_mu4_middle_value": [
        "      mix (gone, gone) = 4 ∧ mix (gone, gi) = 2 ∧ mix (gone, gneg gone) = 0 := by\n",
        "      mix (gone, gone) = 4 ∧ mix (gone, gi) = 3 ∧ mix (gone, gneg gone) = 0 := by\n"
    ],
    "M9_order_four_boundary": [
        "theorem order_four_boundary : Realizable 4 3 ∧ ¬ Realizable 4 4 := by\n",
        "theorem order_four_boundary : Realizable 4 3 ∧ ¬ Realizable 4 3 := by\n"
    ],
    "M10_orbit_count_overshoots": [
        "    (∀ m, m ≤ N / 2 → ∃ j, j < N ∧ rep N j = m) ∧\n",
        "    (∀ m, m ≤ N / 2 + 1 → ∃ j, j < N ∧ rep N j = m) ∧\n"
    ],
    "M11_representative_too_small": [
        "    (∀ j, j < N → rep N j ≤ N / 2) ∧\n",
        "    (∀ j, j < N → rep N j < N / 2) ∧\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class PhaseMultiplicityMutationTests(unittest.TestCase):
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
            path = tmp / "PhaseMultiplicityMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
