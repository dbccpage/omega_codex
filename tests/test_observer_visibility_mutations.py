"""Statement mutations of ObserverVisibility that must fail to compile.

Each mutation changes a definition, a theorem statement or a negative fixture so the
statement becomes false. A mutation that still compiles means the theorem did not
carry the content it claims. Gated like the other real-Lean mutation tests. The
module imports nothing beyond Lean core, so plain `lean` compiles the mutants.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ObserverVisibility.lean"

MUTATIONS = {
    "M1_edge_list_perturbed": [
        "  [(3, 0), (3, 1), (4, 1), (4, 2), (5, 2), (5, 0)]\n",
        "  [(3, 0), (3, 1), (4, 1), (4, 2), (5, 2), (5, 5)]\n"
    ],
    "M2_three_patch_mass_seven": [
        "    sumNu vGauge (patch3_edges.map (cob patch3_s)) = 6 := by\n",
        "    sumNu vGauge (patch3_edges.map (cob patch3_s)) = 7 := by\n"
    ],
    "M3_scaled_mass_seven_lam": [
        "    sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) = 6 * lam.natAbs := by\n",
        "    sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) = 7 * lam.natAbs := by\n"
    ],
    "M4_scaled_leaks_first_coordinate": [
        "  | _ => (0, lam)\n",
        "  | _ => (lam, 0)\n"
    ],
    "M5_unbounded_gap_reversed": [
      "      B < sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) := by\n",
      "      sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) < B := by\n"
    ],
    "M6_gauge_drops_second_coordinate": [
        "def vnu (p : V) : Nat := p.1.natAbs + p.2.natAbs\n",
        "def vnu (p : V) : Nat := p.1.natAbs\n"
    ],
    "M7_gap_split_wrong_term": [
        "    I - maxJ = (I - obs) + (obs - maxJ) := by\n",
        "    I - maxJ = (I - obs) + (maxJ - obs) := by\n"
    ],
    "M8_disjoint_fragment_max": [
        "    j1 + j2 - max j1 j2 = min j1 j2 := by\n",
        "    j1 + j2 - max j1 j2 = max j1 j2 := by\n"
    ],
    "M9_fixture_unwatched_mass": [
        "    sumNu vGauge [((3 : Int), (4 : Int)), (1, 1)] = 9 := by\n",
        "    sumNu vGauge [((3 : Int), (4 : Int)), (1, 1)] = 8 := by\n"
    ],
    "M11_no_recovery_reversed": [
        "      f (Jwatch coord (patch3_edges.map (cob (scaled_s lam)))) <\n        sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) := by\n",
        "      sumNu vGauge (patch3_edges.map (cob (scaled_s lam))) <\n        f (Jwatch coord (patch3_edges.map (cob (scaled_s lam)))) := by\n"
    ],
    "M12_kernel_cover_exists": [
        "    allGreen fs xs ↔ ∀ x ∈ xs, inJointKer fs x :=\n",
        "    allGreen fs xs ↔ ∃ x ∈ xs, inJointKer fs x :=\n"
    ],
    "M13_trivial_kernel_mass_one": [
        "    sumNu NG xs = 0 :=\n  (sumNu_zero_iff NG xs).mpr",
        "    sumNu NG xs = 1 :=\n  (sumNu_zero_iff NG xs).mpr"
    ],
    "M14_noncontractive_fixture_reversed": [
        "    sumNu zGauge [(1 : Int)] < readMass zGauge (fun x : Int => 2 * x) [1] := by\n",
        "    readMass zGauge (fun x : Int => 2 * x) [1] < sumNu zGauge [(1 : Int)] := by\n"
    ],
    "M10_passivity_reversed": [
        "      Jobs NG NH fs xs ≤ sumNu NG xs\n  | [], _ => Nat.zero_le _\n",
        "      sumNu NG xs ≤ Jobs NG NH fs xs\n  | [], _ => Nat.zero_le _\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ObserverVisibilityMutationTests(unittest.TestCase):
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
            path = tmp / "ObserverVisibilityMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
