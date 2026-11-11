"""Statement mutations of ContextualFractionCertificates that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports CfNegativeMassFixtures and EmpiricalRepair; LEAN_PATH points at the
library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ContextualFractionCertificates.lean"

MUTATIONS = {
    "M1_packing_factor_m_minus_two": [
        "- (m - 1) * sumL (fun g => negPart (q g)) (List.range n)\n        ≤ sumL b (List.range n) := by",
        "- (m - 2) * sumL (fun g => negPart (q g)) (List.range n)\n        ≤ sumL b (List.range n) := by"
    ],
    "M2_pstar_factor_three": [
        "(hw : NminOptimum pstar w) : 768 - v ≤ 7 * w :=",
        "(hw : NminOptimum pstar w) : 768 - v ≤ 3 * w :="
    ],
    "M3_five_factor_five_fails": [
        "4 * negMassOn 1024 (spread fiveQid fiveQval) * k < 136900 * k",
        "5 * negMassOn 1024 (spread fiveQid fiveQval) * k < 136900 * k"
    ],
    "M4_five_sharp_ratio_168": [
        "167 * ((136900 - sumL b (List.range 1024)) * k) ≤ 698 * negMassOn 1024 q",
        "168 * ((136900 - sumL b (List.range 1024)) * k) ≤ 698 * negMassOn 1024 q"
    ],
    "M5_five_nmin_bound_raised": [
        "24716 * k ≤ negMassOn 1024 q := by",
        "24717 * k ≤ negMassOn 1024 q := by"
    ],
    "M6_five_cover_bound_lowered": [
        "sumL b (List.range 1024) ≤ 33596 * k := by",
        "sumL b (List.range 1024) ≤ 33595 * k := by"
    ],
    "M7_chain_nmin_coefficient": [
        "(chainTable a d) k q →\n    k * (3 * a - 2 * d) ≤ negMassOn 64 q := by",
        "(chainTable a d) k q →\n    k * (3 * a - 1 * d) ≤ negMassOn 64 q := by"
    ],
    "M8_chain_cover_bound_lowered": [
        "sumL b (List.range 64) ≤ 12 * (d - a) * k := by",
        "sumL b (List.range 64) ≤ 11 * (d - a) * k := by"
    ],
    "M9_chain_packing_weaker_range": [
        "theorem chain_packing (a d : Int) (h1 : 2 * d ≤ 3 * a)",
        "theorem chain_packing (a d : Int) (h1 : d ≤ 3 * a)"
    ],
    "M10_pr_defect_five": [
        "L1Optimum 16 16 chshInc (fn prE) 2 4 := by",
        "L1Optimum 16 16 chshInc (fn prE) 2 5 := by"
    ],
    "M11_near_defect_31": [
        "L1Optimum 16 16 chshInc (fn nearE) 40 32 := by",
        "L1Optimum 16 16 chshInc (fn nearE) 40 31 := by"
    ],
    "M12_boundary_defect_15": [
        "L1Optimum 16 16 chshInc (fn boundaryE) 400000000 16 := by",
        "L1Optimum 16 16 chshInc (fn boundaryE) 400000000 15 := by"
    ],
    "M13_triangle_defect_3": [
        "L1Optimum 12 8 triInc (fn triE) 2 4 := by",
        "L1Optimum 12 8 triInc (fn triE) 2 3 := by"
    ],
    "M14_l1_drops_nonneg_weights": [
        "(hp : ∀ g, g < nG → 0 ≤ p g)\n    (hsum : EmpiricalRepair.sum nG p = k * S)",
        "(hsum : EmpiricalRepair.sum nG p = k * S)"
    ],
    "M15_five_table_entry_flipped": [
        "def fiveL : List Int :=\n  [\n  66600, 1850",
        "def fiveL : List Int :=\n  [\n  66601, 1850"
    ],
    "M16_chain_coefficient_flipped": [
        "  1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, -1,\n  1, -1",
        "  0, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, -1,\n  1, -1"
    ],
    "M17_cf_bound_drops_total": [
        "(htot : sumL P (List.range 64) = 6144)\n    (hv : PackingOptimum P v) (hw : NminOptimum P w)",
        "(hv : PackingOptimum P v) (hw : NminOptimum P w)"
    ],
    "M18_column_sum_seven": [
        "sumL (fun c => inc c g) (List.range 64) = 8 := by",
        "sumL (fun c => inc c g) (List.range 64) = 7 := by"
    ],
    "M19_five_incidence_wrong_bit": [
        "bit5 g (5 + c / 4 % 5) == c % 2",
        "bit5 g (5 + c / 4 % 5) == c / 2 % 2"
    ],
    "M20_pr_signed_cost_one": [
        "(fn [1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0]) = 0 := by",
        "(fn [1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0]) = 1 := by"
    ],
    "M21_packing_drops_column_sums": [
        "(hcol : ∀ g, g < n → sumL (fun c => inc c g) cs = m)\n    (hext : ∀ c, c ∈ cs → sumL (fun g => q g * inc c g) (List.range n) = P c)\n    (hP : ∀ c, c ∈ cs → 0 ≤ P c) :\n    ∃ b",
        "(hext : ∀ c, c ∈ cs → sumL (fun g => q g * inc c g) (List.range n) = P c)\n    (hP : ∀ c, c ∈ cs → 0 ≤ P c) :\n    ∃ b"
    ],
    "X1_cert_m_minus_two": [
        "    sumL q (List.range n) - sumL (fun c => y c * P c) cs\n      ≤ (m - 1) *",
        "    sumL q (List.range n) - sumL (fun c => y c * P c) cs\n      ≤ (m - 2) *"
    ],
    "X2_seven_negmass_to_two": [
        "∀ k q, SignedExt P k q → (768 - v) * k ≤ 7 * negMass q := by",
        "∀ k q, SignedExt P k q → (768 - v) * k ≤ 2 * negMass q := by"
    ],
    "X3_chain_four_to_three": [
        "(4 * d - sumL b (List.range 64)) * k ≤ 4 * negMassOn 64 q := by",
        "(4 * d - sumL b (List.range 64)) * k ≤ 3 * negMassOn 64 q := by"
    ],
    "X4_chain_exact_negmass": [
        "      negMassOn 64 q = 12 * (3 * a - 2 * d)) ∧",
        "      negMassOn 64 q = 11 * (3 * a - 2 * d)) ∧"
    ],
    "X5_five_extension_mass": [
        "    negMassOn 1024 (spread fiveQid fiveQval) = 24716 := by\n  have key",
        "    negMassOn 1024 (spread fiveQid fiveQval) = 24715 := by\n  have key"
    ],
    "X6_l1_dual_D_minus_one": [
        "k * (EmpiricalRepair.sum nI (fun i => y i * e i) + z * S) ≤ D * l1Cost nI nG A e k p := by",
        "k * (EmpiricalRepair.sum nI (fun i => y i * e i) + z * S) ≤ (D - 1) * l1Cost nI nG A e k p := by"
    ],
    "X7_pr_not_local_4": [
        "EmpiricalRepair.sum 16 p = k * 2 → 0 < l1Cost 16 16 chshInc (fn prE) k p := by",
        "EmpiricalRepair.sum 16 p = k * 2 → 4 < l1Cost 16 16 chshInc (fn prE) k p := by"
    ],
    "X8_classical_defect_1": [
        "L1Optimum 16 16 chshInc (fn classicalE) 2 0 := by",
        "L1Optimum 16 16 chshInc (fn classicalE) 2 1 := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ContextualFractionCertificatesMutationTests(unittest.TestCase):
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
            path = tmp / "ContextualFractionCertificatesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
