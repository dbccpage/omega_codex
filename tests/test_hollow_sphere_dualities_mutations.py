"""Statement mutations of HollowSphereDualities that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports HigherSimplicialCohomology; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/HollowSphereDualities.lean"

MUTATIONS = {
    "M1_W_fixture_flux_six": [
        "    pent_d3 cycleW = 5 ∧\n",
        "    pent_d3 cycleW = 6 ∧\n"
    ],
    "M2_vstar_lower_bound_seven": [
        "(∀ C : S4Cochain3, 6 ≤ l1S4 (subS4 vstar (s4_d3 C)))",
        "(∀ C : S4Cochain3, 7 ≤ l1S4 (subS4 vstar (s4_d3 C)))"
    ],
    "M3_s4_lp_drops_closed": [
        "(hclosed : s4_d3T u = zeroS4_3) (hbox : boxS4 u) :",
        "(hbox : boxS4 u) :"
    ],
    "M4_pent_lp_drops_box": [
        "(hclosed : pent_d2T u = zeroPent2) (hbox : boxPent3 u) :",
        "(hclosed : pent_d2T u = zeroPent2) :"
    ],
    "M5_s4_d3_sign_flipped": [
        "c.t0134 - c.t0124 + c.t0123\n",
        "c.t0134 - c.t0124 - c.t0123\n"
    ],
    "M6_vstar_not_alternating": [
        "def vMul (k : Int) : S4Cochain4 := ⟨-k, k, -k, k, -k, k⟩",
        "def vMul (k : Int) : S4Cochain4 := ⟨-k, k, -k, k, k, k⟩"
    ],
    "M7_poison_phi2_seven": [
        "    l1Two (subTwo poisonB (twoD1 zeroTwo1)) = 8 := by",
        "    l1Two (subTwo poisonB (twoD1 zeroTwo1)) = 7 := by"
    ],
    "M8_poison_second_charge_positive": [
        "bianchiCharge poisonB.s1 = -4 ∧",
        "bianchiCharge poisonB.s1 = 4 ∧"
    ],
    "M9_suboptimal_gauge_optimal": [
        "0, 0, 0, 0, 0, 0, 0⟩)) = 16 := by",
        "0, 0, 0, 0, 0, 0, 0⟩)) = 6 := by"
    ],
    "M10_two_cavity_weak_plus_one": [
        "iabs (bianchiCharge B.s0) + iabs (bianchiCharge B.s1) ≤ l1Two (subTwo B (twoD1 ω))",
        "iabs (bianchiCharge B.s0) + iabs (bianchiCharge B.s1) + 1 ≤ l1Two (subTwo B (twoD1 ω))"
    ],
    "M11_prim_wrong_face": [
        "    t2345 := G.p02345 }",
        "    t2345 := G.p01345 }"
    ],
    "M12_pent_strong_off_by_one": [
        "    l1Pent3 (subPent3 H (pent_d2 (primPentachoron3 H))) = iabs (pent_d3 H) := by\n  have e",
        "    l1Pent3 (subPent3 H (pent_d2 (primPentachoron3 H))) = iabs (pent_d3 H) + 1 := by\n  have e"
    ],
    "M13_closed_chains_even_multiples": [
        "    s4_d3T u = zeroS4_3 ↔ ∃ k : Int, u = vMul k := by",
        "    s4_d3T u = zeroS4_3 ↔ ∃ k : Int, u = vMul (2 * k) := by"
    ],
    "M14_total_flux_upper_bound": [
        "    iabs (totalFlux B) ≤ iabs (bianchiCharge B.s0) + iabs (bianchiCharge B.s1) := by",
        "    iabs (bianchiCharge B.s0) + iabs (bianchiCharge B.s1) ≤ iabs (totalFlux B) := by"
    ],
    "M15_box_countermodel_in_box": [
        "s4_d3T (vMul 2) = zeroS4_3 ∧ ¬ boxS4 (vMul 2)",
        "s4_d3T (vMul 2) = zeroS4_3 ∧ boxS4 (vMul 2)"
    ],
    "M16_two_cavity_exact_one_shell": [
        "(∃ ω : TwoShell1, twoD1 ω = B) ↔ bianchiCharge B.s0 = 0 ∧ bianchiCharge B.s1 = 0 := by",
        "(∃ ω : TwoShell1, twoD1 ω = B) ↔ bianchiCharge B.s0 = 0 := by"
    ],
    "M17_pent_closed_chains_even_multiples": [
        "    pent_d2T u = zeroPent2 ↔ ∃ k : Int, u = wMul k := by",
        "    pent_d2T u = zeroPent2 ↔ ∃ k : Int, u = wMul (2 * k) := by"
    ],
    "M18_pent_d2T_sign_flipped": [
        "    f014 := u.t0124 + u.t0134\n",
        "    f014 := u.t0124 - u.t0134\n"
    ],
    "M19_pent_weak_plus_one": [
        "    iabs (pent_d3 H) ≤ l1Pent3 (subPent3 H (pent_d2 F)) := by",
        "    iabs (pent_d3 H) + 1 ≤ l1Pent3 (subPent3 H (pent_d2 F)) := by"
    ],
    "M20_s4_weak_plus_one": [
        "    iabs (s4Flux G) ≤ l1S4 (subS4 G (s4_d3 C)) := by",
        "    iabs (s4Flux G) + 1 ≤ l1S4 (subS4 G (s4_d3 C)) := by"
    ],
    "M21_two_cavity_strong_plus_one": [
        "      iabs (bianchiCharge B.s0) + iabs (bianchiCharge B.s1) := by\n  simp only [l1Two, subTwo, twoD1, primTwo]",
        "      iabs (bianchiCharge B.s0) + iabs (bianchiCharge B.s1) + 1 := by\n  simp only [l1Two, subTwo, twoD1, primTwo]"
    ],
    "M22_dualPent_signs_swapped": [
        "if pent_d3 H < 0 then wMul (-1) else wMul 1",
        "if pent_d3 H < 0 then wMul 1 else wMul (-1)"
    ],
    "M23_dualS4_signs_swapped": [
        "if s4Flux G < 0 then vMul (-1) else vMul 1",
        "if s4Flux G < 0 then vMul 1 else vMul (-1)"
    ],
    "M24_s4_exact_iff_flux_one": [
        "(s4Flux G = 0 ↔ ∃ C : S4Cochain3, s4_d3 C = G)",
        "(s4Flux G = 1 ↔ ∃ C : S4Cochain3, s4_d3 C = G)"
    ],
    "M25_exact_total_flux_one": [
        "totalFlux (twoD1 ω) = 0 := by",
        "totalFlux (twoD1 ω) = 1 := by"
    ],
    "M26_unit_cell_phi4_two": [
        "(∀ C : S4Cochain3, 1 ≤ l1S4 (subS4 ⟨1, 0, 0, 0, 0, 0⟩ (s4_d3 C)))",
        "(∀ C : S4Cochain3, 2 ≤ l1S4 (subS4 ⟨1, 0, 0, 0, 0, 0⟩ (s4_d3 C)))"
    ],
    "M27_all_ones_closed": [
        "s4_d3T ⟨1, 1, 1, 1, 1, 1⟩ ≠ zeroS4_3",
        "s4_d3T ⟨1, 1, 1, 1, 1, 1⟩ = zeroS4_3"
    ],
    "M28_vstar_not_closed": [
        "theorem s4_d3T_vstar : s4_d3T vstar = zeroS4_3 := by decide",
        "theorem s4_d3T_vstar : s4_d3T vstar ≠ zeroS4_3 := by decide"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class HollowSphereDualitiesMutationTests(unittest.TestCase):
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
            path = tmp / "HollowSphereDualitiesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
