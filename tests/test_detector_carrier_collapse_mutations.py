"""Statement mutations of DetectorCarrierCollapse that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports GuardedChainTransport and GenesisIncidence; LEAN_PATH points at the
library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/DetectorCarrierCollapse.lean"

MUTATIONS = {
    "M1_forest_exact_drops_peel": [
        "theorem forest_exact (ws : List WEdge) (h : Peel (shape ws)) : Exact ws :=",
        "theorem forest_exact (ws : List WEdge) : Exact ws :="
    ],
    "M2_e0_tree_drops_earlier_citations": [
        "(hc : ∀ k, k < n → ∀ c rest, cites k = c :: rest → c < k) : Exact (e0Tree cites defect n) :=",
        ": Exact (e0Tree cites defect n) :="
    ],
    "M3_in_star_drops_sink": [
        "    (hsink : ∀ e ∈ es, e.1 ≠ v) :\n",
        ""
    ],
    "M4_cyc_exact_wrong_sign": [
        "Exact (cyc a b c) ↔ a + b + c = 0 := by",
        "Exact (cyc a b c) ↔ a + b - c = 0 := by"
    ],
    "M5_gtri_exact_wrong_pairing": [
        "Exact (gtri x y z) ↔ x - y + z = 0 := by",
        "Exact (gtri x y z) ↔ x + y + z = 0 := by"
    ],
    "M6_cyc_cancel_same_sign": [
        "∀ e ∈ cyc d (-d) 0, e.w = delta 1 d e.tgt - delta 1 d e.src := by",
        "∀ e ∈ cyc d d 0, e.w = delta 1 d e.tgt - delta 1 d e.src := by"
    ],
    "M7_e1_triangle_defect_on_two_edges": [
        "theorem e1_triangle_exact_iff (d : Int) : Exact (gtri 0 0 d) ↔ d = 0 := by",
        "theorem e1_triangle_exact_iff (d : Int) : Exact (gtri 0 d d) ↔ d = 0 := by"
    ],
    "M8_digon_weights_equal": [
        "def digon : List WEdge := [⟨0, 1, 1⟩, ⟨0, 1, -1⟩]",
        "def digon : List WEdge := [⟨0, 1, 1⟩, ⟨0, 1, 1⟩]"
    ],
    "M9_digon_pairing_zero": [
        "digonCochain.apply digonCycle = 2 := by decide",
        "digonCochain.apply digonCycle = 0 := by decide"
    ],
    "M10_holSum_iff_drops_chords_on_tree": [
        "\n    (hC : ∀ c ∈ C, Occurs c.src (shape T) ∧ Occurs c.tgt (shape T)) :\n    holSum T C = 0 ↔",
        " :\n    holSum T C = 0 ↔"
    ],
    "M11_holSum_iff_drops_connected": [
        "(T C : List WEdge) (hT : ConnPeel (shape T))\n    (hC",
        "(T C : List WEdge) (hT : Peel (shape T))\n    (hC"
    ],
    "M12_tree_potential_l1_off_by_one": [
        "    l1Scaled 1 (T ++ C) (pot T) = holSum T C := by",
        "    l1Scaled 1 (T ++ C) (pot T) = holSum T C + 1 := by"
    ],
    "M13_star3_sum_two": [
        "holSum star3T star3C = 1 ∧ holSum path3124T path3124C = 3 ∧",
        "holSum star3T star3C = 2 ∧ holSum path3124T path3124C = 3 ∧"
    ],
    "M14_path3124_sum_one": [
        "holSum star3T star3C = 1 ∧ holSum path3124T path3124C = 3 ∧",
        "holSum star3T star3C = 1 ∧ holSum path3124T path3124C = 1 ∧"
    ],
    "M15_star1_sum_one": [
        "holSum star1T star1C = 2 ∧ holSum path1234T path1234C = 2 :=",
        "holSum star1T star1C = 1 ∧ holSum path1234T path1234C = 2 :="
    ],
    "M16_phi1_lower_two": [
        "theorem k4_phi1_lower (N : Int) (q : Nat → Int) : N ≤ l1Scaled N k4Unit q := by",
        "theorem k4_phi1_lower (N : Int) (q : Nat → Int) : 2 * N ≤ l1Scaled N k4Unit q := by"
    ],
    "M17_phi1_attained_zero": [
        "l1Scaled 1 k4Unit (fun _ => 0) = 1 := by decide",
        "l1Scaled 1 k4Unit (fun _ => 0) = 0 := by decide"
    ],
    "M18_mutual_cites_fixture_reordered": [
        "e0Tree mutualCites (fun _ => some 1) 2 = [⟨0, 1, 1⟩, ⟨1, 0, 1⟩] ∧",
        "e0Tree mutualCites (fun _ => some 1) 2 = [⟨1, 0, 1⟩, ⟨0, 1, 1⟩] ∧"
    ],
    "M19_kernel_pairing_wrong_sign": [
        "      a * x + b * y + c * z = 0 := by",
        "      a * x - b * y + c * z = 0 := by"
    ],
    "M21_k4_unit_exact": [
        "theorem k4_unit_not_exact : ¬ Exact k4Unit := by",
        "theorem k4_unit_not_exact : Exact k4Unit := by"
    ],
    "M20_e1_list_iff_one_zero": [
        "    Exact (e1Tri ds k) ↔ ∀ d ∈ ds, d = 0 := by",
        "    Exact (e1Tri ds k) ↔ ∀ d ∈ ds, d = 1 := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class DetectorCarrierCollapseMutationTests(unittest.TestCase):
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
            path = tmp / "DetectorCarrierCollapseMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
