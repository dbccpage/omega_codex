"""Statement mutations of ZeroObstructionWithoutFidelity that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports BalancePreservingEdits and Obstruction; LEAN_PATH points at the
library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ZeroObstructionWithoutFidelity.lean"

MUTATIONS = {
    "M1_ground_phi1_seven": [
        "theorem ground_phi1 : phi1 ground = 6 := by decide",
        "theorem ground_phi1 : phi1 ground = 7 := by decide"
    ],
    "M2_faithful_repair_value_wrong": [
        "def faithfulRepair : Table := update (update (update zeroTable 0 1 1) 1 2 2) 2 0 (-3)",
        "def faithfulRepair : Table := update (update (update zeroTable 0 1 1) 1 2 2) 2 0 (-2)"
    ],
    "M3_zeroed_claims_called_faithful": [
        "∧ faithfulOn shared ground (cut ground (ofTable zeroTable)).2 = false := by",
        "∧ faithfulOn shared ground (cut ground (ofTable zeroTable)).2 = true := by"
    ],
    "M4_incomplete_fixture_admitted": [
        "(cut ground (dropEdge (ofTable faithfulRepair) 0 1)).1 = .incomplete",
        "(cut ground (dropEdge (ofTable faithfulRepair) 0 1)).1 = .admitted"
    ],
    "M5_cut_skips_completeness": [
        "  if complete p = true then\n",
        "  if true = true then\n"
    ],
    "M6_unshared_edge_declared_shared": [
        "def shared : List (Nat × Nat) := [(0, 1), (1, 2)]",
        "def shared : List (Nat × Nat) := [(0, 1), (1, 2), (2, 0)]"
    ],
    "M7_minimum_strict": [
        "(∀ f : Nat → Int, phi1 c ≤ residual c f) ∧",
        "(∀ f : Nat → Int, phi1 c < residual c f) ∧"
    ],
    "M8_tight_potential_wrong": [
        "fun v => if v = 0 then c 0 1 + c 1 2 else",
        "fun v => if v = 0 then c 0 1 else"
    ],
    "M9_blindness_drops_completeness": [
        "    (hc : complete p = complete q) (hphi : phi1 (fill p) = phi1 (fill q)) :",
        "    (hphi : phi1 (fill p) = phi1 (fill q)) :"
    ],
    "M10_blindness_drops_phi1": [
        "    (hc : complete p = complete q) (hphi : phi1 (fill p) = phi1 (fill q)) :",
        "    (hc : complete p = complete q) :"
    ],
    "M11_close_sign_flipped": [
        "fun u v => if u = 2 ∧ v = 0 then -(g 0 1 + g 1 2) else g u v",
        "fun u v => if u = 2 ∧ v = 0 then (g 0 1 + g 1 2) else g u v"
    ],
    "M12_refusal_drops_incomplete": [
        "(p : Proposal) (hp : complete p = false) :",
        "(p : Proposal) :"
    ],
    "M13_all_shared_drops_fidelity": [
        "theorem all_shared_keeps_phi1 (g c : Table) (h : faithfulOn triEdges g c = true) :",
        "theorem all_shared_keeps_phi1 (g c : Table) :"
    ],
    "M14_zero_faithful_one_edge": [
        "faithfulOn shared g zeroTable = true ↔ g 0 1 = 0 ∧ g 1 2 = 0 := by",
        "faithfulOn shared g zeroTable = true ↔ g 0 1 = 0 := by"
    ],
    "M15_residual_weight_two": [
        "sumOver triEdges (fun e => 1 * qabs (c e.1 e.2 - (f e.1 - f e.2)))",
        "sumOver triEdges (fun e => 2 * qabs (c e.1 e.2 - (f e.1 - f e.2)))"
    ],
    "M16_zero_fill_keeps_fidelity": [
        "(cutZeroFill ground (dropEdge (ofTable faithfulRepair) 0 1)).2\n          = false := by",
        "(cutZeroFill ground (dropEdge (ofTable faithfulRepair) 0 1)).2\n          = true := by"
    ],
    "M17_incomplete_phi1_changes": [
        "∧ phi1 (cut ground (dropEdge (ofTable faithfulRepair) 0 1)).2 = 6 := by",
        "∧ phi1 (cut ground (dropEdge (ofTable faithfulRepair) 0 1)).2 = 0 := by"
    ],
    "M18_gauge_by_non_coboundary": [
        "phi1 (fun a b => c a b + (f a - f b)) = phi1 c",
        "phi1 (fun a b => c a b + (f a + f b)) = phi1 c"
    ],
    "M19_exactness_on_shared_only": [
        "phi1 c = 0 ↔ ∃ f : Nat → Int, ∀ e ∈ triEdges, c e.1 e.2 = f e.1 - f e.2 := by",
        "phi1 c = 0 ↔ ∃ f : Nat → Int, ∀ e ∈ shared, c e.1 e.2 = f e.1 - f e.2 := by"
    ],
    "M20_zero_cut_defect_increase": [
        "cut s (ofTable zeroTable) = (.admitted, zeroTable) := by",
        "cut s (ofTable zeroTable) = (.defectIncrease, zeroTable) := by"
    ],
    "M21_fidelity_read_from_phi1": [
        "    ¬ ∃ F : Int → Bool, ∀ p : Proposal,",
        "    ∃ F : Int → Bool, ∀ p : Proposal,"
    ],
    "M22_completeness_countermodel_same_verdict": [
        "(cut ground (dropEdge (ofTable zeroTable) 0 1)).1 ≠ (cut ground (ofTable zeroTable)).1",
        "(cut ground (dropEdge (ofTable zeroTable) 0 1)).1 = (cut ground (ofTable zeroTable)).1"
    ],
    "M23_phi1_countermodel_same_verdict": [
        "(cut ground (ofTable overshoot)).1 ≠ (cut ground (ofTable zeroTable)).1",
        "(cut ground (ofTable overshoot)).1 = (cut ground (ofTable zeroTable)).1"
    ],
    "M24_complete_proposal_refused": [
        "(cut ground (ofTable zeroTable)).1 ≠ .incomplete := by",
        "(cut ground (ofTable zeroTable)).1 = .incomplete := by"
    ],
    "M25_unfaithful_keeps_phi1": [
        "phi1 zeroTable ≠ phi1 ground := by",
        "phi1 zeroTable = phi1 ground := by"
    ],
    "M26_all_shared_phi1_not_six": [
        "    phi1 c ≠ 0 := by",
        "    phi1 c ≠ 6 := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ZeroObstructionWithoutFidelityMutationTests(unittest.TestCase):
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
            path = tmp / "ZeroObstructionWithoutFidelityMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
