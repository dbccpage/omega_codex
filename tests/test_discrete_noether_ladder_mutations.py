"""Statement mutations of DiscreteNoetherLadder that must fail to compile.

Each mutation changes the dual product rule, the stationarity equation, the invariance
condition, the rotation generator, the recurrence, or a theorem statement or negative
fixture, so that the mathematics is false. A mutation that still compiles means the
theorem did not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports nothing beyond Lean core, so the mutants compile with plain `lean`.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/DiscreteNoetherLadder.lean"

MUTATIONS = {
    "M1_dual_product_rule_drops_term": [
        "instance : Mul Dual := ⟨fun a b => ⟨a.re * b.re, a.re * b.du + a.du * b.re⟩⟩\n",
        "instance : Mul Dual := ⟨fun a b => ⟨a.re * b.re, a.re * b.du⟩⟩\n"
    ],
    "M2_stationarity_sign_flipped": [
        "  ∀ v : P, D₂ L (q (k - 1)) (q k) v + D₁ L (q k) (q (k + 1)) v = 0\n",
        "  ∀ v : P, D₂ L (q (k - 1)) (q k) v - D₁ L (q k) (q (k + 1)) v = 0\n"
    ],
    "M3_invariance_uses_wrong_slot": [
        "  ∀ a b : P, D₁ L a b (ξ a) + D₂ L a b (ξ b) = 0\n",
        "  ∀ a b : P, D₂ L a b (ξ a) + D₂ L a b (ξ b) = 0\n"
    ],
    "M4_rotation_not_a_rotation": [
        "def rot (p : P) : P := (-p.2, p.1)\n",
        "def rot (p : P) : P := (p.2, p.1)\n"
    ],
    "M5_recurrence_sign": [
        "  ((2 - c) * b.1 - a.1, (2 - c) * b.2 - a.2)\n",
        "  ((2 - c) * b.1 + a.1, (2 - c) * b.2 - a.2)\n"
    ],
    "M6_central_charge_factor": [
        "    charge (central c) rot a b = 2 * (a.1 * b.2 - a.2 * b.1) := by\n",
        "    charge (central c) rot a b = 3 * (a.1 * b.2 - a.2 * b.1) := by\n"
    ],
    "M7_charge_const_wrong_edge": [
        "    charge L ξ (q k) (q (k + 1)) = charge L ξ (q 0) (q 1) :=\n",
        "    charge L ξ (q k) (q (k + 1)) = charge L ξ (q 0) (q 1) + 1 :=\n"
    ],
    "M8_aniso_charge_value": [
        "      charge aniso rot (1, 1) (anisoNext (1, 0) (1, 1)) = 4 := by\n",
        "      charge aniso rot (1, 1) (anisoNext (1, 0) (1, 1)) = 2 := by\n"
    ],
    "M9_shift_symmetric_for_c_one": [
        "theorem shift_invariant_free : Invariant (central 0) shift := by\n",
        "theorem shift_invariant_free : Invariant (central 1) shift := by\n"
    ],
    "M10_variation_wrong_derivative": [
        "      D₂ L (q (k - 1)) (q k) v + D₁ L (q k) (q (k + 1)) v := by\n  obtain",
        "      D₂ L (q (k - 1)) (q k) v + D₂ L (q k) (q (k + 1)) v := by\n  obtain"
    ],
    "M11_nonstationary_history_made_flat": [
        "  | 1 => (1, 0)\n  | _ => (1, 1)\n",
        "  | 1 => (1, 0)\n  | _ => (1, 0)\n"
    ],
    "M12_aniso_history_wrong_order": [
        "  | n + 2 => anisoNext (anisoHist a b n) (anisoHist a b (n + 1))\n",
        "  | n + 2 => anisoNext (anisoHist a b (n + 1)) (anisoHist a b n)\n"
    ],
    "M13_invariance_fixture_wrong_charge": [
        "      charge aniso rot (anisoHist (1, 0) (1, 1) 1) (anisoHist (1, 0) (1, 1) 2) = 4 :=\n",
        "      charge aniso rot (anisoHist (1, 0) (1, 1) 1) (anisoHist (1, 0) (1, 1) 2) = 2 :=\n"
    ],
    "M14_shift_charge_value": [
        "(solve 1 (0, 0) (1, 0) 1) = 2 ∧\n",
        "(solve 1 (0, 0) (1, 0) 1) = 3 ∧\n"
    ],
    "M15_nonstationary_charge_value": [
        "      charge (central 0) rot (nsHist 1) (nsHist 2) = 2 := by\n",
        "      charge (central 0) rot (nsHist 1) (nsHist 2) = 0 := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class DiscreteNoetherLadderMutationTests(unittest.TestCase):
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
            path = tmp / "DiscreteNoetherLadderMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
