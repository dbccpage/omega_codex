"""Statement mutations of ForwardDifferenceCertificates that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports FiniteHermitianization; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ForwardDifferenceCertificates.lean"

MUTATIONS = {
    "M1_third_rate_constant_halved": [
        "1 / 3 - (2 / 3) / natQ n ≤ (natQ n + 2) / (3 * natQ n) ∧\n    (natQ n + 2) / (3 * natQ n) ≤ 1 / 3 + (2 / 3) / natQ n := by",
        "1 / 3 - (2 / 3) / natQ n ≤ (natQ n + 2) / (3 * natQ n) ∧\n    (natQ n + 2) / (3 * natQ n) ≤ 1 / 3 + (1 / 3) / natQ n := by"
    ],
    "M2_third_rate_wrong_limit": [
        "1 / 3 - (2 / 3) / natQ n ≤ (natQ n + 2) / (3 * natQ n) ∧\n    (natQ n + 2) / (3 * natQ n) ≤ 1 / 3 + (2 / 3) / natQ n := by",
        "1 / 2 - (2 / 3) / natQ n ≤ (natQ n + 2) / (3 * natQ n) ∧\n    (natQ n + 2) / (3 * natQ n) ≤ 1 / 2 + (2 / 3) / natQ n := by"
    ],
    "M3_third_rate_from_zero": [
        "theorem third_rate : ∀ n, 1 ≤ n →",
        "theorem third_rate : ∀ n, 0 ≤ n →"
    ],
    "M4_eval_diff_step_two": [
        "theorem eval_diff (p : Poly) (x : Q) : eval (diff p) x = eval p (x + 1) - eval p x := by",
        "theorem eval_diff (p : Poly) (x : Q) : eval (diff p) x = eval p (x + 2) - eval p x := by"
    ],
    "M5_nonneg_from_drops_constant_check": [
        "(p : Poly), constAfter d p = true →\n    startsNonneg",
        "(p : Poly),\n    startsNonneg"
    ],
    "M6_rated_limit_drops_positive_start": [
        "(n0 dD dU dW : Nat) (hn0 : 0 < n0)",
        "(n0 dD dU dW : Nat)"
    ],
    "M7_strict_start_made_weak": [
        "decide (0 < eval p (natQ n0)) && startsNonneg n0 d (diff p)",
        "decide (0 ≤ eval p (natQ n0)) && startsNonneg n0 d (diff p)"
    ],
    "M8_halving_without_reciprocal": [
        "∀ k, k0 ≤ k → 0 ≤ c - eval g (natQ (2 ^ k))⁻¹ ∧ 0 ≤ c + eval g (natQ (2 ^ k))⁻¹ := by",
        "∀ k, k0 ≤ k → 0 ≤ c - eval g (natQ (2 ^ k)) ∧ 0 ≤ c + eval g (natQ (2 ^ k)) := by"
    ],
    "M9_halving_identity_from_depth_zero": [
        "theorem halving_identity : ∀ k, 1 ≤ k →",
        "theorem halving_identity : ∀ k, 0 ≤ k →"
    ],
    "M10_reverse_power_off_by_one": [
        "∀ p : Poly, eval p.reverse x * x = qpow x p.length * eval p x⁻¹",
        "∀ p : Poly, eval p.reverse x * x = qpow x (p.length + 1) * eval p x⁻¹"
    ],
    "M11_lt_trans_reversed": [
        "(hab : a < b) (hbc : b < c) : a < c := by",
        "(hab : a < b) (hbc : b < c) : c < a := by"
    ],
    "M12_needs_const_fixture_flipped": [
        "startsNonneg 0 0 [1, -1] = true ∧ constAfter 0 [1, -1] = false ∧\n      ¬ (0 ≤ eval [1, -1] (natQ 2))",
        "startsNonneg 0 0 [1, -1] = true ∧ constAfter 0 [1, -1] = false ∧\n      ¬ (0 ≤ eval [1, -1] (natQ 1))"
    ],
    "M13_sharpness_fixture_with_true_constant": [
        "¬ ((natQ 1 + 2) / (3 * natQ 1) ≤ 1 / 3 + (1 / 3) / natQ 1)",
        "¬ ((natQ 1 + 2) / (3 * natQ 1) ≤ 1 / 3 + (2 / 3) / natQ 1)"
    ],
    "M14_eval_reverse_drops_nonzero": [
        "theorem eval_reverse {x : Q} (hx : x ≠ 0) (c : Q)",
        "theorem eval_reverse {x : Q} (c : Q)"
    ],
    "M15_qpow_pos_drops_positivity": [
        "theorem qpow_pos {x : Q} (hx : 0 < x) : ∀ n : Nat, 0 < qpow x n",
        "theorem qpow_pos {x : Q} : ∀ n : Nat, 0 < qpow x n"
    ],
    "M16_rated_limit_drops_positive_den": [
        "(hDs : startsPositive n0 dD D = true)\n",
        ""
    ],
    "M17_lt_irrefl_negated": [
        "theorem lt_irrefl (a : Q) : ¬ a < a := by",
        "theorem lt_irrefl (a : Q) : a ≤ a → a < a := by"
    ],
    "M18_rated_limit_upper_shifted_index": [
        "      eval P (natQ n) / eval D (natQ n) ≤ L + C / natQ n := by",
        "      eval P (natQ n) / eval D (natQ n) ≤ L + C / (natQ n + 1) := by"
    ],
    "M19_eval_rateUpper_sign_flipped": [
        "eval (rateUpper P D L C) x = L * (x * eval D x) + (C * eval D x + -(x * eval P x)) := by",
        "eval (rateUpper P D L C) x = L * (x * eval D x) + (C * eval D x + x * eval P x) := by"
    ],
    "M20_nonneg_step_strict_conclusion": [
        "(hs : ∀ n, n0 ≤ n → 0 ≤ f (n + 1) - f n) : ∀ n, n0 ≤ n → 0 ≤ f n := by",
        "(hs : ∀ n, n0 ≤ n → 0 ≤ f (n + 1) - f n) : ∀ n, n0 ≤ n → 0 < f n := by"
    ],
    "M21_positive_den_countermodel_unnegated": [
        "      ¬ (0 - (-1) / natQ 1 ≤ eval [0] (natQ 1) / eval [-1] (natQ 1)) :=",
        "      (0 - (-1) / natQ 1 ≤ eval [0] (natQ 1) / eval [-1] (natQ 1)) :="
    ],
    "M22_least_constant_raised": [
        "(h : ∀ n, 1 ≤ n → (natQ n + 2) / (3 * natQ n) ≤ 1 / 3 + C / natQ n) : 2 / 3 ≤ C := by",
        "(h : ∀ n, 1 ≤ n → (natQ n + 2) / (3 * natQ n) ≤ 1 / 3 + C / natQ n) : 1 ≤ C := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ForwardDifferenceCertificatesMutationTests(unittest.TestCase):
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
            path = tmp / "ForwardDifferenceCertificatesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
