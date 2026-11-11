"""Statement mutations of ChshRepairFloor that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports EmpiricalModel and EmpiricalRepair; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ChshRepairFloor.lean"

MUTATIONS = {
    "M1_floor_half_local_bound": [
        "absI (score p) - 2 * (D : Int) ≤ l1 p l",
        "absI (score p) - (D : Int) ≤ l1 p l"
    ],
    "M2_lipschitz_doubled": [
        "    score p - score q ≤ l1 p q ∧ score q - score p ≤ l1 p q := by",
        "    2 * (score p - score q) ≤ l1 p q ∧ score q - score p ≤ l1 p q := by"
    ],
    "M3_mixture_bound_one": [
        "score (marg m) ≤ 2 * (total m : Int) := by",
        "score (marg m) ≤ 1 * (total m : Int) := by"
    ],
    "M4_exclusion_drops_enclosure": [
        "    (hE : l1 obs act ≤ E) (hv : 2 * (D : Int) + E < absI (score obs)) :",
        "    (hv : 2 * (D : Int) + E < absI (score obs)) :"
    ],
    "M5_exclusion_non_strict": [
        "(hv : 2 * (D : Int) + E < absI (score obs))",
        "(hv : 2 * (D : Int) + E ≤ absI (score obs))"
    ],
    "M6_iso_matched_wrong_distance": [
        "l1 (isoT (2 * h) i) (halfLocal h) = 16 * (i - h) ∧",
        "l1 (isoT (2 * h) i) (halfLocal h) = 8 * (i - h) ∧"
    ],
    "M7_isotropic34_distance_15": [
        "IsLocal 16 l34 ∧ l1 p34 l34 = 16 ∧\n",
        "IsLocal 16 l34 ∧ l1 p34 l34 = 15 ∧\n"
    ],
    "M8_p34_visibility_half": [
        "def p34 : Nat → Int := isoT 4 3",
        "def p34 : Nat → Int := isoT 4 2"
    ],
    "M9_l34_wrong_scale": [
        "def l34 : Nat → Int := halfLocal 2",
        "def l34 : Nat → Int := halfLocal 3"
    ],
    "M10_coeff_sign_table": [
        "(if x && y then -1 else 1)",
        "(if x || y then -1 else 1)"
    ],
    "M11_prbox_flipped": [
        "(ab j != bb j) == (xb j && yb j)",
        "(ab j == bb j) == (xb j && yb j)"
    ],
    "M12_signed_weight_positive": [
        "(if K ω == 2 then 3 else -1, ω)",
        "(if K ω == 2 then 3 else 1, ω)"
    ],
    "M13_isotropic27_distance": [
        "IsLocal 200 l27 ∧ l1 p27 l27 = 32 ∧",
        "IsLocal 200 l27 ∧ l1 p27 l27 = 31 ∧"
    ],
    "M14_iso_not_local_at_half": [
        "(hi : (n : Int) < 2 * i) (D : Nat)",
        "(hi : (n : Int) ≤ 2 * i) (D : Nat)"
    ],
    "M15_context_total_drops_range": [
        "(c : Nat) (hc : c < 4) :",
        "(c : Nat) :"
    ],
    "M16_fine_drops_normalization": [
        "theorem fine_forward (A B : Nat) (hs : List Hidden) (hn : ∀ e, e ∈ hs → Normalized A B e) :",
        "theorem fine_forward (A B : Nat) (hs : List Hidden) :"
    ],
    "M17_uncertainty_remainder_nine": [
        "(hE : l1 p34 act ≤ 8) (hl : IsLocal 16 l) : 8 ≤ l1 act l",
        "(hE : l1 p34 act ≤ 8) (hl : IsLocal 16 l) : 9 ≤ l1 act l"
    ],
    "M18_negativity_floor_factor": [
        "absI (score (margZ m)) - 2 * totalZ m ≤ 4 * negMass m := by",
        "absI (score (margZ m)) - 2 * totalZ m ≤ 2 * negMass m := by"
    ],
    "M19_below_half_beyond_half": [
        "theorem iso_local_below_half (n i : Nat) (hi : 2 * i ≤ n) :",
        "theorem iso_local_below_half (n i : Nat) (hi : 2 * i ≤ n + 1) :"
    ],
    "M20_stochastic_bound_one": [
        "      score (stoch hs) ≤ 2 * ((A * B * hTotal hs : Nat) : Int) := by",
        "      score (stoch hs) ≤ 1 * ((A * B * hTotal hs : Nat) : Int) := by"
    ],
    "M21_uncertain_floor_drops_enclosure_margin": [
        "absI (score obs) - 2 * (D : Int) - E ≤ l1 act l",
        "absI (score obs) - 2 * (D : Int) ≤ l1 act l"
    ],
    "M22_iso_matched_lower_plus_one": [
        "(k : Int) * (16 * (i - h)) ≤ l1 (scaleT k (isoT (2 * h) i)) l",
        "(k : Int) * (16 * (i - h)) + 1 ≤ l1 (scaleT k (isoT (2 * h) i)) l"
    ],
    "M23_local_iff_stochastic_normalised_two": [
        "(∀ e, e ∈ hs → Normalized 1 1 e) ∧ hTotal hs = D",
        "(∀ e, e ∈ hs → Normalized 2 2 e) ∧ hTotal hs = D"
    ],
    "M24_fine_forward_wrong_scale": [
        "IsLocal (A * B * (A * B * hTotal hs)) (scaleT (A * B) (stoch hs))",
        "IsLocal (A * B * hTotal hs) (scaleT (A * B) (stoch hs))"
    ],
    "M25_iso_local_scale_halved": [
        "(hi : 2 * i ≤ n) : IsLocal (4 * n) (isoT n i)",
        "(hi : 2 * i ≤ n) : IsLocal (2 * n) (isoT n i)"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ChshRepairFloorMutationTests(unittest.TestCase):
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
            path = tmp / "ChshRepairFloorMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
