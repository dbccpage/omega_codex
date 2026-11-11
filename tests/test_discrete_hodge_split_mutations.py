"""Statement mutations of DiscreteHodgeSplit that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports nothing beyond Lean core; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/DiscreteHodgeSplit.lean"

MUTATIONS = {
    "M1_triangle_laplacian_two": [
        "laplacian 3 3 1 triangleD0 triangleD1 g e = 3 * g e",
        "laplacian 3 3 1 triangleD0 triangleD1 g e = 2 * g e"
    ],
    "M2_orthogonal_drops_rims_close": [
        "theorem three_way_orthogonal (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int)\n    (hr : RimsClose nV nE nF d0 d1) (p h q : Nat → Int)",
        "theorem three_way_orthogonal (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int)\n    (p h q : Nat → Int)"
    ],
    "M3_triangle_rim_sign_flipped": [
        "def triangleD1 : Nat → Nat → Int := tbl [[1, -1, 1]]",
        "def triangleD1 : Nat → Nat → Int := tbl [[1, 1, 1]]"
    ],
    "M4_two_hole_norm_unscaled": [
        "theorem twoHole_harmonic_norm : inner 9 twoHoleH twoHoleH = 24",
        "theorem twoHole_harmonic_norm : inner 9 twoHoleH twoHoleH = 6"
    ],
    "M5_two_hole_harmonic_entry_flipped": [
        "def twoHoleH : Nat → Int := vec [0, 0, 0, 1, -2, -1, -3, 3, 0]",
        "def twoHoleH : Nat → Int := vec [0, 0, 0, 1, -2, -1, 3, 3, 0]"
    ],
    "M6_b1_three": [
        "harmonicBasis.length = 2 ∧ betti 2",
        "harmonicBasis.length = 3 ∧ betti 2"
    ],
    "M7_harmonic_basis_scale_two": [
        "3 * h e = h 7 * harmU e + h 8 * harmW e",
        "2 * h e = h 7 * harmU e + h 8 * harmW e"
    ],
    "M8_harmonic_vanishes_hollow": [
        "(hb : Balanced 3 3 1 triangleD0 triangleD1 g) : ∀ e, e < 3 → g e = 0",
        "(hb : Balanced 3 3 0 triangleD0 triangleD1 g) : ∀ e, e < 3 → g e = 0"
    ],
    "M9_split_unique_drops_rims_close": [
        "(hr : RimsClose nV nE nF d0 d1) (f p h q p' h' q' : Nat → Int)",
        "(f p h q p' h' q' : Nat → Int)"
    ],
    "M10_two_hole_unique_drops_normalization": [
        "(hs : Rebuilds 6 9 2 twoHoleD0 twoHoleD1 twoHoleLoad p h q) (hp0 : p 0 = 0) :",
        "(hs : Rebuilds 6 9 2 twoHoleD0 twoHoleD1 twoHoleLoad p h q) :"
    ],
    "M11_two_triangle_exact_energy": [
        "inner 5 (applyD0 4 twoTriD0 twoTriP) (applyD0 4 twoTriD0 twoTriP) = 360 ∧",
        "inner 5 (applyD0 4 twoTriD0 twoTriP) (applyD0 4 twoTriD0 twoTriP) = 361 ∧"
    ],
    "M12_near_rim_made_closed": [
        "def nearRimD1 : Nat → Nat → Int := tbl [[1, 1, 1, 0, 0]]",
        "def nearRimD1 : Nat → Nat → Int := tbl [[1, 1, -1, 0, 0]]"
    ],
    "M13_d0_kernel_zero": [
        "∀ v, v < 6 → p v = p 0 := by",
        "∀ v, v < 6 → p v = 0 := by"
    ],
    "M14_two_triangle_balanced_entry": [
        "def twoTriH : Nat → Int := vec [1, -2, -1, 3, -3]",
        "def twoTriH : Nat → Int := vec [1, -2, -1, 3, 3]"
    ],
    "M15_d1_preimage_wrong_face": [
        "applyD1 9 twoHoleD1 (vec [1]) c = if c = 0 then 1 else 0",
        "applyD1 9 twoHoleD1 (vec [1]) c = if c = 1 then 1 else 0"
    ],
    "M16_sum_zero_without_squares": [
        "(h : sumTo n (fun i => x i * x i) = 0) :",
        "(h : sumTo n (fun i => x i) = 0) :"
    ],
    "M17_harmonic_vanishes_drops_balance": [
        "theorem triangle_harmonic_vanishes (g : Nat → Int)\n    (hb : Balanced 3 3 1 triangleD0 triangleD1 g) :",
        "theorem triangle_harmonic_vanishes (g : Nat → Int) :"
    ],
    "M18_delta_squared_drops_rims_close": [
        "theorem nilpotent_delta (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int)\n    (hr : RimsClose nV nE nF d0 d1) (q : Nat → Int) :",
        "theorem nilpotent_delta (nV nE nF : Nat) (d0 d1 : Nat → Nat → Int)\n    (q : Nat → Int) :"
    ],
    "M19_two_hole_load_entry": [
        "def twoHoleLoad : Nat → Int := vec [6, -2, 4, 0, 8, 2, -4, 10, 2]",
        "def twoHoleLoad : Nat → Int := vec [6, -2, 4, 0, 8, 2, -4, 10, 3]"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class DiscreteHodgeSplitMutationTests(unittest.TestCase):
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
            path = tmp / "DiscreteHodgeSplitMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
