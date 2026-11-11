"""Statement mutations of the six FiniteToContinuum modules that must fail to compile.

Each mutation changes a definition, a hypothesis or a conclusion so that a statement of the
module becomes false or loses a premise its proof uses. A mutation that still compiles means
the theorem did not carry the content it claims. Each unmutated module is compiled first as a
control. Gated like the other real-Lean mutation tests; the library build must exist under
.lake/build/lib/lean (DyadicCharacterStabilization imports CharacterOrthogonality and
DyadicDualThreads imports WitnessedDifference.DyadicPresentation).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parents[1]
DIR = ROOT / "lean4/FiniteToContinuum"

MUTATIONS = {
    "FiniteCyclicDuality": {
        "D1_nondegenerate_to_zero": (
            "theorem nondegenerate (N k : Nat) (h : ∀ x, pair N k x = 0) : k % N = 0 := by\n",
            "theorem nondegenerate (N k : Nat) (h : ∀ x, pair N k x = 0) : k = 0 := by\n"),
        "D2_index_bound_too_small": (
            "    φ.toFun 1 < N ∧ ∀ x, φ.toFun x = (ofIndex N (φ.toFun 1) h).toFun x :=\n",
            "    φ.toFun 1 < N - 1 ∧ ∀ x, φ.toFun x = (ofIndex N (φ.toFun 1) h).toFun x :=\n"),
        "D3_injective_without_bound": (
            "theorem index_injective (N k k' : Nat) (h : 0 < N) (hk : k < N) (hk' : k' < N)\n",
            "theorem index_injective (N k k' : Nat) (h : 0 < N) (hk : k ≤ k) (hk' : k' < N)\n"),
        "D4_pair2_wrong_weight": (
            "  (k1 * x1 * N2 + k2 * x2 * N1) % (N1 * N2)\n",
            "  (k1 * x1 * N2 + k2 * x2 * N2) % (N1 * N2)\n"),
        "D5_separation_swapped": (
            "    x1 = y1 ∧ x2 = y2 := by\n",
            "    x1 = y2 ∧ x2 = y1 := by\n"),
        "D6_character2_without_second_period": (
            "  kill2 : toFun 0 N2 = 0\n",
            "  kill2 : toFun 0 0 = 0\n"),
        "D7_index2_injective_without_bound": (
            "    (hk1 : k1 < N1) (hl1 : l1 < N1) (hk2 : k2 < N2) (hl2 : l2 < N2)\n",
            "    (hk1 : k1 ≤ k1) (hl1 : l1 < N1) (hk2 : k2 < N2) (hl2 : l2 < N2)\n"),
        "D9_bounded_pairing_too_small": (
            "    ∃ k1 k2, k1 < N1 ∧ k2 < N2 ∧ ∀ x1 x2, φ.toFun x1 x2 = pair2 N1 N2 k1 k2 x1 x2 := by\n",
            "    ∃ k1 k2, k1 < N1 - 1 ∧ k2 < N2 ∧ ∀ x1 x2, φ.toFun x1 x2 = pair2 N1 N2 k1 k2 x1 x2 := by\n"),
        "D8_character_kills_one": (
            "theorem Character.period {N : Nat} (φ : Character N) : φ.toFun N = 0 := by\n",
            "theorem Character.period {N : Nat} (φ : Character N) : φ.toFun 1 = 0 := by\n"),
    },
    "CharacterOrthogonality": {
        "O1_cancellation_without_domain": (
            "theorem nontrivial_sum_zero (hz : NoZeroDivisors S) (N : Nat) (c : Character S N)\n",
            "theorem nontrivial_sum_zero (hz : True) (N : Nat) (c : Character S N)\n"),
        "O2_character_without_period": (
            "  period : χ N = S.one\n",
            "  period : χ 0 = S.one\n"),
        "O6_translate_changes_sum": (
            "    sumTo S (fun x => c.χ (x + y)) N = sumTo S c.χ N := by\n",
            "    sumTo S (fun x => c.χ (x + y)) N = sumTo S c.χ (N + y) := by\n"),
        "O3_gaussian_trivial_sum": (
            "    gsum (fun x => gpow (0, 1) (0 * x)) 4 = (4, 0) ∧\n",
            "    gsum (fun x => gpow (0, 1) (0 * x)) 4 = (0, 0) ∧\n"),
        "O4_group_ring_is_domain": (
            "    ¬ NoZeroDivisors groupRing := by\n",
            "    NoZeroDivisors groupRing := by\n"),
        "O5_sign_sum_two": (
            "theorem sign_character_sum_zero : sumTo intScalars signChar.χ 2 = 0 :=\n",
            "theorem sign_character_sum_zero : sumTo intScalars signChar.χ 2 = 2 :=\n"),
    },
    "DyadicCharacterStabilization": {
        "S1_alias_at_modulus": (
            "    (k : Int) (hb : k.natAbs < N) :\n",
            "    (k : Int) (hb : k.natAbs ≤ N) :\n"),
        "S2_dyadic_alias_at_modulus": (
            "    (hr : DyadicRoots S ζ) (k : Int) (n : Nat) (hb : k.natAbs < 2 ^ n) (inv : R)\n",
            "    (hr : DyadicRoots S ζ) (k : Int) (n : Nat) (hb : k.natAbs ≤ 2 ^ n) (inv : R)\n"),
        "S3_constant_coefficient_at_one": (
            "  | t :: ts => if t.1 = 0 then S.add t.2 (constCoeff ts) else constCoeff ts\n",
            "  | t :: ts => if t.1 = 1 then S.add t.2 (constCoeff ts) else constCoeff ts\n"),
        "S4_integer_fourth_root": (
            "theorem no_integer_fourth_root (z : Int) : ¬ PrimitiveRoot intScalars 4 z := by\n",
            "theorem no_integer_fourth_root (z : Int) : PrimitiveRoot intScalars 4 z := by\n"),
        "S5_trivial_sum_one": (
            "    sumTo intScalars (freqChar intScalars neg_one_primitive 0).χ 2 = 2 := by\n",
            "    sumTo intScalars (freqChar intScalars neg_one_primitive 0).χ 2 = 1 := by\n"),
        "S6_normalized_swapped": (
            "    S.mul inv (sumTo S (freqChar S h k).χ N) = (if k = 0 then S.one else S.zero) := by\n",
            "    S.mul inv (sumTo S (freqChar S h k).χ N) = (if k = 0 then S.zero else S.one) := by\n"),
        "S7_trivial_iff_double_period": (
            "    (∀ x, (freqChar S h k).χ x = S.one) ↔ (N : Int) ∣ k := by\n",
            "    (∀ x, (freqChar S h k).χ x = S.one) ↔ (2 * N : Int) ∣ k := by\n"),
        "S8_no_integer_square_root": (
            "theorem no_integer_dyadic_root (m : Nat) (z : Int) : ¬ PrimitiveRoot intScalars (2 ^ (m + 2)) z :=\n",
            "theorem no_integer_dyadic_root (m : Nat) (z : Int) : ¬ PrimitiveRoot intScalars (2 ^ (m + 1)) z :=\n"),
        "S10_normalized_polynomial_is_one": (
            "    S.mul inv (sumTo S (polyAt S (hr.root n) ts) (2 ^ n)) = constCoeff S ts := by\n",
            "    S.mul inv (sumTo S (polyAt S (hr.root n) ts) (2 ^ n)) = S.one := by\n"),
        "S9_poly_sum_without_coefficient": (
            "    sumTo S (polyAt S h ts) N = S.mul (constCoeff S ts) (sumTo S (fun _ => S.one) N) := by\n",
            "    sumTo S (polyAt S h ts) N = sumTo S (fun _ => S.one) N := by\n"),
    },
    "DyadicDualThreads": {
        "T1_restriction_without_inclusion": (
            "    (k * (2 * m)) % order (n + 1) = 2 * (((k % order n) * m) % order n) := by\n",
            "    (k * (2 * m)) % order (n + 1) = (((k % order n) * m) % order n) := by\n"),
        "T2_third_wrong_lift": (
            "             else third n + 2 ^ n\n",
            "             else third n + 1\n"),
        "T3_third_is_integer": (
            "    ¬ ∃ m : Int, ∀ n : Nat, m % ((2 : Int) ^ n) = ((third n : Nat) : Int) := by\n",
            "    ∃ m : Int, ∀ n : Nat, m % ((2 : Int) ^ n) = ((third n : Nat) : Int) := by\n"),
        "T4_integer_thread_one_level_up": (
            "    (m % ((2 : Int) ^ (n + 1))) % ((2 : Int) ^ n) = m % ((2 : Int) ^ n) := by\n",
            "    (m % ((2 : Int) ^ (n + 1))) % ((2 : Int) ^ n) = m % ((2 : Int) ^ (n + 1)) := by\n"),
        "T5_prefix_past_the_level": (
            "    ∀ j, j ≤ n → T.t n % 2 ^ j = T.t j := by\n",
            "    ∀ j, j ≤ n + 1 → T.t n % 2 ^ j = T.t j := by\n"),
        "T6_third_is_an_integer_thread": (
            "theorem third_thread_not_integer (m : Int) : (intThread m).t ≠ thirdThread.t := by\n",
            "theorem third_thread_not_integer (m : Int) : (intThread m).t = thirdThread.t := by\n"),
        "T7_integer_thread_bound_too_small": (
            "    0 ≤ m % ((2 : Int) ^ n) ∧ m % ((2 : Int) ^ n) < (2 : Int) ^ n := by\n",
            "    0 ≤ m % ((2 : Int) ^ n) ∧ m % ((2 : Int) ^ n) < (2 : Int) ^ n - 1 := by\n"),
    },
    "CochainSymmetry": {
        "C1_presentation_without_law": (
            "  law : ∀ x, d1 (d0 x) = z2\n",
            "  law : ∀ x, d1 (d0 x) = d1 (d0 x)\n"),
        "C2_symmetry_without_commute1": (
            "  commute1 : ∀ x, C.d1 (p1 x) = p2 (C.d1 x)\n",
            "  commute1 : ∀ x, C.d1 (p1 x) = C.d1 (p1 x)\n"),
        "C5_kernel_without_fixed_zero": (
            "    (hP : P z = z) (commute : ∀ x, D (P x) = P (D x)) (x : V) (hx : D x = z) :\n",
            "    (hP : True) (commute : ∀ x, D (P x) = P (D x)) (x : V) (hx : D x = z) :\n"),
        "C3_triangle_not_a_complex": (
            "  d1 e := e.1 + e.2.1 - e.2.2\n",
            "  d1 e := e.1 + e.2.1 + e.2.2\n"),
        "C4_noncommuting_map_keeps_cocycle": (
            "    triangle.d1 ((fun e : Int × Int × Int => (e.1, e.2.1, 0)) (1, 2, 3)) ≠ triangle.z2 := by\n",
            "    triangle.d1 ((fun e : Int × Int × Int => (e.1, e.2.1, 0)) (1, 2, 3)) = triangle.z2 := by\n"),
    },
    "EnclosureAlgebra": {
        "E1_sub_wrong_ends": (
            "    l1 - h2 ≤ a - b ∧ a - b ≤ h1 - l2 :=\n",
            "    l1 - l2 ≤ a - b ∧ a - b ≤ h1 - h2 :=\n"),
        "E2_mul_without_sign": (
            "theorem mul_encloses_nonneg (l1 a h1 l2 b h2 : Int) (h0 : 0 ≤ l1) (h0' : 0 ≤ l2)\n",
            "theorem mul_encloses_nonneg (l1 a h1 l2 b h2 : Int) (h0 : True) (h0' : 0 ≤ l2)\n"),
        "E3_round_up_drops_neg": (
            "theorem round_up_ge (a s d : Int) (hd : 0 < d) : a * s ≤ -((-(a * s)) / d) * d := by\n",
            "theorem round_up_ge (a s d : Int) (hd : 0 < d) : a * s ≤ ((a * s) / d) * d := by\n"),
        "E4_trapezoid_wrong_error": (
            "theorem trapezoid_square_error (N : Nat) : 3 * trapScaled sq N = 2 * (N * N * N) + N := by\n",
            "theorem trapezoid_square_error (N : Nat) : 3 * trapScaled sq N = 2 * (N * N * N) + 2 * N := by\n"),
        "E5_neville_wrong_weights": (
            "    (h2 : A2 * g2 = f * A2 + c) : A2 * g2 - A1 * g1 = f * (A2 - A1) := by\n",
            "    (h2 : A2 * g2 = f * A2 + c) : A2 * g2 - A1 * g1 = f * (A2 + A1) := by\n"),
        "E6_wrong_power_returns_f": (
            "    L2 * G2 - L1 * G1 ≠ f * (L1 ^ 3 * L2 ^ 3) * (L2 - L1) := by\n",
            "    L2 * G2 - L1 * G1 = f * (L1 ^ 3 * L2 ^ 3) * (L2 - L1) := by\n"),
        "E7_wrong_power_without_c": (
            "theorem neville_wrong_power (f c L1 L2 G1 G2 : Int) (hc : c ≠ 0) (h1 : 0 < L1) (h12 : L1 < L2)\n",
            "theorem neville_wrong_power (f c L1 L2 G1 G2 : Int) (hc : True) (h1 : 0 < L1) (h12 : L1 < L2)\n"),
        "E8_understated_misses_by_more": (
            "    6 * trapScaled sq N - N > 4 * (N * N * N) := by\n",
            "    6 * trapScaled sq N - 2 * N > 4 * (N * N * N) := by\n"),
        "E9_understated_at_zero_panels": (
            "theorem understated_constant_misses (N : Nat) (h : 1 ≤ N) :\n",
            "theorem understated_constant_misses (N : Nat) (h : True) :\n"),
        "E10_trapezoid_interior_weight_one": (
            "def trapScaled (g : Nat → Nat) (N : Nat) : Nat := g 0 + g N + 2 * (partialSum g N - g 0)\n",
            "def trapScaled (g : Nat → Nat) (N : Nat) : Nat := g 0 + g N + (partialSum g N - g 0)\n"),
        "E11_carrier_too_tight": (
            "theorem carrier_encloses (v x b : Int) (h : x - v ≤ b ∧ v - x ≤ b) : v - b ≤ x ∧ x ≤ v + b :=\n",
            "theorem carrier_encloses (v x b : Int) (h : x - v ≤ b ∧ v - x ≤ b) : v - b + 1 ≤ x ∧ x ≤ v + b :=\n"),
        "E12_refinement_lower_end_min": (
            "    (h2' : l2 ≤ x ∧ x ≤ h2) : max l1 l2 ≤ x ∧ x ≤ min h1 h2 :=\n",
            "    (h2' : l2 ≤ x ∧ x ≤ h2) : min h1 h2 ≤ x ∧ x ≤ min h1 h2 :=\n"),
    },
}


# per-compile limit; each module compiles in a few seconds
TIMEOUT = 300
NAME_ONLY = ("Unknown identifier", "unknown identifier", "Invalid field", "Unknown constant")


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class FiniteToContinuumMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = dict(os.environ)
        cls.env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")

    def _compile(self, name, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / f"{name}Mutant.lean"
            path.write_text(text, encoding="utf-8")
            try:
                return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                      capture_output=True, text=True, encoding="utf-8",
                                      timeout=TIMEOUT)
            except subprocess.TimeoutExpired:
                return None
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    def test_originals_compile(self):
        for name in MUTATIONS:
            with self.subTest(module=name):
                result = self._compile(name, (DIR / f"{name}.lean").read_text(encoding="utf-8"))
                self.assertIsNotNone(result, f"{name}: compile exceeded {TIMEOUT} s")
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        jobs = []
        for name, muts in MUTATIONS.items():
            original = (DIR / f"{name}.lean").read_text(encoding="utf-8")
            for label, (old, new) in muts.items():
                self.assertEqual(original.count(old), 1, label)
                jobs.append((name, label, original.replace(old, new, 1)))
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(lambda j: (j[1], self._compile(j[0], j[2])), jobs))
        for label, result in results:
            with self.subTest(label=label):
                # a timeout is INCONCLUSIVE, never a kill: it fails the test
                self.assertIsNotNone(result, f"{label}: INCONCLUSIVE, compile exceeded {TIMEOUT} s")
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                out = result.stdout + result.stderr
                # a mutant killed only by name resolution says nothing about the statement
                self.assertFalse(any(m in out for m in NAME_ONLY), label + " fails only by name: " + out[:400])


if __name__ == "__main__":
    unittest.main()
