"""Statement mutations of RationalCircleSquares that must fail to compile.

Each mutation changes a theorem statement, a hypothesis or a fixture so that the statement
becomes false. A mutation that still compiles means the theorem did not carry the content it
claims. Gated like the other real-Lean mutation tests. Each copy is compiled with
`lake env lean`, so the module itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how its
falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False` with a
  counterexample; all refutations are appended to the unmutated module and must compile with
  no `sorry`. This shows the mutated statement is false, independently of why the mutated
  proof script stops.

To keep the run short, mutants are compiled in batches: one copy of the module carries
several mutations at once, cut at the first section header after the last one. Two mutants
share a batch only if they mutate different declarations and neither declaration mentions
the other by name, so an error inside a mutated declaration comes from its own mutation.
Each mutant is then checked on the first error inside its own declaration.
"""
from concurrent.futures import ThreadPoolExecutor
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/RationalCircleSquares.lean"
END = "end WitnessedDifference.RationalCircleSquares"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_torsion_drops_i": (
        "    Mu4 z := by\n  obtain ⟨w, c, hc, rfl⟩",
        "    z = gone ∨ z = gneg gone := by\n  obtain ⟨w, c, hc, rfl⟩",
        "circle_torsion", "refute"),
    "M2_torsion_drops_positive_exponent": (
        "theorem circle_torsion (z : GaussianRat) (n : Nat) (hn : 0 < n) (h : gpow z n = gone) :",
        "theorem circle_torsion (z : GaussianRat) (n : Nat) (h : gpow z n = gone) :",
        "circle_torsion", "refute"),
    "M3_exponent_two": (
        "    gpow z 4 = gone :=\n  mu4_pow_four",
        "    gpow z 2 = gone :=\n  mu4_pow_four",
        "torsion_exponent_four", "refute"),
    "M4_fourth_root_trivial": (
        "theorem cube_root_trivial (z : GaussianRat) (h : gpow z 3 = gone) : z = gone := by",
        "theorem cube_root_trivial (z : GaussianRat) (h : gpow z 4 = gone) : z = gone := by",
        "cube_root_trivial", "refute"),
    "M5_pythagorean_drops_positive_exponent": (
        "theorem pythagorean_infinite_order (n : Nat) (hn : 0 < n) :",
        "theorem pythagorean_infinite_order (n : Nat) :",
        "pythagorean_infinite_order", "refute"),
    "M6_mod_five_residue_wrong": (
        "    (zpow ⟨3, 4⟩ (k + 1)).re % 5 = 3 ∧ (zpow ⟨3, 4⟩ (k + 1)).im % 5 = 4 := by",
        "    (zpow ⟨3, 4⟩ (k + 1)).re % 5 = 2 ∧ (zpow ⟨3, 4⟩ (k + 1)).im % 5 = 4 := by",
        "pyth_pow_mod_five", "decide"),
    "M7_five_multiple_exponent_shifted": (
        "    zpow ⟨3, 4⟩ (k + 1) ≠ ⟨5 ^ (k + 1) * u.re, 5 ^ (k + 1) * u.im⟩ := by",
        "    zpow ⟨3, 4⟩ (k + 1) ≠ ⟨5 ^ k * u.re, 5 ^ k * u.im⟩ := by",
        "pyth_not_five_multiple", "refute"),
    "M8_descent_drops_nondivisibility": (
        "    (a b : Int) (h : (p : Int) ∣ a * a + b * b) (ha : ¬ (p : Int) ∣ a) :",
        "    (a b : Int) (h : (p : Int) ∣ a * a + b * b) :",
        "sum_two_squares_of_prime_dvd", "refute"),
    "M9_three_mod_four_dropped": (
        "    (h3 : p % 4 = 3) (a b : Int) (h : (p : Int) ∣ a * a + b * b) :\n"
        "    (p : Int) ∣ a ∧ (p : Int) ∣ b := by",
        "    (a b : Int) (h : (p : Int) ∣ a * a + b * b) :\n"
        "    (p : Int) ∣ a ∧ (p : Int) ∣ b := by",
        "prime_three_mod_four_dvd_sum_sq", "refute"),
    "M10_primality_dropped": (
        "theorem prime_three_mod_four_dvd_sum_sq {p : Nat} (hp : RationalUnitaryReachability.IsPrime p)\n"
        "    (h3 : p % 4 = 3)",
        "theorem prime_three_mod_four_dvd_sum_sq {p : Nat}\n"
        "    (h3 : p % 4 = 3)",
        "prime_three_mod_four_dvd_sum_sq", "refute"),
    "M11_valuation_drops_coprime_cofactor": (
        "    (hm : ¬ (p : Int) ∣ m) : j % 2 = 0 := by",
        "    : j % 2 = 0 := by",
        "sum_sq_valuation_even", "refute"),
    "M12_necessity_drops_positivity": (
        "theorem two_squares_necessity (r : Rat) (hr : 0 < r) (h : ∃ x y : Rat, x * x + y * y = r) :",
        "theorem two_squares_necessity (r : Rat) (h : ∃ x y : Rat, x * x + y * y = r) :",
        "two_squares_necessity", "refute"),
    "M13_odd_valuation_drops_parity": (
        "    (i j : Nat) (hij : (i + j) % 2 = 1) (s t : Int) (hs : ¬ (p : Int) ∣ s)",
        "    (i j : Nat) (s t : Int) (hs : ¬ (p : Int) ∣ s)",
        "odd_valuation_not_two_rational_squares", "refute"),
    "M14_seven_is_six": (
        "theorem seven_not_three_squares (a b c : Nat) : a * a + b * b + c * c ≠ 7 := by",
        "theorem seven_not_three_squares (a b c : Nat) : a * a + b * b + c * c ≠ 6 := by",
        "seven_not_three_squares", "refute"),
    "M15_four_square_table_entry_wrong": (
        "[(0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0), (2, 0, 0, 0), (2, 1, 0, 0),",
        "[(0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0), (2, 0, 0, 0), (2, 1, 1, 0),",
        "four_square_table_ok", "decide"),
    "M16_mod7_order_four": (
        "    pow7 (2, 2) 8 = (1, 0) ∧ ∀ k : Fin 8, 0 < k.val → pow7 (2, 2) k.val ≠ (1, 0) := by decide",
        "    pow7 (2, 2) 4 = (1, 0) ∧ ∀ k : Fin 8, 0 < k.val → pow7 (2, 2) k.val ≠ (1, 0) := by decide",
        "mod7_generator_order", "decide"),
    # key theorems
    "M17_iff_drops_positive_exponent": (
        "    (∃ n : Nat, 0 < n ∧ gpow z n = gone) ↔ Mu4 z :=",
        "    (∃ n : Nat, gpow z n = gone) ↔ Mu4 z :=",
        "circle_torsion_iff", "refute"),
    "M18_two_squares_wrong_sign": (
        "      (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) := by",
        "      (a * c - b * d) * (a * c - b * d) + (a * d - b * c) * (a * d - b * c) := by",
        "two_squares_mul", "refute"),
    "M19_four_squares_wrong_sign": (
        "      (a * h + b * g - c * f + d * e) * (a * h + b * g - c * f + d * e) := by",
        "      (a * h + b * g + c * f + d * e) * (a * h + b * g + c * f + d * e) := by",
        "four_squares_mul", "refute"),
    "M20_norm_additive": (
        "    GaussInt.norm (GaussInt.mul z w) = GaussInt.norm z * GaussInt.norm w := by",
        "    GaussInt.norm (GaussInt.mul z w) = GaussInt.norm z + GaussInt.norm w := by",
        "znorm_mul", "refute"),
    "M21_sum_two_squares_not_two_mod_four": (
        "theorem sum_two_sq_mod_four (x y : Int) : (x * x + y * y) % 4 ≠ 3 := by",
        "theorem sum_two_sq_mod_four (x y : Int) : (x * x + y * y) % 4 ≠ 2 := by",
        "sum_two_sq_mod_four", "refute"),
    "M22_prime_power_exponent_raised": (
        "      (p : Int) ^ (k + 1) ∣ a ∧ (p : Int) ^ (k + 1) ∣ b := by",
        "      (p : Int) ^ (k + 2) ∣ a ∧ (p : Int) ^ (k + 2) ∣ b := by",
        "prime_pow_dvd_sum_sq", "refute"),
    "M23_even_valuation_drops_nonzero": (
        "    (h3 : p % 4 = 3) (a b : Int) (h0 : a * a + b * b ≠ 0) :",
        "    (h3 : p % 4 = 3) (a b : Int) :",
        "sum_sq_even_prime_valuation", "refute"),
    "M24_norm_iff_drops_positivity": (
        "    (r : Rat) (hr : 0 < r) :\n    (∃ a : GaussianRat, gnorm a = r) ↔",
        "    (r : Rat) :\n    (∃ a : GaussianRat, gnorm a = r) ↔",
        "gaussian_norm_iff_prime_parity_of_sufficiency", "refute"),
    "M25_two_not_two_squares": (
        "theorem three_not_two_rational_squares : ¬ ∃ x y : Rat, x * x + y * y = 3 := by",
        "theorem three_not_two_rational_squares : ¬ ∃ x y : Rat, x * x + y * y = 2 := by",
        "three_not_two_rational_squares", "refute"),
    "M26_one_half_not_two_squares": (
        "theorem one_third_not_two_rational_squares : ¬ ∃ x y : Rat, (x * x + y * y) * 3 = 1 := by",
        "theorem one_third_not_two_rational_squares : ¬ ∃ x y : Rat, (x * x + y * y) * 2 = 1 := by",
        "one_third_not_two_rational_squares", "refute"),
    "M27_five_does_not_divide_five": (
        "    RationalUnitaryReachability.IsPrime 5 ∧ (5 : Int) ∣ 1 * 1 + 2 * 2 ∧ ¬ (5 : Int) ∣ 1 :=",
        "    RationalUnitaryReachability.IsPrime 5 ∧ (5 : Int) ∣ 1 * 1 + 2 * 2 ∧ ¬ (5 : Int) ∣ 5 :=",
        "three_mod_four_needed", "decide"),
    "M28_fifteen_divides_wrong_sum": (
        "      (15 : Int) ∣ 6 * 6 + 12 * 12 ∧ ¬ (15 : Int) ∣ 6 := by",
        "      (15 : Int) ∣ 6 * 6 + 12 * 13 ∧ ¬ (15 : Int) ∣ 6 := by",
        "primality_needed", "decide"),
    "M29_norm_parity_one_false": (
        "theorem norm_parity_zero_false : ¬ RationalUnitaryReachability.RationalNormParity 0 := by",
        "theorem norm_parity_zero_false : ¬ RationalUnitaryReachability.RationalNormParity 1 := by",
        "norm_parity_zero_false", "refute"),
    "M30_one_not_norm_parity": (
        "theorem three_not_norm_parity : ¬ RationalUnitaryReachability.RationalNormParity (Q.ofInt 3) :=",
        "theorem three_not_norm_parity : ¬ RationalUnitaryReachability.RationalNormParity (Q.ofInt 1) :=",
        "three_not_norm_parity", "refute"),
    "M31_three_squares_below_150": (
        "    ∃ a b c d : Nat, a * a + b * b + c * c + d * d = n :=",
        "    ∃ a b c : Nat, a * a + b * b + c * c = n :=",
        "four_squares_below_150", "refute"),
    "M32_mod7_seven_powers": (
        "    ∀ x y : Fin 7, x * x + y * y = 1 ↔ ∃ k : Fin 8, pow7 (2, 2) k.val = (x, y) := by decide",
        "    ∀ x y : Fin 7, x * x + y * y = 1 ↔ ∃ k : Fin 7, pow7 (2, 2) k.val = (x, y) := by decide",
        "mod7_circle_powers", "decide"),
    "M33_mod7_count_four": (
        "      = 8 := by decide",
        "      = 4 := by decide",
        "mod7_circle_count", "decide"),
    "M34_congruence_drops_successor": (
        "    gpow RationalUnitaryReachability.pythagoreanPhase (k + 1) ≠ gone := by",
        "    gpow RationalUnitaryReachability.pythagoreanPhase k ≠ gone := by",
        "pythagorean_infinite_order_by_congruence", "refute"),
    # hypothesis deletions
    "D1_exponent_four_drops_positive_exponent": (
        "theorem torsion_exponent_four (z : GaussianRat) (n : Nat) (hn : 0 < n) (h : gpow z n = gone) :",
        "theorem torsion_exponent_four (z : GaussianRat) (n : Nat) (h : gpow z n = gone) :",
        "torsion_exponent_four", "refute"),
    "D2_torsion_drops_power_equation": (
        "theorem circle_torsion (z : GaussianRat) (n : Nat) (hn : 0 < n) (h : gpow z n = gone) :\n    Mu4 z := by",
        "theorem circle_torsion (z : GaussianRat) (n : Nat) (hn : 0 < n) :\n    Mu4 z := by",
        "circle_torsion", "refute"),
    "D3_cube_root_drops_equation": (
        "theorem cube_root_trivial (z : GaussianRat) (h : gpow z 3 = gone) : z = gone := by",
        "theorem cube_root_trivial (z : GaussianRat) : z = gone := by",
        "cube_root_trivial", "refute"),
    "D4_descent_drops_primality": (
        "theorem sum_two_squares_of_prime_dvd {p : Nat} (hp : RationalUnitaryReachability.IsPrime p)\n    (a b : Int)",
        "theorem sum_two_squares_of_prime_dvd {p : Nat}\n    (a b : Int)",
        "sum_two_squares_of_prime_dvd", "refute"),
    "D5_divisibility_drops_hypothesis": (
        "    (h3 : p % 4 = 3) (a b : Int) (h : (p : Int) ∣ a * a + b * b) :\n"
        "    (p : Int) ∣ a ∧ (p : Int) ∣ b := by",
        "    (h3 : p % 4 = 3) (a b : Int) :\n"
        "    (p : Int) ∣ a ∧ (p : Int) ∣ b := by",
        "prime_three_mod_four_dvd_sum_sq", "refute"),
    "D6_divisors_drop_positivity": (
        "    ∀ d : Int, 0 < d → d ∣ (p : Int) → d = 1 ∨ d = (p : Int) := by",
        "    ∀ d : Int, d ∣ (p : Int) → d = 1 ∨ d = (p : Int) := by",
        "int_divisors_of_isPrime", "refute"),
    "D7_prime_power_drops_three_mod_four": (
        "theorem prime_pow_dvd_sum_sq {p : Nat} (hp : RationalUnitaryReachability.IsPrime p)\n"
        "    (h3 : p % 4 = 3) (k : Nat) :",
        "theorem prime_pow_dvd_sum_sq {p : Nat} (hp : RationalUnitaryReachability.IsPrime p)\n"
        "    (k : Nat) :",
        "prime_pow_dvd_sum_sq", "refute"),
    "D8_valuation_drops_three_mod_four": (
        "    (h3 : p % 4 = 3) (a b m : Int) (j : Nat) (h : a * a + b * b = (p : Int) ^ j * m)",
        "    (a b m : Int) (j : Nat) (h : a * a + b * b = (p : Int) ^ j * m)",
        "sum_sq_valuation_even", "refute"),
    "D9_split_drops_positive_n": (
        "theorem exists_pow_mul_not_dvd (p : Nat) (hp : 2 ≤ p) (n : Nat) (hn : 0 < n) :",
        "theorem exists_pow_mul_not_dvd (p : Nat) (hp : 2 ≤ p) (n : Nat) :",
        "exists_pow_mul_not_dvd", "refute"),
    "D10_split_drops_base_bound": (
        "theorem exists_pow_mul_not_dvd (p : Nat) (hp : 2 ≤ p) (n : Nat) (hn : 0 < n) :",
        "theorem exists_pow_mul_not_dvd (p : Nat) (n : Nat) (hn : 0 < n) :",
        "exists_pow_mul_not_dvd", "refute"),
    "D11_even_valuation_drops_primality": (
        "theorem sum_sq_even_prime_valuation {p : Nat} (hp : RationalUnitaryReachability.IsPrime p)\n"
        "    (h3 : p % 4 = 3) (a b : Int) (h0",
        "theorem sum_sq_even_prime_valuation {p : Nat}\n"
        "    (h3 : p % 4 = 3) (a b : Int) (h0",
        "sum_sq_even_prime_valuation", "refute"),
    "D12_euclid_drops_primality": (
        "theorem prime_dvd_mul {p : Nat} (hp : RationalUnitaryReachability.IsPrime p) {x y : Int}",
        "theorem prime_dvd_mul {p : Nat} {x y : Int}",
        "prime_dvd_mul", "refute"),
    "D13_odd_valuation_drops_cofactor_t": (
        "(s t : Int) (hs : ¬ (p : Int) ∣ s)\n    (ht : ¬ (p : Int) ∣ t) :",
        "(s t : Int) (hs : ¬ (p : Int) ∣ s) :",
        "odd_valuation_not_two_rational_squares", "refute"),
    "D14_odd_valuation_drops_cofactor_s": (
        "(s t : Int) (hs : ¬ (p : Int) ∣ s)\n    (ht : ¬ (p : Int) ∣ t) :",
        "(s t : Int)\n    (ht : ¬ (p : Int) ∣ t) :",
        "odd_valuation_not_two_rational_squares", "refute"),
    "D15_odd_valuation_drops_primality": (
        "theorem odd_valuation_not_two_rational_squares {p : Nat}\n"
        "    (hp : RationalUnitaryReachability.IsPrime p) (h3 : p % 4 = 3)",
        "theorem odd_valuation_not_two_rational_squares {p : Nat}\n"
        "    (h3 : p % 4 = 3)",
        "odd_valuation_not_two_rational_squares", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M1_torsion_drops_i": """
example (H : ∀ (z : GaussianRat) (n : Nat), 0 < n → gpow z n = gone →
    z = gone ∨ z = gneg gone) : False := by
  rcases H gi 4 (by decide) (by decide) with h | h <;> exact absurd h (by decide)
""",
    "M2_torsion_drops_positive_exponent": """
example (H : ∀ (z : GaussianRat) (n : Nat), gpow z n = gone → Mu4 z) : False := by
  rcases H RationalUnitaryReachability.pythagoreanPhase 0 rfl with h | h | h | h <;>
    exact absurd h (by decide)
""",
    "M3_exponent_two": """
example (H : ∀ (z : GaussianRat) (n : Nat), 0 < n → gpow z n = gone → gpow z 2 = gone) :
    False := absurd (H gi 4 (by decide) (by decide)) (by decide)
""",
    "M4_fourth_root_trivial": """
example (H : ∀ z : GaussianRat, gpow z 4 = gone → z = gone) : False :=
  absurd (H gi (by decide)) (by decide)
""",
    "M5_pythagorean_drops_positive_exponent": """
example (H : ∀ n : Nat, gpow RationalUnitaryReachability.pythagoreanPhase n ≠ gone) : False :=
  H 0 rfl
""",
    "M7_five_multiple_exponent_shifted": """
example (H : ∀ (k : Nat) (u : GaussInt), zpow ⟨3, 4⟩ (k + 1) ≠ ⟨5 ^ k * u.re, 5 ^ k * u.im⟩) :
    False := H 0 ⟨3, 4⟩ (by decide)
""",
    "M8_descent_drops_nondivisibility": """
example (H : ∀ {p : Nat}, RationalUnitaryReachability.IsPrime p → ∀ a b : Int,
    (p : Int) ∣ a * a + b * b → ∃ X Y : Int, X * X + Y * Y = p) : False := by
  obtain ⟨X, Y, h⟩ := H isPrime_three 3 0 (by decide)
  have := sum_two_sq_mod_four X Y
  rw [h] at this
  exact this (by decide)
""",
    "M9_three_mod_four_dropped": """
example (H : ∀ {p : Nat}, RationalUnitaryReachability.IsPrime p → ∀ a b : Int,
    (p : Int) ∣ a * a + b * b → (p : Int) ∣ a ∧ (p : Int) ∣ b) : False :=
  absurd (H isPrime_five 1 2 (by decide)).1 (by decide)
""",
    "M10_primality_dropped": """
example (H : ∀ {p : Nat}, p % 4 = 3 → ∀ a b : Int,
    (p : Int) ∣ a * a + b * b → (p : Int) ∣ a ∧ (p : Int) ∣ b) : False :=
  absurd (H (p := 15) (by decide) 6 12 (by decide)).1 (by decide)
""",
    "M11_valuation_drops_coprime_cofactor": """
example (H : ∀ {p : Nat}, RationalUnitaryReachability.IsPrime p → p % 4 = 3 →
    ∀ (a b m : Int) (j : Nat), a * a + b * b = (p : Int) ^ j * m → j % 2 = 0) : False :=
  absurd (H isPrime_three (by decide) 3 0 3 1 (by decide)) (by decide)
""",
    "M12_necessity_drops_positivity": """
example (H : ∀ r : Rat, (∃ x y : Rat, x * x + y * y = r) →
    RationalUnitaryReachability.RationalNormParity r) : False :=
  norm_parity_zero_false (H 0 ⟨0, 0, by decide⟩)
""",
    "M13_odd_valuation_drops_parity": """
example (H : ∀ {p : Nat}, RationalUnitaryReachability.IsPrime p → p % 4 = 3 →
    ∀ (i j : Nat) (s t : Int), ¬ (p : Int) ∣ s → ¬ (p : Int) ∣ t →
    ¬ ∃ x y : Rat, (x * x + y * y) * Q.ofInt ((p : Int) ^ j * t) = Q.ofInt ((p : Int) ^ i * s)) :
    False :=
  H isPrime_three (by decide) 0 0 1 1 (by decide) (by decide) ⟨1, 0, by decide⟩
""",
    "M14_seven_is_six": """
example (H : ∀ a b c : Nat, a * a + b * b + c * c ≠ 6) : False := H 2 1 1 rfl
""",
    "M17_iff_drops_positive_exponent": """
example (H : ∀ z : GaussianRat, (∃ n : Nat, gpow z n = gone) ↔ Mu4 z) : False := by
  rcases (H RationalUnitaryReachability.pythagoreanPhase).mp ⟨0, rfl⟩ with h | h | h | h <;>
    exact absurd h (by decide)
""",
    "M18_two_squares_wrong_sign": """
example (H : ∀ a b c d : Int, (a * a + b * b) * (c * c + d * d) =
    (a * c - b * d) * (a * c - b * d) + (a * d - b * c) * (a * d - b * c)) : False :=
  absurd (H 1 1 1 1) (by decide)
""",
    "M19_four_squares_wrong_sign": """
example (H : ∀ a b c d e f g h : Int,
    (a * a + b * b + c * c + d * d) * (e * e + f * f + g * g + h * h) =
      (a * e - b * f - c * g - d * h) * (a * e - b * f - c * g - d * h) +
      (a * f + b * e + c * h - d * g) * (a * f + b * e + c * h - d * g) +
      (a * g - b * h + c * e + d * f) * (a * g - b * h + c * e + d * f) +
      (a * h + b * g + c * f + d * e) * (a * h + b * g + c * f + d * e)) : False :=
  absurd (H 1 1 1 1 1 1 1 1) (by decide)
""",
    "M20_norm_additive": """
example (H : ∀ z w : GaussInt,
    GaussInt.norm (GaussInt.mul z w) = GaussInt.norm z + GaussInt.norm w) : False :=
  absurd (H zOne zOne) (by decide)
""",
    "M21_sum_two_squares_not_two_mod_four": """
example (H : ∀ x y : Int, (x * x + y * y) % 4 ≠ 2) : False := H 1 1 (by decide)
""",
    "M22_prime_power_exponent_raised": """
example (H : ∀ {p : Nat}, RationalUnitaryReachability.IsPrime p → p % 4 = 3 → ∀ (k : Nat),
    ∀ a b : Int, (p : Int) ^ (2 * k + 1) ∣ a * a + b * b →
      (p : Int) ^ (k + 2) ∣ a ∧ (p : Int) ^ (k + 2) ∣ b) : False :=
  absurd (H isPrime_three (by decide) 0 3 0 (by decide)).1 (by decide)
""",
    "M23_even_valuation_drops_nonzero": """
example (H : ∀ {p : Nat}, RationalUnitaryReachability.IsPrime p → p % 4 = 3 → ∀ a b : Int,
    RationalUnitaryReachability.EvenPrimeValuation p (a * a + b * b).natAbs) : False := by
  obtain ⟨k, _, hk⟩ := H isPrime_three (by decide) 0 0
  exact hk (Nat.dvd_zero _)
""",
    "M24_norm_iff_drops_positivity": """
-- Relative to the sufficiency premise (true, by Fermat's theorem, and not carried): any proof
-- of the premise turns the mutated statement into False at r = 0.
example (S : ∀ r : Rat, 0 < r →
      RationalUnitaryReachability.RationalNormParity r → ∃ x y : Rat, x * x + y * y = r)
    (H : (∀ r : Rat, 0 < r →
      RationalUnitaryReachability.RationalNormParity r → ∃ x y : Rat, x * x + y * y = r) →
      ∀ r : Rat, (∃ a : GaussianRat, gnorm a = r) ↔ RationalUnitaryReachability.RationalNormParity r) :
    False :=
  norm_parity_zero_false ((H S 0).mp ⟨⟨0, 0⟩, by decide⟩)
""",
    "M25_two_not_two_squares": """
example (H : ¬ ∃ x y : Rat, x * x + y * y = 2) : False := H ⟨1, 1, by decide⟩
""",
    "M26_one_half_not_two_squares": """
example (H : ¬ ∃ x y : Rat, (x * x + y * y) * 2 = 1) : False :=
  H ⟨Q.mk ⟨1, 2, by decide⟩, Q.mk ⟨1, 2, by decide⟩, by decide⟩
""",
    "M29_norm_parity_one_false": """
example (H : ¬ RationalUnitaryReachability.RationalNormParity 1) : False :=
  H ⟨⟨1, 1, by decide⟩, rfl, fun p hp _ => by
    have h1 : RationalUnitaryReachability.EvenPrimeValuation p 1 :=
      ⟨0, Nat.one_dvd _, fun h => by
        have h2 := Nat.le_of_dvd (by decide) h
        have h3 := hp.1
        simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_one] at h2
        omega⟩
    exact ⟨h1, h1⟩⟩
""",
    "M30_one_not_norm_parity": """
example (H : ¬ RationalUnitaryReachability.RationalNormParity (Q.ofInt 1)) : False :=
  H ⟨⟨1, 1, by decide⟩, rfl, fun p hp _ => by
    have h1 : RationalUnitaryReachability.EvenPrimeValuation p 1 :=
      ⟨0, Nat.one_dvd _, fun h => by
        have h2 := Nat.le_of_dvd (by decide) h
        have h3 := hp.1
        simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_one] at h2
        omega⟩
    exact ⟨h1, h1⟩⟩
""",
    "M31_three_squares_below_150": """
example (H : ∀ n : Nat, n < 150 → ∃ a b c : Nat, a * a + b * b + c * c = n) : False := by
  obtain ⟨a, b, c, h⟩ := H 7 (by decide)
  exact seven_not_three_squares a b c h
""",
    "M34_congruence_drops_successor": """
example (H : ∀ k : Nat, gpow RationalUnitaryReachability.pythagoreanPhase k ≠ gone) : False :=
  H 0 rfl
""",
    "D1_exponent_four_drops_positive_exponent": """
example (H : ∀ (z : GaussianRat) (n : Nat), gpow z n = gone → gpow z 4 = gone) : False :=
  absurd (H RationalUnitaryReachability.pythagoreanPhase 0 rfl) (by decide)
""",
    "D2_torsion_drops_power_equation": """
example (H : ∀ (z : GaussianRat) (n : Nat), 0 < n → Mu4 z) : False := by
  rcases H RationalUnitaryReachability.pythagoreanPhase 1 (by decide) with h | h | h | h <;>
    exact absurd h (by decide)
""",
    "D3_cube_root_drops_equation": """
example (H : ∀ z : GaussianRat, z = gone) : False := absurd (H gi) (by decide)
""",
    "D4_descent_drops_primality": """
example (H : ∀ {p : Nat}, ∀ a b : Int, (p : Int) ∣ a * a + b * b → ¬ (p : Int) ∣ a →
    ∃ X Y : Int, X * X + Y * Y = p) : False := by
  obtain ⟨X, Y, h⟩ := H (p := 6) 3 3 (by decide) (by decide)
  have b : ∀ x : Int, x * x ≤ 6 → -2 ≤ x ∧ x ≤ 2 := fun x hx =>
    int_sq_le_four (by
      if h1 : x ≤ 2 then
        if h2 : -2 ≤ x then
          have : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
        else
          have : 3 * 3 ≤ (-x) * (-x) := Int.mul_le_mul (by omega) (by omega) (by decide) (by omega)
          have e : (-x) * (-x) = x * x := by int_ring
          omega
      else
        have : 3 * 3 ≤ x * x := Int.mul_le_mul (by omega) (by omega) (by decide) (by omega)
        omega)
  have hX := b X (by have := int_sq_nonneg Y; omega)
  have hY := b Y (by have := int_sq_nonneg X; omega)
  have hXc : X = -2 ∨ X = -1 ∨ X = 0 ∨ X = 1 ∨ X = 2 := by omega
  have hYc : Y = -2 ∨ Y = -1 ∨ Y = 0 ∨ Y = 1 ∨ Y = 2 := by omega
  rcases hXc with rfl | rfl | rfl | rfl | rfl <;> rcases hYc with rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide
""",
    "D5_divisibility_drops_hypothesis": """
example (H : ∀ {p : Nat}, RationalUnitaryReachability.IsPrime p → p % 4 = 3 → ∀ a b : Int,
    (p : Int) ∣ a ∧ (p : Int) ∣ b) : False :=
  absurd (H isPrime_three (by decide) 1 0).1 (by decide)
""",
    "D6_divisors_drop_positivity": """
example (H : ∀ {p : Nat}, RationalUnitaryReachability.IsPrime p → ∀ d : Int,
    d ∣ (p : Int) → d = 1 ∨ d = (p : Int)) : False := by
  rcases H isPrime_three (-1) (by decide) with h | h <;> exact absurd h (by decide)
""",
    "D7_prime_power_drops_three_mod_four": """
example (H : ∀ {p : Nat}, RationalUnitaryReachability.IsPrime p → ∀ (k : Nat),
    ∀ a b : Int, (p : Int) ^ (2 * k + 1) ∣ a * a + b * b →
      (p : Int) ^ (k + 1) ∣ a ∧ (p : Int) ^ (k + 1) ∣ b) : False :=
  absurd (H isPrime_five 0 1 2 (by decide)).1 (by decide)
""",
    "D8_valuation_drops_three_mod_four": """
example (H : ∀ {p : Nat}, RationalUnitaryReachability.IsPrime p →
    ∀ (a b m : Int) (j : Nat), a * a + b * b = (p : Int) ^ j * m → ¬ (p : Int) ∣ m →
      j % 2 = 0) : False :=
  absurd (H isPrime_five 1 2 1 1 (by decide) (by decide)) (by decide)
""",
    "D9_split_drops_positive_n": """
example (H : ∀ p : Nat, 2 ≤ p → ∀ n : Nat, ∃ j m : Nat, n = p ^ j * m ∧ ¬ p ∣ m) : False := by
  obtain ⟨j, m, h1, h2⟩ := H 2 (by decide) 0
  have : m = 0 := by
    rcases Nat.mul_eq_zero.mp h1.symm with h | h
    · exact absurd h (Nat.ne_of_gt (Nat.pow_pos (by decide)))
    · exact h
  exact h2 (this ▸ Nat.dvd_zero 2)
""",
    "D10_split_drops_base_bound": """
example (H : ∀ p : Nat, ∀ n : Nat, 0 < n → ∃ j m : Nat, n = p ^ j * m ∧ ¬ p ∣ m) : False := by
  obtain ⟨_, m, _, h⟩ := H 1 1 (by decide)
  exact h (Nat.one_dvd m)
""",
    "D11_even_valuation_drops_primality": """
example (H : ∀ {p : Nat}, p % 4 = 3 → ∀ a b : Int, a * a + b * b ≠ 0 →
    RationalUnitaryReachability.EvenPrimeValuation p (a * a + b * b).natAbs) : False := by
  obtain ⟨k, hk1, hk2⟩ := H (p := 15) (by decide) 6 12 (by decide)
  have h180 : (6 * 6 + 12 * 12 : Int).natAbs = 180 := by decide
  rw [h180] at hk1 hk2
  have hk : k < 2 := by
    if h : 2 ≤ k then
      have := Nat.le_of_dvd (by decide)
        (Nat.dvd_trans (Nat.pow_dvd_pow 15 (by omega : 4 ≤ 2 * k)) hk1)
      have h4 : 15 ^ 4 = 50625 := by decide
      omega
    else omega
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · exact hk2 (by decide)
  · exact absurd hk1 (by decide)
""",
    "D12_euclid_drops_primality": """
example (H : ∀ {p : Nat} {x y : Int}, (p : Int) ∣ x * y → (p : Int) ∣ x ∨ (p : Int) ∣ y) :
    False := by
  rcases H (p := 4) (x := 2) (y := 2) (by decide) with h | h <;> exact absurd h (by decide)
""",
    "D13_odd_valuation_drops_cofactor_t": """
example (H : ∀ {p : Nat}, RationalUnitaryReachability.IsPrime p → p % 4 = 3 →
    ∀ (i j : Nat), (i + j) % 2 = 1 → ∀ (s t : Int), ¬ (p : Int) ∣ s →
    ¬ ∃ x y : Rat, (x * x + y * y) * Q.ofInt ((p : Int) ^ j * t) = Q.ofInt ((p : Int) ^ i * s)) :
    False :=
  H isPrime_three (by decide) 1 0 (by decide) 1 3 (by decide) ⟨1, 0, by decide⟩
""",
    "D14_odd_valuation_drops_cofactor_s": """
example (H : ∀ {p : Nat}, RationalUnitaryReachability.IsPrime p → p % 4 = 3 →
    ∀ (i j : Nat), (i + j) % 2 = 1 → ∀ (s t : Int), ¬ (p : Int) ∣ t →
    ¬ ∃ x y : Rat, (x * x + y * y) * Q.ofInt ((p : Int) ^ j * t) = Q.ofInt ((p : Int) ^ i * s)) :
    False :=
  H isPrime_three (by decide) 1 0 (by decide) 3 1 (by decide) ⟨3, 0, by decide⟩
""",
    "D15_odd_valuation_drops_primality": """
example (H : ∀ {p : Nat}, p % 4 = 3 →
    ∀ (i j : Nat), (i + j) % 2 = 1 → ∀ (s t : Int), ¬ (p : Int) ∣ s → ¬ (p : Int) ∣ t →
    ¬ ∃ x y : Rat, (x * x + y * y) * Q.ofInt ((p : Int) ^ j * t) = Q.ofInt ((p : Int) ^ i * s)) :
    False :=
  H (p := 15) (by decide) 1 0 (by decide) 3 1 (by decide) (by decide) ⟨6, 3, by decide⟩
""",
}

DECL_START = re.compile(r"^(?:private )?(?:theorem|def|abbrev|example|instance|structure)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")
SECTION = re.compile(r"^/-! ## ", re.M)


def declaration_at(text, line_no):
    """Name of the declaration that contains 1-based line `line_no`."""
    lines = text.splitlines()
    for i in range(min(line_no, len(lines)) - 1, -1, -1):
        m = DECL_START.match(lines[i])
        if m:
            return m.group(1)
    return None


def errors(output):
    """(line, text) of every error, in order."""
    out = []
    for line in output.splitlines():
        m = ERROR_LINE.search(line)
        if m:
            out.append((int(m.group(1)), line))
    return out


def declaration_text(text, name):
    """The source of declaration `name`, up to the next declaration."""
    lines = text.splitlines()
    starts = [i for i, l in enumerate(lines) if DECL_START.match(l)]
    for k, i in enumerate(starts):
        if DECL_START.match(lines[i]).group(1) == name:
            j = starts[k + 1] if k + 1 < len(starts) else len(lines)
            return "\n".join(lines[i:j])
    raise KeyError(name)


def mutation_batches(original):
    """Greedy batches of mutants with distinct, mutually independent declarations."""
    decls = {}
    for label, (old, _new, decl, _kind) in MUTATIONS.items():
        line_no = original[:original.index(old)].count("\n") + 1
        # the mutated declaration, and the one where the error must land (a fixture
        # mutation lands in the theorem that checks the fixture)
        decls[label] = {declaration_at(original, line_no), decl}

    def word(n):
        return re.compile(r"(?<![\w.])" + re.escape(n) + r"(?![\w])")

    def conflict(a, b):
        if decls[a] & decls[b]:
            return True
        return any(word(x).search(declaration_text(original, y)) is not None
                   for x in decls[a] for y in decls[b]) or \
            any(word(y).search(declaration_text(original, x)) is not None
                for x in decls[a] for y in decls[b])

    batches = []
    for label in MUTATIONS:
        for batch in batches:
            if not any(conflict(label, other) for other in batch):
                batch.append(label)
                break
        else:
            batches.append([label])
    return batches


def cut_after(text, pos):
    """The module cut at the first section header after position `pos`."""
    m = SECTION.search(text, pos)
    if m is None:
        return text
    return text[:m.start()] + END + "\n"


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class RationalCircleSquaresMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_every_refute_mutation_has_a_refutation(self):
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)
        self.assertGreaterEqual(len(MUTATIONS), 6)

    def test_refutations_compile(self):
        """The unmutated module compiles, and so does every refutation appended to it."""
        self.assertEqual(self.original.count(END), 1)
        block = "\n".join(REFUTATIONS.values())
        result = self._compile(self.original.replace(END, block + "\n" + END, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        batches = mutation_batches(self.original)
        covered = sorted(label for batch in batches for label in batch)
        self.assertEqual(covered, sorted(MUTATIONS))
        texts = []
        for batch in batches:
            mutated, last = self.original, 0
            for label in batch:
                old, new, _decl, _kind = MUTATIONS[label]
                self.assertEqual(mutated.count(old), 1, label)
                pos = mutated.index(old)
                mutated = mutated.replace(old, new, 1)
                last = max(last, pos + len(new))
            texts.append(cut_after(mutated, last))
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(self._compile, texts))
        for batch, text, result in zip(batches, texts, results):
            output = result.stdout + result.stderr
            first = {}
            for line_no, line in errors(output):
                first.setdefault(declaration_at(text, line_no), line)
            for label in batch:
                _old, _new, decl, kind = MUTATIONS[label]
                with self.subTest(label=label):
                    self.assertNotEqual(result.returncode, 0, label + " still compiles")
                    self.assertIn(decl, first, label + " has no error in " + decl)
                    if kind == "decide":
                        self.assertIn("`decide` proved that the proposition", first[decl], label)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "RationalCircleSquaresMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900, capture_output=True, text=True,
                                  encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
