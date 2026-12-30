import Mathlib

namespace Maass.HardSubspace₂.SeparatingFlags₂

theorem descent {d : ℕ → ℝ} {a : ℝ} {i N : ℕ} (p : 0 ≤ a) (q : ∀ i, 0 ≤ d i) (o : i ≤ N)
    (h : ∀ i < N, d (i + 1) ^ 2 ≤ d i ^ 2 + (d i + 2 * ((i + 1) * a)) ^ 2) : d N / √2 ^ N ≤ (d i + (8 * i + 30) * a) / √2 ^ i := by
  induction o using Nat.decreasingInduction with
  | self => gcongr; exact le_add_of_nonneg_right (by positivity)
  | of_succ i o k =>
    have := q i
    have b : d (i + 1) ≤ √2 * (d i + 2 * ((i + 1) * a)) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      grw [h i o, mul_pow, Real.sq_sqrt zero_le_two, two_mul (_ ^ 2)]; gcongr; exact le_add_of_nonneg_right (by positivity)
    have c : 1.4 * ((6 * i + 28) * a) ≤ √2 * ((6 * i + 28) * a) := by gcongr; exact Real.le_sqrt_of_sq_le (by norm_num)
    grw [k, pow_succ', ← div_div]; gcongr ?_ / _
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith [mul_nonneg i.cast_nonneg p]

end Maass.HardSubspace₂.SeparatingFlags₂
