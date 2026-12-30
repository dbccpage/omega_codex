import Gln.GaussianModel.Foundations.Sites.Binomial
import Mathlib.RingTheory.Polynomial.Bernstein

namespace RankTwoForms.Hybrid.Smoothing
open GaussianFoundations Finset

theorem sum_variance (p : ℝ) (d : ℕ) : ∑ i ∈ range (d + 1), (d * p - i) ^ 2 * (binTail p d i - binTail p d (i + 1)) = d * p * (1 - p) := by
  simpa [Polynomial.eval_finsetSum, bernsteinPolynomial, binTail_sub] using congrArg (·.eval p) (bernsteinPolynomial.variance ℝ d)

theorem exists_level {p r D : ℝ} {d : ℕ} {f : ℕ → ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (big : 8 ≤ r) (e : d * (1 - p) = r ^ 2) (f0 : ∀ i, 0 ≤ f i) (pos : 0 < D)
    (sum : ∑ i ∈ range (d + 1), f i ≤ D) : ∃ i ≤ d, letI c := (d - i) * (binTail p d i - binTail p d (i + 1))
      binTail p d (i + 1) ≤ 7 / 8 ∧ r ≤ 160 * c ∧ f i * r ^ 2 ≤ 16 * D * c := by
  have r0 : 0 < r := by linarith
  have var := sum_variance p d
  have b0 (i : ℕ) := sub_nonneg.2 (binTail_antitone p0 p1 d (i.le_add_right 1))
  have low (n) : ∑ i ∈ range n, (if 7 / 8 < binTail p d (i + 1) then binTail p d i - binTail p d (i + 1) else 0) ≤ min (1 / 8) (1 - binTail p d n) := by
    induction n with
    | zero => simp
    | succ n h => rw [le_min_iff] at h ⊢; rw [sum_range_succ]; split_ifs <;> constructor <;> linarith [b0 n]
  have window (n) : ∑ i ∈ range n, (if |d * p - i| ≤ 4 * r then 1 else 0) ≤ min (8 * r + 1) (max (n - (d * p - 4 * r)) 0) := by
    induction n with
    | zero => simp; linarith
    | succ n h => rw [sum_range_succ]; push_cast; grind
  have total : ∑ i ∈ range (d + 1), (binTail p d i - binTail p d (i + 1)) = 1 := by simp [sum_range_sub' (binTail p d), binTail_eq_zero, -sum_sub_distrib]
  obtain ⟨i, m, h⟩ : ∃ i ∈ range (d + 1), letI b := binTail p d i - binTail p d (i + 1)
      (if 7 / 8 < binTail p d (i + 1) then b else 0) + (d * p - i) ^ 2 * b / (4 * r) ^ 2 + f i / (8 * D) + (if |d * p - i| ≤ 4 * r then 1 else 0) / (80 * r) < b := by
    refine exists_lt_of_sum_lt ?_
    simp only [sum_add_distrib, ← sum_div, var, total]
    calc _ ≤ (1 / 8 + 1 / 16 + 1 / 8 + 1 / 8 : ℝ) := by
          gcongr ?_ + ?_ + ?_ + ?_ <;> try rw [div_le_iff₀ (by positivity)]
          exacts [(le_min_iff.1 (low _)).1, by nlinarith, by linarith, by linarith [(le_min_iff.1 (window (d + 1))).1]]
      _ < _ := by norm_num
  refine ⟨i, by grind, ?_⟩
  replace b0 := b0 i
  generalize binTail p d i - binTail p d (i + 1) = b at h b0
  have a₁ : 0 ≤ if 7 / 8 < binTail p d (i + 1) then b else 0 := by positivity
  have a₂ : 0 ≤ (d * p - i) ^ 2 * b / (4 * r) ^ 2 := by positivity
  have a₃ : 0 ≤ f i / (8 * D) := div_nonneg (f0 i) (by positivity)
  have a₄ : 0 ≤ (if |d * p - i| ≤ 4 * r then 1 else 0) / (80 * r) := by positivity
  have near : |d * p - i| ≤ 4 * r := abs_le_of_sq_le_sq (lt_of_mul_lt_mul_right ((div_lt_iff₀' (by positivity)).1 (by linarith)) b0).le (by positivity)
  rw [ite_eq_left near] at h a₄
  have half : r ^ 2 / 2 * b ≤ (d - i) * b := by gcongr; nlinarith [(abs_le.1 near).1]
  have x : 1 ≤ b * (80 * r) := (div_le_iff₀ (by positivity)).1 (by linarith)
  have y : f i ≤ b * (8 * D) := (div_le_iff₀ (by positivity)).1 (by linarith)
  exact ⟨by split_ifs at h <;> linarith, by nlinarith, by linear_combination r ^ 2 * y + 16 * D * half⟩

end RankTwoForms.Hybrid.Smoothing
