import Mathlib

namespace FontaineMazurTheory.Fine

theorem exists_le_of_doubling {a : ℝ} (ha : a < 1) (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (g : ℕ → ℝ) (t T : ℕ), 0 < t → t < 2 * T →
      (∀ k, t ≤ k → k < T → 2 * g k ≤ g (2 * k) + C * (k : ℝ) ^ a) →
      (∀ k, t ≤ k → T ≤ k → k < 2 * T → g k ≤ C * (k : ℝ) ^ a) → g t ≤ C' * (t : ℝ) ^ a := by
  have gap : 0 < 2 - (2 : ℝ) ^ a := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two ha
  obtain ⟨C', nonneg, le, room⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ C ≤ C' ∧ C / (2 - 2 ^ a) ≤ C' :=
    ⟨max 0 (max C (C / (2 - 2 ^ a))), by simp, by simp, by simp⟩
  rw [div_le_iff₀ gap] at room
  refine ⟨C', nonneg, fun g t T pos lt step top => ?_⟩
  suffices ∀ n k, T ≤ k + n → t ≤ k → k < 2 * T → g k ≤ C' * (k : ℝ) ^ a from this T t (by omega) le_rfl lt
  intro n
  induction n with
  | zero => exact fun k h₁ h₂ h₃ => (top k h₂ h₁ h₃).trans (by gcongr)
  | succ n ih =>
    intro k h₁ h₂ h₃
    rcases le_or_gt T k with large | small
    · exact ih k (by omega) h₂ h₃
    have h := ih (2 * k) (by omega) (by omega) (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow zero_le_two k.cast_nonneg] at h
    nlinarith [step k h₂ small, Real.rpow_nonneg k.cast_nonneg a]

end FontaineMazurTheory.Fine
