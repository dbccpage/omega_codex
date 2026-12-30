import Gln.Reciprocity.FontaineMazur.Traces.Readings.Boxes

open Finset Real CatZeroCone EuclideanCone
open scoped RealInnerProductSpace Pointwise

namespace FontaineMazurTheory.Traces.Rep

theorem spread_le (R : Rep) : ∃ C : ℕ, ∀ {n : ℕ} {γ Λ : ℝ} (S : Digits R.ℓ n),
    Nonempty (R.Level (R.level n) γ) → C ≤ Λ → γ ≤ Λ → C ≤ S.k → S.k + C ≤ n → Λ ^ C ≤ n →
    S.carry S.diff ≤ n / Λ ^ C →
    (∀ p, R.Good p → p ≤ Λ ^ C → S.carry (PadicInt.toZModPow n (R.trace p 1) • S.diff) ≤ n / Λ ^ C) →
    ∀ q j : ℕ, R.Good q → log ((q : ℝ) ^ j) ≤ Λ →
      S.spread (PadicInt.toZModPow n (R.trace q j)) S ≤ n / Λ := by
  obtain ⟨C, hC, boxes⟩ := R.exists_areBoxes
  obtain ⟨D, hD⟩ := exists_nat_ge (3 * (R.dim * log R.ℓ))
  obtain ⟨C', big⟩ : ∃ C', 8 * C + 12 + D + R.copyLevel ≤ C' := ⟨_, le_rfl⟩
  refine ⟨C', fun {n γ Λ} S ⟨M⟩ hΛ hγ le_k k_le hn one carries q j hq hj => ?_⟩
  have twelve : 12 ≤ Λ := le_trans (mod_cast by omega) hΛ
  have DΛ : (D : ℝ) ≤ Λ := le_trans (mod_cast by omega) hΛ
  have oneΛ : 1 ≤ Λ := by linarith
  have pos : 0 < Λ := by linarith
  have hX : Λ ≤ Λ ^ (4 * C) := le_self_pow₀ oneΛ (by omega)
  have two := M.two_le
  obtain ⟨B, h⟩ := boxes (Λ := Λ ^ 3) (X₁ := Λ ^ (4 * C)) M
    (le_trans (by linarith) (le_self_pow₀ oneΛ (by omega)))
    (by rw [← pow_mul]; exact (pow_le_pow_right₀ oneΛ (by omega)).trans hn)
    (by rw [pow_mul, pow_succ' Λ 3]; gcongr)
  have absorb (m : ℕ) (lt : m < C') : 12 * Λ ^ m ≤ Λ ^ C' :=
    le_trans (by rw [pow_succ']; gcongr) (pow_le_pow_right₀ oneΛ lt)
  have hS : R.Admissible (n / (Λ ^ 3) ^ C) (Λ ^ (4 * C)) S := by
    refine (admissible_of_carry_le (by positivity) (M.first_le.trans (hγ.trans hX)) (by omega)
      (by omega) one fun p hp le => carries p hp ?_).mono ?_
    · rw [← pow_mul] at le
      linarith [absorb (4 * C * 2) (by omega), pow_pos pos (4 * C * 2)]
    · grw [← absorb (3 * C) (by omega), pow_mul]
      exact le_of_eq (by field_simp)
  have hq1 : (1 : ℝ) ≤ q ^ j := one_le_pow₀ (mod_cast hq.1.one_le)
  have near := h.dist_le (oneΛ.trans hX) hS ⌈Λ⌉₊ (X' := q ^ j * Λ ^ (4 * C)) le_rfl
    (le_mul_of_one_le_left (by positivity) hq1) (by
      refine mul_le_mul_of_nonneg_right ((le_exp_of_log_le (hj.trans (Nat.le_ceil Λ))).trans ?_)
        (by positivity)
      rw [← exp_one_pow]
      gcongr
      linarith [exp_one_lt_d9])
  have box := h.isBox hS le_rfl
  have spread := h.spread_le j hS hS hq
  generalize B S (Λ ^ (4 * C)) = x, B S (q ^ j * Λ ^ (4 * C)) = y at near box spread
  have I0 := EuclideanCone.norm_nonneg (M.whole (R.Sample n))
  have moved := inner_sub_inner_le x x y
  grw [box.norm_le, near, (Nat.ceil_lt_add_one pos.le).le, EuclideanCone.inner_self] at moved
  calc _ ≤ (2 * Λ + 4) * (Λ ^ 3)⁻¹ * ‖M.whole (R.Sample n)‖ ^ 2 := by
        rw [Points.rel] at spread
        linarith [(abs_le.1 box.abs_le).1]
    _ ≤ 3 * Λ * (Λ ^ 3)⁻¹ * (R.dim * (n * log R.ℓ)) := by
        gcongr ?_ * _ * ?_
        exacts [by linarith, R.norm_whole_sq_le ..]
    _ = 3 * (R.dim * log R.ℓ) / Λ * (n / Λ) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one pos).2 (hD.trans DΛ))

end FontaineMazurTheory.Traces.Rep
