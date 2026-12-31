import Mathlib.Tactic

namespace RankTwoForms.Component.JetRanks
open Filter Finset

theorem exists_sum_le {γ : Type} [Fintype γ] (f : γ → ℝ) {q} (l : q ≤ Fintype.card γ) : ∃ C : Finset γ, #C = q ∧ ∑ c ∈ C, f c ≤ q * ((∑ c, f c) / Fintype.card γ) := by
  classical
  induction q with
  | zero => exact ⟨∅, by simp⟩
  | succ q ih =>
    obtain ⟨C, rfl, h⟩ := ih (by omega)
    obtain ⟨c, m, k⟩ := Cᶜ.exists_min_image f (card_pos.1 (by rw [card_compl]; omega))
    refine ⟨cons c C (mem_compl.1 m), card_cons _, ?_⟩
    have a := card_nsmul_le_sum _ _ _ k; have b := sum_add_sum_compl C f; have p : (#C + 1 : ℝ) ≤ Fintype.card γ := mod_cast l
    have e := mul_div_cancel₀ (∑ c, f c) (lt_of_lt_of_le (by positivity) p).ne'
    rw [nsmul_eq_mul, card_compl, Nat.cast_sub (by omega)] at a; rw [sum_cons]; push_cast
    obtain x | x := le_total (f c) ((∑ c, f c) / Fintype.card γ) <;> nlinarith

theorem exists_slices {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) (k r : ℕ) : ∃ T > k, ∀ᶠ Θ : ℕ in atTop, ∀ (ℓ : ℕ → ℝ) (h : ℝ), (∀ n, 0 ≤ ℓ n) → ℓ Θ ≤ Θ ^ 2 / 2 + a * Θ →
    (∀ J, r ≤ J → J + T ≤ Θ → ∑ t ∈ range T, (J + t) * (2 * J - (ℓ (J + t + 1) - ℓ (J + t))) ≤ k * (J ^ 2 + c * J) + (T - k) * (J ^ 2 + b * J - (J - r) * h)) →
      h ≤ a + b + 4 := by
  have big (x : ℝ) : ∀ᶠ n : ℕ in atTop, x < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop x
  obtain ⟨T, lt, hT⟩ := ((big k).and (big ((k * (a + 4 + c) + 1) / 2))).exists
  obtain ⟨N, le, hN⟩ := ((big r).and (big (T ^ 3 + T ^ 2 * (a + 2) + (T - k) * r * (a + b + 4)))).exists
  refine ⟨T, mod_cast lt, (big ((N + T) ^ 2 / 2 + (a + 1) * (N + T))).mono fun Θ large ℓ h pos top key => ?_⟩
  obtain ⟨n, m, min⟩ := (Iic Θ).exists_min_image (fun n => ℓ n - n ^ 2 / 2 - (a + 1) * n) ⟨0, by simp⟩
  simp only [mem_Iic] at m min
  have : N + T ≤ n := by
    by_contra! x; have x : (n : ℝ) ≤ N + T := mod_cast x.le
    grw [← x] at large; linarith [min Θ le_rfl, pos n]
  obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right this)
  have J' : (N : ℝ) ≤ J := mod_cast Nat.le_of_add_le_add_right this
  have : ∀ t ≤ T, t * (J ^ 2 - T ^ 2 - (J + T) * (a + 2)) - (J + t) * (ℓ (J + t) - (J + t) ^ 2 / 2 - (a + 1) * (J + t) - (ℓ (J + T) - (J + T) ^ 2 / 2 - (a + 1) * (J + T))) ≤
      ∑ t ∈ range t, (J + t) * (2 * J - (ℓ (J + t + 1) - ℓ (J + t))) := fun t l => by
    induction t with
    | zero => have := min J (by omega); push_cast at this; simp; nlinarith
    | succ t ih =>
      have := min (J + t + 1) (by omega); have x : (t : ℝ) ≤ T := mod_cast Nat.le_of_succ_le l
      rw [sum_range_succ, ← add_assoc]; push_cast at this ⊢; nlinarith [ih (by omega), t.cast_nonneg (α := ℝ)]
  have := (this T le_rfl).trans (key J (mod_cast le.le.trans J') m)
  by_contra! x
  nlinarith [mul_pos (sub_pos.2 lt) (mul_pos (sub_pos.2 (le.trans_le J')) (sub_pos.2 x)), mul_nonneg J.cast_nonneg (sub_pos.2 hT).le]

end RankTwoForms.Component.JetRanks
