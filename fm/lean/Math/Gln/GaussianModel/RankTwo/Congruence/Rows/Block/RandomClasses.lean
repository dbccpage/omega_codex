import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

namespace RankTwoForms.Congruence.Rows.Block
open Finset

variable {α : Type} {p n : ℕ} {η : ℝ} {φ err : α → ℝ} {T : Finset α} {c : α → ℕ} (card : ∀ x, #{h ∈ T | c h = x} ≤ 2 * (#T / p : ℝ))
include card

theorem le_card_outside {S : Finset ℕ} (l : 2 * #S / p ≤ η) : (1 - η) * #T ≤ #{h ∈ T | c h ∉ S} := by
  have a := card_filter_add_card_filter_not (s := T) (c · ∈ S)
  rw [← sum_card_fiberwise_eq_card_filter, ← Nat.cast_inj (R := ℝ)] at a
  have b := sum_le_card_nsmul S _ _ fun x _ => card x
  push_cast [nsmul_eq_mul] at a b; linear_combination b - a + (#T : ℝ) * l

variable (lt : ∀ h, c h < p) (μ : Weight (Fin n → ℕ)) [μ.IsMean] (uniform : ∀ j (f : ℕ → ℝ), (μ fun x => f (x j % p)) = (p : ℝ)⁻¹ * ∑ x ∈ range p, f x)
  (hη : η ∈ Set.Ioc 0 1) {good : Set (Fin n → ℕ)} (most : μ.prob goodᶜ ≤ η / 8) (hφ : ∀ h, φ h ∈ Set.Icc 0 1)
include lt uniform hη most hφ

theorem exists_classes : ∃ x ∈ good, n / p * ∑ h ∈ T, (φ h - η / 2) ≤ ∑ j, ∑ h ∈ T with c h = x j % p, φ h := by
  have m x : ∑ h ∈ T with c h = x, φ h ∈ Set.Icc 0 (2 * (#T / p : ℝ)) :=
    ⟨sum_nonneg fun h _ => (hφ h).1, (sum_le_sum fun h _ => (hφ h).2).trans (by simpa using card x)⟩
  rw [sum_sub_distrib, ← sum_fiberwise_of_maps_to (g := c) (t := range p) (fun h _ => mem_range.2 (lt h)) φ]
  obtain ⟨f, e⟩ : ∃ f : ℕ → ℝ, ∀ x, ∑ h ∈ T with c h = x, φ h = f x := ⟨_, fun _ => rfl⟩
  simp only [e] at m ⊢
  have pos (x : Fin n → ℕ) : 0 ≤ ∑ j, f (x j % p) := sum_nonneg fun _ _ => (m _).1
  have le (x : Fin n → ℕ) : ∑ j, f (x j % p) ≤ n * (2 * (#T / p)) := by simpa using sum_le_sum (s := univ) fun j _ => (m (x j % p)).2
  obtain ⟨x, k⟩ : good.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => by simp [e] at most; linarith [hη.2]
  by_contra! h
  have z := (pos x).trans_lt (h x k)
  have o : 0 < (n * (#T / p) : ℝ) := lt_of_le_of_ne' (by positivity) fun k => by simp at k; rcases k with k | k | k <;> simp [← e, k] at z
  have := μ.le_add_prob goodᶜ (fun x k => (h x (not_not.1 k)).le) (fun x _ => le_add_of_nonneg_of_le z.le (le x)) (.of_mem fun x => ⟨pos x, le x⟩)
  grw [most] at this
  simp [uniform, div_eq_mul_inv] at this o; nlinarith [mul_pos o hη.1]

theorem exists_inside (inj : ∀ x ∈ good, (x · % p).Injective) (pos : ∀ h, 0 ≤ err h) (small : ∑ h ∈ T, err h ≤ #T * (η / 2)) :
    ∃ x ∈ good, n / p * ∑ h ∈ T, (φ h - η) ≤ ∑ h ∈ T with c h ∈ univ.image (x · % p) ∧ err h ≤ 1, φ h := by
  obtain ⟨x, m, l⟩ := exists_classes card lt μ uniform hη most (φ := fun h => if err h ≤ 1 then φ h else 0) (by grind)
  refine ⟨x, m, le_trans ?_ (l.trans_eq ?_)⟩
  · gcongr _ * ?_
    have : ∑ h ∈ T, φ h ≤ ∑ h ∈ T, ((if err h ≤ 1 then φ h else 0) + err h) := sum_le_sum fun h _ => by grind
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at this ⊢; linarith
  · rw [← filter_filter, sum_filter (err · ≤ 1), ← sum_fiberwise_eq_sum_filter, sum_image (inj x m).injOn]

end RankTwoForms.Congruence.Rows.Block
