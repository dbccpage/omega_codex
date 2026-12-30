import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace RankTwoForms.Congruence.Rows.Bound
open Finset

variable {α : Type*} {C δ n p η : ℝ} {f err : α → ℝ}

noncomputable def score (C δ n : ℝ) (f err : α → ℝ) (g : α) : ℝ := max 0 (f g - 4 * δ - C * n / δ * err g) / C

theorem score_mem_Icc (hC : 0 < C) (hδ : 0 < δ) (hn : 0 < n) (hf : ∀ g, f g ≤ C) (he : ∀ g, 0 ≤ err g) (g : α) :
    score C δ n f err g ∈ Set.Icc 0 1 := by
  have : 0 ≤ C * n / δ * err g := by have := he g; positivity
  exact ⟨by unfold score; positivity, (div_le_one hC).2 (max_le hC.le (by linarith [hf g]))⟩

theorem row_le {T inside outside : Finset α} {F β : α → ℝ} (B U : ℝ) (hC : 0 < C) (hδ : 0 < δ) (hn : 0 < n) (hp : 0 < p) (hη : 0 ≤ η)
    (hf : ∀ g, f g ≤ C) (he : ∀ g, 0 ≤ err g) (si : inside ⊆ T) (so : outside ⊆ T) (most : (#T : ℝ) ≤ 2 * #outside)
    (fair : n / p * ∑ g ∈ T, (score C δ n f err g - η) ≤ ∑ g ∈ inside, score C δ n f err g)
    (hi : ∀ g ∈ inside, err g ≤ δ / n → B + (f g - 2 * δ) / n ≤ F g - β g) (ho : ∀ g ∈ outside, err g ≤ δ / n → F g + β g ≤ B + δ / n + err g) :
    ∑ g ∈ T, f g ≤ ∑ g ∈ T, (4 * δ + C * η + p * max 0 (F g - U - β g) + 2 * (C * n / δ) * (max 0 (U - F g - β g) + err g)) := by
  have k0 : 0 < C * n / δ := by positivity
  have k1 : C * n / δ * (δ / n) = C := by field_simp
  have a0 : 0 ≤ p * ∑ g ∈ T, max 0 (F g - U - β g) := by positivity
  have b0 : 0 ≤ C * n / δ * ∑ g ∈ T, max 0 (U - F g - β g) := by positivity
  have e0 := mul_nonneg k0.le (sum_nonneg fun g (_ : g ∈ T) => he g)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rcases le_total U (B + 2 * (δ / n)) with h | h
  · have a g (m : g ∈ inside) : score C δ n f err g ≤ n * max 0 (F g - U - β g) / C := by
      refine div_le_div_of_nonneg_right (max_le (by positivity) ?_) hC.le
      rcases le_total (err g) (δ / n) with l | l
      · have : (f g - 4 * δ) / n ≤ max 0 (F g - U - β g) := le_max_of_le_right (by linear_combination hi g m l + h)
        linarith [(div_le_iff₀' hn).1 this, mul_nonneg k0.le (he g)]
      · linarith [mul_le_mul_of_nonneg_left l k0.le, hf g, show 0 ≤ n * max 0 (F g - U - β g) by positivity]
    have b := (fair.trans (sum_le_sum a)).trans (sum_le_sum_of_subset_of_nonneg si fun _ _ _ => by positivity)
    have c : ∑ g ∈ T, (f g - 4 * δ - C * n / δ * err g) ≤ ∑ g ∈ T, max 0 (f g - 4 * δ - C * n / δ * err g) := sum_le_sum fun _ _ => le_max_right ..
    simp only [score, sum_sub_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul] at b c
    generalize ∑ g ∈ T, max 0 (f g - 4 * δ - C * n / δ * err g) = s at b c
    field_simp at b
    linarith
  · have a g (m : g ∈ outside) : δ / n ≤ max 0 (U - F g - β g) + err g := by
      rcases le_total (err g) (δ / n) with l | l
      · linarith [ho g m l, le_max_right 0 (U - F g - β g)]
      · linarith [le_max_left 0 (U - F g - β g)]
    have b := (sum_le_sum a).trans (sum_le_sum_of_subset_of_nonneg so fun g _ _ => by have := he g; positivity)
    have c := sum_le_sum fun g (_ : g ∈ T) => hf g
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at b c
    have d := mul_le_mul_of_nonneg_left b k0.le
    rw [mul_left_comm, k1] at d
    linarith [mul_le_mul_of_nonneg_left most hC.le, show 0 ≤ #T * (4 * δ + C * η) by positivity]

end RankTwoForms.Congruence.Rows.Bound
