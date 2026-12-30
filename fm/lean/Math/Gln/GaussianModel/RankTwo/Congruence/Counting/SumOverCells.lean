import Gln.GaussianModel.RankTwo.Congruence.LatticeDegrees

namespace RankTwoForms.Congruence.Count
open Finset
variable {ι : Type} [Fintype ι] {R C : ι → ℝ → Prop} {π δ δ' f u a a' : ι → ℝ} {τ n : ℝ}

theorem exists_balanced (p : 0 < τ) (one : τ ≤ 1) (total : ∑ i, π i = 1) (π0 : ∀ i, 0 ≤ π i) (pos : ∀ i, 0 ≤ δ i) (pos' : ∀ i, 0 ≤ δ' i)
    (small : ∑ i, δ i + ∑ i, δ' i ≤ τ ^ 2)
    (count : ∀ i, ∃ a b, R i a ∧ C i b ∧ 2 * π i ≤ (1 + τ) * a + b / (1 + τ) + δ i)
    (count' : ∀ i, ∃ a b, R i a ∧ C i b ∧ 2 * π i ≤ (1 + τ)⁻¹ * a + b / (1 + τ)⁻¹ + δ' i)
    (compare : ∀ a b : ι → ℝ, (∀ i, R i (a i)) → (∀ i, C i (b i)) → ∑ i, (a i + b i) ≤ 2 + τ ^ 2) :
    ∃ a b f : ι → ℝ, (∀ i, R i (a i)) ∧ (∀ i, C i (b i)) ∧ ∑ i, f i ≤ 2 * τ ∧ ∀ i, 0 ≤ f i ∧ π i - f i ≤ min (a i) (b i) := by
  have ex (i : ι) : ∃ a b, R i a ∧ C i b ∧ (1 + τ) * (2 * π i - (δ i + δ' i)) ≤ a + b + τ * (2 + τ) * min a b := by
    obtain ⟨a, b, r, c, h⟩ := count i
    obtain ⟨a', b', r', c', h'⟩ := count' i
    refine ⟨max a a', max b b', max_rec' _ r r', max_rec' _ c c', ?_⟩
    grw [le_max_left a a', le_max_left b b'] at h
    grw [le_max_right a a', le_max_right b b'] at h'
    rcases min_choice (max a a') (max b b') with e | e <;> rw [e]
    · linear_combination (norm := (apply le_of_eq; field_simp; ring)) (1 + τ) * (h + pos' i)
    · linear_combination (norm := (apply le_of_eq; field_simp; ring)) (1 + τ) * (h' + pos i)
  choose a b r c h using ex
  have q : 0 < τ * (2 + τ) := by positivity
  refine ⟨a, b, fun i => (a i + b i + (2 * (δ i + δ' i) + (τ ^ 2 - 2) * π i)) / (τ * (2 + τ)), r, c, ?_, fun i => ?_⟩
  · grw [← sum_div, sum_add_distrib, compare a b r c, sum_add_distrib, ← mul_sum, ← mul_sum, total, sum_add_distrib, small, div_le_iff₀ q]
    nlinarith [pow_pos p 3]
  · have := mul_nonneg (sub_nonneg.2 one) (add_nonneg (pos i) (pos' i))
    refine ⟨div_nonneg ?_ q.le, by rw [sub_le_comm, le_div_iff₀ q]; linarith [h i]⟩
    rcases le_total (min (a i) (b i)) (π i) with k | k
    · linear_combination h i + this + τ * (2 + τ) * k
    · linarith [min_le_left (a i) (b i), min_le_right (a i) (b i), pos i, pos' i, mul_nonneg (sq_nonneg τ) (π0 i)]

theorem sum_excess_le {R : Bool → ι → ℝ → Prop} (h : Bounds R n u) (r' : ∀ i, R false i (a' i)) (l : ∀ i, 0 ≤ f i ∧ π i - f i ≤ a' i)
    (r : ∀ i, R true i (a i)) : ∑ i, max 0 (a i - π i - u i) ≤ n - ∑ i, π i + ∑ i, f i := by
  have k := h (fun i => π i + u i ≤ a i) (fun i => if π i + u i ≤ a i then a i else a' i) fun i => by split <;> simp [*]
  have := sum_le_sum (s := univ) (f := fun i => max 0 (a i - π i - u i) + π i + if π i + u i ≤ a i then u i else 0)
    (g := fun i => (if π i + u i ≤ a i then a i else a' i) + f i) fun i _ => by have := l i; grind
  simp only [sum_add_distrib, sum_filter, decide_eq_true_eq] at k this
  linarith

end RankTwoForms.Congruence.Count
