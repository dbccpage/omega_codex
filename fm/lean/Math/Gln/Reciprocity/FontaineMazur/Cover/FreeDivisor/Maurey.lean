import Mathlib

open MeasureTheory

namespace FontaineMazurTheory.Cover

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {g : β → α → ℝ} {w : β → ℝ} {x : α → ℝ} {B : ℝ}

variable (μ ν g w x B) in
structure IsMeanOf : Prop where
  measurable : Measurable g.uncurry
  measurable_mean : Measurable x
  integrable : Integrable w ν
  nonneg : ∀ k, 0 ≤ w k
  integral_le : ∫ k, w k ∂ν ≤ 1
  bound_nonneg : 0 ≤ B
  bound : ∀ k, w k ≠ 0 → ∀ y, |g k y| ≤ B
  eq : ∀ᵐ y ∂μ, x y = ∫ k, w k * g k y ∂ν

theorem IsMeanOf.norm_le (h : IsMeanOf μ ν g w x B) (k y) : ‖w k * g k y‖ ≤ w k * B := by
  by_cases z : w k = 0
  · simp [z]
  · rw [norm_mul, Real.norm_of_nonneg (h.nonneg k)]
    exact mul_le_mul_of_nonneg_left (h.bound k z y) (h.nonneg k)

theorem IsMeanOf.abs_le (h : IsMeanOf μ ν g w x B) : ∀ᵐ y ∂μ, |x y| ≤ B := h.eq.mono fun y e => by
  rw [e]
  refine (norm_integral_le_of_norm_le (h.integrable.mul_const B) (.of_forall (h.norm_le · y))).trans ?_
  rw [integral_mul_const]
  exact mul_le_of_le_one_left h.bound_nonneg h.integral_le

variable [IsFiniteMeasure μ] [SFinite ν]

theorem IsMeanOf.exists_term (h : IsMeanOf μ ν g w x B) {v : α → ℝ} (hv : Integrable v μ) :
    ∃ f, (f = 0 ∨ ∃ k, w k ≠ 0 ∧ f = g k) ∧ ∫ y, v y * f y ∂μ ≤ ∫ y, v y * x y ∂μ + 1 := by
  by_contra! H
  have neg := H 0 (.inl rfl)
  simp only [Pi.zero_apply, mul_zero, integral_zero] at neg
  have int : Integrable (fun z : α × β => v z.1 * (w z.2 * g z.2 z.1)) (μ.prod ν) :=
    (hv.norm.mul_prod (h.integrable.mul_const B)).mono'
      (hv.1.comp_fst.mul (h.integrable.1.comp_snd.mul (h.measurable.comp measurable_swap).aestronglyMeasurable))
      (.of_forall fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h.norm_le _ _) (norm_nonneg _))
  have e : ∫ y, v y * x y ∂μ = ∫ k, ∫ y, v y * (w k * g k y) ∂μ ∂ν := by
    rw [← integral_integral_swap (f := fun y k => v y * (w k * g k y)) int]
    exact integral_congr_ae (h.eq.mono fun y e => by simp only [integral_const_mul, e])
  have le : ∫ k, w k * (∫ y, v y * x y ∂μ + 1) ∂ν ≤ ∫ k, ∫ y, v y * (w k * g k y) ∂μ ∂ν :=
    integral_mono (h.integrable.mul_const _) int.integral_prod_right fun k => by
      by_cases z : w k = 0
      · simp [z]
      · simp only [mul_left_comm _ (w k), integral_const_mul]
        exact mul_le_mul_of_nonneg_left (H _ (.inr ⟨k, z, rfl⟩)).le (h.nonneg k)
  rw [← e, integral_mul_const] at le
  nlinarith [h.integral_le]

theorem IsMeanOf.exists_sum (h : IsMeanOf μ ν g w x B) {p : ℕ → (α → ℝ) → Prop} (zero : p 0 0)
    (step : ∀ n s f, p n s → (f = 0 ∨ ∃ k, w k ≠ 0 ∧ f = g k) → p (n + 1) (s + f)) (n : ℕ) :
    ∃ v : α → ℝ, p n ((n : ℝ) • x + v) ∧ MemLp v 2 μ ∧ ∫ y, v y ^ 2 ∂μ ≤ n * (μ.real .univ * (2 * B) ^ 2 + 2) := by
  induction n with
  | zero => exact ⟨0, by simpa, .zero, by simp⟩
  | succ n ih =>
    obtain ⟨v, hp, mv, le⟩ := ih
    obtain ⟨f, hf, small⟩ := h.exists_term (mv.integrable one_le_two)
    obtain ⟨meas, bound⟩ : Measurable f ∧ ∀ y, |f y| ≤ B := by
      obtain rfl | ⟨k, z, rfl⟩ := hf
      · exact ⟨measurable_zero, by simp [h.bound_nonneg]⟩
      · exact ⟨h.measurable.of_uncurry_left, h.bound k z⟩
    have mf : MemLp f 2 μ := .of_bound meas.aestronglyMeasurable B (.of_forall bound)
    have mx : MemLp x 2 μ := .of_bound h.measurable_mean.aestronglyMeasurable B h.abs_le
    refine ⟨v + (f - x), by convert step n _ f hp hf using 1; push_cast; module, mv.add (mf.sub mx), ?_⟩
    have i₁ := mv.integrable_sq
    have i₂ : Integrable (fun y => v y * f y) μ := mv.integrable_mul mf
    have i₃ : Integrable (fun y => v y * x y) μ := mv.integrable_mul mx
    calc _ ≤ ∫ y, v y ^ 2 + 2 * (v y * f y - v y * x y) + (2 * B) ^ 2 ∂μ :=
          integral_mono_ae (mv.add (mf.sub mx)).integrable_sq (by fun_prop) (h.abs_le.mono fun y hy => by
            have := _root_.abs_le.1 hy
            have := _root_.abs_le.1 (bound y)
            have : (f y - x y) ^ 2 ≤ (2 * B) ^ 2 := sq_le_sq' (by linarith) (by linarith)
            simp only [Pi.add_apply, Pi.sub_apply]
            linarith)
      _ ≤ _ := by
          rw [integral_add (by fun_prop) (by fun_prop), integral_add i₁ (by fun_prop), integral_const_mul,
            integral_sub i₂ i₃, integral_const, smul_eq_mul]
          push_cast
          linarith

variable (μ ν B) in
theorem exists_average_near {ε : ℝ} (pos : 0 < ε) : ∃ n > 0, ∀ {g w x}, IsMeanOf μ ν g w x B →
    ∀ p : ℕ → (α → ℝ) → Prop, p 0 0 →
      (∀ n s f, p n s → (f = 0 ∨ ∃ k, w k ≠ 0 ∧ f = g k) → p (n + 1) (s + f)) →
      ∃ s, p n s ∧ Integrable (fun y => |x y - (n : ℝ)⁻¹ * s y|) μ ∧ ∫ y, |x y - (n : ℝ)⁻¹ * s y| ∂μ ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((μ.real .univ + (μ.real .univ * (2 * B) ^ 2 + 2)) / ε)
  have m0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  refine ⟨m ^ 2, pow_pos (mod_cast m0) 2, fun {g w x} h p zero step => ?_⟩
  obtain ⟨v, hp, mv, le⟩ := h.exists_sum zero step (m ^ 2)
  have e : ∀ y, |x y - ((m ^ 2 : ℕ) : ℝ)⁻¹ * (((m ^ 2 : ℕ) : ℝ) • x + v) y| = |v y| / m ^ 2 := fun y => by
    simp [mul_add, m0.ne', div_eq_inv_mul]
  have int := (mv.integrable one_le_two).abs
  refine ⟨_, hp, by simpa only [e] using int.div_const _, ?_⟩
  have : ∫ y, m * |v y| ∂μ ≤ ∫ y, m ^ 2 + v y ^ 2 ∂μ := integral_mono (int.const_mul _)
    ((integrable_const _).add mv.integrable_sq) fun y => by nlinarith [sq_abs (v y), sq_nonneg (|v y| - m)]
  rw [integral_const_mul, integral_add (integrable_const _) mv.integrable_sq, integral_const, smul_eq_mul] at this
  simp only [e, integral_div]
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ pos] at hm
  push_cast at le
  exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_left hm.le (sq_nonneg (m : ℝ))]) m0

end FontaineMazurTheory.Cover
