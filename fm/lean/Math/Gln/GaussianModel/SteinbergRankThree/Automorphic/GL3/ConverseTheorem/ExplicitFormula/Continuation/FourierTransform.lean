import Mathlib

noncomputable section
namespace AutomorphicGLn.Input.Continuation
open Complex Filter Set MeasureTheory ComplexConjugate
open scoped ContDiff FourierTransform Real

def hat (φ : ℝ → ℂ) (t : ℝ) : ℂ := ∫ x : ℝ, φ x * exp (t * x * I)

structure IsTest (φ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  zero : ∀ x ≤ 0, φ x = 0

def Pairs (φ F : ℝ → ℂ) (r : ℂ) : Prop :=
  Integrable (fun t => (F t + conj (F t)) * hat φ t) ∧ ∫ t, (F t + conj (F t)) * hat φ t = 2 * π * r

variable {φ F G : ℝ → ℂ} {r r' : ℂ}

theorem Pairs.add (h : Pairs φ F r) (h' : Pairs φ G r') : Pairs φ (fun t => F t + G t) (r + r') := by
  simp only [Pairs, map_add, add_add_add_comm (F _) (G _), add_mul (F _ + _)]
  exact ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2, mul_add]⟩

theorem Pairs.neg (h : Pairs φ F r) : Pairs φ (fun t => -F t) (-r) := by
  simp only [Pairs, map_neg, ← neg_add, neg_mul]
  exact ⟨h.1.neg, by rw [integral_neg, h.2, mul_neg]⟩

theorem Pairs.sum {ι : Type*} {F : ι → ℝ → ℂ} (T : Finset ι) (h : ∀ i ∈ T, Pairs φ (F i) 0) : Pairs φ (∑ i ∈ T, F i) 0 :=
  Finset.sum_induction _ (Pairs φ · 0) (fun _ _ a b => add_zero (0 : ℂ) ▸ a.add b) (by simp [Pairs]) h

theorem hat_eq (φ : ℝ → ℂ) (t : ℝ) : hat φ t = 𝓕⁻ φ (t / (2 * π)) := by
  rw [Real.fourierInv_eq', hat]
  congr 1; ext x
  rw [mul_comm, smul_eq_mul]; congr 3
  simp; field_simp

namespace IsTest
variable (h : IsTest φ)
include h

theorem exists_schwartz : ∃ f : SchwartzMap ℝ ℂ, ⇑f = 𝓕⁻ φ :=
  ⟨𝓕⁻ (h.compact.toSchwartzMap h.smooth), SchwartzMap.fourierInv_coe _⟩

theorem continuous : Continuous (hat φ) := by
  obtain ⟨f, e⟩ := h.exists_schwartz
  rw [funext (hat_eq φ), ← e]; fun_prop

theorem integrable : Integrable (hat φ) := by
  obtain ⟨f, e⟩ := h.exists_schwartz
  rw [funext (hat_eq φ), ← e]; exact f.integrable.comp_div (by positivity)

theorem moment : Integrable fun t => (1 + |t|) * ‖hat φ t‖ := by
  obtain ⟨f, e⟩ := h.exists_schwartz
  refine (h.integrable.norm.add (((f.integrable_pow_mul volume 1).comp_div (R := 2 * π) (by positivity)).const_mul
    (2 * π))).congr (.of_forall fun t => ?_)
  simp [hat_eq, e, abs_of_pos Real.pi_pos]; field_simp

theorem inversion (y : ℝ) :
    Integrable (fun t : ℝ => exp (-(t * y * I)) * hat φ t) ∧ ∫ t : ℝ, exp (-(t * y * I)) * hat φ t = 2 * π * φ y := by
  refine ⟨h.integrable.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (by simp [norm_exp]), ?_⟩
  have e := Measure.integral_comp_div (fun v : ℝ => exp (↑(-2 * π * v * y) * I) • 𝓕⁻ φ v) (2 * π)
  rw [← Real.fourier_real_eq_integral_exp_smul, h.smooth.continuous.fourier_fourierInv_eq
    (h.compact.toSchwartzMap h.smooth).integrable (𝓕 (h.compact.toSchwartzMap h.smooth)).integrable,
    abs_of_pos Real.two_pi_pos] at e
  refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) (e.trans (by simp))
  simp only [hat_eq, smul_eq_mul]; congr 2
  push_cast; field_simp

theorem pairs_const_add_mul_exp (α β : ℂ) {y : ℝ} (hy : 0 ≤ y) : Pairs φ (fun t => α + β * exp (-(t * y * I))) (β * φ y) := by
  have e (t : ℝ) : (α + β * exp (-(t * y * I)) + conj (α + β * exp (-(t * y * I)))) * hat φ t =
      (α + conj α) * (exp (-(t * (0 : ℝ) * I)) * hat φ t) + β * (exp (-(t * y * I)) * hat φ t) +
        conj β * (exp (-(t * (-y : ℝ) * I)) * hat φ t) := by simp [← exp_conj]; ring
  have i (c : ℂ) (y : ℝ) := (h.inversion y).1.const_mul c
  simp only [Pairs, e]
  refine ⟨((i _ _).add (i _ _)).add (i _ _), ?_⟩
  rw [integral_add ((i _ _).fun_add (i _ _)) (i _ _), integral_add (i _ _) (i _ _)]
  simp only [integral_const_mul, (h.inversion _).2, h.zero 0 le_rfl, h.zero (-y) (by simpa)]; ring

theorem const (α : ℂ) : Pairs φ (fun _ => α) 0 := by simpa using h.pairs_const_add_mul_exp α 0 le_rfl

theorem integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {K : ℝ → X → ℂ} {w : X → ℝ} {r : X → ℂ}
    (hK : Measurable fun q : ℝ × X => K q.1 q.2) (hw : Integrable w μ)
    (H : ∀ᵐ x ∂μ, (∀ t, ‖K t x‖ ≤ (1 + |t|) * w x) ∧ Pairs φ (K · x) (r x)) :
    Pairs φ (fun t => ∫ x, K t x ∂μ) (∫ x, r x ∂μ) := by
  have := h.continuous
  have i : Integrable (Function.uncurry fun t x => (K t x + conj (K t x)) * hat φ t) (volume.prod μ) := by
    refine ((h.moment.mul_prod hw).const_mul 2).mono'
      ((hK.add (continuous_conj.measurable.comp hK)).mul (this.measurable.comp measurable_fst)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae H] with ⟨t, x⟩ hx
    grw [Function.uncurry_apply_pair, norm_mul, norm_add_le, norm_conj, hx.1]
    exact le_of_eq (by ring)
  have e (t : ℝ) : ((∫ x, K t x ∂μ) + conj (∫ x, K t x ∂μ)) * hat φ t = ∫ x, (K t x + conj (K t x)) * hat φ t ∂μ := by
    have j : Integrable (K t) μ :=
      (hw.const_mul _).mono' (hK.comp measurable_prodMk_left).aestronglyMeasurable (H.mono fun _ h => h.1 t)
    rw [integral_mul_const, integral_add j (g := fun x => conj (K t x)) (conjCLE.toContinuousLinearMap.integrable_comp j),
      integral_conj]
  simp only [Pairs, e]
  refine ⟨i.integral_prod_left, ?_⟩
  rw [integral_integral_swap i, ← integral_const_mul]
  exact integral_congr_ae (H.mono fun _ h => h.2.2)

end IsTest
end AutomorphicGLn.Input.Continuation
