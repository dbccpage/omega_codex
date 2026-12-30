import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Gap.GaussianIntegrals
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Defs
import Mathlib.Probability.Distributions.Gaussian.Fernique

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Recording MeasureTheory ProbabilityTheory Real

theorem preserves_signs {I : Type} [Fintype I] {ε : I → ℝ} (h : ∀ i, ε i ^ 2 = 1) : MeasurePreserving (ε * ·) (gauss I) (gauss I) :=
  measurePreserving_pi _ _ (f := fun i x => ε i * x) fun i => ⟨by fun_prop, by rw [gaussianReal_map_const_mul]; simp [h]⟩

theorem integral_signs {I : Type} [Fintype I] {ε : I → ℝ} (h : ∀ i, ε i ^ 2 = 1) (f : (I → ℝ) → ℝ) : ∫ ξ, f (ε * ξ) ∂gauss I = ∫ ξ, f ξ ∂gauss I :=
  (preserves_signs h).integral_comp (MeasurableEquiv.ofInvolutive (ε * ·) (fun ξ => by ext; simp [← mul_assoc, ← sq, h]) (by fun_prop)).measurableEmbedding f

theorem exists_mgf_le : ∃ t > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ u : ℝ, u ^ 2 ≤ 1 →
    Integrable (fun p : ℝ × ℝ => exp (t * u * p.1 * p.2)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
      ∫ p, exp (t * u * p.1 * p.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤ exp (u ^ 2 * K) := by
  obtain ⟨C, pos, i⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 1)
  refine ⟨√(2 * C), by positivity, ∫ x, exp (C * ‖x‖ ^ 2) ∂gaussianReal 0 1, by positivity, fun u l => ?_⟩
  have e (x : ℝ) : ∫ y, exp (√(2 * C) * u * x * y) ∂gaussianReal 0 1 = exp (u ^ 2 * (C * ‖x‖ ^ 2)) :=
    (congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) _).trans (by simp only [mul_pow, sq_sqrt (by positivity : 0 ≤ 2 * C)]; simp; ring)
  have k (x : ℝ) : exp (u ^ 2 * x) ≤ u ^ 2 * exp x + 1 := by
    have := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ 0) (sq_nonneg u) (sub_nonneg.2 l) (by ring)
    simp at this; linarith [sq_nonneg u]
  have j := (i.const_mul (u ^ 2)).fun_add (integrable_const 1)
  have n : Integrable (fun p : ℝ × ℝ => exp (√(2 * C) * u * p.1 * p.2)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine (integrable_prod_iff (by fun_prop)).2 ⟨.of_forall fun x => integrable_exp_mul_gaussianReal (√(2 * C) * u * x), ?_⟩
    simp only [norm_of_nonneg (exp_nonneg _), e]
    exact j.mono' (by fun_prop) (.of_forall fun x => (norm_of_nonneg (exp_nonneg _)).trans_le (k _))
  refine ⟨n, le_trans ?_ (add_one_le_exp _)⟩
  simp only [integral_prod _ n, e]
  refine (integral_mono_of_nonneg (.of_forall fun _ => exp_nonneg _) j (.of_forall fun _ => k _)).trans_eq ?_
  rw [integral_add (i.const_mul _) (integrable_const _), integral_const_mul]; simp

theorem exists_bound_mgf_reading : ∃ t > (0 : ℝ), ∃ K, ∀ {R : ℕ} (s : Finset (Fin R)) ρ (ε : ℝ), ε ^ 2 = 1 →
    Integrable (fun ξ => exp (ε * (t * reading s ξ ρ))) (gauss _) ∧ ∫ ξ, exp (ε * (t * reading s ξ ρ)) ∂gauss _ ≤ K := by
  obtain ⟨t, pos, K, k, h⟩ := exists_mgf_le
  refine ⟨t, pos, exp K, fun {R} s ρ ε one => ?_⟩
  have m := ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin R) _ _).symm.comp (measurePreserving_sumPiEquivProdPi fun _ => gaussianReal 0 1)).comp
    (preserves_gauss (e := Sum.elim (fun i : Fin R => (false, i)) fun i => (true, ρ i)) (by rintro (i | i) (j | j) <;> simp))
  let u (i : Fin R) := if i ∈ s then ε / √R else 0
  have l i : u i ^ 2 ≤ (R : ℝ)⁻¹ := by simp only [u]; split <;> simp [div_pow, one]
  replace h i := h (u i) ((l i).trans (Nat.cast_inv_le_one R))
  have i := Integrable.fintype_prod fun i => (h i).1
  have j := integral_map m.aemeasurable (m.map_eq ▸ i.1)
  have e (ξ : Bool × Fin R → ℝ) : exp (ε * (t * reading s ξ ρ)) = ∏ i, exp (t * u i * ξ (false, i) * ξ (true, ρ i)) := by
    rw [← exp_sum, reading, ← Fintype.sum_ite_mem s]; simp only [sum_div, mul_sum, u]
    congr! 2; split <;> ring
  simp only [e]
  refine ⟨m.integrable_comp_of_integrable i, j.symm.trans_le ?_⟩
  rw [m.map_eq, integral_fintype_prod_eq_prod fun i (p : ℝ × ℝ) => exp (t * u i * p.1 * p.2)]
  calc _ ≤ ∏ _ : Fin R, exp ((R : ℝ)⁻¹ * K) := by gcongr with i; grw [(h i).2, l i]
    _ ≤ _ := by rw [← exp_sum]; simpa [← mul_assoc] using mul_le_of_le_one_left k mul_inv_le_one

theorem exists_moment_le (k : ℕ) : ∃ K, ∀ {R : ℕ} (s : Finset (Fin R)) ρ,
    Integrable (fun ξ => reading s ξ ρ ^ (2 * k)) (gauss _) ∧ ∫ ξ, reading s ξ ρ ^ (2 * k) ∂gauss _ ≤ K := by
  obtain ⟨t, pos, K, h⟩ := exists_bound_mgf_reading
  refine ⟨(2 * k).factorial / t ^ (2 * k) * (K + K), fun s ρ => ?_⟩
  obtain ⟨i, a⟩ := h s ρ 1 (by simp)
  obtain ⟨j, b⟩ := h s ρ (-1) (by simp)
  have p (x : ℝ) : 0 ≤ x ^ (2 * k) := (even_two_mul k).pow_nonneg x
  have l (x : ℝ) : x ^ (2 * k) ≤ (2 * k).factorial / t ^ (2 * k) * (exp (1 * (t * x)) + exp (-1 * (t * x))) := by
    have := (pow_div_factorial_le_exp _ (abs_nonneg (t * x)) (2 * k)).trans (exp_abs_le _)
    rw [(even_two_mul k).pow_abs, div_le_iff₀' (by positivity), mul_pow] at this
    rwa [one_mul, neg_one_mul, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  have n := (i.fun_add j).const_mul ((2 * k).factorial / t ^ (2 * k))
  refine ⟨n.mono' (Measurable.aestronglyMeasurable (by unfold reading; fun_prop)) (.of_forall fun _ => (norm_of_nonneg (p _)).trans_le (l _)),
    (integral_mono_of_nonneg (.of_forall fun _ => p _) n (.of_forall fun _ => l _)).trans ?_⟩
  grw [integral_const_mul, integral_add i j, a, b]

end GaussianFoundations.Points.Construction.GaussianMixingBounds
