import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.ExponentialTestFunction

noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Complex Filter Topology Set MeasureTheory LFun
open scoped ContDiff FourierTransform
variable {A : ℝ → ℝ} {g S w : ℝ → ℂ} {s : ℂ} {n : ℝ → ℕ}

structure Waves (A : ℝ → ℝ) (g S : ℝ → ℂ) : Prop where
  continuous : Continuous g
  path : Continuous S
  re (y) : (S y).re = 2
  decay : Integrable fun y => ‖g y‖ * ‖S y‖ ^ 2
  eq (ξ) : (A ξ : ℂ) = ∫ y, g y * exp (-S y * ξ)

theorem exists_waves (d : ContDiff ℝ ∞ A) (c : HasCompactSupport A) : ∃ g S, Waves A g S := by
  let F := ((c.mul_right (f' := fun ξ => Real.exp (2 * ξ))).comp_left ofReal_zero).toSchwartzMap (ofRealCLM.contDiff.comp (d.mul (by fun_prop)))
  refine ⟨(𝓕⁻ F : SchwartzMap ℝ ℂ), fun y => 2 + 2 * Real.pi * y * I, (𝓕⁻ F).continuous, by fun_prop, by simp, ?_, fun ξ => ?_⟩
  · refine ((((𝓕⁻ F).integrable_pow_mul volume 0).mul_const 4).add (((𝓕⁻ F).integrable_pow_mul volume 2).mul_const
      (4 * Real.pi ^ 2))).congr (.of_forall fun y => ?_)
    simp [← normSq_eq_norm_sq, normSq_apply]; ring
  · have e : A ξ = 𝓕 (𝓕⁻ F : SchwartzMap ℝ ℂ) ξ * exp (-2 * ξ) := by
      rw [FourierTransform.fourier_fourierInv_eq]; simp [F, mul_assoc, ← exp_add]
    rw [e, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← integral_mul_const]
    congr 1; ext y; rw [smul_eq_mul, mul_right_comm, mul_comm, ← exp_add]; congr 2; push_cast; ring

namespace Waves
variable (h : Waves A g S) {μ : Measure ℝ} [SFinite μ]
include h

theorem two_le (y) : 2 ≤ ‖S y‖ := (h.re y).ge.trans (re_le_norm _)

theorem integrable : Integrable g := h.decay.mono' h.continuous.aestronglyMeasurable <| .of_forall fun y =>
  le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_two.trans (h.two_le y)))

theorem swap (i : Integrable (fun ξ => w ξ * exp (-2 * ξ)) μ) : Integrable (fun y => g y * ∫ ξ, w ξ * exp (-S y * ξ) ∂μ) ∧
    ∫ ξ, w ξ * A ξ ∂μ = ∫ y, g y * ∫ ξ, w ξ * exp (-S y * ξ) ∂μ := by
  have := h.path
  have j : Integrable (Function.uncurry fun y ξ => g y * (w ξ * exp (-S y * ξ))) (volume.prod μ) :=
    ((h.integrable.mul_prod i).mul_bdd (g := fun p => exp ((2 - S p.1) * p.2)) (c := 1) (by fun_prop) (by simp [norm_exp, h.re])).congr <|
      .of_forall fun p => by simp only [mul_assoc, ← exp_add, Function.uncurry]; ring_nf
  simp only [h.eq, ← integral_const_mul, mul_left_comm (w _)]
  exact ⟨j.integral_prod_left, (integral_integral_swap j).symm⟩

end Waves

theorem norm_inv_sub_rho (l : 2 ≤ s.re) (t : ℝ) : ‖(s - (1 / 2 + t * I))⁻¹‖ ≤ 2 * ‖s‖ / ‖(1 / 2 + t * I : ℂ)‖ := by
  have : 1 ≤ ‖s - (1 / 2 + t * I)‖ := le_trans (by simp; linarith) (re_le_norm _)
  rw [norm_inv, le_div_iff₀ (norm_rho_pos t), inv_mul_le_iff₀ (by linarith)]
  nlinarith [norm_le_norm_add_norm_sub s (1 / 2 + t * I), re_le_norm s]

theorem summable_of_sparse (h : Sparse fun t => n t) : Summable fun t : ℝ => n t / ‖(1 / 2 + t * I : ℂ)‖ ^ 2 :=
  summable_rho (fun _ => by positivity) (by simpa using h.summable)

theorem summable_sq {n : ℝ → ℂ} (h : Sparse n) (s : ℂ) : Summable fun t : ℝ => n t / (s - 1 / 2 - t * I) ^ 2 :=
  (h.summable_mul small_sq (up s)).neg.congr fun t => by
    rw [show s - 1 / 2 - t * I = (up s - t) * I by unfold up; linear_combination (s - 1 / 2) * I_sq]; simp [mul_pow, div_eq_mul_inv]

theorem explicit (F : LFun.Formula 1 1 1 fun t => n t) (d : ContDiff ℝ ∞ A) (c : HasCompactSupport A) (p : tsupport A ⊆ Ioi 0) :
    HasSum (fun t => n t * tilde A t) ((∫ ξ, A ξ) + (∫ ξ, Real.exp ξ * A ξ) - ∫ ξ, A ξ ∂primeMeasure : ℝ) := by
  obtain ⟨g, S, h⟩ := exists_waves (A := fun ξ => A ξ * ξ⁻¹) (contDiff_iff_contDiffAt.2 fun ξ => by
    by_cases m : ξ ∈ tsupport A
    · exact d.contDiffAt.mul (contDiffAt_inv _ (p m).out.ne')
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 m).mono fun x e => by simp [e])) c.mul_right
  have e (ξ : ℝ) : max ξ 0 * (A ξ * ξ⁻¹) = A ξ := by
    by_cases z : A ξ = 0
    · simp [z]
    · have := (p (subset_tsupport _ z)).out; rw [max_eq_left this.le]; field_simp
  have key (z : ℂ) (μ : Measure ℝ) [SFinite μ] (i : Integrable (rampExponential (2 - z)) μ) :
      Integrable (fun y => g y * ∫ ξ, rampExponential (S y - z) ξ ∂μ) ∧ ∫ ξ, A ξ * exp (z * ξ) ∂μ = ∫ y, g y * ∫ ξ, rampExponential (S y - z) ξ ∂μ := by
    have r (s) (ξ : ℝ) : (max ξ 0 : ℝ) * exp (z * ξ) * exp (-s * ξ) = rampExponential (s - z) ξ := by rw [← expTestFunction_mul_exp, rampExponential]; ring
    have := h.swap (μ := μ) (w := fun ξ => (max ξ 0 : ℝ) * exp (z * ξ)) (by simpa only [r])
    simp only [r] at this
    simpa only [mul_right_comm _ (exp _), ← ofReal_mul, e] using this
  have vol (z : ℂ) (l : z.re < 2) : Integrable (fun y => g y * (S y - z)⁻¹ ^ 2) ∧ ∫ ξ, A ξ * exp (z * ξ) = ∫ y, g y * (S y - z)⁻¹ ^ 2 := by
    simpa [fun y => integral_expTestFunction (s := S y - z) (by simpa [h.re])] using key z volume (integrable_rampExponential (by simpa))
  obtain ⟨i₀, e₀⟩ := vol 0 (by simp)
  obtain ⟨i₁, e₁⟩ := vol 1 (by simp)
  obtain ⟨i₂, e₂⟩ := key 0 primeMeasure (integrable_expTestFunction_primeMeasure (by simp))
  simp only [zero_mul, exp_zero, mul_one, one_mul] at e₀ e₁ e₂
  simp only [tilde, fun t : ℝ => (vol (1 / 2 + t * I) (by norm_num)).2, ofReal_sub, ofReal_add, ← integral_complex_ofReal, ofReal_mul,
    ofReal_exp, mul_comm (exp _), e₀, e₁, e₂, ← integral_const_mul (n _ : ℂ)]
  rw [← integral_add i₀ i₁, ← integral_sub (i₀.fun_add i₁) i₂]
  have sum := summable_of_sparse F.sparse
  refine hasSum_integral sum (h.decay.const_mul 4) (fun t => ((vol (1 / 2 + t * I) (by norm_num)).1.const_mul _).1) (fun t y => ?_) fun y => ?_
  · grw [norm_mul, norm_mul, norm_pow, norm_inv_sub_rho (h.re y).ge, Complex.norm_natCast]; exact le_of_eq (by ring)
  have l : 1 < (S y).re := by simp [h.re]
  convert (summable_sq F.sparse (S y)).hasSum.mul_left (g y) using 1
  · ext t; rw [inv_pow, sub_sub]; ring
  · have := integral_expTestFunction_mul_eq_LSeries F.measurable F.bound l
    rw [F.eq _ l]
    simp only [Pi.one_apply, mul_one, sub_zero, inv_pow] at this ⊢
    rw [this]; ring

end GaussianFoundations.Zeros.Zeta
