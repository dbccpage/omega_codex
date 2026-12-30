import Mathlib

noncomputable section
namespace AutomorphicGLn.Converse.Average
open Complex Filter Set MeasureTheory Topology
open scoped ContDiff FourierTransform Real

section
variable {g : ℂ → ℂ} {a b C : ℝ}
  (hg : ∀ s : ℂ, s.re ∈ Icc a b → DifferentiableAt ℂ g s ∧ ‖g s‖ ≤ C * (1 + s.im ^ 2)⁻¹)
include hg

theorem integrable_line {x : ℝ} (hx : x ∈ Icc a b) : Integrable fun t : ℝ => g (x + t * I) := by
  have h (t : ℝ) := hg (x + t * I) (by simpa using hx)
  refine (integrable_inv_one_add_sq.const_mul C).mono' (Continuous.aestronglyMeasurable ?_)
    (.of_forall fun t => by simpa using (h t).2)
  exact continuous_iff_continuousAt.2 fun t =>
    (h t).1.continuousAt.comp (f := fun t : ℝ => (x + t * I : ℂ)) (by fun_prop)

theorem shift_line (hab : a ≤ b) : ∫ t : ℝ, g (b + t * I) = ∫ t : ℝ, g (a + t * I) := by
  have side {f : ℝ → ℝ} (hf : ∀ T, f T ^ 2 = T ^ 2) : Tendsto (fun T => ∫ x : ℝ in a..b, g (x + f T * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun T => C * (1 + T ^ 2)⁻¹ * |b - a|)
      (fun T => intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_) ?_
    · rw [uIoc_of_le hab] at hx
      simpa [hf] using (hg (x + f T * I) (by simpa using Ioc_subset_Icc_self hx)).2
    · simpa using (((tendsto_atTop_add_const_left _ (1 : ℝ)
        (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop).const_mul C).mul_const |b - a|
  have line {x} (hx : x ∈ Icc a b) :=
    (intervalIntegral_tendsto_integral (integrable_line hg hx) tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have lim := (((side neg_sq).sub (side fun _ => rfl)).add (line ⟨hab, le_rfl⟩)).sub (line ⟨le_rfl, hab⟩)
  have := tendsto_nhds_unique (lim.congr (f₂ := fun _ => 0) fun T =>
    integral_boundary_rect_eq_zero_of_differentiableOn g ⟨a, -T⟩ ⟨b, T⟩ fun s hs =>
      (hg s (uIcc_of_le hab ▸ hs.1)).1.differentiableWithinAt) tendsto_const_nhds
  exact mul_left_cancel₀ I_ne_zero (by linear_combination this)

end

def laplace (φ : ℝ → ℂ) (s : ℂ) : ℂ := ∫ x : ℝ, φ x * exp (s * x)

variable {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
include hφ hc

theorem integrable_mul {f : ℝ → ℂ} (hf : Continuous f) : Integrable fun x => φ x * f x :=
  (hφ.continuous.mul hf).integrable_of_hasCompactSupport hc.mul_right

theorem integrable_norm_mul {f : ℝ → ℝ} (hf : Continuous f) : Integrable fun x => ‖φ x‖ * f x :=
  (hφ.continuous.norm.mul hf).integrable_of_hasCompactSupport hc.norm.mul_right

theorem differentiable_laplace : Differentiable ℂ (laplace φ) := fun s => by
  have := hφ.continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun z (x : ℝ) => φ x * (exp (z * x) * x))
    (bound := fun x => ‖φ x‖ * (Real.exp ((‖s‖ + 1) * ‖x‖) * ‖x‖)) (Metric.ball_mem_nhds s one_pos)
    (.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop)) (integrable_mul hφ hc (by fun_prop))
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x z hz => ?_) (integrable_norm_mul hφ hc (by fun_prop))
    (.of_forall fun x z _ => (hasDerivAt_mul_const (x : ℂ)).cexp.const_mul _)).2.differentiableAt
  grw [norm_mul, norm_mul, norm_exp_le_exp_norm, norm_mul, norm_real, (norm_lt_of_mem_ball hz).le]

theorem laplace_deriv (s : ℂ) : s * laplace φ s = -laplace (deriv φ) s := by
  have d := contDiff_infty_iff_deriv.1 hφ
  rw [laplace, laplace, ← integral_const_mul, ← integral_mul_deriv_eq_deriv_mul_of_integrable
    (v := fun x : ℝ => exp (s * x)) (v' := fun x : ℝ => exp (s * x) * s) (fun x _ => (d.1 x).hasDerivAt)
    (fun x _ => (hasDerivAt_const_mul s).cexp.comp_ofReal) (integrable_mul hφ hc (by fun_prop))
    (integrable_mul d.2 hc.deriv (by fun_prop)) (integrable_mul hφ hc (by fun_prop))]
  congr 1; ext x; ring

theorem laplace_decay (l : ℕ) : ∃ C, ∀ s : ℂ, |s.re| ≤ 1 → (1 + ‖s‖) ^ l * ‖laplace φ s‖ ≤ C := by
  induction l generalizing φ with
  | zero =>
    refine ⟨∫ x, ‖φ x‖ * Real.exp |x|, fun s hs => ?_⟩
    rw [pow_zero, one_mul]
    refine norm_integral_le_of_norm_le (integrable_norm_mul hφ hc (by fun_prop)) (.of_forall fun x => ?_)
    grw [norm_mul, norm_exp, re_mul_ofReal, le_abs_self (s.re * x), abs_mul, hs, one_mul]
  | succ l ih =>
    obtain ⟨C, h⟩ := ih hφ hc
    obtain ⟨C', h'⟩ := ih (contDiff_infty_iff_deriv.1 hφ).2 hc.deriv
    refine ⟨C + C', fun s hs => le_of_eq_of_le ?_ (add_le_add (h s hs) (h' s hs))⟩
    rw [← norm_neg (laplace (deriv φ) s), ← laplace_deriv hφ hc, norm_mul]; ring

theorem fourier_inversion (y : ℝ) : ∫ t : ℝ, laplace φ (t * I) * exp (-(t * I) * y) = 2 * π * φ y := by
  have e := Measure.integral_comp_div (fun v : ℝ => exp (↑(-2 * π * v * y) * I) • 𝓕⁻ φ v) (2 * π)
  rw [← Real.fourier_real_eq_integral_exp_smul, hφ.continuous.fourier_fourierInv_eq
    (hc.toSchwartzMap hφ).integrable (𝓕 (hc.toSchwartzMap hφ)).integrable, abs_of_pos Real.two_pi_pos] at e
  refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) (e.trans (by simp))
  simp only [Real.fourierInv_eq', laplace, smul_eq_mul]
  rw [mul_comm]; congr 2
  · push_cast; field_simp
  · ext x; rw [mul_comm]; congr 2
    simp; field_simp

theorem laplace_inversion (y : ℝ) : ∫ t : ℝ, laplace φ (1 + t * I) * exp (-(1 + t * I) * y) = 2 * π * φ y := by
  have := fourier_inversion (φ := fun x => φ x * exp x) (hφ.mul (contDiff_exp.comp ofRealCLM.contDiff)) hc.mul_right y
  refine mul_right_cancel₀ (exp_ne_zero y) ?_
  rw [mul_assoc _ (φ y), ← this, ← integral_mul_const]
  simp only [laplace, mul_assoc, ← exp_add]
  congr 1; ext t; ring_nf

theorem smooth_sum_le (l : ℕ) {δ : ℝ} (hδ : δ ∈ Icc 0 1) {ι : Type} [Countable ι] (d : ι → ℝ) :
    ∃ C ≥ 0, ∀ (a : ι → ℂ) (f : ℂ → ℂ) (X y : ℝ), 0 ≤ X → (∀ s : ℂ, s.re = 1 → HasSum (fun i => a i * exp (-s * d i)) (f s)) →
      (∀ s : ℂ, s.re ∈ Icc (-δ) 1 → DifferentiableAt ℂ f s ∧ ‖f s‖ ≤ X * (1 + ‖s‖) ^ l) →
      ‖∑' i, a i * φ (d i - y)‖ ≤ C * X * Real.exp (-δ * y) := by
  obtain ⟨C, hC⟩ := laplace_decay hφ hc (l + 2)
  have C0 : 0 ≤ C := le_trans (by positivity) (hC 0 (by simp))
  have D := differentiable_laplace hφ hc
  have ab {s : ℂ} (hs : s.re ∈ Icc (-δ) 1) : |s.re| ≤ 1 := abs_le.2 ⟨by linarith [hδ.2, hs.1], hs.2⟩
  have le : -δ ≤ 1 := by linarith [hδ.1]
  have dec {s : ℂ} (hs : s.re ∈ Icc (-δ) 1) : (1 + ‖s‖) ^ l * ‖laplace φ s‖ ≤ C * (1 + s.im ^ 2)⁻¹ := by
    have : 1 + s.im ^ 2 ≤ (1 + ‖s‖) ^ 2 := by nlinarith [abs_le.1 (abs_im_le_norm s), norm_nonneg s]
    grw [le_mul_inv_iff₀ (by positivity), this, ← hC s (ab hs)]; apply le_of_eq; ring
  refine ⟨C / 2, by positivity, fun a f X y X0 sum hf => ?_⟩
  let g (s : ℂ) := exp (s * y) * (f s * laplace φ s)
  have bd {s : ℂ} (hs : s.re ∈ Icc (-δ) 1) : ‖g s‖ ≤ Real.exp (s.re * y) * X * C * (1 + s.im ^ 2)⁻¹ := by
    simp only [g, norm_mul, norm_exp, re_mul_ofReal, mul_assoc]
    grw [(hf s hs).2, mul_assoc, dec hs]
  have sh := shift_line (g := g) (C := Real.exp |y| * X * C) (fun s hs => ⟨by have := (hf s hs).1; fun_prop,
    by grw [bd hs, le_abs_self (s.re * y), abs_mul, ab hs, one_mul]⟩) le
  have int := integrable_line (g := laplace φ) (C := C) (fun s hs => ⟨D s,
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))).trans (dec hs)⟩) ⟨le, le_rfl⟩
  rw [ofReal_one] at sh int
  have key : HasSum (fun i => ∫ t : ℝ, a i * (laplace φ (1 + t * I) * exp (-(1 + t * I) * (d i - y : ℝ))))
      (∫ t : ℝ, g (1 + t * I)) := by
    have := D.continuous
    refine hasSum_integral_of_dominated_convergence
      (fun i (t : ℝ) => ‖a i * exp (-1 * d i)‖ * (Real.exp y * ‖laplace φ (1 + t * I)‖))
      (fun i => Continuous.aestronglyMeasurable (by fun_prop)) (fun i => .of_forall fun t => le_of_eq ?_)
      (.of_forall fun t => (sum 1 rfl).summable.norm.mul_right _) ?_ (.of_forall fun t => ?_)
    · simp [norm_exp, sub_eq_add_neg, Real.exp_add]; ring
    · simp only [tsum_mul_right]; exact (int.norm.const_mul _).const_mul _
    · refine (((sum (1 + t * I) (by simp)).mul_right _).mul_left _).congr_fun fun i => ?_
      rw [show -(1 + t * I) * (d i - y : ℝ) = (1 + t * I) * y + -(1 + t * I) * d i by push_cast; ring, exp_add]; ring
  simp only [integral_const_mul, laplace_inversion hφ hc, sh] at key
  simp only [mul_left_comm (a _)] at key
  have := norm_integral_le_of_norm_le (f := fun t : ℝ => g ((-δ : ℝ) + t * I))
    (integrable_inv_one_add_sq.const_mul (Real.exp (-δ * y) * X * C))
    (.of_forall fun t => by simpa using bd (s := (-δ : ℝ) + t * I) (by simpa using le))
  rw [← key.tsum_eq, tsum_mul_left, integral_const_mul, integral_univ_inv_one_add_sq, norm_mul, norm_mul,
    Complex.norm_of_nonneg Real.pi_pos.le, norm_ofNat] at this
  exact le_of_mul_le_mul_left (by linarith) Real.pi_pos

end AutomorphicGLn.Converse.Average
