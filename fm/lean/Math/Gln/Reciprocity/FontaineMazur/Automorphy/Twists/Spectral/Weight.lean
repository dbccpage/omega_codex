import Mathlib

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped FourierTransform

namespace FontaineMazurTheory.Automorphy.Twists

def onLine (F : ℂ → ℂ) (κ t τ : ℝ) : ℂ := F (κ + τ * I) * exp ((κ + τ * I) ^ 2 - (κ + τ * I) * t)

def lineIntegral (F : ℂ → ℂ) (κ t : ℝ) : ℂ := ∫ τ, onLine F κ t τ

structure OnStrip (a b C : ℝ) (F : ℂ → ℂ) : Prop where
  differentiable : ∀ s : ℂ, s.re ∈ Icc a b → DifferentiableAt ℂ F s
  le : ∀ s : ℂ, s.re ∈ Icc a b → ‖F s‖ ≤ C * Real.exp (s.im ^ 2 / 2)

theorem onLine_add (F : ℂ → ℂ) (κ t u τ : ℝ) : onLine F κ (t + u) τ = onLine F κ t τ * exp (-((κ + τ * I) * u)) := by
  simp only [onLine, mul_assoc, ← exp_add]
  congr 2; push_cast; ring

theorem lineIntegral_eq_fourier (F : ℂ → ℂ) (κ t : ℝ) :
    lineIntegral F κ t = exp (-(κ * t)) * 𝓕 (onLine F κ 0) (t / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul, lineIntegral]
  congr 1; ext τ
  conv_lhs => rw [← zero_add t, onLine_add, mul_comm]
  rw [smul_eq_mul, ← mul_assoc, ← exp_add]
  congr 2; push_cast; field_simp; ring

namespace OnStrip

variable {a b C κ κ' : ℝ} {F : ℂ → ℂ} (h : OnStrip a b C F)
include h

theorem norm_onLine_le (hκ : κ ∈ Icc a b) (t τ : ℝ) :
    ‖onLine F κ t τ‖ ≤ C * Real.exp (κ ^ 2 - κ * t) * Real.exp (-2⁻¹ * τ ^ 2) := by
  grw [onLine, norm_mul, h.le _ (by simpa using hκ), norm_exp, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine le_of_eq (congrArg _ (congrArg _ ?_))
  simp [sq]; ring

theorem continuous_onLine (hκ : κ ∈ Icc a b) (t : ℝ) : Continuous (onLine F κ t) :=
  .mul (continuous_iff_continuousAt.2 fun τ =>
    (h.differentiable (κ + τ * I) (by simpa using hκ)).continuousAt.comp (f := fun τ : ℝ => κ + τ * I) (by fun_prop))
    (by fun_prop)

theorem integrable (hκ : κ ∈ Icc a b) (t : ℝ) : Integrable (onLine F κ t) :=
  ((integrable_exp_neg_mul_sq (by norm_num)).const_mul _).mono' (h.continuous_onLine hκ t).aestronglyMeasurable
    (.of_forall (h.norm_onLine_le hκ t))

theorem lineIntegral_eq (hκ : κ ∈ Icc a b) (hκ' : κ' ∈ Icc a b) (t : ℝ) : lineIntegral F κ t = lineIntegral F κ' t := by
  have sub := uIcc_subset_Icc hκ hκ'
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image (f := fun x => C * Real.exp (x ^ 2 - x * t))
    (by fun_prop)
  have edge (e : ℝ → ℝ) (he : ∀ T, e T ^ 2 = T ^ 2) : Tendsto (fun T => ∫ x in κ..κ', onLine F x t (e T)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun T => B * Real.exp (-2⁻¹ * T ^ 2) * |κ' - κ|)
      (fun T => intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_) ?_
    · have hx := sub (uIoc_subset_uIcc hx)
      exact he T ▸ (h.norm_onLine_le hx t _).trans (mul_le_mul_of_nonneg_right (hB ⟨x, hx, rfl⟩) (by positivity))
    · simpa using ((Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (r := -2⁻¹) (by norm_num))).const_mul B).mul_const |κ' - κ|
  have side {x} (hx : x ∈ Icc a b) :=
    (intervalIntegral_tendsto_integral (h.integrable hx t) tendsto_neg_atTop_atBot tendsto_id).const_smul I
  have := tendsto_nhds_unique ((((edge (-·) neg_sq).sub (edge id fun _ => rfl)).add (side hκ')).sub (side hκ))
    (tendsto_const_nhds.congr fun T => (integral_boundary_rect_eq_zero_of_differentiableOn
      (fun s => F s * exp (s ^ 2 - s * t)) ⟨κ, -T⟩ ⟨κ', T⟩ fun s hs =>
        ((h.differentiable s (sub hs.1)).mul (by fun_prop)).differentiableWithinAt).symm)
  simpa [sub_eq_zero, lineIntegral, eq_comm (a := ∫ τ, onLine F κ t τ)] using this

theorem norm_lineIntegral_le (hκ : κ ∈ Icc a b) (hκ' : κ' ∈ Icc a b) (t : ℝ) :
    ‖lineIntegral F κ t‖ ≤ C * (Real.exp (κ' ^ 2) * √(2 * Real.pi)) * Real.exp (-(κ' * t)) := by
  rw [h.lineIntegral_eq hκ hκ']
  refine (norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq (by norm_num)).const_mul _)
    (.of_forall (h.norm_onLine_le hκ' t))).trans_eq ?_
  rw [integral_const_mul, integral_gaussian, sub_eq_add_neg, Real.exp_add, div_inv_eq_mul, mul_comm Real.pi]
  ring

theorem continuous (hκ : κ ∈ Icc a b) : Continuous (lineIntegral F κ) := by
  have : Continuous (𝓕 (onLine F κ 0)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner (h.integrable hκ 0)
  rw [funext (lineIntegral_eq_fourier F κ)]
  fun_prop

theorem exists_ne_zero (hκ : κ ∈ Icc a b) (hκ' : κ' ∈ Icc a b) (ne : F κ' ≠ 0) : ∃ t, lineIntegral F κ t ≠ 0 := by
  by_contra! zero
  have eq : 𝓕 (onLine F κ' 0) = 0 := funext fun t => by
    have := zero (t * (2 * Real.pi))
    rw [h.lineIntegral_eq hκ hκ', lineIntegral_eq_fourier] at this
    simpa using this
  have := (h.integrable hκ' 0).fourierInv_fourier_eq (eq ▸ integrable_zero ..)
    ((h.continuous_onLine hκ' 0).continuousAt (x := 0))
  rw [eq] at this
  simp [Real.fourierInv_eq, onLine, ne] at this

end OnStrip

variable {ι κ : Type} [Fintype κ] {b : ι → ℝ}

theorem one_sub_mem_slitPlane {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : 1 - z ∈ slitPlane :=
  mem_slitPlane_of_norm_lt_one (z := -z) (by rw [norm_neg]; linarith)

private theorem norm_sum_log_le {z : κ → ℂ} {b : ℝ} (half : b ≤ 1 / 2) (le : ∀ i, ‖z i‖ ≤ b) :
    ‖∑ i, -log (1 - z i)‖ ≤ Fintype.card κ * (3 / 2 * b) := by
  refine (norm_sum_le_of_le _ (n := fun _ => 3 / 2 * b) fun i _ => ?_).trans (by simp)
  grw [norm_neg, sub_eq_add_neg, norm_log_one_add_half_le_self (by grw [norm_neg, le, half]), norm_neg, le]

theorem hasProd_euler {z : ι → κ → ℂ} (sum : Summable b) (half : ∀ v, b v ≤ 1 / 2) (le : ∀ v i, ‖z v i‖ ≤ b v) :
    HasProd (fun v => (∏ i, (1 - z v i))⁻¹) (exp (∑' v, ∑ i, -log (1 - z v i))) := by
  refine (((sum.mul_left _).mul_left _).of_norm_bounded fun v => norm_sum_log_le (half v) (le v)).hasSum.cexp.congr_fun
    fun v => ?_
  simp only [Function.comp_apply, exp_sum, exp_neg, Finset.prod_inv_distrib,
    exp_log (slitPlane_ne_zero (one_sub_mem_slitPlane ((le v _).trans (half v))))]

theorem exists_euler {U : Set ℂ} (hU : IsOpen U) {z : ℂ → ι → κ → ℂ} (hz : ∀ v i, Differentiable ℂ (z · v i))
    (sum : Summable b) (half : ∀ v, b v ≤ 1 / 2) (le : ∀ s ∈ U, ∀ v i, ‖z s v i‖ ≤ b v) :
    ∃ (L : ℂ → ℂ) (C : ℝ), DifferentiableOn ℂ L U ∧
      ∀ s ∈ U, L s ≠ 0 ∧ ‖L s‖ ≤ C ∧ HasProd (fun v => (∏ i, (1 - z s v i))⁻¹) (L s) := by
  have sum' := (sum.mul_left (3 / 2)).mul_left (Fintype.card κ : ℝ)
  have bound (v s hs) := norm_sum_log_le (half v) (le s hs v)
  exact ⟨_, _, (differentiableOn_tsum_of_summable_norm sum' (fun v => .fun_sum fun i _ =>
    (((hz v i).const_sub 1).differentiableOn.clog fun s hs => one_sub_mem_slitPlane ((le s hs v i).trans (half v))).neg)
    hU bound).cexp, fun s hs => ⟨exp_ne_zero _, (norm_exp_le_exp_norm _).trans
      (Real.exp_le_exp.2 (tsum_of_norm_bounded sum'.hasSum fun v => bound v s hs)), hasProd_euler sum half (le s hs)⟩⟩

end FontaineMazurTheory.Automorphy.Twists
