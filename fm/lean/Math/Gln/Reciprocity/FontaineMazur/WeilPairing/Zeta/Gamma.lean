import Mathlib

open Complex Filter MeasureTheory Set Topology

namespace FontaineMazurTheory.Weil.Zeta

theorem one_sub_exp_pos {v : ℝ} (hv : 0 < v) : 0 < 1 - Real.exp (-2 * v) := by
  simpa using hv

theorem inv_one_sub_exp_le {v : ℝ} (hv : 0 < v) : (1 - Real.exp (-2 * v))⁻¹ ≤ 1 + (2 * v)⁻¹ := by
  have : Real.exp (-2 * v) ≤ (2 * v + 1)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ (by positivity) (Real.add_one_le_exp _)
  have eq : (1 + (2 * v)⁻¹)⁻¹ = 1 - (2 * v + 1)⁻¹ := by field
  rw [inv_le_comm₀ (one_sub_exp_pos hv) (by positivity), eq]
  linarith

noncomputable def gaussKernel (s : ℂ) (v : ℝ) : ℂ :=
  (exp (-s * v) - Real.exp (-v)) / (1 - Real.exp (-2 * v) : ℝ)

theorem norm_gaussKernel_le {s : ℂ} (hs : 1 ≤ s.re) {v : ℝ} (hv : 0 < v) :
    ‖gaussKernel s v‖ ≤ ‖s - 1‖ * (2 * Real.exp (-2⁻¹ * v)) := by
  have mean : ‖exp (-s * v) - Real.exp (-v)‖ ≤ Real.exp (-v) * v * ‖s - 1‖ := by
    have := (convex_halfSpace_re_ge 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℂ => exp (-s * v)) (C := Real.exp (-v) * v) (x := 1) (y := s)
      (fun z _ => ((hasDerivAt_neg z).mul_const (v : ℂ)).cexp.hasDerivWithinAt)
      (fun z (hz : 1 ≤ z.re) => by simpa [norm_exp, abs_of_pos hv, hv] using hz) (le_refl (1 : ℝ)) hs
    simpa using this
  rw [gaussKernel, norm_div, Complex.norm_of_nonneg (one_sub_exp_pos hv).le, div_eq_mul_inv]
  have := one_sub_exp_pos hv
  calc _ ≤ Real.exp (-v) * v * ‖s - 1‖ * (1 + (2 * v)⁻¹) := by grw [mean, inv_one_sub_exp_le hv]
    _ = ‖s - 1‖ * (2 * (Real.exp (-v) * (v / 2 + 1 / 4))) := by field
    _ ≤ ‖s - 1‖ * (2 * (Real.exp (-v) * Real.exp (v / 2))) := by
        gcongr
        linarith [Real.add_one_le_exp (v / 2)]
    _ = _ := by
        rw [← Real.exp_add]
        ring_nf

theorem integrableOn_gaussKernel {s : ℂ} (hs : 1 ≤ s.re) : IntegrableOn (gaussKernel s) (Ioi 0) :=
  (((exp_neg_integrableOn_Ioi 0 (b := 2⁻¹) (by norm_num)).const_mul 2).const_mul ‖s - 1‖).mono'
    (Measurable.aestronglyMeasurable (by unfold gaussKernel; fun_prop))
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ => norm_gaussKernel_le hs)

theorem integral_beta {s : ℂ} (hs : 0 < s.re) {h : ℝ} (hh : 0 < h) :
    ∫ v : ℝ in Ioi 0, 2 * (exp (-s * v) * ((1 - Real.exp (-2 * v)) ^ (h - 1) : ℝ)) =
      Gamma (s / 2) * Gamma h / Gamma (s / 2 + h) := by
  have image : (fun v : ℝ => Real.exp (-2 * v)) '' Ioi 0 = Ioo 0 1 := by
    ext x
    refine ⟨?_, fun hx => ⟨-Real.log x / 2, ?_, ?_⟩⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Real.exp_pos _, by simpa using hv⟩
    · simpa using Real.log_neg hx.1 hx.2
    · simp [mul_div_cancel₀, Real.exp_log hx.1]
  rw [← betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa), betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← image,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun v _ => ((hasDerivAt_id' v).const_mul (-2)).exp.hasDerivWithinAt)
      (fun x _ y _ h => by simpa using h)]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  rw [ofReal_cpow (one_sub_exp_pos hv).le, cpow_def_of_ne_zero (x := Real.exp (-2 * v)) (by simp),
    ← ofReal_log (Real.exp_nonneg _), Real.log_exp, abs_mul, Real.abs_exp,
    show -s * v = -2 * v + -2 * v * (s / 2 - 1) by ring, exp_add]
  simp
  ring

theorem differentiableAt_Gamma_of_re_pos {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gamma s :=
  differentiableAt_Gamma s fun m h => by
    subst h
    exact hs.not_ge (by simp)

theorem digamma_half_eq {s : ℂ} (hs : 1 ≤ s.re) :
    digamma (s / 2) = digamma (1 / 2) - 2 * ∫ v in Ioi 0, gaussKernel s v := by
  have pos : 0 < s.re := by linarith
  have left : Tendsto (fun h : ℝ => ∫ v in Ioi 0, gaussKernel s v *
      ((1 - Real.exp (-2 * v)) ^ h : ℝ)) (𝓝[>] 0) (𝓝 (∫ v in Ioi 0, gaussKernel s v)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun h => Measurable.aestronglyMeasurable (by unfold gaussKernel; fun_prop)) ?_
      (integrableOn_gaussKernel hs).norm ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have := one_sub_exp_pos hv
      rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Real.rpow_le_one this.le (by simpa using Real.exp_nonneg _) hh.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have := (Real.continuous_const_rpow (one_sub_exp_pos hv).ne').tendsto 0
      simpa using (this.ofReal.const_mul (gaussKernel s v)).mono_left nhdsWithin_le_nhds
  have quotient {z : ℂ} (hz : 0 < z.re) :
      HasDerivAt (fun h : ℝ => Gamma z / Gamma (z + h)) (-digamma z) 0 := by
    have ne := Gamma_ne_zero_of_re_pos hz
    have : HasDerivAt (fun h : ℂ => Gamma (z + h)) (deriv Gamma z) (0 : ℝ) :=
      HasDerivAt.comp_const_add _ _ (by simpa using (differentiableAt_Gamma_of_re_pos hz).hasDerivAt)
    refine ((hasDerivAt_const _ (Gamma z)).div this (by simpa)).comp_ofReal.congr_deriv ?_
    simp [digamma_def, logDeriv_apply, field]
  have one : Tendsto (fun h : ℝ => Gamma (h + 1)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun h : ℝ => (h : ℂ) + 1) (𝓝 0) (𝓝 1) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    simpa [Function.comp_def] using ((differentiableAt_Gamma_of_re_pos (s := 1)
      (by simp)).continuousAt.tendsto.comp this).mono_left nhdsWithin_le_nhds
  have right := one.mul
    ((quotient (z := s / 2) (by simpa)).sub (quotient (z := 1 / 2) (by simp))).tendsto_slope_zero_right
  have := tendsto_nhds_unique_of_eventuallyEq (left.const_mul 2) right ?_
  · linear_combination this
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have integrable {z : ℂ} (hz : 0 < z.re) := Integrable.of_integral_ne_zero <|
    (integral_beta hz hh).trans_ne <| div_ne_zero
      (mul_ne_zero (Gamma_ne_zero_of_re_pos (by simpa)) (Gamma_ne_zero_of_re_pos (by simpa)))
      (Gamma_ne_zero_of_re_pos (by simp; positivity))
  have both := integral_sub (integrable pos) (integrable (z := 1) (by simp))
  rw [integral_beta pos hh, integral_beta (s := 1) (by simp) hh] at both
  rw [← integral_const_mul]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_) (both.trans ?_)
  · simp only [gaussKernel, Real.rpow_sub_one (one_sub_exp_pos hv).ne', ofReal_div, ofReal_exp,
      ofReal_neg, neg_one_mul]
    ring
  · have ne : (h : ℂ) ≠ 0 := by simpa using hh.ne'
    simp only [Gamma_add_one _ ne, Pi.sub_apply, zero_add, ofReal_zero, add_zero,
      div_self (Gamma_ne_zero_of_re_pos (s := s / 2) (by simpa)),
      div_self (Gamma_ne_zero_of_re_pos (s := 1 / 2) (by simp)), real_smul, ofReal_inv]
    generalize Gamma (s / 2 + h) = a, Gamma (1 / 2 + h) = b
    field

noncomputable def gammaTerm (s : ℂ) : ℂ :=
  -(Real.log (4 * Real.pi) + Real.eulerMascheroniConstant : ℝ) / 2 - ∫ v in Ioi 0, gaussKernel s v

theorem hasDerivAt_Gammaℝ {s : ℂ} (hs : 1 ≤ s.re) :
    HasDerivAt Gammaℝ (Gammaℝ s * gammaTerm s) s := by
  have pos : 0 < (s / 2).re := by simp; linarith
  have first := ((hasDerivAt_neg s).div_const 2).const_cpow (c := Real.pi) (by simp)
  have second := (differentiableAt_Gamma_of_re_pos pos).hasDerivAt.comp s
    ((hasDerivAt_id' s).div_const 2)
  refine (first.mul second).congr_deriv ?_
  have eq := digamma_half_eq hs
  rw [digamma_one_half, digamma_def, logDeriv_apply, div_eq_iff (Gamma_ne_zero_of_re_pos pos)] at eq
  have log : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by simp) (by simp), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    simp
  rw [eq, gammaTerm, Gammaℝ_def, log]
  simp [ofReal_log Real.pi_pos.le]
  ring

theorem gammaTerm_add_one {s : ℂ} (hs : 1 ≤ s.re) : gammaTerm (s + 1) =
    gammaTerm s + ∫ v : ℝ in Ioi 0, ((1 + Real.exp (-v))⁻¹ : ℝ) * exp (-s * v) := by
  have := integral_sub (integrableOn_gaussKernel hs)
    (integrableOn_gaussKernel (s := s + 1) (by simp; linarith))
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun v : ℝ => ((1 + Real.exp (-v))⁻¹ : ℝ) * exp (-s * v))] at this
  · rw [this, gammaTerm, gammaTerm]
    ring
  intro v hv
  have ne : ((1 + Real.exp (-v) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  simp only [gaussKernel, ← sub_div, ofReal_inv, inv_mul_eq_div]
  rw [div_eq_div_iff (ofReal_ne_zero.2 (one_sub_exp_pos hv).ne') ne,
    show -(s + 1) * v = -s * v + -v by ring, show -2 * v = -v + -v by ring, exp_add, Real.exp_add]
  push_cast
  ring

end FontaineMazurTheory.Weil.Zeta
