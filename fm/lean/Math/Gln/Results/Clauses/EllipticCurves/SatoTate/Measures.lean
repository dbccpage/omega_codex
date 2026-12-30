import Gln.Results.Clauses.EllipticCurves.SatoTate.MeasureSteps
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Set Polynomial Polynomial.Chebyshev

namespace MainClauses.ArithmeticGeometry.Law

namespace Meas

theorem map_cos (g : ℝ → ENNReal) :
    ((volume.restrict (Icc 0 π)).withDensity fun θ => ENNReal.ofReal (sin θ) * g (cos θ)).map cos
      = (volume.restrict (Icc (-1) 1)).withDensity g := by
  ext s hs
  have hs' : MeasurableSet (cos ⁻¹' s) := measurable_cos hs
  have e : s ∩ Icc (-1) 1 = cos '' (cos ⁻¹' s ∩ Icc 0 π) := by
    rw [image_preimage_inter, bijOn_cos.image_eq]
  rw [Measure.map_apply measurable_cos hs, withDensity_apply _ hs', withDensity_apply _ hs,
    Measure.restrict_restrict hs', Measure.restrict_restrict hs, e,
    lintegral_image_eq_lintegral_abs_deriv_mul (hs'.inter measurableSet_Icc)
      (fun x _ => (hasDerivAt_cos x).hasDerivWithinAt) (injOn_cos.mono inter_subset_right)]
  refine setLIntegral_congr_fun (hs'.inter measurableSet_Icc) fun x hx => ?_
  simp only [abs_neg, abs_of_nonneg (sin_nonneg_of_mem_Icc hx.2)]

theorem map_arc : angles.map cos = arcsineMeasure := by
  rw [arcsineMeasure, ← map_cos, angles, ← withDensity_const]
  congr 1
  refine withDensity_congr_ae ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h := sin_pos_of_mem_Ioo hx
  rw [← ENNReal.ofReal_mul h.le, ← sin_sq, sqrt_sq h.le]
  congr 1
  field_simp

theorem map_semi : (angles.withDensity fun θ => ENNReal.ofReal (2 * sin θ ^ 2)).map cos = semicircle := by
  rw [semicircle, ← map_cos, angles, withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have h := sin_nonneg_of_mem_Icc hx
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul h, ← ENNReal.ofReal_mul (by positivity), ← sin_sq, sqrt_sq h]
  congr 1
  field_simp

theorem map_mixed : ((2⁻¹ : ENNReal) • (angles + Measure.dirac (π / 2))).map cos = mixed := by
  rw [Measure.map_smul, Measure.map_add _ _ measurable_cos, map_arc, Measure.map_dirac' measurable_cos,
    cos_pi_div_two, mixed, add_comm]
  exact measurable_cos.aemeasurable

theorem int_angles (f : ℝ → ℝ) : ∫ θ, f θ ∂angles = π⁻¹ * ∫ θ in 0..π, f θ := by
  rw [angles, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), intervalIntegral.integral_of_le pi_pos.le,
    integral_Icc_eq_integral_Ioc, smul_eq_mul]

theorem int_arc {f : ℝ → ℝ} (hf : Continuous f) : ∫ t, f t ∂arcsineMeasure = π⁻¹ * ∫ θ in 0..π, f (cos θ) := by
  rw [← map_arc, integral_map measurable_cos.aemeasurable hf.aestronglyMeasurable, int_angles]

theorem int_semi {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ t, f t ∂semicircle = π⁻¹ * ∫ θ in 0..π, 2 * sin θ ^ 2 * f (cos θ) := by
  rw [← map_semi, integral_map measurable_cos.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), int_angles]
  congr 2
  ext x
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem integrable_arc {f : ℝ → ℝ} (hf : Continuous f) : Integrable f arcsineMeasure := by
  rw [← map_arc, integrable_map_measure hf.aestronglyMeasurable measurable_cos.aemeasurable, angles]
  exact Integrable.smul_measure (hf.comp continuous_cos).integrableOn_Icc ENNReal.ofReal_ne_top

theorem int_mixed {f : ℝ → ℝ} (hf : Continuous f) : ∫ t, f t ∂mixed = (f 0 + ∫ t, f t ∂arcsineMeasure) / 2 := by
  rw [mixed, integral_smul_measure, integral_add_measure (integrable_dirac (by simp)) (integrable_arc hf), integral_dirac]
  simp [div_eq_inv_mul]

theorem int_cos (k : ℕ) : ∫ θ in (0 : ℝ)..π, cos (k * θ) = if k = 0 then π else 0 := by
  split_ifs with h
  · simp [h]
  · have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hk]
    simp

theorem U_semi (n : ℕ) : ∫ t, (U ℝ n).eval t ∂semicircle = if 0 ∣ n then 1 else 0 := by
  have e : ∀ θ : ℝ, 2 * sin θ ^ 2 * (U ℝ n).eval (cos θ) = cos (n * θ) - cos ((n + 2 : ℕ) * θ) := fun θ => by
    have h := U_real_cos θ n
    have h1 : (n : ℝ) * θ = (n + 1) * θ - θ := by ring
    have h2 : ((n + 2 : ℕ) : ℝ) * θ = (n + 1) * θ + θ := by push_cast; ring
    rw [h2, cos_add, h1, cos_sub]
    push_cast at h
    linear_combination 2 * sin θ * h
  rw [int_semi (Polynomial.continuous _)]
  simp_rw [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), int_cos, int_cos]
  by_cases h : n = 0 <;> simp [h]

theorem T_arc (n : ℕ) : ∫ t, (T ℝ n).eval t ∂arcsineMeasure = if n = 0 then 1 else 0 := by
  rw [int_arc (Polynomial.continuous _)]
  simp_rw [T_real_cos, Int.cast_natCast]
  rw [int_cos]
  by_cases h : n = 0 <;> simp [h]

theorem U_arc (n : ℕ) : ∫ t, (U ℝ n).eval t ∂arcsineMeasure = if 2 ∣ n then 1 else 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using T_arc 0
  | one =>
    have h := T_arc 1
    simp only [Nat.cast_one, T_one, eval_X, one_ne_zero, ite_false] at h
    simp only [Nat.cast_one, U_one, eval_mul, eval_ofNat, eval_X]
    rw [MeasureTheory.integral_const_mul, h]
    simp
  | more n ih _ =>
    have h := T_arc (n + 2)
    push_cast at h ⊢
    rw [U_eq_two_mul_T_add_U]
    simp_rw [eval_add, eval_mul, eval_ofNat]
    rw [integral_add (integrable_arc (by fun_prop)) (integrable_arc (by fun_prop)), MeasureTheory.integral_const_mul, h, ih]
    simp

theorem U_at_zero (n : ℕ) : (U ℝ n).eval 0 = if 4 ∣ n then 1 else if 2 ∣ n then -1 else 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    push_cast
    rw [U_add_two, eval_sub, ih]
    simp only [eval_mul, eval_X, mul_zero, zero_mul]
    split_ifs <;> first | omega | norm_num

theorem U_mixed (n : ℕ) : ∫ t, (U ℝ n).eval t ∂mixed = if 4 ∣ n then 1 else 0 := by
  rw [int_mixed (Polynomial.continuous _), U_arc, U_at_zero]
  split_ifs <;> first | omega | norm_num

theorem prob_of {μ : Measure ℝ} (h : ∫ t, (U ℝ (0 : ℕ)).eval t ∂μ = 1) : IsProbabilityMeasure μ := by
  refine ⟨(ENNReal.toReal_eq_one_iff _).mp ?_⟩
  simpa [Measure.real] using h

instance : IsProbabilityMeasure semicircle := prob_of (by rw [U_semi]; simp)
instance : IsProbabilityMeasure arcsineMeasure := prob_of (by rw [U_arc]; simp)
instance : IsProbabilityMeasure mixed := prob_of (by rw [U_mixed]; simp)
instance : NullSingletonClass semicircle := by rw [semicircle]; infer_instance
instance : NullSingletonClass arcsineMeasure := by rw [arcsineMeasure]; infer_instance

theorem U_complex (μ : Measure ℝ) (n : ℕ) (p : Prop) [Decidable p] (h : ∫ t, (U ℝ n).eval t ∂μ = if p then 1 else 0) :
    ∫ t, (U ℂ n).eval (t : ℂ) ∂μ = if p then 1 else 0 := by
  simp_rw [← complex_ofReal_eval_U]
  rw [integral_complex_ofReal, h]
  split_ifs <;> simp

theorem compl_zero (g : ℝ → ENNReal) : ((volume.restrict (Icc (-1) 1)).withDensity g) (Icc (-1) 1)ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (by rw [Measure.restrict_apply measurableSet_Icc.compl]; simp)

theorem mixed_apply (s : Set ℝ) : mixed s = 2⁻¹ * (Measure.dirac 0 s + arcsineMeasure s) := by
  simp [mixed, mul_add]

theorem mixed_real (s : Set ℝ) [Decidable (0 ∈ s)] : mixed.real s = arcsineMeasure.real s / 2 + if 0 ∈ s then 1 / 2 else 0 := by
  rw [Measure.real, Measure.real, mixed_apply, ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.dirac_apply]
  split_ifs with h
  · simp [h]
    ring
  · simp [h]
    ring

theorem real_Icc {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ t, 0 ≤ g t) {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ((volume.restrict (Icc (-1) 1)).withDensity fun t => ENNReal.ofReal (g t)).real (Icc a b) = ∫ t in a..b, g t := by
  rw [Measure.real, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha hb), intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hg.aestronglyMeasurable]

theorem semi_Icc {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    semicircle.real (Icc a b) = ∫ t in a..b, 2 / π * √(1 - t ^ 2) :=
  real_Icc (by fun_prop) (fun t => by positivity) ha hab hb

theorem arc_Icc {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    arcsineMeasure.real (Icc a b) = (arcsin b - arcsin a) / π := by
  have hd : ∀ x ∈ Ioo a b, HasDerivAt (fun t => arcsin t / π) (1 / (π * √(1 - x ^ 2))) x := fun x hx => by
    have := (hasDerivAt_arcsin (x := x) (by linarith [hx.1]) (by linarith [hx.2])).div_const π
    rwa [div_div, mul_comm] at this
  have hc : Continuous fun t => arcsin t / π := by fun_prop
  rw [arcsineMeasure, real_Icc (by fun_prop) (fun t => by positivity) ha hab hb, sub_div]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.continuousOn hd ?_
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hc.continuousOn ?_ fun x _ => by positivity
  rwa [min_eq_left hab, max_eq_right hab]

theorem semi_scaled (a b : ℝ) : ∫ t in (a / 2)..(b / 2), 2 / π * √(1 - t ^ 2) = ∫ t in a..b, √(4 - t ^ 2) / (2 * π) := by
  have h := intervalIntegral.integral_comp_div (a := a) (b := b) (fun t => 2 / π * √(1 - t ^ 2)) (two_ne_zero (α := ℝ))
  have e : ∀ t : ℝ, √(4 - t ^ 2) / (2 * π) = 2⁻¹ * (2 / π * √(1 - (t / 2) ^ 2)) := fun t => by
    rw [show 4 - t ^ 2 = 2 ^ 2 * (1 - (t / 2) ^ 2) by ring, sqrt_mul (by positivity), sqrt_sq (by positivity)]
    field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul (2⁻¹ : ℝ), h, smul_eq_mul]
  ring

theorem integral_cos_pow_four : ∫ θ in (0 : ℝ)..π, cos θ ^ 4 = 3 / 8 * π := by
  rw [integral_cos_pow (n := 2), integral_cos_sq]
  simp
  ring

theorem integral_cos_pow_six : ∫ θ in (0 : ℝ)..π, cos θ ^ 6 = 5 / 16 * π := by
  rw [integral_cos_pow (n := 4), integral_cos_pow_four]
  simp
  ring

theorem four_arc : ∫ t, t ^ 4 ∂arcsineMeasure = 3 / 8 := by
  rw [int_arc (by fun_prop), integral_cos_pow_four]
  field_simp

theorem four_semi : ∫ t, t ^ 4 ∂semicircle = 1 / 8 := by
  have e : ∀ θ : ℝ, 2 * sin θ ^ 2 * cos θ ^ 4 = 2 * (cos θ ^ 4 - cos θ ^ 6) := fun θ => by rw [sin_sq]; ring
  rw [int_semi (by fun_prop)]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_pow_four, integral_cos_pow_six]
  field_simp
  norm_num

theorem Ioo_ne {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ t, 0 < 1 - t ^ 2 → 0 < g t) {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ((volume.restrict (Icc (-1) 1)).withDensity fun t => ENNReal.ofReal (g t)) (Ioo a b) ≠ 0 := by
  intro h
  rw [withDensity_apply_eq_zero (by fun_prop), Measure.restrict_apply' measurableSet_Icc] at h
  have : volume (Ioo a b) = 0 := by
    refine measure_mono_null ?_ h
    intro x hx
    exact ⟨⟨by simpa using h0 x (by nlinarith [hx.1, hx.2]), hx⟩, by linarith [hx.1], by linarith [hx.2]⟩
  simp at this
  linarith

theorem arcsin_half : arcsin (1 / 2) = π / 6 := by
  rw [← sin_pi_div_six, arcsin_sin] <;> linarith [pi_pos]

theorem semi_half : semicircle.real (Icc (1 / 2) 1) = 1 / 3 - √3 / (4 * π) := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := π / 6) (b := π / 2) (g := fun t => √(1 - t ^ 2))
    (fun x _ => hasDerivAt_sin x) continuous_cos.continuousOn (by fun_prop)
  rw [sin_pi_div_six, sin_pi_div_two] at h
  have e : ∫ x in (π / 6)..(π / 2), ((fun t => √(1 - t ^ 2)) ∘ sin) x * cos x = ∫ x in (π / 6)..(π / 2), cos x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith [pi_pos])] at hx
    have : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hx.1], hx.2⟩
    simp only [Function.comp_apply]
    rw [← cos_sq', sqrt_sq this, sq]
  rw [semi_Icc (by norm_num) (by norm_num) le_rfl, intervalIntegral.integral_const_mul, ← h, e, integral_cos_sq,
    cos_pi_div_two, sin_pi_div_six, cos_pi_div_six]
  field_simp
  ring

theorem arc_half : arcsineMeasure.real (Icc (1 / 2) 1) = 1 / 3 := by
  rw [arc_Icc (by norm_num) (by norm_num) le_rfl, arcsin_half, arcsin_one]
  field_simp
  ring

end Meas

open Meas in
theorem st_measure : St_measure := by
  classical
  have ha0 : arcsineMeasure (Icc (-1) 1)ᶜ = 0 := compl_zero _
  refine ⟨⟨map_arc, map_semi, map_mixed⟩, ⟨inferInstance, inferInstance, inferInstance⟩, ⟨compl_zero _, ha0, ?_⟩,
    ⟨(inferInstance : NullSingletonClass semicircle), (inferInstance : NullSingletonClass arcsineMeasure), ?_, fun t ht => ?_⟩,
    fun a b ha hab hb => ?_, fun n => ⟨U_complex _ _ _ (U_semi n), U_complex _ _ _ (U_arc n), U_complex _ _ _ (U_mixed n)⟩,
    ⟨four_semi, four_arc, ?_⟩, fun a b ha hab hb => ?_, ?_, ?_⟩
  · rw [mixed_apply, ha0]
    simp
  · rw [mixed_real]
    simp [Measure.real]
  · rw [mixed_apply]
    simp [ht.symm]
  · have h1 : -1 ≤ a / 2 := by linarith
    have h2 : a / 2 ≤ b / 2 := by linarith
    have h3 : b / 2 ≤ 1 := by linarith
    refine ⟨by rw [semi_Icc h1 h2 h3, semi_scaled], arc_Icc h1 h2 h3, ?_⟩
    rw [mixed_real, arc_Icc h1 h2 h3, div_div, mul_comm π]
    congr 1
    refine if_congr ?_ rfl rfl
    exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  · rw [int_mixed (by fun_prop), four_arc]
    norm_num
  · have h : arcsineMeasure (Ioo a b) ≠ 0 := Ioo_ne (by fun_prop) (fun t ht => by positivity) ha hab hb
    refine ⟨Ioo_ne (by fun_prop) (fun t ht => by positivity) ha hab hb, h, ?_⟩
    rw [mixed_apply]
    simp [h]
  · rw [semi_half, arc_half]
    have : 0 < √3 / (4 * π) := by positivity
    linarith
  · rw [semi_half, mixed_real, arc_half, ite_eq_right (by norm_num)]
    have h3 : √3 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
    have : √3 / (4 * π) < 1 / 6 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [pi_gt_three]
    linarith

end MainClauses.ArithmeticGeometry.Law
