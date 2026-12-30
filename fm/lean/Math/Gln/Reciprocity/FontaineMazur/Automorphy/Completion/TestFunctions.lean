import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Defs
import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.TestFunctions

noncomputable section

open MeasureTheory Complex Set Filter Topology

namespace FontaineMazurTheory.Automorphy.Completion

open Zeros.Spectrum
open Weil (transform)

attribute [local fun_prop] contDiff_ofReal'

def halfLinePlateau (n : ℕ) : ℝ → ℝ := Weil.plateau (1 / (n + 1)) 0 n

def complexPeak (s : ℂ) (u : ℝ) : ℂ := if 0 ≤ u then exp (-s * u) else exp u

def approximant (s : ℂ) (n : ℕ) : ℝ → ℂ :=
  (s + 1) • lineConv (fun v => exp (-s * v) * halfLinePlateau n v) fun v => exp v * halfLinePlateau n (-v)

private def correlation (w : ℂ) (n : ℕ) (x : ℝ) : ℂ := ∫ v, halfLinePlateau n (v + x) * (halfLinePlateau n v * exp (w * v))

variable {s w : ℂ} {n : ℕ} {u x : ℝ}

theorem isTest_halfLinePlateau (n : ℕ) : Weil.IsTest (halfLinePlateau n) := Weil.isTest_plateau (by positivity) _ _

@[local fun_prop] theorem continuous_halfLinePlateau (n : ℕ) : Continuous (halfLinePlateau n) := (isTest_halfLinePlateau n).continuous

private theorem halfLinePlateau_eq_zero (h : u ≤ 0) : halfLinePlateau n u = 0 := Weil.plateau_of_le (by positivity) n.cast_nonneg h

private theorem norm_halfLinePlateau_le_one (n : ℕ) (u : ℝ) : ‖(halfLinePlateau n u : ℂ)‖ ≤ 1 := (norm_real _).trans_le (Weil.abs_plateau_le ..)

private theorem eventually_halfLinePlateau_eq_one (h : 0 < u) : ∀ᶠ n in atTop, halfLinePlateau n u = 1 := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const h,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop u] with n h1 h2
  exact Weil.plateau_eq_one (by positivity) (by linarith) h2

private theorem variation_halfLinePlateau (n : ℕ) : Weil.VariationLE 2 (halfLinePlateau n) := Weil.variationLE_plateau (by positivity) _ _

private theorem norm_term (n : ℕ) (w : ℂ) (v : ℝ) :
    ‖halfLinePlateau n v * exp (w * v)‖ ≤ (Ioi 0).indicator (fun v => Real.exp (w.re * v)) v := by
  rcases le_or_gt v 0 with h | h
  · simp [halfLinePlateau_eq_zero h, h]
  · grw [norm_mul, norm_halfLinePlateau_le_one]; simp [h, norm_exp]

private theorem integrable_bound (hw : w.re < 0) : Integrable ((Ioi 0).indicator fun v => Real.exp (w.re * v)) :=
  (integrableOn_exp_mul_Ioi hw 0).integrable_indicator measurableSet_Ioi

private theorem tendsto_aux (hw : w.re < 0) {f : ℕ → ℝ → ℂ} (cont : ∀ n, Continuous (f n)) (le : ∀ n v, ‖f n v‖ ≤ 1)
    (one : ∀ v > 0, ∀ᶠ n in atTop, f n v = 1) : Tendsto (fun n => ∫ v, f n v * (halfLinePlateau n v * exp (w * v))) atTop (𝓝 (-w)⁻¹) := by
  rw [show (-w)⁻¹ = ∫ v : ℝ in Ioi 0, exp (w * v) by simp [integral_exp_mul_complex_Ioi hw, neg_div],
    ← integral_indicator measurableSet_Ioi]
  refine tendsto_integral_of_dominated_convergence _ (fun n => Continuous.aestronglyMeasurable (by fun_prop)) (integrable_bound hw)
    (fun n => .of_forall fun v => by grw [norm_mul, le, one_mul, norm_term]) (.of_forall fun v => tendsto_nhds_of_eventually_eq ?_)
  rcases le_or_gt v 0 with h | h
  · simp [halfLinePlateau_eq_zero h, h]
  · filter_upwards [one v h, eventually_halfLinePlateau_eq_one h] with n h1 h2
    simp [h1, h2, h]

theorem tendsto_transform_halfLinePlateau (hw : w.re < 0) : Tendsto (fun n => transform (halfLinePlateau n) w) atTop (𝓝 (-w)⁻¹) := by
  simpa [transform] using tendsto_aux hw (f := fun _ _ => 1) (fun _ => continuous_const) (by simp) (by simp)

theorem norm_mul_transform_halfLinePlateau (hw : w.re < 0) (n : ℕ) : ‖w‖ * ‖transform (halfLinePlateau n) w‖ ≤ 7 := by
  have h1 : |w.re| * ‖transform (halfLinePlateau n) w‖ ≤ 1 := by
    grw [transform, norm_integral_le_of_norm_le (integrable_bound hw) (.of_forall (norm_term n w)),
      integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi hw, abs_of_neg hw]
    simp [neg_div, hw.ne]
  have le (u : ℝ) : Real.exp (w.re * max u 0) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hw.le (by simp))
  have var := (Weil.VariationLE.of_antitone (f := fun u => Real.exp (w.re * max u 0))
    (fun u v h => Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (by gcongr) hw.le)) fun u => ⟨Real.exp_nonneg _, le u⟩).mul
    (variation_halfLinePlateau n) (fun u => (Real.abs_exp _).trans_le (le u)) (Weil.abs_plateau_le _ _ _)
  have h2 := ((isTest_halfLinePlateau n).mul_left (g := fun u => Real.exp ((w.re - 1 / 2) * u)) (by fun_prop)).regular.abs_mul_norm_hat_le
    (var.congr (fun u => by
      rcases le_total u 0 with h | h
      · simp [halfLinePlateau_eq_zero h]
      · rw [max_eq_left h, Pi.mul_apply, ← mul_assoc, ← Real.exp_add]; ring_nf) le_rfl) w.im
  rw [show Weil.hat _ w.im = transform (halfLinePlateau n) w from integral_congr_ae (.of_forall fun u => by
    simp only [Pi.mul_apply]; push_cast
    rw [mul_right_comm, ← exp_add, mul_comm]
    congr 2; linear_combination u * re_add_im w)] at h2
  grw [norm_le_abs_re_add_abs_im w]
  linarith

private theorem test_halfLinePlateau (n : ℕ) : IsComplexTest fun v => halfLinePlateau n v :=
  ⟨contDiff_ofReal'.comp (isTest_halfLinePlateau n).1, (isTest_halfLinePlateau n).2.comp_left ofReal_zero⟩

theorem isComplexTest_approximant (s : ℂ) (n : ℕ) : IsComplexTest (approximant s n) :=
  (((test_halfLinePlateau n).mul_left (h := fun v => exp (-s * v)) (by fun_prop)).lineConv
    ((test_halfLinePlateau n).comp_neg.mul_left (h := fun v => exp v) (by fun_prop))).smul _

private theorem integrable_term (n : ℕ) (w : ℂ) : Integrable fun v => halfLinePlateau n v * exp (w * v) :=
  ((test_halfLinePlateau n).mul_left (h := fun v => exp (w * v)) (by fun_prop)).integrable.congr (.of_forall fun _ => mul_comm ..)

theorem integral_approximant (s z : ℂ) (n : ℕ) : ∫ u, approximant s n u * exp (z * u) =
    (s + 1) * (transform (halfLinePlateau n) (z - s) * transform (halfLinePlateau n) (-(1 + z))) := by
  have h := integral_convolution (ContinuousLinearMap.mul ℂ ℂ) (integrable_term n (z - s)) (integrable_term n (-(1 + z))).comp_neg
  rw [integral_neg_eq_self fun v : ℝ => halfLinePlateau n v * exp (-(1 + z) * v), ContinuousLinearMap.mul_apply'] at h
  rw [transform, transform, ← h, ← integral_const_mul]
  congr 1; ext u
  rw [approximant, Pi.smul_apply, smul_eq_mul, mul_assoc, lineConv, ← integral_mul_const, convolution]
  congr 2; ext v
  have : exp (-s * v) * exp (u - v : ℝ) * exp (z * u) = exp ((z - s) * v) * exp (-(1 + z) * (-(u - v) : ℝ)) := by
    simp only [← exp_add]; push_cast; ring_nf
  rw [ContinuousLinearMap.mul_apply']
  linear_combination halfLinePlateau n v * halfLinePlateau n (-(u - v)) * this

theorem approximant_two (n : ℕ) (u : ℝ) : ∃ r : ℝ, 0 ≤ r ∧ approximant 2 n u = r := by
  have h (v) : 0 ≤ halfLinePlateau n v := Weil.plateau_nonneg (by positivity) n.cast_nonneg v
  refine ⟨(2 + 1) * ∫ v, Real.exp (-2 * v) * halfLinePlateau n v * (Real.exp (u - v) * halfLinePlateau n (-(u - v))),
    mul_nonneg (by norm_num) (integral_nonneg fun v => ?_), by simp [approximant, lineConv, ← integral_complex_ofReal]⟩
  have := h v; have := h (-(u - v))
  simp only [Pi.zero_apply]; positivity

private theorem approximant_eq (s : ℂ) (n : ℕ) (u : ℝ) :
    approximant s n u = (s + 1) * (complexPeak s u * correlation (-(s + 1)) n |u|) := by
  rw [approximant, Pi.smul_apply, smul_eq_mul, correlation, ← integral_const_mul, lineConv, complexPeak]
  congr 1
  split_ifs with h
  · rw [← integral_add_right_eq_self _ u, abs_of_nonneg h]
    congr 1; ext v
    have : exp (-s * (v + u : ℝ)) * exp (-v : ℝ) = exp (-s * u) * exp (-(s + 1) * v) := by
      simp only [← exp_add]; push_cast; ring_nf
    rw [sub_add_cancel_right, neg_neg]
    linear_combination halfLinePlateau n v * halfLinePlateau n (v + u) * this
  · congr 1; ext v
    have : exp (-s * v) * exp (u - v : ℝ) = exp u * exp (-(s + 1) * v) := by simp only [← exp_add]; push_cast; ring_nf
    rw [abs_of_neg (not_le.1 h), neg_sub, ← sub_eq_add_neg]
    linear_combination halfLinePlateau n v * halfLinePlateau n (v - u) * this

@[simp] theorem complexPeak_zero (s : ℂ) : complexPeak s 0 = 1 := by simp [complexPeak]

theorem tendsto_approximant (hs : 1 < s.re) (u : ℝ) : Tendsto (approximant s · u) atTop (𝓝 (complexPeak s u)) := by
  have h := ((tendsto_aux (w := -(s + 1)) (by simp; linarith) (f := fun n v => halfLinePlateau n (v + |u|)) (by fun_prop)
    (fun _ _ => norm_halfLinePlateau_le_one ..) fun v hv => (eventually_halfLinePlateau_eq_one (u := v + |u|) (by positivity)).mono fun n h => by simp [h]).const_mul
    (complexPeak s u)).const_mul (s + 1)
  rw [neg_neg, mul_left_comm, mul_inv_cancel₀ (ne_zero_of_re_pos (by simp; linarith)), mul_one] at h
  exact h.congr fun n => (approximant_eq s n u).symm

private theorem correlation_sub (hw : w.re < 0) (n : ℕ) (x : ℝ) : ‖correlation w n x - correlation w n 0‖ ≤ 2 * |x| := by
  have int (x) : Integrable fun v => halfLinePlateau n (v + x) * (halfLinePlateau n v * exp (w * v)) :=
    (integrable_term n w).bdd_mul (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => norm_halfLinePlateau_le_one ..)
  rw [correlation, correlation, ← integral_sub (int x) (int 0)]
  refine (norm_integral_le_of_norm_le ((variation_halfLinePlateau n).integrable_sub x).abs (.of_forall fun v => ?_)).trans
    ((variation_halfLinePlateau n).integral_abs_sub_le x)
  rw [← sub_mul, norm_mul, add_zero, ← ofReal_sub, norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) ((norm_term ..).trans (indicator_apply_le'
    (fun h => Real.exp_le_one_iff.2 (mul_neg_of_neg_of_pos hw h).le) fun _ => zero_le_one))

theorem tendsto_integral_approximant (hs : 1 < s.re) {B : ℝ → ℂ} (hB : Measurable B) {C : ℝ} (hC : ∀ u, ‖B u‖ ≤ C) :
    Tendsto (fun n => ∫ u, (approximant s n u - peak 2 u • approximant s n 0) * B u ∂weilMeasure) atTop (𝓝 (-laplace B s)) := by
  obtain ⟨σ, hσ, h2, hs'⟩ : ∃ σ : ℝ, 1 < σ ∧ σ ≤ 2 ∧ σ ≤ s.re := ⟨min 2 s.re, by simpa, by simp⟩
  have pos {u : ℝ} (h : 0 ≤ u) : complexPeak s u - peak 2 u = exp (-s * u) - exp (-2 * u) := by simp [complexPeak, h, peak_of_nonneg]
  have neg {u : ℝ} (h : u < 0) : complexPeak s u - peak 2 u = 0 := by simp [complexPeak, h.not_ge, peak_of_nonpos h.le]
  have le₁ (u) : ‖complexPeak s u‖ ≤ peak σ u := by
    unfold complexPeak; split_ifs with h
    · exact peak_of_nonneg h ▸ norm_cexp_le h hs'
    · simp [peak_of_nonpos (not_le.1 h).le]
  have le₂ (u) : ‖complexPeak s u - peak 2 u‖ ≤ ‖s - 2‖ * (|u| * peak σ u) := by
    rcases le_or_gt 0 u with h | h
    · rw [pos h, abs_of_nonneg h, peak_of_nonneg h]; exact norm_cexp_sub_le h hs' h2
    · have := peak_pos σ u
      rw [neg h, norm_zero]; positivity
  have val : -laplace B s = ∫ u, (complexPeak s u - peak 2 u) * B u ∂weilMeasure := by
    have : Measurable (complexPeak s) := .ite measurableSet_Ici (by fun_prop) (by fun_prop)
    rw [integral_weilMeasure ((((integrable_peak hσ).const_mul _).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall le₂)).mul_bdd hB.aestronglyMeasurable (.of_forall hC)), laplace, ← integral_neg]
    refine integral_congr_ae (ae_pos.mono fun u hu => ?_)
    simp only [pos hu.le, neg (neg_neg_of_pos hu), zero_mul, smul_zero]; ring
  rw [val]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun n => ?_) ?_
    (((integrable_peak hσ).const_mul (2 * ‖s + 1‖ + 2 * ‖s - 2‖)).mul_const C) (.of_forall fun u => ?_)
  · have := (isComplexTest_approximant s n).continuous
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [(tendsto_approximant hs 0).norm.eventually_le_const (u := 2) (by simp)] with n hn
    refine .of_forall fun u => norm_mul_le_of_le ?_ (hC u)
    rw [show approximant s n u - peak 2 u • approximant s n 0 = (s + 1) * complexPeak s u *
      (correlation (-(s + 1)) n |u| - correlation (-(s + 1)) n 0) + approximant s n 0 * (complexPeak s u - peak 2 u) by
        simp only [approximant_eq, complexPeak_zero, abs_zero, real_smul]; ring]
    grw [norm_add_le, norm_mul, norm_mul, norm_mul, correlation_sub (by simp; linarith), hn, le₂, le₁, abs_abs]
    linarith
  · simpa using ((tendsto_approximant hs u).sub ((tendsto_approximant hs 0).const_smul (peak 2 u))).mul_const (B u)

end FontaineMazurTheory.Automorphy.Completion
