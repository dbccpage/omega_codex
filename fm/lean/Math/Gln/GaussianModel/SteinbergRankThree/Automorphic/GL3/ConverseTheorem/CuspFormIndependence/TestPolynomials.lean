import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.CuspFormIndependence.ExplicitFormula
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Markov

noncomputable section
namespace AutomorphicGLn.Converse.Dual
open Complex Set MeasureTheory Filter Polynomial

variable {φ : ℂ[X]} {a b r y Y : ℝ} {z : ℂ} {l : ℕ}

def ends (a b : ℝ) : ℂ[X] := (X - C (a : ℂ)) * (X - C (b : ℂ))

def cut (a b : ℝ) (φ : ℂ[X]) (y : ℝ) : ℂ := φ.eval ((max a (min y b) : ℝ) : ℂ)

def mass (a b : ℝ) (φ : ℂ[X]) : ℝ := ∫ y in a..b, ‖φ.eval (y : ℂ)‖

def moment (a b : ℝ) (φ : ℂ[X]) (z : ℂ) : ℂ := ∫ y in a..b, φ.eval (y : ℂ) * exp (z * y)

theorem mass_nonneg (hab : a ≤ b) : 0 ≤ mass a b φ := intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _

theorem eval_ends (h : ends a b ∣ φ) : φ.eval (a : ℂ) = 0 ∧ φ.eval (b : ℂ) = 0 := by
  obtain ⟨ψ, rfl⟩ := h; simp [ends]

theorem cut_of_mem (h : y ∈ Icc a b) : cut a b φ y = φ.eval (y : ℂ) := by simp [cut, h.1, h.2]

theorem cut_eq_zero (h : ends a b ∣ φ) (hy : y ∉ Ioo a b) : cut a b φ y = 0 := by
  obtain e | e : max a (min y b) = a ∨ max a (min y b) = b := by grind
  all_goals simp only [cut, e, eval_ends h]

theorem lap_cut (hab : a ≤ b) (h : ends a b ∣ φ) : lap (cut a b φ) = moment a b φ := by
  ext z
  rw [lap, moment, intervalIntegral.integral_of_le hab, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b)]
  · exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by rw [cut_of_mem (Ioc_subset_Icc_self hy)]
  · exact fun y hy => by rw [cut_eq_zero h fun h => hy (Ioo_subset_Ioc_self h), zero_mul]

theorem norm_moment_le (hab : a ≤ b) (h : ∀ y ∈ Icc a b, z.re * y ≤ r) : ‖moment a b φ z‖ ≤ Real.exp r * mass a b φ := by
  rw [mul_comm, mass, ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.norm_integral_le_of_norm_le hab (.of_forall fun y hy => norm_mul_le_of_le le_rfl
    (by simpa [norm_exp] using h y (Ioc_subset_Icc_self hy))) (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem differentiable_moment : Differentiable ℂ (moment a b φ) := fun z => by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    (f := fun q : ℂ × ℝ => φ.eval (q.2 : ℂ) * (exp (q.1 * q.2) * q.2)) (by fun_prop)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (bound := fun _ => M)
    (F := fun (z : ℂ) (y : ℝ) => φ.eval (y : ℂ) * exp (z * y)) (F' := fun z y => φ.eval (y : ℂ) * (exp (z * y) * y))
    (Metric.closedBall_mem_nhds z one_pos) (.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.intervalIntegrable (by fun_prop) a b) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun y hy w hw => hM (w, y) ⟨hw, uIoc_subset_uIcc hy⟩) intervalIntegrable_const
    (.of_forall fun y _ w _ => (hasDerivAt_mul_const _).cexp.const_mul _)).2.differentiableAt

theorem moment_derivative (h : ends a b ∣ φ) : moment a b φ.derivative z = -(z * moment a b φ z) := by
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun y _ => (φ.hasDerivAt (y : ℂ)).comp_ofReal) (fun y _ => (hasDerivAt_const_mul (x := (y : ℂ)) z).cexp.comp_ofReal)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [eval_ends h, ← mul_assoc, intervalIntegral.integral_mul_const] at this
  unfold moment; linear_combination this

theorem mass_derivative (hab : a < b) (hY : φ.natDegree ≤ Y) (one : 1 ≤ Y) (wide : 64 / (b - a) ≤ Y) :
    mass a b φ.derivative ≤ Y ^ 5 * mass a b φ := by
  refine (intervalIntegral.integral_mono_on (μ := volume) hab.le (Continuous.intervalIntegrable (by fun_prop) _ _)
    intervalIntegrable_const (markov hab hY (markov_integral hab hY one))).trans ?_
  have := sub_pos.2 hab
  have := mass_nonneg (φ := φ) hab.le
  rw [intervalIntegral.integral_const, ← mass, smul_eq_mul]
  calc _ = Y ^ 4 * (64 / (b - a)) * mass a b φ := by field_simp; ring
    _ ≤ _ := by grw [wide]; rfl

theorem moment_decay (hab : a < b) (hY : φ.natDegree ≤ Y) (one : 1 ≤ Y) (wide : 64 / (b - a) ≤ Y)
    (h : ∀ y ∈ Icc a b, z.re * y ≤ r) (hφ : ends a b ^ l ∣ φ) :
    ‖z‖ ^ l * ‖moment a b φ z‖ ≤ (Y ^ 5) ^ l * (Real.exp r * mass a b φ) := by
  induction l generalizing φ with
  | zero => simpa using norm_moment_le hab.le h
  | succ l ih =>
    have := ih (φ := φ.derivative) (le_trans (Nat.cast_le.2 ((natDegree_derivative_le φ).trans (Nat.sub_le _ _))) hY)
      (by simpa only [Nat.add_sub_cancel] using pow_sub_one_dvd_derivative_of_pow_dvd hφ)
    grw [moment_derivative ((dvd_pow_self _ l.succ_ne_zero).trans hφ), norm_neg, norm_mul, mass_derivative hab hY one wide] at this
    convert this using 1 <;> ring

theorem isSmall_cut {η ε T E : ℝ} (ha : 0 ≤ a) (hab : a < b) (hY : φ.natDegree ≤ Y) (one : 1 ≤ Y) (wide : 64 / (b - a) ≤ Y)
    (hφ : ends a b ^ (l + 2) ∣ φ) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hb : ε * b ≤ 1) (hT : Y ^ 6 ≤ T)
    (left : Real.exp (-η * a) ≤ E / T) (far : 6 * Y ^ 10 / Y ^ l ≤ E) : IsSmall (cut a b φ) η ε T (E * mass a b φ) := by
  have e : ends a b ∣ φ := (dvd_pow_self _ (by omega)).trans hφ
  have m := mass_nonneg (φ := φ) hab.le
  refine ⟨by unfold cut; fun_prop, .intro (isCompact_Icc (a := a) (b := b)) fun y hy => cut_eq_zero e (by grind),
    fun y hy => cut_eq_zero e (by grind), lap_cut hab.le e ▸ differentiable_moment, fun z hz => ?_, fun z hz ht => ?_⟩
  · grw [lap_cut hab.le e, norm_moment_le (r := -η * a) hab.le fun y hy => by rw [hz]; nlinarith [hy.1], left, mul_div_right_comm]
  · have := moment_decay (z := z) (r := 1) hab hY one wide (fun y hy => by nlinarith [hy.1, hy.2]) hφ
    have t1 : 1 ≤ |z.im| := (one_le_pow₀ one).trans (hT.trans ht)
    have sq : (1 + z.im ^ 2) / 2 ≤ ‖z‖ ^ 2 := by nlinarith [abs_im_le_norm z, sq_abs z.im]
    have lo : (Y ^ 5) ^ l * Y ^ l ≤ ‖z‖ ^ l := by rw [← mul_pow]; gcongr; exact hT.trans (ht.trans (abs_im_le_norm z))
    grw [pow_add ‖z‖, ← sq, ← lo, Real.exp_one_lt_three.le, pow_add] at this
    have := le_of_mul_le_mul_left (a := (Y ^ 5) ^ l) (by simpa only [mul_assoc] using this) (by positivity)
    grw [lap_cut hab.le e, ← far]
    field_simp
    linarith

end AutomorphicGLn.Converse.Dual
