import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Basic
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.TriangleWave

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Weil

variable {u v : ℝ} {k : ℝ → ℝ}

def tent (u : ℝ) : ℝ := exp u * truncatedTriangleWave (exp (-u))

@[fun_prop] theorem continuous_tent : Continuous tent := by unfold tent; fun_prop

theorem tent_nonneg : 0 ≤ tent := fun u => mul_nonneg (exp_nonneg u) (truncatedTriangleWave_nonneg _)

theorem abs_tent (u : ℝ) : |tent u| = tent u := abs_of_nonneg (tent_nonneg u)

theorem tent_le_exp (u : ℝ) : tent u ≤ exp u :=
  mul_le_of_le_one_right (exp_nonneg u) (truncatedTriangleWave_le_one _)

theorem tent_le_one (u : ℝ) : tent u ≤ 1 := by
  grw [tent, truncatedTriangleWave_le_abs]
  simp [← exp_add]

theorem tent_eq_zero (h : log 2 ≤ u) : tent u = 0 := by
  refine mul_eq_zero_of_right _ (wave_eq_zero_of_abs_le ?_)
  grw [abs_exp, ← h, exp_neg, exp_log two_pos]

theorem abs_tent_sub_le_one_sub_exp (h : u ≤ v) : |tent v - tent u| ≤ 3 * (1 - exp (u - v)) := by
  have le : 0 ≤ 1 - exp (u - v) := by simpa
  have eq : tent v - tent u =
      (1 - exp (u - v)) * tent v - exp u * (truncatedTriangleWave (exp (-u)) - truncatedTriangleWave (exp (-v))) := by
    simp only [tent, exp_sub]
    field
  rw [eq]
  grw [abs_sub, abs_mul, abs_mul, abs_tent, tent_le_one, abs_truncatedTriangleWave_sub_le]
  rw [abs_of_nonneg le, abs_exp, abs_of_nonneg (by simpa), exp_sub, exp_neg, exp_neg]
  exact le_of_eq (by field)

theorem abs_tent_sub_le (u v : ℝ) : |tent u - tent v| ≤ 3 * |u - v| := by
  wlog h : v ≤ u
  · simpa only [abs_sub_comm] using this v u (le_of_not_ge h)
  linarith [abs_tent_sub_le_one_sub_exp h, add_one_le_exp (v - u), le_abs_self (u - v)]

theorem regular_tent : Regular tent := by
  obtain ⟨K, hK⟩ := exists_le_envelope_of_le_exp (C := 1) (D := tent)
    (by simp [abs_tent, tent_le_exp]) ((eventually_ge_atTop _).mono fun _ => tent_eq_zero)
  have step {u v} (h : u ≤ v) :
      |exp (v / 2) * tent v - exp (u / 2) * tent u| ≤ 7 * |exp (v / 2) - exp (u / 2)| := by
    have grow := mul_le_mul_of_nonneg_left (add_one_le_exp (v / 2 - u / 2)) (exp_nonneg (u / 2))
    rw [← exp_add, add_sub_cancel] at grow
    rw [show exp (v / 2) * tent v - exp (u / 2) * tent u =
      (exp (v / 2) - exp (u / 2)) * tent v + exp (u / 2) * (tent v - tent u) by ring]
    grw [abs_add_le, abs_mul, abs_mul, abs_tent_sub_le, abs_tent, tent_le_one]
    rw [abs_exp, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [le_abs_self (exp (v / 2) - exp (u / 2))]
  have cut (u) : exp (u / 2) * tent u = exp (min u (log 2) / 2) * tent (min u (log 2)) := by
    obtain h | h := le_total u (log 2) <;> simp [h, tent_eq_zero]
  have var : VariationLE (7 * (exp (log 2 / 2) - 0)) fun u => exp (u / 2) * tent u := by
    refine (VariationLE.of_monotone (f := fun u => exp (min u (log 2) / 2))
      (fun u v h => by dsimp only; gcongr) fun u => ⟨exp_nonneg _, by gcongr; simp⟩).of_le (by simp)
      fun u v h => ?_
    rw [cut u, cut v]
    exact step (by gcongr)
  exact ⟨_, fun u => (hK u).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (envelope_pos u).le),
    var.mono (le_max_right ..)⟩

private theorem exp_sub_log_two (u : ℝ) : exp (u - log 2) = exp u / 2 := by
  rw [exp_sub, exp_log two_pos]

private theorem exp_neg_sub_log_two (u : ℝ) : exp (-(u - log 2)) = 2 * exp (-u) := by
  rw [exp_neg, exp_sub_log_two, exp_neg]
  field

theorem tent_eq_arches_sub (u : ℝ) : tent u = arches u - 2⁻¹ * arches (u - log 2) := by
  simp only [tent, arches, wave_eq_evenDist_sq_sub, exp_neg_sub_log_two, exp_sub_log_two]
  ring

private theorem tendsto_low : Tendsto (fun u => exp u * evenDist (exp (-u))) atBot (𝓝 0) :=
  squeeze_zero (fun u => mul_nonneg (exp_nonneg u) (evenDist_nonneg _))
    (fun u => mul_le_of_le_one_right (exp_nonneg u) (evenDist_le_one _)) tendsto_exp_atBot

private theorem tendsto_high : Tendsto (fun u => exp u * evenDist (exp (-u))) atTop (𝓝 1) :=
  tendsto_nhds_of_eventually_eq <| (eventually_ge_atTop 0).mono fun u h => by
    rw [evenDist_of_abs_le (by simpa)]
    simp [← exp_add]

theorem fold_tent_eq_one (u : ℝ) : fold 2 tent u = 1 := by
  refine (fold_eq_of_sub regular_tent le_rfl (fun u => ?_) tendsto_low tendsto_high u).trans (by simp)
  simp only [tent, wave_eq_evenDist_sub, Nat.cast_ofNat, exp_neg_sub_log_two, exp_sub_log_two]
  ring

theorem fold_reflect_tent_eq_one (u : ℝ) : fold 2 (reflect tent) u = 1 := by
  refine (fold_eq_of_sub regular_tent.reflect le_rfl (fun u => ?_)
    ((tendsto_high.comp (tendsto_atTop_add_const_right _ (-log 2) tendsto_neg_atBot_atTop)).pow 2).neg
    ((tendsto_low.comp (tendsto_atBot_add_const_right _ (-log 2) tendsto_neg_atTop_atBot)).pow 2).neg
    u).trans (by simp)
  simp only [reflect, tent, wave_eq_evenDist_sq_sub, Nat.cast_ofNat, Function.comp_apply, ← sub_eq_add_neg,
    show -(u - log 2) - log 2 = -u by ring, exp_neg_sub_log_two, exp_sub_log_two]
  ring

@[simp] theorem deg_tent_eq_log_two : deg tent = log 2 := by
  simpa using deg_eq_of_fold_eq regular_tent le_rfl fold_tent_eq_one

@[simp] theorem wt_tent_eq_log_two : wt tent = log 2 := by
  simpa using deg_eq_of_fold_eq regular_tent.reflect le_rfl fold_reflect_tent_eq_one

theorem isNull_tent : IsNull tent := by
  refine isNull_of_hat_eq_zero regular_tent fun t => RightIntegrable.hat_eq_zero
    (G := fun u => 2 * hinge (u - log 2) - 4 * hinge u)
    (.of_bounded (C := 4) (b := log 2) (by fun_prop) (fun u => ?_) fun u h => ?_)
    (.of_bounded continuous_tent (fun u => (abs_tent u).trans_le (tent_le_one u))
      fun _ => tent_eq_zero) fun u => ?_
  · have := hinge_mem u
    have := hinge_mem (u - log 2)
    grind
  · simp [hinge_eq_zero (sub_nonneg.2 h), hinge_eq_zero ((log_nonneg one_le_two).trans h)]
  · convert! ((hasSum_hinge (u - log 2)).mul_left 2).sub ((hasSum_hinge u).mul_left 4) using 1
    · ext n
      ring_nf
    · rw [tent_eq_arches_sub, exp_neg_sub_log_two]
      ring

theorem isBalanced_tent : IsBalanced tent := .of_fold_eq isNull_tent continuous_tent fold_tent_eq_one

theorem isBalanced_reflect_tent : IsBalanced (reflect tent) :=
  .of_fold_eq isNull_tent.reflect (by unfold reflect; fun_prop) fold_reflect_tent_eq_one

theorem IsTest.isBalancedDivisor_conv_tent (hk : IsTest k) (h0 : 0 ≤ k) :
    IsBalancedDivisor (conv k tent) :=
  (isBalanced_tent.conv hk).divisor (hk.isSmooth_conv regular_tent) (conv_nonneg h0 tent_nonneg)

theorem IsTest.isBalancedDivisor_reflect_conv_tent (hk : IsTest k) (h0 : 0 ≤ k) :
    IsBalancedDivisor (reflect (conv k tent)) :=
  ⟨(hk.isBalancedDivisor_conv_tent h0).1.reflect,
    reflect_conv k tent ▸ (isBalanced_reflect_tent.conv hk.reflect).3⟩

theorem IsTest.exists_abs_conv_tent_le_exp (hk : IsTest k) : ∃ K > 0, ∀ u, |conv k tent u| ≤ K * exp u :=
  hk.exists_abs_conv_le_exp fun u => (abs_tent u).trans_le (tent_le_exp u)

theorem IsTest.eventually_conv_tent_eq_zero (hk : IsTest k) : ∀ᶠ u in atTop, conv k tent u = 0 :=
  have ⟨_, h⟩ := Filter.eventually_atTop.1 hk.eventually_atTop
  (eventually_ge_atTop _).mono fun _ =>
    conv_eq_zero_of_ge (fun v hv => h v hv.le) fun _ => tent_eq_zero

theorem exists_mul_exp_le_integral_tent : ∃ c > 0, ∀ u ≤ 0, c * exp u ≤ ∫ v in (0 : ℝ)..2, tent (u - v) := by
  have pos : 0 < ∫ y in (0 : ℝ)..2, truncatedTriangleWave y :=
    intervalIntegral.integral_pos two_pos continuous_truncatedTriangleWave.continuousOn (fun y _ => truncatedTriangleWave_nonneg y)
      ⟨1, by simp, by rw [truncatedTriangleWave_eq_of_near_odd 0] <;> simp⟩
  refine ⟨exp (-4) * ∫ y in (0 : ℝ)..2, truncatedTriangleWave y, by positivity, fun u hu => ?_⟩
  have one : 1 ≤ exp (-u) := by simpa
  have low := Int.le_ceil (exp (-u))
  calc _ = exp (2 * u - 4) * (exp (-u) * ∫ y in (0 : ℝ)..2, truncatedTriangleWave y) := by
        rw [mul_right_comm, ← mul_assoc, ← exp_add, ← exp_add]
        ring_nf
    _ ≤ exp (2 * u - 4) * ∫ y in exp (-u)..exp (-u) + ⌈exp (-u)⌉ • 2, truncatedTriangleWave y := by
        rw [periodic_truncatedTriangleWave.intervalIntegral_add_zsmul_eq _ _ continuous_truncatedTriangleWave.intervalIntegrable,
          periodic_truncatedTriangleWave.intervalIntegral_add_eq _ 0, zero_add, zsmul_eq_mul]
        gcongr
    _ ≤ exp (2 * u - 4) * ∫ y in exp (0 - u)..exp (2 - u), truncatedTriangleWave y := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval (by simp)
          (by rw [zsmul_eq_mul]; linarith) ?_ (.of_forall truncatedTriangleWave_nonneg)
          (continuous_truncatedTriangleWave.intervalIntegrable _ _)) (exp_nonneg _)
        rw [zsmul_eq_mul, sub_eq_add_neg, exp_add]
        nlinarith [Int.ceil_lt_add_one (exp (-u)), quadratic_le_exp_of_nonneg zero_le_two]
    _ ≤ _ := by
        rw [← intervalIntegral.integral_comp_mul_deriv (f := fun v => exp (v - u))
          (fun v _ => (hasDerivAt_exp _).comp_sub_const v u) (by fun_prop) continuous_truncatedTriangleWave,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on zero_le_two
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun v hv => ?_
        rw [tent, neg_sub, mul_left_comm, ← exp_add, mul_comm]
        exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith [hv.2])) (truncatedTriangleWave_nonneg _)

theorem exists_tents_ge : ∃ K > 0, ∀ a, ∃ k, IsTest k ∧ 0 ≤ k ∧ (∀ u ≤ a, exp u ≤ conv k tent u) ∧
    (∀ u, conv k tent u ≤ K * exp u) ∧ ∀ u, a + 4 ≤ u → conv k tent u = 0 := by
  obtain ⟨c, pos, hc⟩ := exists_mul_exp_le_integral_tent
  have test := isTest_plateau one_pos (-1) 2
  have h0 : 0 ≤ plateau 1 (-1) 2 := plateau_nonneg one_pos (by norm_num)
  obtain ⟨K, pos', hK⟩ := test.exists_abs_conv_tent_le_exp
  have low (u) (hu : u ≤ 0) : c * exp u ≤ conv (plateau 1 (-1) 2) tent u := by
    refine (hc u hu).trans (le_of_eq_of_le ?_ (setIntegral_le_integral (s := Ioc 0 2)
      (regular_tent.integrable_conv test.integrable u)
      (.of_forall fun v => mul_nonneg (h0 v) (tent_nonneg _))))
    rw [intervalIntegral.integral_of_le zero_le_two]
    exact setIntegral_congr_fun measurableSet_Ioc fun v hv => by
      simp [plateau_eq_one one_pos (a := -1) (by linarith [hv.1]) hv.2]
  refine ⟨K / c, by positivity, fun a => ⟨_, (test.translate a).smul (exp a / c),
    smul_nonneg (by positivity) fun u => h0 (u - a), ?_⟩⟩
  simp only [conv_smul_left, conv_translate_left, Pi.smul_apply, translate_apply, smul_eq_mul]
  refine ⟨fun u hu => ?_, fun u => ?_, fun u hu => mul_eq_zero_of_right _ ?_⟩
  · grw [← low _ (sub_nonpos.2 hu), exp_sub]
    exact le_of_eq (by field)
  · grw [le_of_abs_le (hK _), exp_sub]
    exact le_of_eq (by field)
  · exact conv_eq_zero_of_ge (fun v hv => plateau_of_ge one_pos (by norm_num) hv.le)
      (fun _ => tent_eq_zero) (by linarith [log_le_sub_one_of_pos two_pos])

end FontaineMazurTheory.Weil
