import Gln.GaussianModel.RankTwo.Square.Zeros.Parseval
import Gln.GaussianModel.RankTwo.Square.Zeros.SumOverZeros

noncomputable section
namespace RankTwoForms.FewZeros
open Square MeasureTheory Set Complex Metric
variable {a b h : ℝ}

theorem norm_integral_exp_le {s : ℂ} {u v c x D M : ℝ} (l : u ≤ v) (p : 0 < c) (two : 2 ≤ D) (short : v - u ≤ D * c) (fast : |x| ≤ ‖s‖)
    (le : ∀ y ∈ Icc u v, ‖exp (s * y)‖ ≤ M) : ‖∫ y in Ioo u v, exp (s * y)‖ ≤ 2 * (M * D) * decay c x := by
  have m := (norm_nonneg _).trans (le u ⟨le_rfl, l⟩)
  refine le_decay p ((norm_setIntegral_le_of_norm_le_const (by simp) fun y m => le y (Ioo_subset_Icc_self m)).trans ?_) ?_
  · rw [Real.volume_real_Ioo_of_le l, mul_assoc]; gcongr
  grw [fast, ← two]
  obtain rfl | z := eq_or_ne s 0; simpa
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le l, integral_exp_mul_complex z, ← norm_mul, div_mul_cancel₀ _ z, mul_two]
  exact norm_sub_le_of_le (le v ⟨l, le_rfl⟩) (le u ⟨le_rfl, l⟩)

theorem norm_integral_arc (p : 0 < b) (k : ℤ) : ‖∫ x : UnitAddCircle in ball 0 (b / 2), fourier k x‖ ≤ 4 * decay (min 1 b) k := by
  have q : 0 < min 1 b := by positivity
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_integral_exp_le (s := 2 * Real.pi * I * k) (u := -(min 1 b / 2)) (v := min 1 b / 2) (x := k) (M := 1) (by linarith) q le_rfl
    (by linarith) (by simp [abs_of_pos Real.pi_pos]; nlinarith [Real.two_le_pi, abs_nonneg (k : ℝ)]) (by simp [norm_exp])).trans_eq (by ring))
  rw [← integral_indicator measurableSet_ball, ← AddCircle.integral_preimage 1 (-2⁻¹), integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1 with y
  have := (AddCircle.norm_coe_eq_abs_iff 1 (x := y) one_ne_zero).2
  simp only [indicator, mem_ball_zero_iff, fourier_coe_apply, ofReal_one, div_one, mem_Ioo]; grind

theorem norm_transform_le (S) (p : 0 < a) (q : 0 < b) (n : 0 ≤ h) (k t) : ‖transform ((positionBoxOfClasses 0 a b S).indicator fun _ => h) k t‖ ≤
    2 * 4 ^ datum.d * (h * (Real.exp a * (2 + a))) * (decay (min 1 a) t * ∏ i, decay (min 1 b) (k.1 i)) := by
  have e : transform ((positionBoxOfClasses 0 a b S).indicator fun _ => h) k t =
      h * ((∫ y in Ioo 0 a, exp ((1 / 2 + t * I) * y)) * ((∏ i, ∫ x : UnitAddCircle in ball 0 (b / 2), fourier (k.1 i) x) * ∫ c in S, k.2 c)) := by
    rw [← integral_fintype_prod_eq_prod, ← Measure.restrict_pi_pi, ← ball_pi (fun _ => 0) (half_pos q), ← setIntegral_prod_mul, ← setIntegral_prod_mul, ← integral_const_mul,
      ← integral_indicator (measurableSet_Ioo.prod (measurableSet_ball.prod S.measurableSet)), transform]
    congr 1 with σ
    simp [positionBoxOfClasses, turnChar_apply, indicator, Pi.zero_def, UnitAddTorus.mFourier, mul_assoc, apply_ite ofReal]
  have c : ‖∫ c in S, k.2 c‖ ≤ 1 := (norm_setIntegral_le_of_norm_le_const (C := 1) (by simp) (by simp)).trans ((one_mul _).trans_le measureReal_le_one)
  have l := norm_integral_exp_le (s := 1 / 2 + t * I) (c := min 1 a) (x := t) (D := 2 + a) (M := Real.exp a) p.le (by positivity) (by linarith)
    (by obtain k | k := le_total 1 a <;> simp [k]; nlinarith) (by simpa using abs_im_le_norm (1 / 2 + t * I)) fun y m => by simp [norm_exp]; linarith [m.2]
  refine e ▸ (norm_mul_le_of_le (Complex.norm_of_nonneg n).le (norm_mul_le_of_le l (norm_mul_le_of_le ((norm_prod ..).trans_le
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_integral_arc q (k.1 i))) c))).trans_eq ?_
  rw [Finset.prod_mul_distrib, Fin.prod_const]; ring

end RankTwoForms.FewZeros
