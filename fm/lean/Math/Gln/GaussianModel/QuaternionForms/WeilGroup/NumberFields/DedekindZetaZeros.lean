import Gln.GaussianModel.Foundations.Motives.Conductors.HeckeDedekindZeros

noncomputable section
namespace QuaternionForms.Weil.Numbers
open GaussianFoundations Statement Zeros LFun Complex Filter Topology NumberField Module
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {Λ : ℂ → ℂ}

theorem tendsto_step (h : (1 : Hecke K).IsXi m 0 Λ) :
    Tendsto (fun x : ℝ => Λ (x + 2) / Λ x / (x / 2 / Real.pi) ^ finrank ℚ K) atTop (𝓝 (discr K).natAbs) := by
  have ratio (a : ℂ) : Tendsto (fun x : ℝ => (x + a) / x) atTop (𝓝 1) := .congr' (f₁ := fun x : ℝ => 1 + a * (x⁻¹ : ℝ))
    ((eventually_ne_atTop 0).mono fun x n => by simp [add_div, n, ← div_eq_mul_inv]) (by simpa using (tendsto_inv_atTop_zero.ofReal.const_mul a).const_add 1)
  have S := (LSeries.tendsto_atTop (f := (1 : Hecke K).logCoeff) ((LSeries.abscissaOfAbsConv_le_of_le_const ⟨_, fun n _ => Hecke.norm_logCoeff _ n⟩).trans_lt (EReal.coe_lt_top 1))).cexp
  have T := ((((((ratio 2).mul (ratio 1)).div (ratio (-1)) one_ne_zero).pow m).mul (((tendsto_finsetProd .univ fun (v : InfinitePlace K) _ =>
    tendsto_finsetProd (.range v.mult) fun (i : ℕ) _ => ratio ((1 : Hecke K).shift v + i)).const_mul ((discr K).natAbs : ℂ)).mul
    ((S.comp (tendsto_atTop_add_const_right _ 2 tendsto_id)).div S (exp_ne_zero _)))))
  refine (T.congr' ((eventually_gt_atTop 1).mono fun x l => ?_)).trans_eq (by simp)
  have ne : (x : ℂ) ≠ 0 := mod_cast (one_pos.trans l).ne'
  rw [h.eq (by simp; linarith), h.eq (by simpa)]
  simp only [ofReal_zero, zero_mul, sub_zero, Hecke.factor, Pi.div_apply, Function.comp, id]
  rw [mul_div_mul_comm (_ ^ m), mul_div_assoc (_ / _ ^ m), mul_div_mul_comm (exp _ * _), mul_div_right_comm (_ * _ / _), mul_div_mul_comm (exp _),
    mul_div_assoc (exp _ / _), ← div_pow, Hecke.series_eq_exp _ (by simp; linarith), Hecke.series_eq_exp _ (by simpa), ofReal_add]
  congr 2
  · rw [← sub_eq_add_neg]; field_simp; ring
  congr 1
  · rw [← exp_sub, show ∀ a : ℂ, a / 2 * (x + 2) - a / 2 * x = a by intro; ring, ← ofReal_exp, Real.exp_log] <;> simp [Hecke.level, discr_ne_zero, -Nat.cast_natAbs]
  simp only [Hecke.gamma, Hecke.gammaAt, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.pow_eq_prod_const, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have pos : 0 < (x + ((1 : Hecke K).shift v + i)).re := by have := (1 : Hecke K).shift_re v; simp only [add_re, ofReal_re, natCast_re]; positivity
  have := Gammaℝ_ne_zero_of_re_pos pos
  rw [add_right_comm, Gammaℝ_add_two (ne_zero_of_re_pos pos)]; field_simp

theorem exists_log {n : ℝ → ℕ} (h : (1 : Hecke K).IsXi m 0 Λ) (s : LFun.Sparse fun t => n t)
    (e : ∃ c > 0, ∀ x > (0 : ℝ), ‖product (fun t => n t) (up x)‖ = c * ‖Λ x‖) : ∃ P : ℝ → ℝ, (∀ y > 0, HasDerivAt P (∑' t, n t * (y / (y ^ 2 + t ^ 2))) y) ∧
      Tendsto (fun y => P (y + 2) - P y - finrank ℚ K * Real.log ((y + 1 / 2) / 2 / Real.pi)) atTop (𝓝 (Real.log (discr K).natAbs)) := by
  refine ⟨fun y => (logProd (fun t => n t) (-I * y)).re, fun y l => ?_, ?_⟩
  · refine ((s.hasDerivAt_logProd (by simp [l.ne'])).comp (y : ℂ) (hasDerivAt_const_mul (-I))).real_of_complex.congr_deriv ?_
    rw [poles, ← tsum_mul_right, re_tsum ((s.summable_mul small_pole _).mul_right _)]
    congr 1; ext t; simp [pole, normSq_apply, sq, add_comm]
  obtain ⟨c, pos, e⟩ := e
  have T := (tendsto_step h).comp (tendsto_atTop_add_const_right _ (1 / 2) tendsto_id)
  refine ((T.norm.log (by simp [discr_ne_zero])).congr' ((eventually_gt_atTop 0).mono fun y l => ?_)).trans_eq (by rw [Complex.norm_natCast])
  replace e {y : ℝ} (l : 0 < y) : ‖Λ (y + 1 / 2 : ℝ)‖ = Real.exp (logProd (fun t => n t) (-I * y)).re / c := by
    rw [eq_div_iff pos.ne', mul_comm, ← e _ (by positivity), show up (y + 1 / 2 : ℝ) = -I * y by simp [up],
      LFun.Sparse.product_eq_exp (n := fun t => n t) s (by simp [l.ne']), norm_exp]; rfl
  simp only [Function.comp, id, norm_div, norm_pow]
  rw [show ((y + 1 / 2 : ℝ) + 2 : ℂ) = (y + 2 + 1 / 2 : ℝ) by push_cast; ring, e l, e (by positivity), div_div_div_cancel_right₀ pos.ne', ← Real.exp_sub,
    Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_two, Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_pow]

end QuaternionForms.Weil.Numbers
