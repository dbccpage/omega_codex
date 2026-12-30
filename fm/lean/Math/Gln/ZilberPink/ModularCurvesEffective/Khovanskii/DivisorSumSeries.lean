import Mathlib
import Gln.ZilberPink.Modular.Reduction.Statement
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open UpperHalfPlane ModularForm EisensteinSeries

namespace J0

noncomputable section

def ser (k : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℕ) : ℂ) * q ^ (n : ℕ)

theorem ser_le (k : ℕ) (hk : k ≤ 5) (q : ℂ) (hq : ‖q‖ ≤ 1 / 80) : ‖ser k q‖ ≤ 5 * ‖q‖ := by
  unfold ser
  set r := ‖q‖ with hr
  have r0 : 0 ≤ r := norm_nonneg _
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => ((ArithmeticFunction.sigma k n : ℕ) : ℂ) * q ^ n)]
  have h0 : 0 ≤ 64 * r := by positivity
  have h1 : 64 * r < 1 := by linarith
  have hs := (hasSum_geometric_of_lt_one h0 h1).mul_left r
  have hb : ∀ n : ℕ, ‖((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℂ) * q ^ (n + 1)‖ ≤
      r * (64 * r) ^ n := by
    intro n
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hn : ArithmeticFunction.sigma k (n + 1) ≤ 64 ^ n := by
      calc ArithmeticFunction.sigma k (n + 1) ≤ (n + 1) ^ (k + 1) :=
            ArithmeticFunction.sigma_le_pow_succ k (n + 1)
        _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (2 ^ n) ^ 6 := Nat.pow_le_pow_left (Nat.lt_two_pow_self) 6
        _ = 64 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hn' : ((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℝ) ≤ (64 : ℝ) ^ n := by exact_mod_cast hn
    calc ((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℝ) * r ^ (n + 1) ≤ (64 : ℝ) ^ n * r ^ (n + 1) := by
          gcongr
      _ = r * (64 * r) ^ n := by rw [mul_pow, pow_succ]; ring
  refine (tsum_of_norm_bounded hs hb).trans ?_
  have h2 : 0 < 1 - 64 * r := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ h2]
  nlinarith

theorem norm_ee_le_one_div_eighty (z : ℂ) (hz : 7 / 10 ≤ z.im) : ‖ZilberPinkModularCurves.ee z‖ ≤ 1 / 80 := by
  have e : ‖ZilberPinkModularCurves.ee z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
    unfold ZilberPinkModularCurves.ee
    rw [Complex.norm_exp]; congr 1; simp
  have hpi := Real.pi_gt_d4
  have h12 : Real.exp (-(2 * Real.pi * z.im)) ≤ Real.exp (-(4 + 398 / 1000)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  rw [e]
  refine h12.trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), Real.exp_add]
  have he := Real.exp_one_gt_d9
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h27 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith
  have h5 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 398 / 1000 by norm_num)
  rw [h4]
  calc ((1 / 80)⁻¹ : ℝ) ≤ (2718 / 1000) ^ 4 * (1 + 398 / 1000 + (398 / 1000) ^ 2 / 2) := by norm_num
    _ ≤ Real.exp 1 ^ 4 * Real.exp (398 / 1000) := by gcongr

theorem E2_eq (τ : ℍ) : E2 τ = 1 - 24 * ser 1 (ZilberPinkModularCurves.ee τ) := E2_eq_tsum_cexp τ

theorem E4_eq_one_add_mul_ser_ee (τ : ℍ) : E₄ τ = 1 + 240 * ser 3 (ZilberPinkModularCurves.ee τ) := by
  have h : E₄ τ = _ := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ τ
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 1
  have h1 : (PowerSeries.coeff 1) (qExpansion 1 ⇑E₄) = 240 := E₄_qExpansion_coeff_one
  simp only [one_ne_zero, if_false] at hc
  rw [h1] at hc
  norm_num at hc
  have hs : (∑' n : ℕ+, ((ArithmeticFunction.sigma (4 - 1) (n : ℕ) : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = ser 3 (ZilberPinkModularCurves.ee τ) := by
    simp only [zpow_natCast]; rfl
  rw [h, hs]
  linear_combination (-(ser 3 (ZilberPinkModularCurves.ee τ))) * hc

theorem E6_eq (τ : ℍ) : E₆ τ = 1 - 504 * ser 5 (ZilberPinkModularCurves.ee τ) := by
  have h : E₆ τ = _ := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) ⟨3, rfl⟩ τ
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ 1
  have h1 : (PowerSeries.coeff 1) (qExpansion 1 ⇑E₆) = -504 := E₆_qExpansion_coeff_one
  simp only [one_ne_zero, if_false] at hc
  rw [h1] at hc
  norm_num at hc
  have hs : (∑' n : ℕ+, ((ArithmeticFunction.sigma (6 - 1) (n : ℕ) : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = ser 5 (ZilberPinkModularCurves.ee τ) := by
    simp only [zpow_natCast]; rfl
  rw [h, hs]
  linear_combination (ser 5 (ZilberPinkModularCurves.ee τ)) * hc

theorem prod_le (q : ℂ) (hq : ‖q‖ ≤ 1 / 80) :
    ‖(∏' n : ℕ, (1 - q ^ (n + 1))) - 1‖ ≤ 21 / 10 * ‖q‖ := by
  set r := ‖q‖ with hr
  have r0 : 0 ≤ r := norm_nonneg _
  have r1 : r < 1 := by linarith
  have hp := (multipliable_one_sub_pow (q := q) r1).hasProd
  have hs := (hasSum_geometric_of_lt_one r0 r1).mul_left r
  refine le_of_tendsto ((hp.sub_const 1).norm) (Filter.Eventually.of_forall fun t => ?_)
  have h1 := Finset.norm_prod_one_add_sub_one_le t (fun n : ℕ => -q ^ (n + 1))
  have h2 : ∑ n ∈ t, ‖-q ^ (n + 1)‖ ≤ r * (1 - r)⁻¹ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
      (sum_le_hasSum t (fun n _ => by positivity) hs)
    rw [norm_neg, norm_pow, pow_succ']
  have h3 : r * (1 - r)⁻¹ ≤ 21 / 20 * r := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 := Real.abs_exp_sub_one_le (x := 21 / 20 * r) (by rw [abs_of_nonneg (by positivity)]; linarith)
  rw [abs_of_nonneg (show 0 ≤ 21 / 20 * r by positivity)] at h4
  have h5 := Real.exp_le_exp.2 (h2.trans h3)
  have h6 := le_abs_self (Real.exp (21 / 20 * r) - 1)
  simp only [← sub_eq_add_neg] at h1
  linarith

theorem norm_pow_four_sub_one_le (P : ℂ) (r : ℝ) (hr : r ≤ 1 / 80) (h : ‖P - 1‖ ≤ 21 / 10 * r) :
    ‖P ^ 4 - 1‖ ≤ 10 * r := by
  obtain ⟨u, rfl⟩ : ∃ u, P = 1 + u := ⟨P - 1, by ring⟩
  rw [add_sub_cancel_left] at h
  have e : (1 + u) ^ 4 - 1 = u * (4 + u * (6 + u * (4 + u))) := by ring
  have u0 := norm_nonneg u
  have u1 : ‖u‖ ≤ 1 / 20 := by linarith
  have a1 : ‖4 + u‖ ≤ 5 := (norm_add_le _ _).trans (by simp only [Complex.norm_ofNat]; linarith)
  have a2 : ‖6 + u * (4 + u)‖ ≤ 7 := (norm_add_le _ _).trans (by
    simp only [Complex.norm_ofNat, norm_mul]; nlinarith [norm_nonneg (4 + u)])
  have a3 : ‖4 + u * (6 + u * (4 + u))‖ ≤ 9 / 2 := (norm_add_le _ _).trans (by
    simp only [Complex.norm_ofNat, norm_mul]; nlinarith [norm_nonneg (6 + u * (4 + u))])
  rw [e, norm_mul]
  nlinarith [norm_nonneg (4 + u * (6 + u * (4 + u)))]

theorem sS_div_eq_tprod_pow_four (z : ℂ) : sS z / ZilberPinkModularCurves.ee (z / 6) = (∏' n : ℕ, (1 - ZilberPinkModularCurves.ee z ^ (n + 1))) ^ 4 := by
  have h0 : ZilberPinkModularCurves.ee (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have h1 : Function.Periodic.qParam 24 z ^ 4 = ZilberPinkModularCurves.ee (z / 6) := by
    unfold ZilberPinkModularCurves.ee Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [div_eq_iff h0, sS, eta, mul_pow, h1, mul_comm]
  simp only [eta_q_eq_pow]
  rfl

theorem ram (h : ZilberPinkModular.Z.R5) (z : ℂ) (hz : z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) :
    HasDerivAt eP (twoPiI₂ * ((eP z ^ 2 - eQ z) / 12)) z ∧
    HasDerivAt eQ (twoPiI₂ * ((eP z * eQ z - eR z) / 3)) z ∧
    HasDerivAt eR (twoPiI₂ * ((eP z * eR z - eQ z ^ 2) / 2)) z ∧
    HasDerivAt eta (twoPiI₂ / 24 * eP z * eta z) z ∧ dC z = eta z ^ 24 ∧
    ZilberPinkModularCurves.modularJComplex₂ z = eQ z ^ 3 / eta z ^ 24 ∧ eta z ^ 24 = (eQ z ^ 3 - eR z ^ 2) / 1728 := by
  obtain ⟨r1, r2, r3⟩ := h ⟨z, hz⟩
  rw [Derivative.normalizedDerivOfComplex, inv_mul_eq_iff_eq_mul₀ Complex.two_pi_I_ne_zero] at r1 r2 r3
  have e : eta z ^ 24 = _ := discriminant_eq_E₄_cube_sub_E₆_sq ⟨z, hz⟩
  have n := eta_ne_zero hz
  have v2 : eP z = E2 ⟨z, hz⟩ := by simp only [eP, ofComplex_apply_of_im_pos hz]
  have v4 : eQ z = E₄ ⟨z, hz⟩ := by simp only [eQ, ofComplex_apply_of_im_pos hz]
  have v6 : eR z = E₆ ⟨z, hz⟩ := by simp only [eR, ofComplex_apply_of_im_pos hz]
  rw [v2, v4, v6]
  simp only [dC, ZilberPinkModularCurves.modularJComplex₂, ZilberPinkModularCurves.modularJ, ofComplex_apply_of_im_pos hz]
  exact ⟨(mdifferentiableAt_iff.1 (E2_mdifferentiable ⟨z, hz⟩)).hasDerivAt.congr_deriv r1,
    (mdifferentiableAt_iff.1 (ModularFormClass.holo E₄ ⟨z, hz⟩)).hasDerivAt.congr_deriv r2,
    (mdifferentiableAt_iff.1 (ModularFormClass.holo E₆ ⟨z, hz⟩)).hasDerivAt.congr_deriv r3,
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hz).hasDerivAt.congr_deriv (((div_eq_iff n).1
      (logDeriv_eta_eq_E2 ⟨z, hz⟩)).trans (by unfold twoPiI₂; ring)), rfl, rfl, e⟩

end

end J0

open J0 in
theorem J0_of (h : ZilberPinkModular.Z.R5) : J0 := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ram h z hz
    have n := eta_ne_zero hz
    have s0 : sS z ≠ 0 := pow_ne_zero 4 n
    have s6 : sS z ^ 6 = eta z ^ 24 := (pow_mul _ 4 6).symm
    have hs : HasDerivAt sS (twoPiI₂ * sS z * eP z / 6) z :=
      (h4.fun_pow 4).congr_deriv (by unfold sS; push_cast; ring)
    rw [← s6] at h5 h6 h7
    refine ⟨s0, h5.symm, ?_, ?_, hs.congr_deriv ?_,
      (h2.fun_div (hs.fun_pow 2) (pow_ne_zero 2 s0)).congr_deriv ?_,
      (h3.fun_div (hs.fun_pow 3) (pow_ne_zero 3 s0)).congr_deriv ?_,
      (h1.fun_div hs s0).congr_deriv ?_, h1.congr_deriv (by ring), h2.congr_deriv (by ring),
      h3.congr_deriv (by ring)⟩
    · unfold g2 g3
      field_simp
      linear_combination -1728 * h7
    · rw [h6, g2, div_pow, ← pow_mul]
    · unfold rr; field_simp
    · unfold g3; push_cast; field_simp; ring
    · unfold g2; push_cast; field_simp; ring
    · unfold rr g2; field_simp; ring
  · have hz' : 0 < z.im := by linarith
    have hq := norm_ee_le_one_div_eighty z hz
    have v2 : eP z = 1 - 24 * ser 1 (ZilberPinkModularCurves.ee z) := by
      simp only [eP, ofComplex_apply_of_im_pos hz']; exact E2_eq ⟨z, hz'⟩
    have v4 : eQ z = 1 + 240 * ser 3 (ZilberPinkModularCurves.ee z) := by
      simp only [eQ, ofComplex_apply_of_im_pos hz']; exact E4_eq_one_add_mul_ser_ee ⟨z, hz'⟩
    have v6 : eR z = 1 - 504 * ser 5 (ZilberPinkModularCurves.ee z) := by
      simp only [eR, ofComplex_apply_of_im_pos hz']; exact E6_eq ⟨z, hz'⟩
    have b1 := ser_le 1 (by norm_num) _ hq
    have b3 := ser_le 3 (by norm_num) _ hq
    have b5 := ser_le 5 (by norm_num) _ hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [v2, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_ofNat]; linarith
    · rw [v4, add_sub_cancel_left, norm_mul, Complex.norm_ofNat]; linarith
    · rw [v6, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_ofNat]; linarith
    · rw [sS_div_eq_tprod_pow_four]; exact norm_pow_four_sub_one_le _ _ hq (prod_le _ hq)

end ModularCurvesEffective.K
