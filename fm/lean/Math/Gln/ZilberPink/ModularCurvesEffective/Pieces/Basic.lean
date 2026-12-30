import Mathlib
import Gln.ZilberPink.ModularCurves.Defs
import Gln.ZilberPink.ModularCurves.JInvariant.Main
import Gln.ZilberPink.Modular.Reduction.Statement
import Gln.ZilberPink.ModularCurvesEffective.CountingOrbitStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective

namespace W0

open Complex


open Complex ArithmeticFunction

theorem sigma_series_le (k : ℕ) (hk : k ≤ 5) (q : ℂ) (hq : ‖q‖ ≤ 1 / 100000) :
    ‖∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℕ) : ℂ) * q ^ ((n : ℕ) : ℤ)‖ ≤ 1001 / 1000 * ‖q‖ := by
  set r := ‖q‖ with hr
  have r0 : 0 ≤ r := norm_nonneg _
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => ((ArithmeticFunction.sigma k n : ℕ) : ℂ) * q ^ (n : ℤ))]
  have h0 : 0 ≤ 64 * r := by positivity
  have h1 : 64 * r < 1 := by linarith
  have hs := (hasSum_geometric_of_lt_one h0 h1).mul_left r
  have hb : ∀ n : ℕ, ‖((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℂ) * q ^ (((n + 1 : ℕ)) : ℤ)‖ ≤ r * (64 * r) ^ n := by
    intro n
    rw [zpow_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    have hn : ArithmeticFunction.sigma k (n + 1) ≤ 64 ^ n := by
      calc ArithmeticFunction.sigma k (n + 1) ≤ (n + 1) ^ (k + 1) := sigma_le_pow_succ k (n + 1)
        _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (2 ^ n) ^ 6 := Nat.pow_le_pow_left (Nat.lt_two_pow_self) 6
        _ = 64 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hn' : ((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℝ) ≤ (64 : ℝ) ^ n := by exact_mod_cast hn
    calc ((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℝ) * r ^ (n + 1) ≤ (64 : ℝ) ^ n * r ^ (n + 1) := by gcongr
      _ = r * (64 * r) ^ n := by rw [mul_pow, pow_succ]; ring
  have key := tsum_of_norm_bounded hs hb
  refine key.trans ?_
  have h2 : 0 < 1 - 64 * r := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ h2]
  nlinarith

theorem exp_small (y : ℝ) (hy : 2 ≤ y) : Real.exp (-(2 * Real.pi * y)) ≤ 1 / 100000 := by
  have hpi := Real.pi_gt_three
  have h12 : Real.exp (-(2 * Real.pi * y)) ≤ Real.exp (-12) := by
    apply Real.exp_le_exp.mpr; nlinarith
  refine h12.trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have he := Real.exp_one_gt_d9
  have : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith
  calc ((1 / 100000)⁻¹ : ℝ) ≤ (27 / 10) ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 := by gcongr

theorem norm_q (z : ℂ) : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [Complex.norm_exp]; congr 1; simp

theorem poly_bound (a b : ℂ) (s : ℝ) (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : s ≤ 1 / 50000) :
    ‖(1 + 240 * a) ^ 3 - (1 - 504 * b) ^ 2‖ ≤ 1740 * s := by
  have e : (1 + 240 * a) ^ 3 - (1 - 504 * b) ^ 2 =
      720 * a + 172800 * a ^ 2 + 13824000 * a ^ 3 + 1008 * b - 254016 * b ^ 2 := by ring
  rw [e]
  have s0 : 0 ≤ s := (norm_nonneg a).trans ha
  have na := norm_nonneg a
  have nb := norm_nonneg b
  calc ‖720 * a + 172800 * a ^ 2 + 13824000 * a ^ 3 + 1008 * b - 254016 * b ^ 2‖
      ≤ 720 * ‖a‖ + 172800 * ‖a‖ ^ 2 + 13824000 * ‖a‖ ^ 3 + 1008 * ‖b‖ + 254016 * ‖b‖ ^ 2 := by
        refine (norm_sub_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_ <;>
          simp [norm_pow]
    _ ≤ 720 * s + 172800 * s ^ 2 + 13824000 * s ^ 3 + 1008 * s + 254016 * s ^ 2 := by gcongr
    _ ≤ 1740 * s := by
        have : s ^ 2 ≤ s / 50000 := by nlinarith
        have : s ^ 3 ≤ s / 50000 ^ 2 := by nlinarith
        nlinarith


end W0

namespace W0


open UpperHalfPlane ModularForm

noncomputable section

def ser (k : ℕ) (τ : ℍ) : ℂ :=
  ∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℕ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)

theorem E4_eq_one_add_mul_ser (τ : ℍ) : E₄ τ = 1 + 240 * ser 3 τ := by
  have h : E₄ τ = _ := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ τ
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 1
  have h1 : (PowerSeries.coeff 1) (qExpansion 1 ⇑E₄) = 240 := E₄_qExpansion_coeff_one
  simp only [one_ne_zero, if_false] at hc
  rw [h1] at hc
  norm_num at hc
  have hs : (∑' n : ℕ+, ((ArithmeticFunction.sigma (4 - 1) (n : ℕ) : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = ser 3 τ := rfl
  rw [h, hs]
  linear_combination (-(ser 3 τ)) * hc

theorem E6_eq (τ : ℍ) : E₆ τ = 1 - 504 * ser 5 τ := by
  have h : E₆ τ = _ := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) ⟨3, rfl⟩ τ
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ 1
  have h1 : (PowerSeries.coeff 1) (qExpansion 1 ⇑E₆) = -504 := E₆_qExpansion_coeff_one
  simp only [one_ne_zero, if_false] at hc
  rw [h1] at hc
  norm_num at hc
  have hs : (∑' n : ℕ+, ((ArithmeticFunction.sigma (6 - 1) (n : ℕ) : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = ser 5 τ := rfl
  rw [h, hs]
  linear_combination (ser 5 τ) * hc

theorem bounds (τ : ℍ) (hy : 2 ≤ (τ : ℂ).im) :
    Real.exp (-(2 * Real.pi * (τ : ℂ).im)) ≤ 1 / 100000 ∧
    ‖E₄ τ - 1‖ ≤ 241 * Real.exp (-(2 * Real.pi * (τ : ℂ).im)) ∧
    ‖E₆ τ - 1‖ ≤ 505 * Real.exp (-(2 * Real.pi * (τ : ℂ).im)) ∧
    ‖discriminant τ‖ ≤ 2 * Real.exp (-(2 * Real.pi * (τ : ℂ).im)) := by
  set r := Real.exp (-(2 * Real.pi * (τ : ℂ).im)) with hr
  have hr1 : r ≤ 1 / 100000 := exp_small _ hy
  have r0 : 0 ≤ r := (Real.exp_pos _).le
  have hq : ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ = r := norm_q _
  have hA : ‖ser 3 τ‖ ≤ 1001 / 1000 * r := by
    have := sigma_series_le 3 (by norm_num) _ (hq ▸ hr1)
    rw [hq] at this; exact this
  have hB : ‖ser 5 τ‖ ≤ 1001 / 1000 * r := by
    have := sigma_series_le 5 (by norm_num) _ (hq ▸ hr1)
    rw [hq] at this; exact this
  refine ⟨hr1, ?_, ?_, ?_⟩
  · rw [E4_eq_one_add_mul_ser, add_sub_cancel_left, norm_mul]; norm_num; linarith
  · rw [E6_eq, sub_sub_cancel_left, norm_neg, norm_mul]; norm_num; linarith
  · rw [discriminant_eq_E₄_cube_sub_E₆_sq, E4_eq_one_add_mul_ser, E6_eq, norm_div]
    have := poly_bound (ser 3 τ) (ser 5 τ) (1001 / 1000 * r) hA hB (by linarith)
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    linarith

theorem jC_eq_E4_cube_div_discriminant (z : ℂ) (hz : 0 < z.im) :
    ZilberPinkModularCurves.modularJComplex₂ z = E₄ ⟨z, hz⟩ ^ 3 / discriminant ⟨z, hz⟩ := by
  simp only [ZilberPinkModularCurves.modularJComplex₂, ZilberPinkModularCurves.modularJ, ofComplex_apply_of_im_pos hz]

theorem hasDerivAt_jInvariant (hR5 : ZilberPinkModular.Z.R5) (z : ℂ) (hz : 0 < z.im) :
    HasDerivAt ZilberPinkModularCurves.modularJComplex₂ (-(2 * Real.pi * Complex.I) * E₄ ⟨z, hz⟩ ^ 2 * E₆ ⟨z, hz⟩ /
      discriminant ⟨z, hz⟩) z := by
  set τ : ℍ := ⟨z, hz⟩ with hτ
  have hnhds : {w : ℂ | 0 < w.im} ∈ nhds z :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  have d4 : DifferentiableAt ℂ (⇑E₄ ∘ ofComplex) z :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)).differentiableAt hnhds
  have d6 : DifferentiableAt ℂ (⇑E₆ ∘ ofComplex) z :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)).differentiableAt hnhds
  obtain ⟨-, r4, r6⟩ := hR5 τ
  have c0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have e4 : deriv (⇑E₄ ∘ ofComplex) z =
      2 * Real.pi * Complex.I * ((EisensteinSeries.E2 τ * E₄ τ - E₆ τ) / 3) := by
    rw [← r4, Derivative.normalizedDerivOfComplex]; field_simp; rfl
  have e6 : deriv (⇑E₆ ∘ ofComplex) z =
      2 * Real.pi * Complex.I * ((EisensteinSeries.E2 τ * E₆ τ - E₄ τ ^ 2) / 2) := by
    rw [← r6, Derivative.normalizedDerivOfComplex]; field_simp; rfl
  have h4 := d4.hasDerivAt; rw [e4] at h4
  have h6 := d6.hasDerivAt; rw [e6] at h6
  have v4 : (⇑E₄ ∘ ofComplex) z = E₄ τ := by simp [Function.comp, ofComplex_apply_of_im_pos hz, hτ]
  have v6 : (⇑E₆ ∘ ofComplex) z = E₆ τ := by simp [Function.comp, ofComplex_apply_of_im_pos hz, hτ]
  have hfun : ZilberPinkModularCurves.modularJComplex₂ = fun w => (⇑E₄ ∘ ofComplex) w ^ 3 /
      (((⇑E₄ ∘ ofComplex) w ^ 3 - (⇑E₆ ∘ ofComplex) w ^ 2) / 1728) := by
    funext w
    simp only [ZilberPinkModularCurves.modularJComplex₂, ZilberPinkModularCurves.modularJ, Function.comp, discriminant_eq_E₄_cube_sub_E₆_sq]
  have hD : discriminant τ = (E₄ τ ^ 3 - E₆ τ ^ 2) / 1728 := discriminant_eq_E₄_cube_sub_E₆_sq τ
  have hDne : discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hDne' : ((⇑E₄ ∘ ofComplex) z ^ 3 - (⇑E₆ ∘ ofComplex) z ^ 2) / 1728 ≠ 0 := by
    rw [v4, v6, ← hD]; exact hDne
  have hj := (h4.pow 3).div (((h4.pow 3).sub (h6.pow 2)).div_const 1728) hDne'
  have hj' : HasDerivAt (fun w => (⇑E₄ ∘ ofComplex) w ^ 3 /
      (((⇑E₄ ∘ ofComplex) w ^ 3 - (⇑E₆ ∘ ofComplex) w ^ 2) / 1728)) _ z := hj
  rw [hfun]
  refine hj'.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.sub_apply, v4, v6]
  rw [hD]
  have hD' : (E₄ τ ^ 3 - E₆ τ ^ 2) / 1728 ≠ 0 := hD ▸ hDne
  rw [div_eq_div_iff (pow_ne_zero 2 hD') hD']
  ring

end


end W0

namespace W0

open UpperHalfPlane ModularForm

theorem one_le_norm_E (a : ℂ) (s : ℝ) (h : ‖a - 1‖ ≤ s) : 1 - s ≤ ‖a‖ := by
  have := norm_sub_le a (a - 1)
  rw [sub_sub_cancel, norm_one] at this
  linarith

theorem norm_E_le (a : ℂ) (s : ℝ) (h : ‖a - 1‖ ≤ s) : ‖a‖ ≤ 1 + s := by
  have := norm_add_le (a - 1) 1
  rw [sub_add_cancel, norm_one] at this
  linarith

end W0

open UpperHalfPlane ModularForm in
theorem jInvariant_numerical_estimates_of (hR5 : ZilberPinkModular.Z.R5) : W0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hy
    have hz : 0 < z.im := by linarith
    obtain ⟨hr1, b4, -, bD⟩ := W0.bounds ⟨z, hz⟩ hy
    set r := Real.exp (-(2 * Real.pi * z.im)) with hr
    have r0 : 0 < r := Real.exp_pos _
    have l4 := W0.one_le_norm_E _ _ b4
    have hDpos : 0 < ‖discriminant (⟨z, hz⟩ : ℍ)‖ := norm_pos_iff.mpr (discriminant_ne_zero _)
    have hexp : Real.exp (2 * Real.pi * z.im) * r = 1 := by rw [hr, ← Real.exp_add]; simp
    rw [W0.jC_eq_E4_cube_div_discriminant z hz, norm_div, norm_pow]
    have hle : Real.exp (2 * Real.pi * z.im) / 4 ≤ ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 3 / ‖discriminant (⟨z, hz⟩ : ℍ)‖ := by
      rw [div_le_div_iff₀ (by norm_num) hDpos]
      have e0 : 0 < Real.exp (2 * Real.pi * z.im) := Real.exp_pos _
      have h1 : Real.exp (2 * Real.pi * z.im) * ‖discriminant (⟨z, hz⟩ : ℍ)‖ ≤ 2 := by
        calc Real.exp (2 * Real.pi * z.im) * ‖discriminant (⟨z, hz⟩ : ℍ)‖
            ≤ Real.exp (2 * Real.pi * z.im) * (2 * r) := by gcongr
          _ = 2 := by linear_combination 2 * hexp
      have h2 : (1 / 2 : ℝ) ≤ ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 3 := by
        have : (99 / 100 : ℝ) ≤ ‖E₄ (⟨z, hz⟩ : ℍ)‖ := by linarith
        calc (1 / 2 : ℝ) ≤ (99 / 100) ^ 3 := by norm_num
          _ ≤ _ := by gcongr
      linarith
    have hl4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    calc 2 * Real.pi * z.im - 10 ≤ 2 * Real.pi * z.im - Real.log 4 := by linarith
      _ = Real.log (Real.exp (2 * Real.pi * z.im) / 4) := by
        rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
      _ ≤ _ := Real.log_le_log (by positivity) hle
  · intro z hy
    have hz : 0 < z.im := by linarith
    obtain ⟨hr1, b4, b6, -⟩ := W0.bounds ⟨z, hz⟩ hy
    set r := Real.exp (-(2 * Real.pi * z.im)) with hr
    have r0 : 0 < r := Real.exp_pos _
    have l4 := W0.norm_E_le _ _ b4
    have l6 := W0.one_le_norm_E _ _ b6
    have hDpos : 0 < ‖discriminant (⟨z, hz⟩ : ℍ)‖ := norm_pos_iff.mpr (discriminant_ne_zero _)
    rw [(W0.hasDerivAt_jInvariant hR5 z hz).deriv, W0.jC_eq_E4_cube_div_discriminant z hz]
    have hn : ‖-(2 * (Real.pi : ℂ) * Complex.I) * E₄ (⟨z, hz⟩ : ℍ) ^ 2 * E₆ (⟨z, hz⟩ : ℍ) /
        discriminant (⟨z, hz⟩ : ℍ)‖ = 2 * Real.pi * (‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 2 * ‖E₆ (⟨z, hz⟩ : ℍ)‖) /
        ‖discriminant (⟨z, hz⟩ : ℍ)‖ := by
      rw [norm_div, norm_mul, norm_mul, norm_neg, norm_pow, norm_mul, norm_mul, Complex.norm_I,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      norm_num; ring
    rw [hn, norm_div, norm_pow]
    apply div_le_div_of_nonneg_right _ hDpos.le
    have hpi := Real.pi_gt_three
    have e6 : ‖E₄ (⟨z, hz⟩ : ℍ)‖ ≤ 2 * Real.pi * ‖E₆ (⟨z, hz⟩ : ℍ)‖ := by nlinarith
    calc ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 3 = ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 2 * ‖E₄ (⟨z, hz⟩ : ℍ)‖ := by ring
      _ ≤ ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 2 * (2 * Real.pi * ‖E₆ (⟨z, hz⟩ : ℍ)‖) := by gcongr
      _ = _ := by ring
  · intro z hz h0 h1
    have hz' : 0 < z.im := hz
    rw [(W0.hasDerivAt_jInvariant hR5 z hz').deriv]
    rw [W0.jC_eq_E4_cube_div_discriminant z hz'] at h0 h1
    have hD := discriminant_eq_E₄_cube_sub_E₆_sq (⟨z, hz'⟩ : ℍ)
    have hDne := discriminant_ne_zero (⟨z, hz'⟩ : ℍ)
    have h4 : E₄ (⟨z, hz'⟩ : ℍ) ≠ 0 := by
      intro h; apply h0; rw [h]; simp
    have h6 : E₆ (⟨z, hz'⟩ : ℍ) ≠ 0 := by
      intro h; apply h1
      rw [h] at hD
      rw [div_eq_iff hDne, hD]; ring
    have c0 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr c0) (pow_ne_zero _ h4)) h6) hDne
  · intro x
    obtain ⟨τ, hτ⟩ := ZilberPinkModularCurves.J.J2_holds x
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
    refine ⟨((g • τ : ℍ) : ℂ), ⟨(g • τ).coe_im_pos, hg.2, ?_⟩, ?_⟩
    · have h1 := hg.1
      rw [Complex.normSq_eq_norm_sq] at h1
      nlinarith [norm_nonneg ((g • τ : ℍ) : ℂ)]
    · rw [ZilberPinkModularCurves.modularJComplex₂, ofComplex_apply]
      exact (ZilberPinkModularCurves.J.J1_holds.2.1 g τ).1.trans hτ
  · intro z _
    exact discriminant_ne_zero _
  · exact ZilberPinkModularCurves.J.J1_holds.1.2
  · intro z hz e
    have hz' : 0 < z.im := hz
    have hze : 0 < (z + e).im := by simpa using hz'
    have hof : ofComplex (z + e) = ModularGroup.T ^ e • ofComplex z := by
      ext
      rw [ofComplex_apply_of_im_pos hze, modular_T_zpow_smul, coe_vadd, ofComplex_apply_of_im_pos hz']
      simp [add_comm]
    show discriminant (ofComplex (z + e)) = discriminant (ofComplex z)
    rw [hof, (ZilberPinkModularCurves.J.J1_holds.2.1 _ _).2]
    simp [ModularGroup.coe_T_zpow]

end ModularCurvesEffective
