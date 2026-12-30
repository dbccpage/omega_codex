import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.CuspInequalities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

namespace J3

open J2

theorem rf (h0 : J0) {z : ℂ} (h1 : 12 ≤ z.im) :
    0 < ‖ZilberPinkModularCurves.ee (z / 6)‖ ∧ ‖ZilberPinkModularCurves.ee (z / 6)‖ ≤ 1 / 10 ^ 5 ∧ z.im * ‖ZilberPinkModularCurves.ee (z / 6)‖ ≤ 1 / 72 ∧
    16 / 25 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 4 ≤ ‖zt z‖ ^ 2 ∧ ‖zt z‖ ^ 2 ≤ 169 / 100 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 4 ∧
    ‖zt z‖ ^ 2 ≤ 1 ∧ ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 9 * ‖zt z‖ ^ 2 ∧
    ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 5 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 5 ∧ ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 2 ≤ 1 / 10 ^ 10 ∧
    ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 4 ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, -, -, -, -, -, -, z1, z2, -⟩ := sz h0 h1
  have Es := norm_exp_div_six_le_of_im_ge h1
  have yE := yE h1
  set E := ‖ZilberPinkModularCurves.ee (z / 6)‖ with hE
  have E0 : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have E2 : E ^ 2 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ E0.le Es 2
    norm_num at this ⊢
    linarith
  have E4 : E ^ 4 ≤ 1 / 10 ^ 20 := by
    have := pow_le_pow_left₀ E0.le Es 4
    norm_num at this ⊢
    linarith
  have nl : 16 / 25 * E ^ 4 ≤ ‖zt z‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) z1 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have nh : ‖zt z‖ ^ 2 ≤ 169 / 100 * E ^ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) z2 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have Qn : E ^ 6 ≤ 1 / 10 ^ 9 * ‖zt z‖ ^ 2 := by
    have e6 : E ^ 6 = E ^ 2 * E ^ 4 := by ring
    have k := mul_le_mul_of_nonneg_right E2 (by positivity : (0 : ℝ) ≤ E ^ 4)
    have E4' : 0 ≤ E ^ 4 := by positivity
    linarith
  have E65 : E ^ 6 ≤ 1 / 10 ^ 5 * E ^ 5 := by
    have e6 : E ^ 6 = E * E ^ 5 := by ring
    have := mul_le_mul_of_nonneg_right Es (by positivity : (0 : ℝ) ≤ E ^ 5)
    linarith
  exact ⟨E0, Es, yE, nl, nh, by linarith, Qn, E65, E2, E4⟩

theorem za (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) : ‖z - (a : ℂ)‖ ≤ 1 + z.im := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [abs_of_pos (show 0 < z.im by linarith)]
  linarith

theorem cond12 (h0 : J0) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(rr z - g3 z * zt z) * (g2 z * g2 z)‖ < 1 ∧ ‖(z - a) * sS z * (zt z * zt z)‖ ≤ 1 / 4 := by
  obtain ⟨s0, q0, g0, hc, hsg, s1, s2, z1, z2, a1, dl, pb⟩ := sz h0 h1
  obtain ⟨E0, Es, yE, nl, nh, n1, Qn, E65, E2, E4⟩ := rf h0 h1
  have zb := za a h1 h2
  set E := ‖ZilberPinkModularCurves.ee (z / 6)‖ with hE
  have n0 : 0 ≤ ‖zt z‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have p1 : ‖(rr z - g3 z * zt z) * (g2 z * g2 z)‖ * (‖sS z‖ * ‖zt z‖ ^ 2) =
        ‖sS z * (rr z - g3 z * zt z)‖ := by
      rw [← norm_pow, ← norm_mul, ← norm_mul]
      congr 1
      linear_combination (sS z * (rr z - g3 z * zt z) * (g2 z * zt z + 1)) * hc
    have m1 : 576 / 1000 * E ^ 5 ≤ ‖sS z‖ * ‖zt z‖ ^ 2 := by
      have := mul_le_mul s1 nl (by positivity) (norm_nonneg _)
      have e5 : 9 / 10 * E * (16 / 25 * E ^ 4) = 576 / 1000 * E ^ 5 := by ring
      linarith
    have E5 : 0 < E ^ 5 := by positivity
    by_contra k
    push Not at k
    have := mul_le_mul_of_nonneg_right k (by positivity : (0 : ℝ) ≤ ‖sS z‖ * ‖zt z‖ ^ 2)
    linarith
  · have p2 : ‖(z - a) * sS z * (zt z * zt z)‖ = ‖z - (a : ℂ)‖ * ‖sS z‖ * ‖zt z‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, sq]
    rw [p2]
    have k1 : ‖z - (a : ℂ)‖ * ‖sS z‖ ≤ (1 + z.im) * (11 / 10 * E) :=
      mul_le_mul zb s2 (norm_nonneg _) (by linarith)
    have k2 : (1 + z.im) * (11 / 10 * E) ≤ 1 := by nlinarith
    have k3 := mul_le_mul (k1.trans k2) (nh.trans (show 169 / 100 * E ^ 4 ≤ 1 / 4 by linarith)) n0
      (by norm_num)
    linarith

theorem bd1 (h0 : J0) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖sS z * zt z ^ 2 * (1 + (z - a) * twoPiI₂ * (eP z / 6 + 2 / 3 * (eR z / eQ z)))‖ ≤ ‖zt z‖ ^ 2 / 10 := by
  obtain ⟨s0, q0, g0, hc, hsg, s1, s2, z1, z2, a1, dl, pb⟩ := sz h0 h1
  obtain ⟨E0, Es, yE, nl, nh, n1, Qn, E65, E2, E4⟩ := rf h0 h1
  have zb := za a h1 h2
  set E := ‖ZilberPinkModularCurves.ee (z / 6)‖ with hE
  have n0 : 0 ≤ ‖zt z‖ ^ 2 := by positivity
  have t7 := norm_tpi_le_seven
  have Q9 : E ^ 6 ≤ 1 / 10 ^ 9 := by nlinarith
  have m : ‖eP z / 6 + 2 / 3 * (eR z / eQ z)‖ ≤ 5 / 6 + 1 / 10 ^ 6 := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖2 / 3 * (eR z / eQ z)‖ = 2 / 3 * ‖eR z / eQ z‖ := by
      rw [norm_mul]
      simp only [norm_div, Complex.norm_ofNat]
    rw [k, norm_div]
    simp only [Complex.norm_ofNat]
    have p1 := near_hi a1
    have p2 := near_hi dl
    linarith
  have B1 : ‖1 + (z - a) * twoPiI₂ * (eP z / 6 + 2 / 3 * (eR z / eQ z))‖ ≤ 1 + (1 + z.im) * (584 / 100) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul]
    have k := mul_le_mul (mul_le_mul zb t7 (norm_nonneg _) (by linarith)) m (norm_nonneg _) (by positivity)
    have k2 : (1 + z.im) * 7 * (5 / 6 + 1 / 10 ^ 6) ≤ (1 + z.im) * (584 / 100) := by nlinarith
    linarith
  rw [norm_mul, norm_mul, norm_pow]
  have k1 := mul_le_mul s2 B1 (norm_nonneg _) (by positivity)
  have k2 : 11 / 10 * E * (1 + (1 + z.im) * (584 / 100)) ≤ 1 / 10 := by nlinarith
  have k3 := mul_le_mul_of_nonneg_left (k1.trans k2) n0
  linarith

end J3

end

end ModularCurvesEffective.K
