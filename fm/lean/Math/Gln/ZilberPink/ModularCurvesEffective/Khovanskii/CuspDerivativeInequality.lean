import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.CuspPointwise

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

namespace J3

open J2

theorem bd2 (h0 : J0) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖sS z * (rr z - g3 z * zt z) + (z - a) * twoPiI₂ * sS z ^ 2 *
      ((rr z - g3 z * zt z) ^ 2 / 12 + 720 * zt z ^ 2)‖ ≤ ‖zt z‖ ^ 2 / 1000 := by
  obtain ⟨s0, q0, g0, hc, hsg, s1, s2, z1, z2, a1, dl, pb⟩ := sz h0 h1
  obtain ⟨E0, Es, yE, nl, nh, n1, Qn, E65, E2, E4⟩ := rf h0 h1
  have zb := za a h1 h2
  have e2 : sS z * (rr z - g3 z * zt z) + (z - a) * twoPiI₂ * sS z ^ 2 *
      ((rr z - g3 z * zt z) ^ 2 / 12 + 720 * zt z ^ 2) = sS z * (rr z - g3 z * zt z) +
      (z - a) * twoPiI₂ * ((sS z * (rr z - g3 z * zt z)) ^ 2 / 12 + 720 * (sS z * zt z) ^ 2) := by ring
  rw [e2]
  set P := sS z * (rr z - g3 z * zt z) with hP
  set E := ‖ZilberPinkModularCurves.ee (z / 6)‖ with hE
  set n := ‖zt z‖ ^ 2 with hn
  have n0 : 0 ≤ n := by positivity
  have t7 := norm_tpi_le_seven
  have E5 : 0 ≤ E ^ 5 := by positivity
  have pp : ‖P‖ ≤ E ^ 5 := by linarith
  have pp2 : ‖P‖ ^ 2 ≤ E ^ 10 := by
    have := pow_le_pow_left₀ (norm_nonneg _) pp 2
    rw [← pow_mul] at this
    exact this
  have e10 : E ^ 10 ≤ E ^ 2 * n := by
    have k1 := mul_le_mul_of_nonneg_left E4 (by positivity : (0 : ℝ) ≤ E ^ 6)
    have k2 := mul_le_mul_of_nonneg_left nl (by positivity : (0 : ℝ) ≤ E ^ 2)
    have x1 : E ^ 10 = E ^ 6 * E ^ 4 := by ring
    have x2 : E ^ 2 * (16 / 25 * E ^ 4) = 16 / 25 * E ^ 6 := by ring
    have E6 : 0 ≤ E ^ 6 := by positivity
    linarith
  have sz2 : ‖sS z‖ ^ 2 * n ≤ 121 / 100 * E ^ 2 * n := by
    have := pow_le_pow_left₀ (norm_nonneg _) s2 2
    have k := mul_le_mul_of_nonneg_right this n0
    rw [mul_pow] at k
    norm_num at k ⊢
    linarith
  have i1 : ‖P ^ 2 / 12 + 720 * (sS z * zt z) ^ 2‖ ≤ 873 * E ^ 2 * n := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖720 * (sS z * zt z) ^ 2‖ = 720 * (‖sS z‖ ^ 2 * n) := by
      rw [norm_mul, norm_pow, norm_mul, mul_pow, hn]
      simp
    rw [k, norm_div, norm_pow]
    simp only [Complex.norm_ofNat]
    have E2n : 0 ≤ E ^ 2 * n := by positivity
    linarith
  have w2 : (1 + z.im) * E ^ 2 ≤ 14 / 10 ^ 8 := by
    have x : (1 + z.im) * E ^ 2 = E * E + (z.im * E) * E := by ring
    have k1 := mul_le_mul_of_nonneg_right Es E0.le
    have k2 := mul_le_mul yE Es E0.le (by norm_num)
    linarith
  have k := mul_le_mul (mul_le_mul zb t7 (norm_nonneg _) (by linarith)) i1 (norm_nonneg _) (by positivity)
  have k5 : (1 + z.im) * 7 * (873 * E ^ 2 * n) ≤ 6111 * (14 / 10 ^ 8) * n := by
    have x : (1 + z.im) * 7 * (873 * E ^ 2 * n) = 6111 * ((1 + z.im) * E ^ 2) * n := by ring
    rw [x]
    exact mul_le_mul_of_nonneg_right (by linarith) n0
  have k6 : ‖P + (z - a) * twoPiI₂ * (P ^ 2 / 12 + 720 * (sS z * zt z) ^ 2)‖ ≤
      ‖P‖ + ‖z - (a : ℂ)‖ * ‖twoPiI₂‖ * ‖P ^ 2 / 12 + 720 * (sS z * zt z) ^ 2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul ((z - (a : ℂ)) * twoPiI₂), norm_mul (z - (a : ℂ)) twoPiI₂]
  linarith

theorem bdL (h0 : J0) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    |(twoPiI₂ * eP z / 6 * e).im| ≤ 105 / 100 * |e.re| + 140 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6 * ‖e‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, a1, -, -⟩ := sz h0 h1
  have e1 : twoPiI₂ * eP z / 6 * e = twoPiI₂ / 6 * e + twoPiI₂ * (eP z - 1) / 6 * e := by ring
  rw [e1, Complex.add_im]
  refine (abs_add_le _ _).trans ?_
  rw [(x0 e).2.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)]
  have k2 : |(twoPiI₂ * (eP z - 1) / 6 * e).im| ≤ ‖twoPiI₂‖ * ‖eP z - 1‖ / 6 * ‖e‖ := by
    refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_div, norm_mul]
    simp
  have k3 : ‖twoPiI₂‖ * ‖eP z - 1‖ ≤ 7 * (120 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6) :=
    mul_le_mul norm_tpi_le_seven a1 (norm_nonneg _) (by norm_num)
  have k4 := mul_le_mul_of_nonneg_right k3 (norm_nonneg e)
  have p : Real.pi / 3 ≤ 105 / 100 := by linarith [Real.pi_lt_d2]
  have k5 := mul_le_mul_of_nonneg_right p (abs_nonneg e.re)
  linarith

theorem bdX (h0 : J0) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    2 * |e.re| ≤ |(twoPiI₂ * sS z * (-g3 z / 3) * e * zt z).im| +
        7 / 3 * (3800 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6) * ‖e‖ ∧
      2 * |e.im| ≤ |(twoPiI₂ * sS z * (-g3 z / 3) * e * zt z).re| +
        7 / 3 * (3800 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6) * ‖e‖ := by
  obtain ⟨-, -, -, -, hsg, -, -, -, -, -, dl, -⟩ := sz h0 h1
  have hX : twoPiI₂ * sS z * (-g3 z / 3) * e * zt z =
      -(twoPiI₂ / 3) * e + -(twoPiI₂ / 3) * ((eR z / eQ z - 1) * e) := by
    linear_combination (-(twoPiI₂ / 3) * e) * hsg
  rw [hX]
  set u := -(twoPiI₂ / 3) * ((eR z / eQ z - 1) * e) with hu
  have err : ‖u‖ ≤ 7 / 3 * (3800 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6) * ‖e‖ := by
    rw [hu, norm_mul, norm_mul, norm_neg, norm_div]
    simp only [Complex.norm_ofNat]
    have k1 := mul_le_mul norm_tpi_le_seven dl (norm_nonneg _) (by norm_num)
    have k2 := mul_le_mul_of_nonneg_right k1 (norm_nonneg e)
    linarith
  have p2 : 2 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
  constructor
  · have k : -(2 * Real.pi / 3) * e.re = (-(twoPiI₂ / 3) * e + u).im + -u.im := by
      rw [Complex.add_im, (x0 e).1]
      ring
    have k2 : |-(2 * Real.pi / 3) * e.re| ≤ |(-(twoPiI₂ / 3) * e + u).im| + |u.im| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at k2
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.re)
    have := (Complex.abs_im_le_norm u).trans err
    linarith
  · have k : 2 * Real.pi / 3 * e.im = (-(twoPiI₂ / 3) * e + u).re + -u.re := by
      rw [Complex.add_re, (x0 e).2.1]
      ring
    have k2 : |2 * Real.pi / 3 * e.im| ≤ |(-(twoPiI₂ / 3) * e + u).re| + |u.re| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at k2
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.im)
    have := (Complex.abs_re_le_norm u).trans err
    linarith

theorem cond (h0 : J0) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(rr z - g3 z * zt z) * (g2 z * g2 z)‖ < 1 ∧ ‖(z - a) * sS z * (zt z * zt z)‖ ≤ 1 / 4 ∧
    ∀ e : ℂ, |(twoPiI₂ * eP z / 6 * e).im| +
      4 * (‖deriv (fun w => (w - a) * sS w * (zt w * zt w)) z‖ +
        ‖deriv (fun w => (w - a) * sS w * (rr w - g3 w * zt w)) z‖) * ‖e‖ ≤
      2 * |(twoPiI₂ * sS z * (-g3 z / 3) * e * zt z).im| +
        2 * ‖zt z‖ ^ 2 * |(twoPiI₂ * sS z * (-g3 z / 3) * e * zt z).re| := by
  obtain ⟨c1, c2⟩ := cond12 h0 a h1 h2
  refine ⟨c1, c2, fun e => ?_⟩
  obtain ⟨-, -, g0, -⟩ := sz h0 h1
  obtain ⟨-, -, -, -, -, n1, Qn, -⟩ := rf h0 h1
  have hz : z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := show 0 < z.im by linarith
  rw [(hd1 h0 (a : ℂ) hz g0).deriv, (hd2 h0 (a : ℂ) hz g0).deriv]
  have b1 := bd1 h0 a h1 h2
  have b2 := bd2 h0 a h1 h2
  have bL := bdL h0 h1 e
  obtain ⟨xi, xr⟩ := bdX h0 h1 e
  set E := ‖ZilberPinkModularCurves.ee (z / 6)‖ with hE
  set n := ‖zt z‖ ^ 2 with hn
  set kk := 7 / 3 * (3800 * E ^ 6) with hkk
  have N0 : 0 ≤ ‖e‖ := norm_nonneg _
  have hAB : ‖e‖ ≤ |e.re| + |e.im| := Complex.norm_le_abs_re_add_abs_im e
  have n0 : 0 ≤ n := by positivity
  have kk0 : 0 ≤ kk := by positivity
  have nk : n * kk ≤ kk := mul_le_of_le_one_left kk0 n1
  have hc : 140 * E ^ 6 + 4 * (n / 10 + n / 1000) + 2 * kk + 2 * (n * kk) ≤ 41 / 100 * n := by
    rw [hkk] at nk ⊢
    linarith
  have hcN := mul_le_mul hc hAB N0 (by positivity)
  have hnA : n * |e.re| ≤ |e.re| := mul_le_of_le_one_left (abs_nonneg _) n1
  have hnB : 0 ≤ n * |e.im| := by positivity
  have hd := mul_le_mul_of_nonneg_right (add_le_add b1 b2) N0
  have x1 := mul_le_mul_of_nonneg_left xr (by positivity : (0 : ℝ) ≤ 2 * n)
  have A0 := abs_nonneg e.re
  linarith

end J3

end

end ModularCurvesEffective.K
