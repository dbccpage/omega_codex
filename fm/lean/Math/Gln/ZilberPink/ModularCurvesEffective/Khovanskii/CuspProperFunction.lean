import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.CuspDerivativeInequality

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

namespace J3

open J2

theorem g2c (z : ℂ) (a : ℝ) :
    g2 z * Complex.exp (twoPiI₂ * a / 3) = ph z * Complex.exp (twoPiI₂ * (a - z) / 3) := by
  have x1 : ZilberPinkModularCurves.ee (z / 6) ^ 2 = Complex.exp (twoPiI₂ * z / 3) := by
    show Complex.exp (2 * Real.pi * Complex.I * (z / 6)) ^ 2 = Complex.exp (twoPiI₂ * z / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [twoPiI₂]
    push_cast
    ring
  simp only [ph]
  rw [x1, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem twoPiI_mul_sub_div_three_re_im (z : ℂ) (a : ℝ) : (twoPiI₂ * ((a : ℂ) - z) / 3).re = 2 * Real.pi * z.im / 3 ∧
    (twoPiI₂ * ((a : ℂ) - z) / 3).im = 2 * Real.pi * (a - z.re) / 3 := by
  simp only [twoPiI₂]
  constructor <;> simp

theorem hre (h0 : J0) (a : ℝ) {z : ℂ} (h : 12 ≤ z.im) :
    |(g2 z * Complex.exp (twoPiI₂ * a / 3)).re -
        Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3)| ≤
      Real.exp (2 * Real.pi * z.im / 3) / 100 ∧
    ‖g2 z * Complex.exp (twoPiI₂ * a / 3)‖ ≤ 101 / 100 * Real.exp (2 * Real.pi * z.im / 3) := by
  have p := phi_near h0 h
  obtain ⟨w1, w2⟩ := twoPiI_mul_sub_div_three_re_im z a
  rw [g2c]
  set w := Complex.exp (twoPiI₂ * ((a : ℂ) - z) / 3) with hw
  have nw : ‖w‖ = Real.exp (2 * Real.pi * z.im / 3) := by rw [hw, Complex.norm_exp, w1]
  have rw' : w.re = Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3) := by
    rw [hw, Complex.exp_re, w1, w2]
  have e : ph z * w = w + (ph z - 1) * w := by ring
  constructor
  · rw [e, Complex.add_re, rw', add_sub_cancel_left]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, nw]
    have := mul_le_mul_of_nonneg_right p (Real.exp_pos (2 * Real.pi * z.im / 3)).le
    linarith
  · rw [norm_mul, nw]
    have := near_hi p
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem pos_in (h0 : J0) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1 / 8) (hy : 20 ≤ z.im) :
    0 < (g2 z * Complex.exp (twoPiI₂ * a / 3)).re - 2 * Real.exp (8 * Real.pi) := by
  obtain ⟨k, -⟩ := hre h0 a (show 12 ≤ z.im by linarith)
  set R := Real.exp (2 * Real.pi * z.im / 3) with hR
  set θ := 2 * Real.pi * (a - z.re) / 3 with hθ
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_d2
  have t2 : θ ^ 2 ≤ 1 / 10 := by
    have k1 : |a - z.re| ≤ 1 / 8 := by rw [abs_sub_comm]; exact hx
    have k2 : θ ^ 2 = (2 * Real.pi / 3) ^ 2 * (a - z.re) ^ 2 := by rw [hθ]; ring
    have k3 : (a - z.re) ^ 2 ≤ 1 / 64 := by
      have := sq_le_sq' (abs_le.1 k1).1 (abs_le.1 k1).2
      linarith
    have k4 : (2 * Real.pi / 3) ^ 2 ≤ 5 := by nlinarith
    rw [k2]
    nlinarith
  have c : 1 / 2 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  have R0 : 0 < R := Real.exp_pos _
  have R1 : 17 * Real.exp (8 * Real.pi) ≤ R := by
    have a1 : 8 * Real.pi + 16 ≤ 2 * Real.pi * z.im / 3 := by nlinarith
    have a2 := Real.exp_le_exp.2 a1
    rw [Real.exp_add] at a2
    have a3 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    have a4 := mul_le_mul_of_nonneg_left a3 (Real.exp_pos (8 * Real.pi)).le
    rw [← hR] at a2
    linarith
  have k2 := (abs_le.1 k).1
  have k3 := mul_le_mul_of_nonneg_left c R0.le
  have e8 := Real.exp_pos (8 * Real.pi)
  linarith

theorem cos_two_pi_mul_div_three_of_abs_eq_one (t : ℝ) (ht : |t| = 1) : Real.cos (2 * Real.pi * t / 3) = -1 / 2 := by
  have c : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rcases abs_eq (zero_le_one) |>.1 ht with h | h
  · rw [h, mul_one]; exact c
  · rw [h, show 2 * Real.pi * -1 / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg]; exact c

theorem out (h0 : J0) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1) (hy : 12 ≤ z.im)
    (hp : 0 < (g2 z * Complex.exp (twoPiI₂ * a / 3)).re - 2 * Real.exp (8 * Real.pi)) :
    |z.re - a| < 1 ∧ 12 < z.im := by
  obtain ⟨k, kn⟩ := hre h0 a hy
  have e8 := Real.exp_pos (8 * Real.pi)
  have R0 := Real.exp_pos (2 * Real.pi * z.im / 3)
  constructor
  · by_contra q
    have q1 : |a - z.re| = 1 := by rw [abs_sub_comm]; linarith
    rw [cos_two_pi_mul_div_three_of_abs_eq_one _ q1] at k
    have := (abs_le.1 k).2
    linarith
  · by_contra q
    have q1 : z.im = 12 := by linarith
    have k2 := (Complex.re_le_norm _).trans kn
    rw [q1, show 2 * Real.pi * 12 / 3 = 8 * Real.pi by ring] at k2
    linarith

theorem nnb (h0 : J0) {z : ℂ} (h : 12 ≤ z.im) :
    z.im ≤ (g2 z).re * (g2 z).re + (g2 z).im * (g2 z).im := by
  obtain ⟨-, -, -, hc, -, -, -, -, z2, -⟩ := sz h0 h
  obtain ⟨E0, Es, yE, -⟩ := rf h0 h
  have e : (g2 z).re * (g2 z).re + (g2 z).im * (g2 z).im = ‖g2 z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [e]
  have n1 : ‖g2 z‖ * ‖zt z‖ = 1 := by rw [← norm_mul, hc, norm_one]
  set E := ‖ZilberPinkModularCurves.ee (z / 6)‖
  have z3 : z.im * ‖zt z‖ ≤ 1 := by
    have k1 := mul_le_mul_of_nonneg_left z2 (show (0 : ℝ) ≤ z.im by linarith)
    have k2 : z.im * (13 / 10 * E ^ 2) = 13 / 10 * (z.im * E) * E := by ring
    have k3 := mul_le_mul yE Es E0.le (by norm_num)
    nlinarith
  have z4 : ‖zt z‖ ≤ 1 := by
    have : (1 : ℝ) ≤ z.im := by linarith
    nlinarith [norm_nonneg (zt z)]
  have g1 : 1 ≤ ‖g2 z‖ := by nlinarith [norm_nonneg (g2 z), norm_nonneg (zt z)]
  have y1 : z.im ≤ ‖g2 z‖ := by nlinarith [norm_nonneg (g2 z), norm_nonneg (zt z)]
  nlinarith

end J3

end

end ModularCurvesEffective.K
