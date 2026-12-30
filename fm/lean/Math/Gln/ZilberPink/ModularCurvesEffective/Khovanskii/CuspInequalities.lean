import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.CuspDerivatives

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

namespace J3

open J2

theorem x0 (e : ℂ) : (-(twoPiI₂ / 3) * e).im = -(2 * Real.pi / 3) * e.re ∧
    (-(twoPiI₂ / 3) * e).re = 2 * Real.pi / 3 * e.im ∧ (twoPiI₂ / 6 * e).im = Real.pi / 3 * e.re := by
  simp only [twoPiI₂]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> first | ring1 | (ring_nf; simp)

theorem sz (h0 : J0) {z : ℂ} (h : 12 ≤ z.im) :
    sS z ≠ 0 ∧ eQ z ≠ 0 ∧ g2 z ≠ 0 ∧ g2 z * zt z = 1 ∧ sS z * g3 z * zt z = eR z / eQ z ∧
    9 / 10 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ≤ ‖sS z‖ ∧ ‖sS z‖ ≤ 11 / 10 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ∧
    4 / 5 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 2 ≤ ‖zt z‖ ∧ ‖zt z‖ ≤ 13 / 10 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 2 ∧
    ‖eP z - 1‖ ≤ 120 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6 ∧ ‖eR z / eQ z - 1‖ ≤ 3800 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6 ∧
    ‖sS z * (rr z - g3 z * zt z)‖ ≤ 4000 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, s1, s2, -⟩ := est h0 h
  have q := q30 h
  set E := ‖ZilberPinkModularCurves.ee (z / 6)‖ with hE
  have E0 : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have s0 : sS z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  have Q0 : 0 ≤ E ^ 6 := by positivity
  have ql := near_lo a2
  have qh := near_hi a2
  have ql' : 99 / 100 ≤ ‖eQ z‖ := by linarith
  have qh' : ‖eQ z‖ ≤ 101 / 100 := by linarith
  have qn : 0 < ‖eQ z‖ := by linarith
  have q0 : eQ z ≠ 0 := norm_pos_iff.1 qn
  have g0 : g2 z ≠ 0 := div_ne_zero q0 (pow_ne_zero 2 s0)
  have hc : g2 z * zt z = 1 := mul_inv_cancel₀ g0
  have zq : zt z = sS z ^ 2 / eQ z := by simp only [zt, g2, inv_div]
  have hsg : sS z * g3 z * zt z = eR z / eQ z := by
    rw [zq]
    simp only [g3]
    field_simp
  have nz : ‖zt z‖ = ‖sS z‖ ^ 2 / ‖eQ z‖ := by rw [zq, norm_div, norm_pow]
  have d : ‖eR z / eQ z - 1‖ ≤ 3800 * E ^ 6 := by
    have e1 : eR z / eQ z - 1 = ((eR z - 1) - (eQ z - 1)) / eQ z := by field_simp; ring
    rw [e1, norm_div, div_le_iff₀ qn]
    have := norm_sub_le (eR z - 1) (eQ z - 1)
    have := mul_le_mul_of_nonneg_left ql' (by positivity : (0 : ℝ) ≤ 3800 * E ^ 6)
    linarith
  have hP : sS z * (rr z - g3 z * zt z) = eP z - eR z / eQ z := by
    rw [mul_sub, ← mul_assoc, hsg]
    simp only [rr]
    field_simp
  have sl2 := pow_le_pow_left₀ (by positivity) s1 2
  have sh2 := pow_le_pow_left₀ (by positivity) s2 2
  rw [mul_pow] at sl2 sh2
  norm_num at sl2 sh2
  refine ⟨s0, q0, g0, hc, hsg, s1, s2, ?_, ?_, a1, d, ?_⟩
  · rw [nz, le_div_iff₀ qn]
    have := mul_le_mul_of_nonneg_left qh' (by positivity : (0 : ℝ) ≤ 4 / 5 * E ^ 2)
    linarith
  · rw [nz, div_le_iff₀ qn]
    have := mul_le_mul_of_nonneg_left ql' (by positivity : (0 : ℝ) ≤ 13 / 10 * E ^ 2)
    linarith
  · rw [hP]
    have := norm_sub_le (eP z - 1) (eR z / eQ z - 1)
    rw [show eP z - 1 - (eR z / eQ z - 1) = eP z - eR z / eQ z by ring] at this
    linarith

end J3

end

end ModularCurvesEffective.K
