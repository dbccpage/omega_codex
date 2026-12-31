import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.CuspInjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

namespace J3

open J2

theorem fderiv_mul_conj_re {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).re) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).re := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.reCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).re) =
      ⇑Complex.reCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem fderiv_mul_conj_im {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).im) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).im := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.imCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).im) =
      ⇑Complex.imCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem keyW {g c d e : ℂ} (hgc : g * c = 1) :
    2 * |(d * e * c).im| ≤ |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).re| +
      |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).im| := by
  set X := d * e * c
  have k : g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e) =
      g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X) := by
    simp only [X, map_mul, map_neg, map_pow]
    linear_combination (-((starRingEnd ℂ) c * d * e)) * hgc
  have n1 : ‖g‖ * ‖c‖ = 1 := by rw [← norm_mul, hgc, norm_one]
  have n2 : ‖g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X)‖ = 2 * |X.im| := by
    rw [norm_mul, norm_mul, Complex.norm_conj, n1, one_mul, Complex.sub_conj, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  rw [k, ← n2]
  exact Complex.norm_le_abs_re_add_abs_im _

theorem keyV {c d e : ℂ} :
    (c * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (-(d * c ^ 2) * e)).re =
      -2 * ‖c‖ ^ 2 * (d * e * c).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, pow_two]
  ring

theorem hd1 (h0 : J0) (a : ℂ) {z : ℂ} (hz : z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) (hn : g2 z ≠ 0) :
    HasDerivAt (fun w => (w - a) * sS w * (zt w * zt w))
      (sS z * zt z ^ 2 * (1 + (z - a) * twoPiI₂ * (eP z / 6 + 2 / 3 * (eR z / eQ z)))) z := by
  obtain ⟨s0, -, -, -, ds, -, -, -⟩ := h0.1 z hz
  have dz := hasDerivAt_inv_g2 h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul ds).fun_mul (dz.fun_mul dz)
  refine k.congr_deriv ?_
  have q0 : eQ z ≠ 0 := by
    intro q
    apply hn
    simp [g2, q]
  simp only [zt, g2, g3, rr]
  field_simp
  ring

theorem hd2 (h0 : J0) (a : ℂ) {z : ℂ} (hz : z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) (hn : g2 z ≠ 0) :
    HasDerivAt (fun w => (w - a) * sS w * (rr w - g3 w * zt w))
      (sS z * (rr z - g3 z * zt z) + (z - a) * twoPiI₂ * sS z ^ 2 *
        ((rr z - g3 z * zt z) ^ 2 / 12 + 720 * zt z ^ 2)) z := by
  obtain ⟨s0, -, id0, -, ds, -, d3, dr, -⟩ := h0.1 z hz
  have dz := hasDerivAt_inv_g2 h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul ds).fun_mul (dr.fun_sub (d3.fun_mul dz))
  refine k.congr_deriv ?_
  have hc : g2 z * zt z = 1 := mul_inv_cancel₀ hn
  linear_combination ((z - a) * twoPiI₂ * sS z ^ 2 * g2 z * (-1 / 3 - 5 * (g2 z * zt z - 1) / 12)) * hc +
    ((z - a) * twoPiI₂ * sS z ^ 2 * (5 / 12) * zt z ^ 2) * id0

end J3

end

end ModularCurvesEffective.K
