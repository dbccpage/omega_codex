import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.CuspSizes

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

namespace J3

open J2

theorem ph_ne_zero_of_twelve_le_im (h0 : J0) {z : ℂ} (h : 12 ≤ z.im) : ph z ≠ 0 := by
  intro e
  have := phi_near h0 h
  rw [e, zero_sub, norm_neg, norm_one] at this
  norm_num at this

theorem inj (h0 : J0) {z w : ℂ} (hz : 12 < z.im) (hw : 12 < w.im) (hr : |z.re - w.re| < 2)
    (e : g2 z = g2 w) : z = w := by
  have cS : Convex ℝ {c : ℂ | 12 < c.im} := convex_halfSpace_im_gt 12
  have mvt : ‖ph w - ph z‖ ≤ 1 / 10 ^ 20 * ‖w - z‖ :=
    cS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun c => twoPiI₂ / 3 * ZilberPinkModularCurves.ee (c / 6) ^ 2 * (g2 c - sS c * g3 c))
      (fun c hc => (hasDerivAt_cusp_rescaled_g2 h0 (show 0 < c.im by have : 12 < c.im := hc; linarith)).hasDerivWithinAt)
      (fun c hc => norm_deriv_term_le_of_im_ge h0 (le_of_lt hc)) hz hw
  have pz := phi_near h0 hz.le
  have pw := phi_near h0 hw.le
  have pz0 := ph_ne_zero_of_twelve_le_im h0 hz.le
  have pw0 := ph_ne_zero_of_twelve_le_im h0 hw.le
  have g0 : g2 z ≠ 0 := by
    intro k
    apply pz0
    simp [ph, k]
  have x1 : ∀ c, ZilberPinkModularCurves.ee (c / 6) ^ 2 = Complex.exp (twoPiI₂ * c / 3) := fun c => by
    show Complex.exp (2 * Real.pi * Complex.I * (c / 6)) ^ 2 = Complex.exp (twoPiI₂ * c / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [twoPiI₂]
    push_cast
    ring
  have key : Complex.exp (twoPiI₂ * (w - z) / 3) = ph w / ph z := by
    rw [show twoPiI₂ * (w - z) / 3 = twoPiI₂ * w / 3 - twoPiI₂ * z / 3 by ring, Complex.exp_sub, ← x1, ← x1]
    simp only [ph]
    rw [← e, mul_div_mul_left _ _ g0]
  have pzl : (99 / 100 : ℝ) ≤ ‖ph z‖ := by linarith [near_lo pz]
  set η := ph w / ph z - 1 with hη
  have ηe : η = (ph w - ph z) / ph z := by rw [hη]; field_simp
  have η1 : ‖η‖ ≤ 1 / 2 := by
    rw [ηe, norm_div, div_le_iff₀ (by linarith)]
    have := norm_sub_le (ph w - 1) (ph z - 1)
    rw [show ph w - 1 - (ph z - 1) = ph w - ph z by ring] at this
    linarith
  have η2 : ‖η‖ ≤ 2 / 10 ^ 20 * ‖w - z‖ := by
    rw [ηe, norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - z)]
  have hv : ‖Complex.log (1 + η)‖ ≤ 3 / 2 * ‖η‖ := Complex.norm_log_one_add_half_le_self η1
  have ev : Complex.exp (Complex.log (1 + η)) = 1 + η := Complex.exp_log (by
    rw [hη, add_sub_cancel]; exact div_ne_zero pw0 pz0)
  have eu : Complex.exp (twoPiI₂ * (w - z) / 3) = Complex.exp (Complex.log (1 + η)) := by
    rw [key, ev, hη]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 eu
  set v := Complex.log (1 + η)
  have im1 : (twoPiI₂ * (w - z) / 3).im = 2 * Real.pi * (w.re - z.re) / 3 := by
    simp [twoPiI₂]
    try ring
  have im2 : (v + n * (2 * Real.pi * Complex.I)).im = v.im + 2 * Real.pi * n := by
    simp
    try ring
  have h1 : 2 * Real.pi * (w.re - z.re) / 3 = v.im + 2 * Real.pi * n := by rw [← im1, ← im2, hn]
  have hvim : |v.im| ≤ 3 / 4 := (Complex.abs_im_le_norm v).trans (by linarith)
  have p3 := Real.pi_gt_three
  have k1 : |(n : ℝ) - (w.re - z.re) / 3| ≤ 1 / 8 := by
    have a : |2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3)| ≤ 3 / 4 := by
      rw [show 2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3) = -v.im by linarith, abs_neg]
      exact hvim
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at a
    nlinarith [abs_nonneg ((n : ℝ) - (w.re - z.re) / 3)]
  have a1 := abs_le.1 k1
  have a2 := abs_lt.1 hr
  have n1 : (n : ℝ) < 1 := by linarith
  have n2 : (-1 : ℝ) < n := by linarith
  have n0 : n = 0 := by
    have : n < 1 := by exact_mod_cast n1
    have : -1 < n := by exact_mod_cast n2
    omega
  rw [n0, Int.cast_zero, zero_mul, add_zero] at hn
  have u1 : ‖twoPiI₂ * (w - z) / 3‖ = ‖twoPiI₂‖ / 3 * ‖w - z‖ := by
    rw [norm_div, norm_mul]
    simp only [Complex.norm_ofNat]
    ring
  have u2 : 2 * ‖w - z‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by
    have := six_le_norm_tpi
    have b : ‖twoPiI₂ * (w - z) / 3‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by rw [hn]; linarith
    rw [u1] at b
    nlinarith [norm_nonneg (w - z)]
  have : ‖w - z‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (w - z)]) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

def zt (z : ℂ) : ℂ := (g2 z)⁻¹

theorem hasDerivAt_inv_g2 (h0 : J0) {z : ℂ} (hz : z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) (hn : g2 z ≠ 0) :
    HasDerivAt zt (twoPiI₂ * sS z * (g3 z * zt z * zt z / 3)) z := by
  have k := (h0.1 z hz).2.2.2.2.2.1.inv hn
  refine k.congr_deriv ?_
  simp only [zt]
  field_simp
  try ring

theorem pre_adj_zt_nine_of_injOn_g2 (h0 : J0) (hd : K2d) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ ZilberPinkModularCurves.UpperHalfPlaneSet₅) (hi : InjOn g2 U)
    (hn2 : ∀ z ∈ U, g2 z ≠ 0) (hn3 : ∀ z ∈ U, g3 z ≠ 0) : Pre ((EisensteinInvariantsChain U).adj zt) 9 := by
  have P := pre_eisensteinInvariantsChain_five h0 hd hU hs (Or.inl ⟨hi, hn3⟩)
  have dz : ∀ z ∈ U, HasDerivAt zt (twoPiI₂ * sS z * (g3 z * zt z * zt z / 3)) z :=
    fun z hz => hasDerivAt_inv_g2 h0 (hs hz) (hn2 z hz)
  have dzo : DifferentiableOn ℂ zt U := fun z hz => (dz z hz).differentiableAt.differentiableWithinAt
  have sub1 : (EisensteinInvariantsChain U).G ⊆ ((EisensteinInvariantsChain U).adj zt).G := fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, Pol (EisensteinInvariantsChain U) d f → Pol ((EisensteinInvariantsChain U).adj zt) d f :=
    fun hf => J2.up (C := EisensteinInvariantsChain U) (D := (EisensteinInvariantsChain U).adj zt) subset_rfl sub1 hf
  have pz : IsChainPolynomialMap ((EisensteinInvariantsChain U).adj zt) 1 zt := isChainPolynomialMap_complex_iff_re_im.2 ⟨Pol.gen (mem_insert _ _),
    Pol.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  have p3' : IsChainPolynomialMap ((EisensteinInvariantsChain U).adj zt) 1 g3 := fun l => u (p3 U l)
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, fun g hg => sub1 hg⟩
  · rintro g (rfl | rfl | hg)
    exacts [contDiffOn_re_of_differentiableOn hU dzo, contDiffOn_im_of_differentiableOn hU dzo, P.smooth.2 g hg]
  · have x1 := ext_fst (C := EisensteinInvariantsChain U) (f := g2) (by simp [EisensteinInvariantsChain]) (by simp [EisensteinInvariantsChain])
    exact (hd.2.2 (EisensteinInvariantsChain U) 5 2 P.smooth P.base).2.1 zt (fun p => g2 p.1 * p.2 - 1) (cdC hU dzo)
      (isChainPolynomialMap_complex_sub (mulC x1 ext_snd) (isChainPolynomialMap_complex_const 2 1)) fun z hz => ⟨by simp [zt, hn2 z hz], g2 z, hn2 z hz,
        ((hasDerivAt_id (zt z)).const_mul (g2 z) |>.sub_const 1).congr_deriv (by simp)⟩
  · have a := fr_hol (D := (EisensteinInvariantsChain U).adj zt) (α := 3) (fun z hz => ⟨(h0.1 z (hs hz)).1, dz z hz⟩)
      (isChainPolynomialMap_complex_congr (fun z => by ring) (isChainPolynomialMap_complex_mono (le_refl 3) (mulC (mulC (mulC p3' pz) pz) (isChainPolynomialMap_complex_const 0 (1 / 3)))))
    rintro g (rfl | rfl | hg) e
    exacts [(a e).1, (a e).2, u (P.fr g hg e)]

end J3

end

end ModularCurvesEffective.K
