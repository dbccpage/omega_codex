import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.CompactPieceEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

namespace J2

theorem sizes (h0 : J0) {z : ℂ} (h1 : 7 / 10 ≤ z.im) (h2 : z.im ≤ 21) :
    1 / 10 ^ 11 ≤ ‖sS z‖ ∧ ‖sS z‖ ≤ 2 ∧ ‖eP z‖ ≤ 7 ∧ ‖g2 z‖ ≤ 10 ^ 24 ∧ ‖g3 z‖ ≤ 10 ^ 36 ∧
      ‖rr z‖ ≤ 10 ^ 12 := by
  obtain ⟨a1, a2, a3, a4⟩ := h0.2 z h1
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_d4
  have q : ‖ZilberPinkModularCurves.ee z‖ ≤ 1 / 20 := by
    rw [norm_exp_twoPiI, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have e4 : Real.exp 4 ≤ Real.exp (2 * Real.pi * z.im) := Real.exp_le_exp.2 (by nlinarith)
    have e1 : (5 / 2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    rw [Real.exp_one_pow] at e1
    norm_num at e1
    linarith
  have t1 : ‖ZilberPinkModularCurves.ee (z / 6)‖ ≤ 1 := by
    rw [norm_exp_twoPiI, Real.exp_le_one_iff]
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    nlinarith
  have t2 : 1 / 3 ^ 22 ≤ ‖ZilberPinkModularCurves.ee (z / 6)‖ := by
    rw [norm_exp_twoPiI, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    have e4 : Real.exp (2 * Real.pi * (z.im / 6)) ≤ Real.exp ((22 : ℕ) : ℝ) :=
      Real.exp_le_exp.2 (by push_cast; nlinarith)
    rw [← Real.exp_one_pow] at e4
    exact e4.trans (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 22)
  have t0 : ZilberPinkModularCurves.ee (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have es : ‖sS z‖ = ‖sS z / ZilberPinkModularCurves.ee (z / 6)‖ * ‖ZilberPinkModularCurves.ee (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have b1 := near_hi a4
  have b2 := near_lo a4
  have s1 : 1 / 10 ^ 11 ≤ ‖sS z‖ := by
    rw [es]
    calc (1 : ℝ) / 10 ^ 11 ≤ 1 / 2 * (1 / 3 ^ 22) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) t2 (by norm_num) (norm_nonneg _)
  have s2 : ‖sS z‖ ≤ 2 := by
    rw [es]
    calc _ ≤ (2 : ℝ) * 1 := mul_le_mul (by linarith) t1 (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have s3 : ‖(sS z)⁻¹‖ ≤ 10 ^ 11 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [inv_eq_one_div]; exact s1)
  have P : ‖eP z‖ ≤ 7 := by linarith [near_hi a1]
  have Q : ‖eQ z‖ ≤ 100 := by linarith [near_hi a2]
  have R : ‖eR z‖ ≤ 1000 := by linarith [near_hi a3]
  refine ⟨s1, s2, P, ?_, ?_, ?_⟩
  · rw [show g2 z = eQ z * (sS z)⁻¹ * (sS z)⁻¹ by rw [g2]; ring]
    exact (nmul (nmul Q s3) s3).trans (by norm_num)
  · rw [show g3 z = eR z * (sS z)⁻¹ * (sS z)⁻¹ * (sS z)⁻¹ by rw [g3]; ring]
    exact (nmul (nmul (nmul R s3) s3) s3).trans (by norm_num)
  · rw [show rr z = eP z * (sS z)⁻¹ by rw [rr]; ring]
    exact (nmul P s3).trans (by norm_num)

theorem schwarz {f : ℂ → ℂ} {z₀ z : ℂ} {M : ℝ} (hd : DifferentiableOn ℂ f (ball z₀ (1 / 20)))
    (hM : ∀ w ∈ ball z₀ (1 / 20), ‖f w‖ ≤ M) (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    ‖f z - f z₀‖ ≤ 40 * M / 10 ^ 62 := by
  have m0 := hM z₀ (mem_ball_self (by norm_num))
  have k := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M) hd (fun w hw => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f w) (f z₀), hM w hw]) (closedBall_subset_ball (by norm_num) hz)
  rw [dist_eq_norm] at k
  have := mul_le_mul_of_nonneg_left (mem_closedBall.1 hz)
    (show 0 ≤ 2 * M / (1 / 20) by linarith [norm_nonneg (f z₀)])
  linarith

theorem chart {x x' : ℂ → ℂ} {z₀ : ℂ} (hx : ∀ z ∈ ball z₀ (1 / 20), HasDerivAt x (x' z) z)
    (hd : DifferentiableOn ℂ x' (ball z₀ (1 / 20))) (hM : ∀ z ∈ ball z₀ (1 / 20), ‖x' z‖ ≤ 10 ^ 49)
    (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖) {z : ℂ} (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    1 / 10 ^ 12 ≤ ‖x' z‖ ∧ ‖x z - x z₀‖ ≤ 10 ^ 49 * ‖z - z₀‖ ∧
      ∀ w ∈ closedBall z₀ (1 / 10 ^ 62), ‖z - w‖ ≤ 10 ^ 12 * ‖x z - x w‖ := by
  have sb : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · have := schwarz hd hM hz
    have := norm_sub_norm_le (x' z₀) (x' z)
    rw [norm_sub_rev] at this
    linarith
  · exact (convex_ball z₀ (1 / 20)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hx w hw).hasDerivWithinAt) hM (mem_ball_self (by norm_num)) (sb hz)
  · have k := (convex_closedBall z₀ (1 / 10 ^ 62)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => x v - x' z₀ * v) (f' := fun v => x' v - x' z₀)
      (fun v hv => ((hx v (sb hv)).fun_sub (hasDerivAt_const_mul (x' z₀))).hasDerivWithinAt)
      (fun v hv => schwarz hd hM hv) hw hz
    have k2 := norm_sub_le (x z - x w) (x z - x' z₀ * z - (x w - x' z₀ * w))
    rw [show x z - x w - (x z - x' z₀ * z - (x w - x' z₀ * w)) = x' z₀ * (z - w) by ring, norm_mul] at k2
    have := mul_le_mul_of_nonneg_right hm (norm_nonneg (z - w))
    linarith [norm_nonneg (z - w)]

theorem piece (h0 : J0) (hd : K2d) {z₀ : ℂ} (h1 : 3 / 4 ≤ z₀.im) (h2 : z₀.im ≤ 20) {x x' : ℂ → ℂ}
    (hx : ∀ z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, HasDerivAt x (x' z) z ∧ DifferentiableAt ℂ x' z)
    (hM : ∀ z : ℂ, 7 / 10 ≤ z.im → z.im ≤ 21 → ‖x' z‖ ≤ 10 ^ 49) (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖)
    (hp : ∀ U, IsChainPolynomialMap (EisensteinInvariantsChain U) 1 x)
    (hor : ∀ U, InjOn x U → (∀ z ∈ U, x' z ≠ 0) →
      (InjOn g2 U ∧ ∀ z ∈ U, g3 z ≠ 0) ∨ (InjOn g3 U ∧ ∀ z ∈ U, g2 z ≠ 0)) :
    ∃ D, IsAlgebraicChainPiece D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U := by
  have sb : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  have im : ∀ z ∈ ball z₀ (1 / 20), 7 / 10 ≤ z.im ∧ z.im ≤ 21 := by
    intro z hz
    have := abs_le.1 ((Complex.abs_im_le_norm (z - z₀)).trans (mem_ball_iff_norm.1 hz).le)
    rw [Complex.sub_im] at this
    constructor <;> linarith
  have hc : ∀ z ∈ ball z₀ (1 / 20), z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := fun z hz => by
    show 0 < z.im
    linarith [(im z hz).1]
  have ch := fun z hz => chart (z := z) (fun z hz => (hx z (hc z hz)).1)
    (fun z hz => (hx z (hc z hz)).2.differentiableWithinAt) (fun z hz => hM z (im z hz).1 (im z hz).2) hm hz
  let u : ℂ → ℂ := fun z => (x z - x z₀) * 10 ^ 74
  let h : ℂ → ℝ := fun z => 1 - ((u z).re * (u z).re + (u z).im * (u z).im)
  have nu : ∀ z, ‖u z‖ = ‖x z - x z₀‖ * 10 ^ 74 := fun z => by simp [u]
  have hh : ∀ z, 0 < h z ↔ ‖u z‖ < 1 := fun z => by
    simp only [h]
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]
  have du : ∀ z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, HasDerivAt u (x' z * 10 ^ 74) z :=
    fun z hz => ((hx z hz).1.sub_const _).mul_const _
  have cu : ContinuousOn u (closedBall z₀ (1 / 10 ^ 62)) :=
    fun z hz => (du z (hc z (sb hz))).continuousAt.continuousWithinAt
  have chh : ContinuousOn h (closedBall z₀ (1 / 10 ^ 62)) := by
    have a := Complex.continuous_re.comp_continuousOn cu
    have b := Complex.continuous_im.comp_continuousOn cu
    exact continuousOn_const.sub ((a.mul a).add (b.mul b))
  let U : Set ℂ := {z | z ∈ ball z₀ (1 / 10 ^ 62) ∧ 0 < h z}
  have hU : IsOpen U := opn isOpen_ball (chh.mono ball_subset_closedBall)
  have UK : ∀ z ∈ U, z ∈ closedBall z₀ (1 / 10 ^ 62) := fun z hz => ball_subset_closedBall hz.1
  have pre : Pre (EisensteinInvariantsChain U) 5 := by
    refine pre_eisensteinInvariantsChain_five h0 hd hU (fun z hz => hc z (sb (UK z hz))) (hor U ?_ fun z hz => ?_)
    · intro z hz w hw e
      have := (ch z (UK z hz)).2.2 w (UK w hw)
      rw [e, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    · exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (ch z (UK z hz)).1)
  have pu : IsChainPolynomialMap (EisensteinInvariantsChain U) 1 u := mulC (isChainPolynomialMap_complex_sub (hp U) (isChainPolynomialMap_complex_const 1 _)) (isChainPolynomialMap_complex_const 0 _)
  obtain ⟨pr, pi⟩ := isChainPolynomialMap_complex_iff_re_im.1 pu
  have c := cpt (O := ball z₀ (1 / 10 ^ 62)) (nn := fun _ => 0) isClosed_closedBall ball_subset_closedBall chh
    continuousOn_const (fun z hz k => by
      have a := (ch z hz).2.2 z₀ (mem_closedBall_self (by norm_num))
      rw [hh, nu] at k
      rw [mem_ball_iff_norm]
      linarith) (fun R => isBounded_closedBall.subset fun z hz => hz.1)
  obtain ⟨D, hD, eD⟩ := close h0 hd pre (by norm_num) (h := h) (nn := fun _ => 0)
    (sub (cst 2 1) ((pr.mul pr).add (pi.mul pi))) (cst 2 0) (fun z hz => hz.2) (fun _ => le_rfl) c (by
    refine ⟨fun _ => rr z₀, fun _ => 1, fun _ => 1, z₀, ![fun z => (u z).re, fun z => (u z).im, fun _ => 0],
      isChainPolynomialMap_complex_const 2 _, isChainPolynomialMap_complex_const 2 _, isChainPolynomialMap_complex_const 2 _, differentiableOn_const _, differentiableOn_const _, ?_, fun z hz => ?_⟩
    · intro i
      fin_cases i
      exacts [pr.mono (by norm_num), pi.mono (by norm_num), cst 2 0]
    have zb := sb (UK z hz)
    obtain ⟨-, s2, P, G2, -, RR⟩ := sizes h0 (im z zb).1 (im z zb).2
    obtain ⟨-, -, -, -, ds, -, -, dr, -⟩ := h0.1 z (hc z zb)
    have r1 : ‖rr z - rr z₀‖ ≤ 1 / 2 := (schwarz
      (fun w hw => (h0.1 w (hc w hw)).2.2.2.2.2.2.2.1.differentiableAt.differentiableWithinAt)
      (fun w hw => (sizes h0 (im w hw).1 (im w hw).2).2.2.2.2.2) (UK z hz)).trans (by norm_num)
    have u1 := ((hh z).1 hz.2).le
    have z1 : ‖z - z₀‖ ≤ 1 / 20 := (mem_ball_iff_norm.1 zb).le
    have o : ‖(1 : ℂ)‖ ≤ 1 := by simp
    refine ⟨by simp, by rw [mul_one]; linarith, ?_, (nmul (nmul z1 s2) o).trans (by norm_num), fun e => ?_⟩
    · intro i
      fin_cases i
      exacts [(Complex.abs_re_le_norm _).trans u1, (Complex.abs_im_le_norm _).trans u1, by simp]
    have k0 := ((hasDerivAt_id' z).sub_const z₀).fun_mul ds
    have k1 := (k0.mul_const 1).deriv
    have k2 := (k0.fun_mul (dr.sub_const (rr z₀))).deriv
    have n6 : ‖sS z * rr z / 6‖ ≤ 2 * 10 ^ 12 := by
      have := nmul s2 RR
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have n12 : ‖-(rr z ^ 2 + g2 z) / 12‖ ≤ 10 ^ 24 := by
      have := norm_add_le_of_bounds (nmul RR RR) G2
      rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
    have b0 := norm_add_le_of_bounds (nmul o s2) (nmul z1 (nmul (nmul norm_tpi_le_seven s2) n6))
    have b1 := nmul b0 o
    have b2 := norm_add_le_of_bounds (nmul b0 r1) (nmul (nmul z1 s2) (nmul (nmul norm_tpi_le_seven s2) n12))
    rw [← k1] at b1
    rw [← k2] at b2
    have b3 : |(twoPiI₂ * eP z / 6 * e).im| ≤ 9 * ‖e‖ := by
      refine (Complex.abs_im_le_norm _).trans (nmul ?_ le_rfl)
      have := nmul norm_tpi_le_seven P
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have b4 : 10 ^ 62 * ‖e‖ ≤ ‖x' z * 10 ^ 74 * e‖ := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := (ch z (UK z hz)).1
      simp only [norm_pow, Complex.norm_ofNat]
      linarith
    have b5 := Complex.norm_le_abs_re_add_abs_im (x' z * 10 ^ 74 * e)
    rw [← fre (du z (hc z zb)), ← fderiv_im_apply (du z (hc z zb))] at b5
    have b6 := mul_le_mul_of_nonneg_right (add_le_add b1 b2) (norm_nonneg e)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [abs_nonneg (fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z e), norm_nonneg e])
  refine ⟨D, hD, fun z hz => ?_⟩
  rw [eD]
  have zb : z ∈ ball z₀ (1 / 10 ^ 62) := ball_subset_ball (by norm_num) hz
  refine ⟨zb, ?_⟩
  have := (ch z (ball_subset_closedBall zb)).2.1
  have := mem_ball_iff_norm.1 hz
  rw [hh, nu]
  linarith

end J2

open J2 in
theorem J2_of : J0 → K1 → K2d → J2 := by
  intro h0 _ hd z₀ h1 h2
  obtain ⟨s1, -⟩ := sizes h0 (z := z₀) (by linarith) (by linarith)
  have ts : 6 * (1 / 10 ^ 11) ≤ ‖twoPiI₂‖ * ‖sS z₀‖ := mul_le_mul six_le_norm_tpi s1 (by norm_num) (norm_nonneg _)
  by_cases k : 1 ≤ ‖g3 z₀‖
  · refine piece h0 hd h1 h2 (x := g2) (x' := fun z => twoPiI₂ * sS z * (-g3 z / 3)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ p2 fun U hi hn => Or.inl ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, ds, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d2, (ds.differentiableAt.const_mul _).fun_mul (d3.differentiableAt.fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, -, G3, -⟩ := sizes h0 a b
      have : ‖-g3 z / 3‖ ≤ 10 ^ 36 := by
        rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith
      exact (nmul (nmul norm_tpi_le_seven s2) this).trans (by norm_num)
    · simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
      nlinarith
  · have k2 : 1 ≤ ‖g2 z₀‖ := by
      by_contra k2
      push Not at k k2
      have id0 := (h0.1 z₀ (by show 0 < z₀.im; linarith)).2.2.1
      have a := norm_sub_le (g2 z₀ ^ 3) (g3 z₀ ^ 2)
      rw [id0, norm_pow, norm_pow] at a
      simp only [Complex.norm_ofNat] at a
      linarith [pow_le_one₀ (n := 3) (norm_nonneg _) k2.le, pow_le_one₀ (n := 2) (norm_nonneg _) k.le]
    refine piece h0 hd h1 h2 (x := g3) (x' := fun z => twoPiI₂ * sS z * (-g2 z ^ 2 / 2)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ p3 fun U hi hn => Or.inr ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, ds, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d3, (ds.differentiableAt.const_mul _).fun_mul
        ((d2.differentiableAt.fun_pow 2).fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, G2, -⟩ := sizes h0 a b
      have : ‖-g2 z ^ 2 / 2‖ ≤ 10 ^ 48 / 2 := by
        have := nmul G2 G2
        rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
      exact (nmul (nmul norm_tpi_le_seven s2) this).trans (by norm_num)
    · have := one_le_pow₀ (n := 2) k2
      simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat]
      nlinarith

end

end ModularCurvesEffective.K
