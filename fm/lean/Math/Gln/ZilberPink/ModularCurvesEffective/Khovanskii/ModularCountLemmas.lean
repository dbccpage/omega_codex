import Mathlib
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.ChainLinear
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.ModularChains

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K.KhovanskiiModularChain

open Metric Set Module KhovanskiiArcs ChainPolynomialPullback ChainPolynomialAlgebra ChainPolynomialLift

theorem xT_sq_lt_one_and_inverse_and_hasDerivAt (t : ℝ) : realToOpenInterval t ^ 2 < 1 ∧ t = realToOpenInterval t * (1 - realToOpenInterval t * realToOpenInterval t)⁻¹ ∧
    HasDerivAt realToOpenInterval ((1 - realToOpenInterval t * realToOpenInterval t) * (1 - realToOpenInterval t * realToOpenInterval t) * (1 + realToOpenInterval t * realToOpenInterval t)⁻¹) t := by
  have h0 : 0 < 1 + 4 * t ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (8 * t) t :=
    (((hasDerivAt_pow 2 t).const_mul 4).const_add 1).congr_deriv (by simp; ring)
  have hder := ((hasDerivAt_id t).const_mul 2).div ((hd.sqrt h0.ne').const_add 1) (by positivity)
  unfold realToOpenInterval
  refine ⟨?_, ?_, hder.congr_deriv ?_⟩ <;> generalize Real.sqrt (1 + 4 * t ^ 2) = s at *
  all_goals
    have e1 : 2 * t / (1 + s) * (2 * t / (1 + s)) = (s - 1) / (s + 1) := by
      rw [add_comm 1 s]; field_simp; linear_combination (-1 : ℝ) * hss
  · rw [sq, e1, div_lt_one (by positivity)]; linarith
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring]; field_simp; ring
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring,
      show 1 + (s - 1) / (s + 1) = 2 * s / (s + 1) by field_simp; ring, add_comm 1 s]
    simp only [id]
    field_simp
    linear_combination (2 : ℝ) * hss

theorem yT_pos_and_inverse_and_hasDerivAt (u : ℝ) : 0 < yT u ∧ u = yT u + (-1) * (yT u)⁻¹ ∧
    HasDerivAt yT (yT u * yT u * (1 + yT u * yT u)⁻¹) u := by
  have h0 : 0 < u ^ 2 + 4 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * u) u :=
    ((hasDerivAt_pow 2 u).add_const 4).congr_deriv (by simp)
  have hder := ((hasDerivAt_id u).add (hd.sqrt h0.ne')).div_const 2
  unfold yT
  refine ⟨?_, ?_, hder.congr_deriv ?_⟩ <;> generalize Real.sqrt (u ^ 2 + 4) = s at *
  all_goals have hp : 0 < u + s := by nlinarith
  · positivity
  · field_simp; linear_combination (-1 : ℝ) * hss
  · rw [show 1 + (u + s) / 2 * ((u + s) / 2) = s * ((u + s) / 2) by linear_combination (-1 / 4 : ℝ) * hss]
    field_simp
    ring

theorem zT_re_eq_xT (t u : ℝ) : (zT t u).re = realToOpenInterval t := by simp [zT]
theorem zT_im_eq_add_yT (t u : ℝ) : (zT t u).im = 3 / 4 + yT u := by simp [zT]

theorem abs_re_zT_lt_one_and_lt_im (t u : ℝ) : |(zT t u).re| < 1 ∧ 3 / 4 < (zT t u).im := by
  rw [zT_re_eq_xT, zT_im_eq_add_yT]
  exact ⟨(sq_lt_one_iff_abs_lt_one _).1 (xT_sq_lt_one_and_inverse_and_hasDerivAt t).1, by linarith [(yT_pos_and_inverse_and_hasDerivAt u).1]⟩

theorem contDiff_zT (k : ℕ) : ContDiff ℝ k (fun p : ℝ × ℝ => zT p.1 p.2) := by
  have h1 : ContDiff ℝ k realToOpenInterval := by
    unfold realToOpenInterval
    exact ContDiff.div (by fun_prop) (contDiff_const.add (ContDiff.sqrt (by fun_prop)
      fun t => by positivity)) fun t => by positivity
  have h2 : ContDiff ℝ k yT := by
    unfold yT
    exact (contDiff_id.add (ContDiff.sqrt (by fun_prop) fun t => by positivity)).div_const 2
  unfold zT
  exact (Complex.ofRealCLM.contDiff.comp (h1.comp contDiff_fst)).add
    ((contDiff_const.add (Complex.ofRealCLM.contDiff.comp (h2.comp contDiff_snd))).mul contDiff_const)

theorem range_zT_eq_halfStrip : range (fun p : ℝ × ℝ => zT p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im} := by
  ext z
  refine ⟨by rintro ⟨p, rfl⟩; exact abs_re_zT_lt_one_and_lt_im _ _, fun ⟨h1, h2⟩ => ?_⟩
  have hx : 0 < 1 - z.re ^ 2 := by linarith [(sq_lt_one_iff_abs_lt_one _).2 h1]
  have hy : 0 < z.im - 3 / 4 := by linarith
  refine ⟨(z.re / (1 - z.re ^ 2), (z.im - 3 / 4) - 1 / (z.im - 3 / 4)), Complex.ext ?_ ?_⟩
  · show (zT _ _).re = _
    rw [zT_re_eq_xT, realToOpenInterval, show 1 + 4 * (z.re / (1 - z.re ^ 2)) ^ 2 = ((1 + z.re ^ 2) / (1 - z.re ^ 2)) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity),
      show 1 + (1 + z.re ^ 2) / (1 - z.re ^ 2) = 2 / (1 - z.re ^ 2) by field_simp; ring]
    field_simp
  · show (zT _ _).im = _
    rw [zT_im_eq_add_yT, yT]
    generalize hY : z.im - 3 / 4 = Y at hy
    rw [show (Y - 1 / Y) ^ 2 + 4 = (Y + 1 / Y) ^ 2 by field_simp; ring, Real.sqrt_sq (by positivity)]
    linarith

noncomputable def HolomorphicGenerators : List (ℂ → ℂ) := [id, eP, eQ, eR, fun z => (dC z)⁻¹]
noncomputable def h1 (z : ℂ) : ℝ := (1 + z.re * z.re)⁻¹
noncomputable def h2 (z : ℂ) : ℝ := (1 + (z.im - 3 / 4) * (z.im - 3 / 4))⁻¹
noncomputable def RealGenerators : List (ℂ → ℝ) :=
  h1 :: h2 :: (HolomorphicGenerators.map (fun f z => (f z).re) ++ HolomorphicGenerators.map (fun f z => (f z).im))

theorem mem_GL {h : ℂ → ℝ} : h ∈ RealGenerators ↔ h = h1 ∨ h = h2 ∨ (∃ f ∈ HolomorphicGenerators, (fun z => (f z).re) = h) ∨
    ∃ f ∈ HolomorphicGenerators, (fun z => (f z).im) = h := by
  simp only [RealGenerators, List.mem_cons, List.mem_append, List.mem_map]

theorem mem_holomorphicGenerators {f : ℂ → ℂ} : f ∈ HolomorphicGenerators ↔ f = id ∨ f = eP ∨ f = eQ ∨ f = eR ∨ f = fun z => (dC z)⁻¹ := by
  simp only [HolomorphicGenerators, List.mem_cons, List.not_mem_nil, or_false]

theorem hc_open : IsOpen ZilberPinkModularCurves.UpperHalfPlaneSet₅ := isOpen_lt continuous_const Complex.continuous_im

theorem dinv (j0 : J0) {z : ℂ} (hz : z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) :
    HasDerivAt (fun z => (dC z)⁻¹) (-twoPiI₂ * (eP z * (dC z)⁻¹)) z := by
  obtain ⟨a1, a2, -, -, a3, -⟩ := j0.1 z hz
  refine (((a3.fun_pow 6).fun_inv (pow_ne_zero _ a1)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.mem_of_superset (hc_open.mem_nhds hz) fun w hw => ?_)
  · rw [← a2, rr]; push_cast; field_simp
  · show (dC w)⁻¹ = (sS w ^ 6)⁻¹
    rw [(j0.1 w hw).2.1]

theorem contDiffOn_of_mem_FL (j0 : J0) {f : ℂ → ℂ} (hf : f ∈ HolomorphicGenerators) (k : ℕ) : ContDiffOn ℝ k f ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
  have : DifferentiableOn ℂ f ZilberPinkModularCurves.UpperHalfPlaneSet₅ := fun z hz => by
    obtain ⟨-, -, -, -, -, -, -, -, a1, a2, a3⟩ := j0.1 z hz
    rcases mem_holomorphicGenerators.1 hf with rfl | rfl | rfl | rfl | rfl
    exacts [differentiableWithinAt_id, a1.differentiableAt.differentiableWithinAt,
      a2.differentiableAt.differentiableWithinAt, a3.differentiableAt.differentiableWithinAt,
      (dinv j0 hz).differentiableAt.differentiableWithinAt]
  exact (this.contDiffOn hc_open).restrict_scalars ℝ

theorem contDiffOn_of_mem_realGenerators (j0 : J0) {h : ℂ → ℝ} (hh : h ∈ RealGenerators) (k : ℕ) : ContDiffOn ℝ k h ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
  have c1 : ContDiff ℝ k (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have c2 : ContDiff ℝ k (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  rcases mem_GL.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact ((contDiff_const.add (c1.mul c1)).inv fun z => by
      have := mul_self_nonneg z.re; positivity).contDiffOn
  · exact ((contDiff_const.add ((c2.sub contDiff_const).mul (c2.sub contDiff_const))).inv fun z => by
      have := mul_self_nonneg (z.im - 3 / 4); positivity).contDiffOn
  · exact c1.comp_contDiffOn (contDiffOn_of_mem_FL j0 hf k)
  · exact c2.comp_contDiffOn (contDiffOn_of_mem_FL j0 hf k)

def D1 : KhovanskiiChain ℂ := ⟨ZilberPinkModularCurves.UpperHalfPlaneSet₅, {h | h ∈ RealGenerators}⟩

theorem polV_one_of_mem_FL {f : ℂ → ℂ} (hf : f ∈ HolomorphicGenerators) : IsChainPolynomialMap D1 1 f :=
  (isChainPolynomialMap_iff_pol_re_im _ _).2 ⟨.gen (mem_GL.2 (Or.inr (Or.inr (Or.inl ⟨f, hf, rfl⟩)))),
    .gen (mem_GL.2 (Or.inr (Or.inr (Or.inr ⟨f, hf, rfl⟩))))⟩

theorem isChainPolynomialMap_mul {d e : ℕ} {f g : ℂ → ℂ} (hf : IsChainPolynomialMap D1 d f) (hg : IsChainPolynomialMap D1 e g) :
    IsChainPolynomialMap D1 (d + e) (fun z => f z * g z) := (K1_holds ℂ D1).2.2.2.2.2.2 d e f g hf hg

theorem isChainPolynomialMap_three_of_linear_comb {f g h : ℂ → ℂ} (hf : IsChainPolynomialMap D1 2 f) (hg : IsChainPolynomialMap D1 2 g) (a b : ℂ)
    (e : ∀ z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, h z = a * f z + b * g z) : IsChainPolynomialMap D1 3 h := fun l =>
  .congr (fun z hz => by rw [e z hz, map_add]) (.mono (by omega)
    (.add (isChainPolynomialMap_mul (d := 0) (f := fun _ => a) (fun _ => .const _) hf l)
      (isChainPolynomialMap_mul (d := 0) (f := fun _ => b) (fun _ => .const _) hg l)))

theorem polV_three_fderiv_of_mem_FL (j0 : J0) {f : ℂ → ℂ} (hf : f ∈ HolomorphicGenerators) (e : ℂ) : IsChainPolynomialMap D1 3 (fun z => fderiv ℝ f z e) := by
  have fd : ∀ {f : ℂ → ℂ} {w z : ℂ}, HasDerivAt f w z → fderiv ℝ f z e = e * w := fun h => by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; simp
  have P := polV_one_of_mem_FL (mem_holomorphicGenerators.2 (Or.inr (Or.inl rfl)))
  have Q := polV_one_of_mem_FL (mem_holomorphicGenerators.2 (Or.inr (Or.inr (Or.inl rfl))))
  have R := polV_one_of_mem_FL (mem_holomorphicGenerators.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have I := polV_one_of_mem_FL (mem_holomorphicGenerators.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  rcases mem_holomorphicGenerators.1 hf with rfl | rfl | rfl | rfl | rfl
  · exact fun l => .congr (fun z _ => congrArg l (DFunLike.congr_fun fderiv_id e)) (.mono (Nat.zero_le _) (.const (l e)))
  · exact isChainPolynomialMap_three_of_linear_comb (isChainPolynomialMap_mul P P) (polV_mono Q (by omega)) (e * twoPiI₂ / 12) (-(e * twoPiI₂ / 12)) fun z hz => by
      rw [fd (j0.1 z hz).2.2.2.2.2.2.2.2.1]; ring
  · exact isChainPolynomialMap_three_of_linear_comb (isChainPolynomialMap_mul P Q) (polV_mono R (by omega)) (e * twoPiI₂ / 3) (-(e * twoPiI₂ / 3)) fun z hz => by
      rw [fd (j0.1 z hz).2.2.2.2.2.2.2.2.2.1]; ring
  · exact isChainPolynomialMap_three_of_linear_comb (isChainPolynomialMap_mul P R) (isChainPolynomialMap_mul Q Q) (e * twoPiI₂ / 2) (-(e * twoPiI₂ / 2)) fun z hz => by
      rw [fd (j0.1 z hz).2.2.2.2.2.2.2.2.2.2]; ring
  · exact isChainPolynomialMap_three_of_linear_comb (isChainPolynomialMap_mul P I) (isChainPolynomialMap_mul P I) (-(e * twoPiI₂)) 0 fun z hz => by rw [fd (dinv j0 hz)]; ring

theorem pre : Pol D1 1 (fun z => z.re) := ((isChainPolynomialMap_iff_pol_re_im _ _).1 (polV_one_of_mem_FL (mem_holomorphicGenerators.2 (Or.inl rfl)))).1
theorem pol_im_sub_three_quarters : Pol D1 1 (fun z => z.im - 3 / 4) := .congr (fun z _ => sub_eq_add_neg _ _)
  (.add ((isChainPolynomialMap_iff_pol_re_im _ _).1 (polV_one_of_mem_FL (mem_holomorphicGenerators.2 (Or.inl rfl)))).2 (.mono (by omega) (.const (-(3 / 4)))))
theorem ph1 : Pol D1 1 h1 := .gen (mem_GL.2 (Or.inl rfl))
theorem ph2 : Pol D1 1 h2 := .gen (mem_GL.2 (Or.inr (Or.inl rfl)))

theorem GL_der (j0 : J0) {h : ℂ → ℝ} (hh : h ∈ RealGenerators) (e : ℂ) : Pol D1 3 (fun z => fderiv ℝ h z e) := by
  have key : ∀ (a : ℂ → ℝ) (l : ℂ →L[ℝ] ℝ) (z : ℂ), HasFDerivAt a l z →
      fderiv ℝ (fun z => (1 + a z * a z)⁻¹) z e =
        (-2 * l e) * (a z * (1 + a z * a z)⁻¹ * (1 + a z * a z)⁻¹) := by
    intro a l z ha
    have hne : 1 + a z * a z ≠ 0 := by have := mul_self_nonneg (a z); positivity
    have := ((hasDerivAt_inv hne).comp_hasFDerivAt z ((ha.fun_mul ha).const_add 1)).fderiv
    show fderiv ℝ ((fun y => y⁻¹) ∘ fun z => 1 + a z * a z) z e = _
    rw [this]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, sq, mul_inv]
    ring
  have hl : ∀ f ∈ HolomorphicGenerators, ∀ l : ℂ →L[ℝ] ℝ, Pol D1 3 fun z => fderiv ℝ (fun z => l (f z)) z e :=
    fun f hf l => .congr (fun z hz => DFunLike.congr_fun (l.hasFDerivAt.comp z
      (((contDiffOn_of_mem_FL j0 hf 1).differentiableOn (by simp)).differentiableAt
        (hc_open.mem_nhds hz)).hasFDerivAt).fderiv _) (polV_three_fderiv_of_mem_FL j0 hf e l)
  rcases mem_GL.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact .congr (fun z _ => key _ _ z Complex.reCLM.hasFDerivAt) (chainPolynomial_const_mul (.mul (.mul pre ph1) ph1) _)
  · exact .congr (fun z _ => key _ _ z (Complex.imCLM.hasFDerivAt.sub_const (3 / 4)))
      (chainPolynomial_const_mul (.mul (.mul pol_im_sub_three_quarters ph2) ph2) _)
  · exact hl f hf Complex.reCLM
  · exact hl f hf Complex.imCLM

theorem j_pol (j0 : J0) : IsChainPolynomialMap D1 4 ZilberPinkModularCurves.modularJComplex₂ := by
  have Q := polV_one_of_mem_FL (mem_holomorphicGenerators.2 (Or.inr (Or.inr (Or.inl rfl))))
  have I := polV_one_of_mem_FL (mem_holomorphicGenerators.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine fun l => .congr (fun z hz => congrArg l ?_) (isChainPolynomialMap_mul (isChainPolynomialMap_mul (isChainPolynomialMap_mul Q Q) Q) I l)
  obtain ⟨a1, a2, -, a4, -⟩ := j0.1 z hz
  rw [a4, ← a2, g2]; field_simp

end ModularCurvesEffective.K.KhovanskiiModularChain
