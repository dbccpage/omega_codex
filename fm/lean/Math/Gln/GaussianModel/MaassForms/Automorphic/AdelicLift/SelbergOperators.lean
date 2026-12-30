import Gln.GaussianModel.MaassForms.Statement

noncomputable section
namespace Maass.Automorphic.Lift
open UpperHalfPlane Filter Topology MeasureTheory Set
open scoped MatrixGroups Laplacian ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ → ℝ} {f : ℍ → ℝ}

def lap (f : ℍ → E) (z : ℍ) : E := -z.im ^ 2 • Δ (f ∘ ofComplex) z

def IsSmooth (f : ℍ → E) : Prop := ∀ z : ℍ, ContDiffAt ℝ ∞ (f ∘ ofComplex) z

theorem eventually_coe {P : ℂ → Prop} {z : ℍ} (h : ∀ᶠ w : ℍ in 𝓝 z, P w) : ∀ᶠ w in 𝓝 (z : ℂ), P w := by
  rwa [← isOpenEmbedding_coe.map_nhds_eq]

theorem isSmooth_iff {f : ℍ → E} : IsSmooth f ↔ ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im} := by
  rw [isOpen_upperHalfPlaneSet.contDiffOn_iff]
  exact ⟨fun h z p => h ⟨z, p⟩, fun h z => h z.im_pos⟩

theorem IsSmooth.continuous {f : ℍ → E} (h : IsSmooth f) : Continuous f := continuous_iff_continuousAt.2 fun z => by
  simpa [Function.comp_def] using (h z).continuousAt.comp continuous_coe.continuousAt

def dir (v : ℂ) (F : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ F z v

theorem contDiffAt_dir {F z} (h : ContDiffAt ℝ ∞ F z) (v) : ContDiffAt ℝ ∞ (dir v F) z :=
  (h.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const

theorem dir_congr {F F' : ℂ → ℝ} (h : ∀ z : ℍ, F z = F' z) (v) (z : ℍ) : dir v F z = dir v F' z := by
  rw [dir, dir, EventuallyEq.fderiv_eq (eventually_coe (.of_forall h))]

theorem laplacian_dir {F : ℂ → ℝ} {z} (h : ContDiffAt ℝ ∞ F z) : Δ F z = dir 1 (dir 1 F) z + dir .I (dir .I F) z := by
  have d := (h.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  unfold dir
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, fderiv_clm_apply d (differentiableAt_const _)]

def Smooth₂ (K : ℂ → ℂ → ℝ) : Prop := ∀ z w : ℍ, ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => K p.1 p.2) (z, w)

namespace Smooth₂
variable {K : ℂ → ℂ → ℝ} {c : Set ℍ}

theorem left (h : Smooth₂ K) (z w : ℍ) : ContDiffAt ℝ ∞ (K · w) z := (h z w).comp (f := fun z => (z, (w : ℂ))) _ (by fun_prop)

theorem continuous (h : Smooth₂ K) (z : ℍ) : Continuous fun w : ℍ => K z w := continuous_iff_continuousAt.2 fun w =>
  (h z w).continuousAt.comp (f := fun w : ℍ => ((z : ℂ), (w : ℂ))) (by fun_prop)

theorem total (h : Smooth₂ K) (z w : ℍ) : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => fderiv ℝ (K · p.2) p.1) (z, w) :=
  ContDiffAt.fderiv (n := ∞) (f := fun (p : ℂ × ℂ) x => K x p.2) ((h z w).comp (f := fun q : (ℂ × ℂ) × ℂ => (q.2, q.1.2)) ((z, w), z) (by fun_prop))
    contDiffAt_fst le_rfl

theorem der (h : Smooth₂ K) (v) : Smooth₂ fun z w => dir v (K · w) z := fun z w => (h.total z w).clm_apply contDiffAt_const

theorem dir_integral (h : Smooth₂ K) (k : IsCompact c) (m : Continuous f) (z : ℍ) : DifferentiableAt ℝ (fun z => ∫ w in c, K z w * f w) z ∧
    ∀ v, dir v (fun z => ∫ w in c, K z w * f w) z = ∫ w in c, dir v (K · w) z * f w := by
  have t : Continuous fun p : ℍ × ℍ => f p.2 • fderiv ℝ (K · p.2) p.1 := (m.comp continuous_snd).smul (continuous_iff_continuousAt.2 fun p =>
    (h.total p.1 p.2).continuousAt.comp (f := fun p : ℍ × ℍ => ((p.1 : ℂ), (p.2 : ℂ))) (by fun_prop))
  obtain ⟨s, a, b⟩ := exists_compact_mem_nhds z
  obtain ⟨C, l⟩ := (a.prod k).exists_bound_of_continuousOn t.continuousOn
  have i : IntegrableOn (fun w : ℍ => f w • fderiv ℝ (K · w) z) c := (t.comp (.prodMk_right z)).continuousOn.integrableOn_compact k
  have d := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict c) (F := fun z (w : ℍ) => K z w * f w)
    (F' := fun z (w : ℍ) => f w • fderiv ℝ (K · w) z) (bound := fun _ => C) (isOpenEmbedding_coe.image_mem_nhds.2 b)
    (eventually_coe (.of_forall fun z => ((h.continuous z).mul m).aestronglyMeasurable))
    (((h.continuous z).mul m).continuousOn.integrableOn_compact k) i.1
    (ae_restrict_of_forall_mem k.measurableSet fun w n => forall_mem_image.2 fun z p => l (z, w) ⟨p, n⟩)
    (continuousOn_const.integrableOn_compact k)
    (.of_forall fun w => forall_mem_image.2 fun z _ => ((h.left z w).differentiableAt (by simp)).hasFDerivAt.mul_const _)
  refine ⟨d.differentiableAt, fun v => ?_⟩
  rw [dir, d.fderiv, ContinuousLinearMap.integral_apply i]
  simp [dir, mul_comm]

theorem integral (h : Smooth₂ K) (k : IsCompact c) (m : Continuous f) (z : ℍ) : ContDiffAt ℝ ∞ (fun z => ∫ w in c, K z w * f w) z := by
  have o := isOpen_upperHalfPlaneSet
  refine (contDiffOn_infty.2 fun n => ?_).contDiffAt (o.mem_nhds z.im_pos)
  have d {K} (h : Smooth₂ K) : DifferentiableOn ℝ (fun z => ∫ w in c, K z w * f w) upperHalfPlaneSet := fun z p =>
    (h.dir_integral k m ⟨z, p⟩).1.differentiableWithinAt
  induction n generalizing K with
  | zero => exact contDiffOn_zero.2 (d h).continuousOn
  | succ n i =>
    refine contDiffOn_succ_of_fderiv_apply (n := n) (d h) (by simp) fun v => (i (h.der v)).congr fun z p => ?_
    rw [fderivWithin_of_isOpen o p]
    exact (h.dir_integral k m ⟨z, p⟩).2 v

theorem laplacian (h : Smooth₂ K) (k : IsCompact c) (m : Continuous f) (z : ℍ) :
    Δ (fun z => ∫ w in c, K z w * f w) z = ∫ w in c, Δ (K · w) z * f w := by
  have i v : IntegrableOn (fun w : ℍ => dir v (dir v (K · w)) z * f w) c :=
    ((((h.der v).der v).continuous z).mul m).continuousOn.integrableOn_compact k
  have e v := (dir_congr (fun z => (h.dir_integral k m z).2 v) (F' := fun z => ∫ w in c, dir v (K · w) z * f w) v z).trans (((h.der v).dir_integral k m z).2 v)
  simp only [laplacian_dir (h.integral k m z), laplacian_dir (h.left z _), add_mul, e]
  exact (integral_add (i _) (i _)).symm

end Smooth₂

theorem integral_laplacian {h F : ℂ → ℝ} (s : ContDiff ℝ ∞ h) (c : HasCompactSupport h) (d : ∀ z ∈ tsupport h, ContDiffAt ℝ ∞ F z) :
    ∫ z, h z * Δ F z = ∫ z, Δ h z * F z := by
  let A (a : ℂ → ℝ) := ContDiff ℝ ∞ a ∧ tsupport a ⊆ tsupport h
  let B (b : ℂ → ℝ) := ∀ z ∈ tsupport h, ContDiffAt ℝ ∞ b z
  have dA {a} (p : A a) (v) : A (dir v a) := ⟨contDiff_iff_contDiffAt.2 fun z => contDiffAt_dir p.1.contDiffAt v, (tsupport_fderiv_apply_subset ℝ v).trans p.2⟩
  have dB {b} (q : B b) (v) : B (dir v b) := fun z m => contDiffAt_dir (q z m) v
  have i {a b} (p : A a) (q : B b) : Integrable fun z => a z * b z :=
    ((p.1.continuous.continuousOn.mul fun z m => (q z m).continuousAt.continuousWithinAt).integrableOn_compact c).integrable_of_forall_notMem_eq_zero
      fun z n => by simp [image_eq_zero_of_notMem_tsupport fun m => n (p.2 m)]
  have e {a b} (p : A a) (q : B b) (v) : ∫ z, a z * dir v b z = -∫ z, dir v a z * b z :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i (dA p v) q) (i p (dB q v)) (i p q) (fun z _ => p.1.differentiable (by simp) z)
      fun z m => (q z (p.2 m)).differentiableAt (by simp)
  have p : A h := ⟨s, le_rfl⟩
  have l z : h z * Δ F z = h z * dir 1 (dir 1 F) z + h z * dir .I (dir .I F) z := by
    by_cases m : h z = 0
    · simp [m]
    · rw [laplacian_dir (d z (subset_tsupport _ m)), mul_add]
  simp only [l, laplacian_dir s.contDiffAt, add_mul]
  rw [integral_add (i p (dB (dB d _) _)) (i p (dB (dB d _) _)), integral_add (i (dA (dA p _) _) d) (i (dA (dA p _) _) d)]
  simp only [e p (dB d _), e (dA p _) d, neg_neg]

theorem integral_plane {F : ℂ → ℝ} (h : ∀ z : ℂ, ¬0 < z.im → F z = 0) : ∫ z : ℍ, z.im ^ 2 * F z = ∫ z, F z := by
  rw [volume_def, integral_withDensity_eq_integral_smul (by fun_prop), ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := range UpperHalfPlane.coe)
    fun z n => h z fun p => n ⟨⟨z, p⟩, rfl⟩, ← measurableEmbedding_coe.map_comap, measurableEmbedding_coe.integral_map]
  congr with z
  simp [NNReal.smul_def, z.im_ne_zero]

def apart (z w : ℂ) : ℝ := ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) * z.im⁻¹ * w.im⁻¹

theorem apart_comm (z w) : apart z w = apart w z := by unfold apart; ring

theorem apart_eq (z w : ℍ) : apart z w = 2 * Real.cosh (dist z w) - 2 := by
  simp only [cosh_dist', apart, coe_re, coe_im]
  field_simp; ring

theorem apart_smul (g : GL (Fin 2) ℝ) (z w : ℍ) : apart ↑(g • z) ↑(g • w) = apart z w := by
  have e (z w : ℍ) : apart z w = ‖(z - w : ℂ)‖ ^ 2 * z.im⁻¹ * w.im⁻¹ := by rw [Complex.sq_norm]; simp [apart, Complex.normSq_apply, sq]
  have a := denom_ne_zero g z
  have b := denom_ne_zero g w
  have c := g.det.ne_zero
  have d : num g z / denom g z - num g w / denom g w = g.det.1 * (z - w) / (denom g z * denom g w) := by
    field_simp; simp [num, denom, Matrix.det_fin_two]; ring
  rw [e, e, coe_smul, coe_smul, ← map_sub, norm_σ, d]
  simp only [im_smul_eq_div_normSq, norm_div, norm_mul, ← Complex.sq_norm, Complex.norm_real, Real.norm_eq_abs]
  field_simp

theorem dist_le_apart (z w : ℍ) : dist z w ≤ apart z w + 1 := by
  rw [apart_eq, Real.cosh_eq]
  linarith [Real.add_one_le_exp (dist z w), Real.exp_pos (-dist z w)]

structure Test (k : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  compact : HasCompactSupport k

def radial (k : ℝ → ℝ) (u : ℝ) : ℝ := -(u * (u + 4) * deriv (deriv k) u + (2 * u + 4) * deriv k u)

def smear (k : ℝ → ℝ) (f : ℍ → ℝ) (z : ℍ) : ℝ := ∫ w : ℍ, k (apart z w) * f w

namespace Test

theorem der (h : Test k) : Test (deriv k) := ⟨(contDiff_infty_iff_deriv.1 h.1).2, h.2.deriv⟩

theorem rad (h : Test k) : Test (radial k) :=
  ⟨by have := h.der.1; have := h.der.der.1; unfold radial; fun_prop, (h.der.der.2.mul_left.add h.der.2.mul_left).neg⟩

theorem smooth₂ (h : Test k) : Smooth₂ fun z w => k (apart z w) := fun z w => by
  have a : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have b : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  refine h.1.contDiffAt.comp _ ?_
  unfold apart
  fun_prop (disch := exact im_ne_zero _)

theorem radius (h : Test k) : ∃ R, ∀ z w : ℍ, R < dist z w → k (apart z w) = 0 := by
  obtain ⟨R, l⟩ := h.2.isCompact.bddAbove
  exact ⟨R + 1, fun z w d => image_eq_zero_of_notMem_tsupport fun m => by linarith [l m, dist_le_apart z w]⟩

theorem support (h : Test k) (z : ℍ) : HasCompactSupport fun w : ℍ => k (apart z w) :=
  h.radius.elim fun R l => .intro (isCompact_closedBall z R) fun w n => l z w (by simpa [dist_comm] using n)

theorem laplacian (h : Test k) (z w : ℍ) : -z.im ^ 2 * Δ (fun z => k (apart z w)) z = radial k (apart z w) := by
  have x (z : ℍ) := (Complex.reCLM.hasFDerivAt (x := z)).sub_const w.re
  have y (z : ℍ) := (Complex.imCLM.hasFDerivAt (x := z)).sub_const w.im
  have i (z : ℍ) := (hasDerivAt_inv z.im_ne_zero).comp_hasFDerivAt (z : ℂ) Complex.imCLM.hasFDerivAt
  have u (z : ℍ) := show HasFDerivAt (apart · w) _ _ from ((((x z).pow 2).add ((y z).pow 2)).mul (i z)).mul_const w.im⁻¹
  have c {k} (h : Test k) (z : ℍ) := (h.1.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt (z : ℂ) (u z)
  let F (v z : ℂ) := deriv k (apart z w) * ((((z.re - w.re) * v.re + (z.im - w.im) * v.im) * (2 / w.im) - apart z w * v.im) * z.im⁻¹)
  have e v (z : ℍ) : dir v (fun z => k (apart z w)) z = F v z := by
    refine congr($((c h z).fderiv) v).trans ?_
    simp [F, apart]; ring_nf; try simp
  have s v := show HasFDerivAt (F v) _ _ from
    (c h.der z).mul ((((((x z).mul_const v.re).add ((y z).mul_const v.im)).mul_const (2 / w.im)).sub ((u z).mul_const v.im)).mul (i z))
  rw [laplacian_dir (h.smooth₂.left z w), dir_congr (e _), dir_congr (e _), dir, dir, (s _).fderiv, (s _).fderiv, radial]
  simp
  generalize deriv k (apart z w) = a, deriv (deriv k) (apart z w) = b
  simp only [apart, coe_re, coe_im]
  field_simp; ring

theorem eventually (h : Test k) (f) (z : ℍ) : ∀ᶠ R in atTop, smear k f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] fun x => ∫ w in Metric.closedBall z R, k (apart x w) * f w := by
  obtain ⟨R, l⟩ := h.radius
  filter_upwards [eventually_ge_atTop (R + 1)] with S p
  refine eventually_coe ?_
  filter_upwards [Metric.ball_mem_nhds z one_pos] with x (m : dist x z < 1)
  rw [Function.comp_apply, ofComplex_apply, setIntegral_eq_integral_of_forall_compl_eq_zero fun w n => ?_, smear]
  rw [l x w (by linarith [dist_triangle_left w z x, not_le.1 (Metric.mem_closedBall.not.1 n)]), zero_mul]

theorem isSmooth (h : Test k) (m : Continuous f) : IsSmooth (smear k f) := fun z =>
  (h.eventually f z).exists.elim fun _ => (h.smooth₂.integral (isCompact_closedBall _ _) m z).congr_of_eventuallyEq

theorem lap_smear (h : Test k) (m : Continuous f) : lap (smear k f) = smear (radial k) f := by
  ext z
  obtain ⟨R, a, b⟩ := ((h.eventually f z).and (h.rad.eventually f z)).exists
  have e := b.eq_of_nhds
  rw [Function.comp_apply, ofComplex_apply] at e
  rw [lap, (InnerProductSpace.laplacian_congr_nhds a).eq_of_nhds, h.smooth₂.laplacian (isCompact_closedBall _ _) m, e, ← integral_smul]
  simp only [← h.laplacian, smul_eq_mul, mul_assoc]

theorem smear_lap (h : Test k) (s : IsSmooth f) : smear k (lap f) = smear (radial k) f := by
  ext z
  let a := upperHalfPlaneSet.indicator fun w => k (apart w z)
  have e (w : ℍ) : a =ᶠ[𝓝 (w : ℂ)] fun w => k (apart w z) := eventually_coe (.of_forall fun w => indicator_of_mem (s := upperHalfPlaneSet) (a := (w : ℂ)) w.im_pos _)
  have c := (h.support z).isCompact.image continuous_coe
  have t : tsupport a ⊆ (↑) '' tsupport fun w : ℍ => k (apart z w) := closure_minimal (fun w n => by
    obtain ⟨p, q⟩ := indicator_apply_ne_zero.1 n
    exact ⟨⟨w, p⟩, subset_tsupport _ (by rwa [Function.mem_support, apart_comm]), rfl⟩) c.isClosed
  have g := integral_laplacian (h := a) (F := f ∘ ofComplex) (contDiff_iff_contDiffAt.2 fun w => by
    by_cases m : w ∈ tsupport a
    · obtain ⟨w, -, rfl⟩ := t m
      exact (h.smooth₂.left w z).congr_of_eventuallyEq (e w)
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 m))
    (c.of_isClosed_subset (isClosed_tsupport _) t) fun w m => by obtain ⟨w, -, rfl⟩ := t m; exact s w
  have o {w : ℂ} (n : ¬0 < w.im) : a =ᶠ[𝓝 w] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 fun m => by obtain ⟨w, -, rfl⟩ := t m; exact n w.im_pos
  rw [← integral_plane fun w n => by simp [(o n).eq_of_nhds], ← integral_plane fun w n => by simp [(InnerProductSpace.laplacian_congr_nhds (o n)).eq_of_nhds],
    ← neg_inj, ← integral_neg, ← integral_neg] at g
  unfold smear
  convert g using 3 <;> rename_i w
  · rw [(e w).eq_of_nhds, apart_comm, lap, smul_eq_mul]; ring
  · rw [(InnerProductSpace.laplacian_congr_nhds (e w)).eq_of_nhds, apart_comm, ← h.laplacian]; simp; ring

end Test

theorem smear_smul (k) (f : ℍ → ℝ) (g : GL (Fin 2) ℝ) (z) : smear k f (g • z) = smear k (fun w => f (g • w)) z := by
  rw [smear, ← integral_smul_eq_self (g := g)]
  simp only [apart_smul, smear]

theorem smear_const_smul (k) (c : ℝ) (f : ℍ → ℝ) : smear k (c • f) = c • smear k f := by
  ext z; simp [smear, mul_left_comm _ c, integral_const_mul]

theorem Test.smear_add (h : Test k) {g} (a : Continuous f) (b : Continuous g) : smear k (f + g) = smear k f + smear k g := by
  ext z
  have i {f : ℍ → ℝ} (a : Continuous f) := ((h.smooth₂.continuous z).mul a).integrable_of_hasCompactSupport (μ := volume) (h.support z).mul_right
  simpa [smear, mul_add] using integral_add (i a) (i b)

end Maass.Automorphic.Lift
