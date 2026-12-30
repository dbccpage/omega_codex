import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.SmallEigenvalues
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
namespace SteinbergForms.Minors
open Finset MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

variable {G Y : Type} [Group G] [MeasurableSpace G] [MeasurableSpace Y] [MulAction G Y] [MeasurableSMul₂ G Y]
  (ν : Measure G) [IsProbabilityMeasure ν] (μ : Measure Y) [SFinite μ] [SMulInvariantMeasure G Y μ]

theorem preserving_smul : MeasurePreserving (fun p : G × Y => p.1 • p.2) (ν.prod μ) μ :=
  measurePreserving_snd.comp ((MeasurePreserving.id ν).skew_product measurable_smul (.of_forall fun b => (measurePreserving_smul b μ).map_eq))

def constantExtensionLp : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (ν.prod μ) := Lp.compMeasurePreservingₗᵢ ℂ _ measurePreserving_snd

def moving : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (ν.prod μ) := Lp.compMeasurePreservingₗᵢ ℂ _ (preserving_smul ν μ)

def meanWith (M : Lp ℂ 2 (ν.prod μ) →L[ℂ] Lp ℂ 2 (ν.prod μ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (moving ν μ).toContinuousLinearMap.adjoint ∘L M ∘L (constantExtensionLp ν μ).toContinuousLinearMap

variable {ν μ}

theorem coe_constantExtensionLp {f : Lp ℂ 2 μ} {f'} (e : f =ᵐ[μ] f') : constantExtensionLp ν μ f =ᵐ[ν.prod μ] fun p => f' p.2 :=
  (Lp.coeFn_compMeasurePreserving f (measurePreserving_snd (μ := ν))).trans (Measure.quasiMeasurePreserving_snd.ae_eq_comp e)

theorem coe_moving {f : Lp ℂ 2 μ} {f'} (e : f =ᵐ[μ] f') : moving ν μ f =ᵐ[ν.prod μ] fun p => f' (p.1 • p.2) :=
  (Lp.coeFn_compMeasurePreserving f (preserving_smul ν μ)).trans ((preserving_smul ν μ).quasiMeasurePreserving.ae_eq_comp e)

attribute [irreducible] constantExtensionLp moving

variable {M : Lp ℂ 2 (ν.prod μ) →L[ℂ] Lp ℂ 2 (ν.prod μ)}

theorem meanWith_apply (f) : meanWith ν μ M f = (moving ν μ).toContinuousLinearMap.adjoint (M (constantExtensionLp ν μ f)) := rfl

attribute [irreducible] meanWith

theorem inner_meanWith {k : G × Y → ℂ} (e : ∀ f, M f =ᵐ[ν.prod μ] k * ⇑f) {f h : Lp ℂ 2 μ} {f' h' : Y → ℂ}
    (a : h =ᵐ[μ] h') (b : f =ᵐ[μ] f') : Integrable (fun p => conj (h' (p.1 • p.2)) * (k p * f' p.2)) (ν.prod μ) ∧
      ⟪h, meanWith ν μ M f⟫_ℂ = ∫ p, conj (h' (p.1 • p.2)) * (k p * f' p.2) ∂ν.prod μ := by
  have eq : (fun p => ⟪moving ν μ h p, M (constantExtensionLp ν μ f) p⟫_ℂ) =ᵐ[ν.prod μ] fun p => conj (h' (p.1 • p.2)) * (k p * f' p.2) := by
    filter_upwards [coe_moving a, coe_constantExtensionLp b, e (constantExtensionLp ν μ f)] with p a b c
    rw [c, RCLike.inner_apply', Pi.mul_apply, a, b]
  rw [meanWith_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  exact ⟨(L2.integrable_inner ..).congr eq, integral_congr_ae eq⟩

theorem inner_mean (h f : Lp ℂ 2 μ) : Integrable (fun p => conj (h (p.1 • p.2)) * f p.2) (ν.prod μ) ∧
    ⟪h, meanWith ν μ 1 f⟫_ℂ = ∫ p, conj (h (p.1 • p.2)) * f p.2 ∂ν.prod μ := by
  simpa using inner_meanWith (ν := ν) (M := 1) (k := 1) (h := h) (f := f) (by simp) .rfl .rfl

theorem norm_adjoint_moving (x) : ‖(moving ν μ).toContinuousLinearMap.adjoint x‖ ≤ ‖x‖ := by
  grw [ContinuousLinearMap.le_opNorm, LinearIsometryEquiv.norm_map, LinearIsometry.norm_toContinuousLinearMap_le, one_mul]

theorem norm_meanWith_sub_mean (f) : ‖meanWith ν μ M f - meanWith ν μ 1 f‖ ≤ ‖M (constantExtensionLp ν μ f) - constantExtensionLp ν μ f‖ := by
  rw [meanWith_apply, meanWith_apply, ← map_sub]; exact norm_adjoint_moving _

theorem norm_meanWith_sub (f) : ‖meanWith ν μ M f - f‖ ≤ ‖M (constantExtensionLp ν μ f) - moving ν μ f‖ := by
  have e : (moving ν μ).toContinuousLinearMap.adjoint (moving ν μ f) = f := congr($((moving ν μ).adjoint_comp_self) f)
  refine le_of_eq_of_le ?_ (norm_adjoint_moving _); rw [map_sub, e, meanWith_apply]

theorem isPositive_mean [MeasurableInv G] [ν.IsInvInvariant] : (1 - meanWith ν μ 1).IsPositive := by
  refine ⟨LinearMap.IsSymmetric.id.sub fun h f => ?_, fun f => ?_⟩
  · have p := (Measure.measurePreserving_inv ν).skew_product measurable_smul (.of_forall fun b : G => (measurePreserving_smul b μ).map_eq)
    have := integral_map p.aemeasurable (p.map_eq.symm ▸ (inner_mean (ν := ν) h f).1.1)
    rw [p.map_eq] at this
    rw [← inner_conj_symm]; simp only [ContinuousLinearMap.coe_coe, (inner_mean _ _).2, ← integral_conj]
    rw [this]; simp [mul_comm]
  · have := (re_inner_le_norm (𝕜 := ℂ) (meanWith ν μ 1 f) f).trans 
      (mul_le_mul_of_nonneg_right (c := ‖f‖) (by simpa [meanWith_apply] using norm_adjoint_moving (constantExtensionLp ν μ f)) (norm_nonneg f))
    simpa [ContinuousLinearMap.reApplyInnerSelf, inner_sub_left, sq] using this

theorem fewSmallRayleighVectors_mean [IsProbabilityMeasure μ] {C : ℕ} (h : (ν.prod μ).map (fun p => (p.1 • p.2, p.2)) ≤ (C : ℝ≥0∞) • μ.prod μ) (n : C ≠ 0) :
    FewSmallRayleighVectors (1 - meanWith ν μ 1) 2⁻¹ (4 * C) := fun {α _ v} o slow => by
  classical
  let P (p : Y × Y) := ∑ a, ⟪v a p.1, v a p.2⟫_ℂ
  have e (p) : ((‖P p‖ ^ 2 : ℝ) : ℂ) = ∑ a : α × α, ⟪v a.1 p.1, v a.2 p.1⟫_ℂ * ⟪v a.2 p.2, v a.1 p.2⟫_ℂ := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp; ring
  have i (a : α × α) (_ : a ∈ univ) := (L2.integrable_inner (𝕜 := ℂ) (v a.1) (v a.2)).mul_prod (L2.integrable_inner (𝕜 := ℂ) (v a.2) (v a.1))
  have int : Integrable (‖P ·‖ ^ 2) ((C : ℝ≥0∞) • μ.prod μ) := .smul_measure (by simpa only [← e] using! (integrable_finsetSum _ i).re) (by simp)
  have sq : ∫ p, ‖P p‖ ^ 2 ∂μ.prod μ = Fintype.card α := Complex.ofReal_injective <| by
    have k (a b) := integral_prod_mul (μ := μ) (ν := μ) (fun x => ⟪v a x, v b x⟫_ℂ) fun x => ⟪v b x, v a x⟫_ℂ
    simp only [← integral_complex_ofReal, e, integral_finsetSum _ i, k, ← L2.inner_def]
    simp [orthonormal_iff_ite.1 o, Fintype.sum_prod_type]
  have le := integral_mono_measure h (.of_forall fun _ => sq_nonneg _) int
  replace int := int.mono_measure h
  rw [integral_map (by fun_prop) int.1, integral_smul_measure, sq] at le
  replace int := int.comp_measurable (by fun_prop)
  have k := norm_integral_le_of_norm_le (f := fun p : G × Y => 4 * C * P (p.1 • p.2, p.2)) (int.fun_add (integrable_const (4 * C ^ 2 : ℝ))) <|
    .of_forall fun p => by simp; nlinarith [sq_nonneg (‖P (p.1 • p.2, p.2)‖ - 2 * C)]
  have sum : ∫ p, P (p.1 • p.2, p.2) ∂ν.prod μ = ∑ a, ⟪v a, meanWith ν μ 1 (v a)⟫_ℂ := by
    simp only [P, RCLike.inner_apply', (inner_mean _ _).2]; exact integral_finsetSum _ fun _ _ => (inner_mean ..).1
  rw [integral_const_mul, sum, integral_add int (integrable_const _)] at k
  replace k := (Complex.re_le_norm _).trans k
  replace slow := sum_le_sum (s := univ) fun a _ => slow a
  simp [inner_sub_right, o.1] at k le slow
  rify; nlinarith [show (0 : ℝ) < C by positivity]

end SteinbergForms.Minors
