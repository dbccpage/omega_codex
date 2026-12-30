import Gln.GaussianModel.RankTwo.Automorphic.Vectors.LieAlgebraAction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] {φ : Fn F} {D : Module.End ℂ (Fn F)}

theorem hasFDerivAt_orbit {D : Mat F →L[ℝ] Fn F} (d : HasFDerivAt (orbit φ) D 1) (y : (Mat F)ˣ) :
    HasFDerivAt (orbit φ) ((rightBy (archGL y)).restrictScalars ℝ ∘L D ∘L .mul ℝ (Mat F) y⁻¹.1) y :=
  (((rightBy (archGL y)).restrictScalars ℝ).hasFDerivAt.comp y.1 (HasFDerivAt.comp (g := orbit φ) (f := (y⁻¹.1 * ·)) y.1
    (by rwa [y.inv_mul]) (ContinuousLinearMap.mul ℝ (Mat F) y⁻¹.1).hasFDerivAt)).congr_of_eventuallyEq (orbit_near y)

theorem smooth_of_stable (P : Fn F → Prop) (h : ∀ φ, P φ → ∃ D : Mat F →L[ℝ] Fn F, HasFDerivAt (orbit φ) D 1 ∧ ∀ X, P (D X)) (p : P φ) : Smooth φ := by
  refine ContDiffOn.contDiffAt (contDiffOn_infty.2 fun n => ?_) (Units.nhds (1 : (Mat F)ˣ))
  have d {φ} (p : P φ) : DifferentiableOn ℝ (orbit φ) {A | IsUnit A} := by
    rintro _ ⟨y, rfl⟩; exact (hasFDerivAt_orbit (h φ p).choose_spec.1 y).differentiableAt.differentiableWithinAt
  induction n generalizing φ with
  | zero => exact contDiffOn_zero.2 (d p).continuousOn
  | succ n ih =>
  refine contDiffOn_succ_of_fderiv_apply (n := n) (d p) (by simp) fun X => ?_
  obtain ⟨D, e, q⟩ := h φ p
  let b := Module.finBasis ℝ (Mat F)
  have : ContDiffOn ℝ n (Ring.inverse : Mat F → _) {A | IsUnit A} := by rintro _ ⟨y, rfl⟩; exact (contDiffAt_ringInverse ℝ y).contDiffWithinAt
  refine (ContDiffOn.sum (s := .univ) (f := fun i A => b.repr (Ring.inverse A * X) i • orbit (D (b i)) A) fun i _ =>
    ((b.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn (this.mul (contDiffOn_const (c := X)))).smul (ih (q (b i)))).congr ?_
  rintro _ ⟨y, rfl⟩
  refine congr($((fderivWithin_of_mem_nhds y.nhds).trans (hasFDerivAt_orbit e y).fderiv) X).trans
    (congr(rightBy (archGL y) (D $((b.sum_repr (y⁻¹.1 * X)).symm))).trans ?_)
  simp only [map_sum, ContinuousLinearMap.map_smul_of_tower, orbit_unit, Ring.inverse_unit]

variable (F) in
def operators : Subalgebra ℂ (Module.End ℂ (Fn F)) := Algebra.adjoin ℂ (.range der)

theorem lie_mem_operators (σ : F →+* ℂ) (X) : lie σ X ∈ operators F := by
  rw [← lieSum_single]; generalize Pi.single (M := fun _ => Matrix (Fin 2) (Fin 2) ℂ) σ X = a
  induction a using lie_induction with
  | real X => exact Algebra.subset_adjoin ⟨X, (lieSum_complexify X).symm⟩
  | add _ _ p q => rw [map_add]; exact add_mem p q
  | smul c _ p => rw [map_smul]; exact Subalgebra.smul_mem _ p c

theorem casimir_mem_operators (σ : F →+* ℂ) : casimir σ ∈ operators F :=
  have m := lie_mem_operators σ
  add_mem (sub_mem (mul_mem (m _) (m _)) (Subalgebra.smul_mem _ (m _) _)) (Subalgebra.smul_mem _ (mul_mem (m _) (m _)) _)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u : X → Fn F}

structure Tame (μ : Measure X) (u : X → Fn F) : Prop where
  smooth (x : X) : Smooth (u x)
  integrable (L : List (Mat F)) : Integrable (fun x => iteratedRightDerivative L (u x)) μ

namespace Tame
variable (t : Tame μ u)
include t

protected theorem der (Y) : Tame μ fun x => der Y (u x) := ⟨fun _ => smooth_der _ _, fun L => by simpa only [iteratedRightDeriv_concat] using t.2 (L ++ [Y])⟩

theorem exists_deriv : ∃ D : Mat F →L[ℝ] Fn F, HasFDerivAt (orbit (∫ x, u x ∂μ)) D 1 ∧ ∀ Y, D Y = ∫ x, der Y (u x) ∂μ := by
  let : TopologicalSpace (Mat F) := (Matrix.linftyOpNormedRing : NormedRing (Mat F)).toMetricSpace.toUniformSpace.toTopologicalSpace
  let b := Module.finBasis ℝ (Mat F)
  have i : Integrable (fun x => fderiv ℝ (orbit (u x)) 1) μ := by
    convert integrable_finsetSum .univ fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ (Mat F) (Fn F) (b.coord i).toContinuousLinearMap).integrable_comp (t.2 [b i])
    refine ContinuousLinearMap.coe_injective (b.ext fun j => ?_)
    simp [(t.1 _).der_eq, Finsupp.single_apply]
  have j (A) : Integrable (fun x => orbit (u x) A) μ := (rightBy _).integrable_comp (t.2 [])
  have near : ∀ᶠ A in 𝓝 (1 : Mat F), ‖Ring.inverse A‖ ≤ 2 := (NormedRing.inverse_continuousAt (1 : (Mat F)ˣ)).norm.eventually_le_const (by simp)
  refine ⟨∫ x, fderiv ℝ (orbit (u x)) 1 ∂μ, .congr_of_eventuallyEq ?_ (.of_forall fun A => ((rightBy _).integral_comp_comm (t.2 [])).symm),
    fun Y => (ContinuousLinearMap.integral_apply i Y).trans (by simp only [(t.1 _).der_eq])⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun A x => orbit (u x) A) (F' := fun A x => fderiv ℝ (orbit (u x)) A)
    (near.and (Units.nhds (1 : (Mat F)ˣ))) (.of_forall fun A => (j A).1) (j 1) i.1 (.of_forall fun x => ?_) ((Integrable.norm (β := Mat F →L[ℝ] Fn F) i).mul_const 2)
    (.of_forall fun x => ?_)
  · rintro _ ⟨l, y, rfl⟩
    rw [Ring.inverse_unit] at l
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
    rw [show fderiv ℝ (orbit (u x)) y Y = rightBy (archGL y) (fderiv ℝ (orbit (u x)) 1 (y⁻¹.1 * Y)) from congr($(((t.1 x).hasFDerivAt y).fderiv) Y)]
    grw [norm_rightBy, ContinuousLinearMap.le_opNorm, norm_mul_le, l, mul_assoc]
  · rintro _ ⟨-, y, rfl⟩; exact ((t.1 x).hasFDerivAt y).differentiableAt.hasFDerivAt

theorem smooth_integral : Smooth (∫ x, u x ∂μ) := by
  refine smooth_of_stable (fun φ => ∃ u, Tame μ u ∧ φ = ∫ x, u x ∂μ) ?_ ⟨u, t, rfl⟩
  rintro _ ⟨u, t, rfl⟩
  exact t.exists_deriv.imp fun D e => ⟨e.1, fun Y => ⟨_, t.der Y, e.2 Y⟩⟩

theorem operator (m : D ∈ operators F) : Tame μ (fun x => D (u x)) ∧ D (∫ x, u x ∂μ) = ∫ x, D (u x) ∂μ := by
  induction m using Algebra.adjoin_induction generalizing u with
  | mem _ m =>
    obtain ⟨Y, rfl⟩ := m
    obtain ⟨D, d, e⟩ := t.exists_deriv
    exact ⟨t.der Y, by rw [t.smooth_integral.der_eq, d.fderiv, e]⟩
  | algebraMap c =>
    simp only [Module.algebraMap_end_apply]
    exact ⟨⟨fun x => (Vectors.smooth F).smul_mem c (t.1 x), fun L => by simpa only [map_smul] using! (t.2 L).smul c⟩, (integral_smul c u).symm⟩
  | add D E _ _ p q =>
    simp only [LinearMap.add_apply, (p t).2, (q t).2]
    exact ⟨⟨fun x => (Vectors.smooth F).add_mem ((p t).1.1 x) ((q t).1.1 x), fun L => by simpa only [map_add] using! ((p t).1.2 L).add ((q t).1.2 L)⟩,
      (integral_add ((p t).1.2 []) ((q t).1.2 [])).symm⟩
  | mul D E _ _ p q => exact ⟨(p (q t).1).1, (congrArg D (q t).2).trans (p (q t).1).2⟩

theorem eigen (m : D ∈ operators F) {c : ℂ} (e : ∀ x, D (u x) = c • u x) : D (∫ x, u x ∂μ) = c • ∫ x, u x ∂μ := by
  simp only [(t.operator m).2, e, integral_smul]

end Tame

theorem Smooth.continuous_iteratedRightDeriv_rightBy (s : Smooth φ) (L) : Continuous fun y : (Mat F)ˣ => iteratedRightDerivative L (rightBy (archGL y) φ) := by
  induction L using List.reverseRecOn generalizing φ with
  | nil => exact continuous_iff_continuousAt.2 fun y => by simpa [Function.comp_def] using (s.contDiffAt y).continuousAt.comp Units.continuous_val.continuousAt
  | append_singleton L Y ih =>
    let b := Module.finBasis ℝ (Mat F)
    refine (continuous_finsetSum .univ fun i _ => ((b.coord i).continuous_of_finiteDimensional.comp
      ((Units.continuous_coe_inv.mul_const Y).mul Units.continuous_val)).smul (ih (smooth_der (b i) φ))).congr fun y => ?_
    rw [iteratedRightDeriv_concat, s.der_rightBy, ← b.sum_repr (ad _ _)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, ad, inv_inv,
      map_inv, arch_archGL]; rfl

theorem Smooth.tame [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] (s : Smooth φ) {k : X → ℂ} {h : X → (Mat F)ˣ}
    (c : Continuous h) (m : AEStronglyMeasurable k μ) (i : ∀ n : ℕ, Integrable (fun x => stretch (archGL (h x)) ^ n * ‖k x‖) μ) :
    Tame μ fun x => k x • rightBy (archGL (h x)) φ := ⟨fun _ => (smooth F).smul_mem _ (s.right _), fun L => by
  obtain ⟨K, -, l⟩ := s.norm_iteratedRightDeriv_rightBy_le L
  simp only [map_smul]
  exact ((i L.length).const_mul K).mono' (m.smul ((s.continuous_iteratedRightDeriv_rightBy L).comp c).aestronglyMeasurable)
    (.of_forall fun x => by grw [norm_smul, l, mul_rotate'])⟩

end Automorphic.Vectors
