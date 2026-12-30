import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.HaarMeasure
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.SummationFormula

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Function Matrix
open MeasureTheory hiding integral
open Automorphic.Tate (psi Rapid)

variable [Datum] {Φ : AlgebraAdeles → ℂ}

def transform (Φ : AlgebraAdeles → ℂ) (ξ : AlgebraAdeles) : ℂ := ∫ x, Φ x * psi (trd (x * ξ))

def IsRapid (Φ : AlgebraAdeles → ℂ) : Prop := Rapid fun y => Φ (Alg.coords.symm y)
def IsBruhat (Φ : AlgebraAdeles → ℂ) : Prop := Automorphic.Tate.Bruhat fun y => Φ (Alg.coords.symm y)

theorem IsBruhat.rapid (h : IsBruhat Φ) : IsRapid Φ := h.toRapid

section
variable (R : Type) [CommRing R] [Algebra F R]

theorem exists_pairing : ∃ P : Alg D R ≃ₗ[R] Fin (n ^ 2) → R, ∀ ξ i, P ξ i = -trd (Alg.basis D R i * ξ) := by
  choose c h using Alg.exists_repr_eq (B := D)
  refine ⟨.ofBijective (.pi fun i => -trd ∘ₗ .mulLeft R (Alg.basis D R i)) ⟨(injective_iff_map_eq_zero _).2 fun ξ z => ?_, fun η => ?_⟩, fun _ _ => rfl⟩
  · have : trd ∘ₗ .mulRight R ξ = 0 := (Alg.basis D R).ext fun i => by simpa using congrFun z i
    exact Alg.eq_zero_of_reducedTrace_mul fun d => (reducedTrace_mul_comm ξ _).trans (LinearMap.congr_fun this (Alg.of R d))
  · refine ⟨-∑ i, η i • Alg.of R (c i), funext fun j => ?_⟩
    rw [LinearMap.pi_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    simp only [mul_neg, map_neg, neg_neg, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, ← h]; simp [Finsupp.single_apply]

def pairing : Alg D R ≃ₗ[R] Fin (n ^ 2) → R := (exists_pairing R).choose

theorem pairing_apply (ξ i) : pairing R ξ i = -trd (Alg.basis D R i * ξ) := (exists_pairing R).choose_spec ξ i

end

theorem rapid_comp {Ψ : (Fin (n ^ 2) → Adele F) → ℂ} (r : Rapid Ψ) (e : (Fin (n ^ 2) → Adele F) ≃ₗ[Adele F] Fin (n ^ 2) → Adele F) : Rapid fun y => Ψ (e y) :=
  r.comp e.toLinearMap.continuous_on_pi e.symm.toLinearMap.toMatrix'ᵀ fun y => by simp [vecMul_transpose]

theorem exists_transform_eq : ∃ c ≠ (0 : ℂ), ∀ (Φ : AlgebraAdeles → ℂ) ξ,
    Automorphic.Tate.transform (fun y => Φ (Alg.coords.symm y)) (pairing _ ξ) = c * transform Φ ξ := by
  obtain ⟨c, ne, e⟩ := exists_volume_eq
  refine ⟨((c : ℝ) : ℂ)⁻¹, by simpa, fun Φ ξ => ?_⟩
  have m : MeasurableEmbedding (Alg.coords (B := D) (R := Adele F)).symm := (Alg.coords (B := D) (R := Adele F)).symm.toHomeomorph.measurableEmbedding
  rw [transform, e, integral_smul_nnreal_measure, m.integral_map, NNReal.smul_def, Complex.real_smul, inv_mul_cancel_left₀ (by simpa)]
  refine integral_congr_ae (.of_forall fun y => congrArg (fun a => _ * (psi a : ℂ)) ?_)
  rw [show Alg.coords.symm y = _ from (Alg.basis D (Adele F)).equivFun_symm_apply y]
  simp [dotProduct, pairing_apply, Finset.sum_mul, mul_comm]

theorem transform_mul (Φ : AlgebraAdeles → ℂ) (x y : AlgebraAdelesˣ) (ξ) :
    transform (fun a : AlgebraAdeles => Φ (x * a * y)) ξ = ((size (x * y) : ℂ) ^ n)⁻¹ * transform Φ (y⁻¹.1 * ξ * x⁻¹.1) := by
  rw [transform, transform, ← integral_mul]
  refine integral_congr_ae (.of_forall fun a => congrArg (fun a => _ * (psi a : ℂ)) ?_)
  simp [mul_assoc, reducedTrace_mul_comm x.1]

theorem IsRapid.continuous (r : IsRapid Φ) : Continuous Φ := by
  simpa [comp_def] using (Rapid.continuous r).comp (Alg.coords (B := D) (R := Adele F)).continuous

theorem IsRapid.mul (r : IsRapid Φ) (x y : AlgebraAdelesˣ) : IsRapid fun a => Φ (x * a * y) := by
  simpa [IsRapid] using rapid_comp r <| (Alg.coords (B := D) (R := Adele F)).toLinearEquiv.symm ≪≫ₗ x.mulLeftLinearEquiv _ _ ≪≫ₗ
    y.mulRightLinearEquiv _ ≪≫ₗ (Alg.coords (B := D) (R := Adele F)).toLinearEquiv

theorem isBruhat_iff : IsBruhat Φ ↔ IsRapid Φ ∧ IsRapid (transform Φ) := by
  obtain ⟨c, ne, e⟩ := exists_transform_eq
  let P := (Alg.coords (B := D) (R := Adele F)).toLinearEquiv.symm ≪≫ₗ pairing _
  refine ⟨fun b => ⟨b.rapid, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · simpa [IsRapid, P, e, ne] using (rapid_comp (Automorphic.Tate.Bruhat.dual b) P).const_mul c⁻¹
  · simpa [P, ← e] using (rapid_comp h.2 P.symm).const_mul c

theorem IsBruhat.mul (b : IsBruhat Φ) (x y : AlgebraAdelesˣ) : IsBruhat fun a => Φ (x * a * y) :=
  isBruhat_iff.2 ⟨b.rapid.mul x y, by rw [funext (transform_mul Φ x y)]; exact Rapid.const_mul ((isBruhat_iff.1 b).2.mul y⁻¹ x⁻¹) _⟩

theorem coords_rat (d : D) : Alg.coords.symm (algebraMap F (Adele F) ∘ (basisD D).equivFun d) = Alg.of _ d := by
  rw [ContinuousLinearEquiv.symm_apply_eq]; funext i; simp [Alg.coords_apply]

theorem IsRapid.hasSum (r : IsRapid Φ) : HasSum (fun δ => Φ (rational δ)) (∑' d : D, Φ (Alg.of _ d) - Φ 0) := by
  classical
  have s : Summable fun d : D => Φ (Alg.of _ d) := ((Rapid.summable r).comp_injective (basisD D).equivFun.injective).congr fun d => congrArg Φ (coords_rat d)
  simpa [comp_def] using (Units.val_injective.hasSum_iff fun d ne => ite_eq_left (not_not.1 fun z => ne ⟨.mk0 d z, rfl⟩)).2 (hasSum_ite_sub_hasSum s.hasSum 0)

theorem poisson : ∃ c ≠ (0 : ℂ), ∀ Φ, IsBruhat Φ → ∀ x y : AlgebraAdelesˣ,
    HasSum (fun δ => Φ (x * rational δ * y).1 - c * ((size (x * y) : ℂ) ^ n)⁻¹ * transform Φ (x * rational δ * y)⁻¹.1)
      (c * ((size (x * y) : ℂ) ^ n)⁻¹ * transform Φ 0 - Φ 0) := by
  obtain ⟨c, ne, e⟩ := exists_transform_eq
  have p {Φ} (b : IsBruhat Φ) : ∑' d : D, Φ (Alg.of _ d) = c * ∑' d : D, transform Φ (Alg.of _ d) := by
    have := Automorphic.Tate.Bruhat.poisson b
    rw [← (basisD D).equivFun.toEquiv.tsum_eq, ← ((Equiv.ofBijective _ (Alg.bijective_of (B := D))).trans (pairing F).toEquiv).tsum_eq] at this
    rw [← tsum_mul_left]
    refine (tsum_congr fun d => congrArg Φ (coords_rat d).symm).trans (this.trans (tsum_congr fun d => ?_))
    rw [← e]; congr 1; funext i
    show algebraMap F _ (pairing F (Alg.of F d) i) = _
    simp only [pairing_apply, Alg.basis_apply, ← map_mul, reducedTrace_of₂, map_neg]; rfl
  refine ⟨c, ne, fun Φ b x y => ?_⟩
  convert (b.rapid.mul x y).hasSum.sub (((Equiv.inv Dˣ).hasSum_iff.2 ((isBruhat_iff.1 b).2.mul y⁻¹ x⁻¹).hasSum).mul_left
    (c * ((size (x * y) : ℂ) ^ n)⁻¹)) using 1
  · simp only [comp_def, Equiv.inv_apply, map_inv, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
  · rw [p (b.mul x y)]; simp only [transform_mul, tsum_mul_left, mul_zero, zero_mul]; ring

end SteinbergForms.Analysis.Standard
