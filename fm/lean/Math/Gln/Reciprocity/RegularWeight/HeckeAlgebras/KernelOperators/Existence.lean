import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.ConstantsAndPolynomials
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.KernelWeights

open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality.InteriorCohomologyKernel.KernelOperatorExistence
open ChangeOfWeight Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.LocalFactorProjections PhiModuleTheory.RightInvariantOperatorEquivalence PhiModuleTheory.GroupSplittingDoubleCoset PhiModuleTheory.RepresentativeSumTranslation PhiModuleTheory.GroupAlgebraOperator PhiModuleTheory.LocalSplittingAtPlace PhiModuleTheory.PolynomialHeckeOperator PhiModuleTheory.CentralElementKernel PhiModuleTheory.HeckePowerIntegrality PhiModuleTheory.WeightedKernelStatements
open Classicality.InteriorCohomologyKernel.KernelPolynomialConstants

theorem kerEx_of (hCn : KernelWeightConvolution) (hA : KernelWeightAdd) : KerEx := by
  intro hKL _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ μ D a eK r h h' e hΦ hDk hIHD
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hIHD
  have hes := fun i hi => (i4 i hi).1
  clear i1 i3 i4 i5 i6
  have hl : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hf : Ideal.absNorm (F.pv F.v₀).asIdeal = l ^ 𝒢.f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact h𝒢.loc.2.1
  have hq : (Ideal.absNorm (F.pv F.v₀).asIdeal : ℚ) ≠ 0 := by
    rw [hf]; exact_mod_cast pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have hψ := fun k => eqv_inv_smul_representativeSum (μ := μ) hF.kt.1 hF.loc hDk.inv hF.tt a i2 hq k
  have hB0 := NearbyCycles.lPow_holds l E ((Finset.range (2 * Rank.r + 1)).image (psi F μ)) fun x hx => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact psi_in j
  obtain ⟨B, hBl⟩ := hB0
  have hlam : ∀ j ≤ 2 * Rank.r, (l : Ql l) ^ B * psi F μ j ∈ OE E := fun j hj =>
    hBl _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)
  have hC0 := consts D hDk a h h' e
  obtain ⟨c, c', hc0, hc'0, hcO, hc'O, hH, hint⟩ := hC0
  have hker : ∀ x i, ∃ K, IsKernelOfTensorOperator D (coeffDiscriminantScalar c c' x) (coeffDiscriminantHeckeElement a e x) i K ∧ IsCommutingHeckeKernel F.Pt (D.V.q i) K := fun x i =>
    ker_ex a D μ hCn hF hDk e hes x _ i (hint x)
  choose K hK hHk using hker
  have hβex : ∀ x n i, ∃ β : (ClassicalModuleTower D Φ).N n i ⟶ (ClassicalModuleTower D Φ).N n i, IsKer F.Pt (Φ.𝒳t.F n) (D.V.q i) (K x i) β := fun x n i => by
    haveI := Φ.𝒳t.add n
    exact (hKL _ _ _ _ _ F.Pt (Φ.𝒳t.F n) (D.V.q i)).1 _ (hHk x i)
  choose β hβ using hβex
  have hKt : ∀ x i, IsKernelOfTensorOperator D (coeffDiscriminantScalar c c' x) (a.op (tEl (2 * Rank.r) (Ideal.absNorm (F.pv F.v₀).asIdeal) e x)) i (K x i) :=
    fun x i => (congrArg (fun z => IsKernelOfTensorOperator D (coeffDiscriminantScalar c c' x) z i (K x i)) (zEl_eq a e x)).mp (hK x i)
  refine ⟨c, c', β, hc0, hc'0, hH, fun x i => ⟨K x i, hK x i, hHk x i, fun n => hβ x n i⟩,
    fun x x' n i => ?_, fun x n i i' hi => ?_, fun n i f => NearbyCycles.uZero_holds l E L q U F D μ hF hDk Z o Φ n i f, fun x => ?_⟩
  · exact PhiModuleTheory.PolynomialCommutationRelation.comm_rel D Φ μ a hKL hCn hF hDk n i _ _ _ _ (K x i) (K x' i) (β x n i) (β x' n i) (hKt x i) (hKt x' i)
      (hβ x n i) (hβ x' n i)
  · exact NearbyCycles.tensorKernelTransition_holds l E L q U F D μ hF hDk Z o Φ _ _ i i' hi (K x i) (K x i') n (β x n i) (β x n i') (hK x i) (hK x i')
      (hβ x n i) (hβ x n i')
  · have hP0 := exists_kernel_polynomial l E (2 * Rank.r) (psi F μ) ((l : Ql l) ^ B) c c' _ _ e hf (fun j _ => psi_ne hq j)
      (pow_ne_zero _ hl) hlam hcO hc'O x
    obtain ⟨p, p', hp, hev⟩ := hP0
    refine ⟨p, p', fun n i f => ?_, fun u _ hu => ?_⟩
    · exact PhiModuleTheory.PolynomialCommutationRelation.pol_rel D Φ μ a hKL hCn hF hDk (psi F μ) hA hψ n i _ _ (K x i) (β x n i) (hKt x i) (hβ x n i) p p' hp f
    · have e1 : (fun i : Fin (2 * Rank.r) => normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) μ u (i.val + 1) / normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) μ u i.val) =
          fun i : Fin (2 * Rank.r) => psi F μ (i.val + 1) * u (i.val + 1) / (psi F μ i.val * u i.val) :=
        funext fun i => by rw [prdA_eq_psi_mul 𝒢.f hf, prdA_eq_psi_mul 𝒢.f hf]
      exact ⟨(hev u hu).1, (hev u hu).2.trans (congrArg (fun α => MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p *
        coeffDiscriminantValue c c' ((l ^ 𝒢.f : ℕ) : Ql l) e α x) e1.symm)⟩
end Classicality.InteriorCohomologyKernel.KernelOperatorExistence

theorem Classicality.InteriorCohomologyKernel.kerEx_holds : Classicality.InteriorCohomologyKernel.KerEx := Classicality.InteriorCohomologyKernel.KernelOperatorExistence.kerEx_of NearbyCycles.kernelWeightConvolution_holds NearbyCycles.kernelWeightAdd_holds
end
