import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.IwahoriLevel
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
section
open CategoryTheory
open IntegralDuality (InteriorCohomology InvariantDownwardFamily Mor)
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeTorsionAnnihilation
def idMor {Γ Y : Type} [Group Γ] [MulAction Γ Y] (𝒜 : InvariantDownwardFamily Γ Y) : Mor 𝒜 InvariantDownwardFamily.emp 𝒜 InvariantDownwardFamily.emp where
  φ := MonoidHom.id Γ
  ψ := id
  eqv _ _ := rfl
  hA A h := by simpa using h
  hB A _ h := h.elim
set_option backward.isDefEq.respectTransparency false in
theorem annihilatorTransfer_holds : IwahoriHyperspecialStatements.AnnihilatorTransfer := by
  intro Γ Y T T' _ _ _ _ 𝒜 M M' n₀ n Φ Ψ b b' hΦ hΨ hb hkill y hy
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (groupCohomology.π M n)).1 inferInstance y
  have hw : ∀ q, ∃ w : groupCohomology.cocycles M n,
      (∀ γ, (groupCohomology.iCocycles M n w : (Fin n → Γ) → M.V) γ =
        Ψ q (b' • Φ q ((groupCohomology.iCocycles M n z : (Fin n → Γ) → M.V) γ))) ∧ groupCohomology.π M n w = 0 := by
    intro q
    obtain ⟨β, hβI, -, -⟩ := ArithmeticGroupCohomology.semiMap T' T Γ Γ (MonoidHom.id Γ) M M' (Φ q) n (fun γ x => hΦ q γ x)
    obtain ⟨z', hz', hπ⟩ := hβI z
    have hI := IntegralDuality.intN1 Γ Γ Y Y T T' 𝒜 𝒜 M M' (idMor 𝒜) (Φ q) n β (fun γ v => hΦ q γ v) hβI _ hy
    have h0 := hkill _ hI
    rw [hπ, ← map_smul] at h0
    obtain ⟨γq, hγI, -, -⟩ := ArithmeticGroupCohomology.semiMap T T' Γ Γ (MonoidHom.id Γ) M' M (Ψ q) n (fun γ x => hΨ q γ x)
    obtain ⟨w, hw', hπw⟩ := hγI (b' • z')
    refine ⟨w, fun γ => ?_, ?_⟩
    · rw [hw', map_smul]
      simp only [Pi.smul_apply, hz']
      rfl
    · rw [← hπw, h0, map_zero]
  choose w hw1 hw2 using hw
  have hz : b • z = ∑ q, w q := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles M n)).1 inferInstance
    funext γ
    rw [map_smul, map_sum]
    simp only [Pi.smul_apply, Finset.sum_apply, hw1]
    exact hb _
  rw [← map_smul, hz, map_sum]
  exact Finset.sum_eq_zero fun q _ => hw2 q
end HeckeTorsionAnnihilation
end AutomorphicCohomology
end
end
section
noncomputable section
namespace AutomorphicCohomology
namespace IwahoriFromHyperspecial
open IwahoriHyperspecialStatements
variable [IwahoriModel.Rank]
theorem iwahoriGaloisDeterminantOf_of (hM : MkK) (hE : HyperspecialEigenvalues) (hKT : AnnihilatorTransfer) (hF : Filt) (hR : DualBasisPolynomialDecomposition) (hN : ApproximateHomEstimate) (hGn : GenericElementApproximation) : Classicality.T.IwahoriGaloisDeterminantOf :=
  HyperspecialLevelAdmissible.asm HyperspecialLevelAdmissible.hyperspecialLevelIsAdmissible_holds (ComplexEvaluationCore.core_of hM hE hKT hF hR hN hGn)
theorem iwahoriGaloisDeterminantOf_of3 (hM : MkK) (hE : HyperspecialEigenvalues) (hR : DualBasisPolynomialDecomposition) : Classicality.T.IwahoriGaloisDeterminantOf :=
  iwahoriGaloisDeterminantOf_of hM hE HeckeTorsionAnnihilation.annihilatorTransfer_holds NormFiltration.filt_holds hR EigenvalueNormCloseness.approximateHomEstimate_holds IntegralGeneratorCloseness.genericElementApproximation_holds
end IwahoriFromHyperspecial
end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi piQ diamondElementPi)
open Classicality Classicality.T
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace BoundaryAnnihilatorAssembly
open HypercohomologyNormStatements
theorem asm (hHc : RelativeAnnihilatorKillsComplex) (hNm : NormBd) (hFl : FlagStabiliserAnnihilation) : Classicality.T.BdAnn := by
  intro m q D
  obtain ⟨N₂, h2⟩ := hFl m q D
  refine ⟨N₂ * 2 ^ m, ?_⟩
  intro L _ _ m' l q' h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hGL hJ hAt hη hl hm' hq hD E _ Sn e hE he hS a
  subst hm' hq
  obtain ⟨k₀, mm₀, hk⟩ := h2 L m' l q' h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hGL hJ hAt hη hl rfl rfl hD E Sn e hE he hS a
  refine ⟨k₀, mm₀, ?_⟩
  intro n hn k hk' mm hmm hmm1 Ac hAc t ht j x
  have key := hNm L m' l q' h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hGL hJ hAt hη hl n a hn j
    ((eval₂ (C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) A))) (fun x => X (e n x)) t) ^ (N₂ * 2 ^ m')) ?_ x
  · simpa only [map_pow] using key
  intro x'
  have hB := (IntegralDuality.bdK L (GLq L m') (Fin m' → L) (MvPolynomial σ (𝒬.R J n)) (IntegralDuality.stdRep L (Fin m')) (IntegralDuality.InvariantSubspaceFamily.prop _)
    (indRep P (Pk.ℰ.F n) a) (Ideal.span {(C (algebraMap (𝒬.T J n) (𝒬.R J n)
      ((eval₂ (C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) A))) (fun x => X (e n x)) t) ^ N₂)) : MvPolynomial σ (𝒬.R J n))})
    m' j ?_ ?_).1
  · refine hHc _ _ _ _ _ _ _ _ hB _ ?_ x'
    have hmem := Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton (C (algebraMap (𝒬.T J n) (𝒬.R J n)
      ((eval₂ (C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) A))) (fun x => X (e n x)) t) ^ N₂)) : MvPolynomial σ (𝒬.R J n)))) (2 ^ m')
    rw [← map_pow, ← map_pow, ← pow_mul] at hmem
    exact hmem
  · intro W _
    calc Module.finrank L W ≤ Module.finrank L (Fin m' → L) := Submodule.finrank_le W
      _ = m' := Module.finrank_fin_fun L
  · intro F hF hc hch j' _
    have h3 := hk n hn k hk' mm hmm hmm1 Ac hAc t ht F hF (fun W hW => ⟨(hc W hW).1, (hc W hW).2⟩) hch j'
    exact h3
end BoundaryAnnihilatorAssembly
end AutomorphicCohomology
end
end
