import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.GeneratorSmallness
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SmallDeterminantSupportPoint
open T UnitTorsionStatements SmallGenerators ResidualTorusValues BlockSymmetricValues
def BlockProductCloseToFrobeniusDet : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ M s, (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) →
  ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j, ∀ z' : ConePolynomialRing F →+* Ql l, (∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b) →
    (∀ b, (∀ x : ModP Φ j, b • x = 0) → z' b = 0) → ∀ i : Fin q, ∃ φ : ℕ → G, (∀ n, FrAt (F.Λ.w n i) (φ n)) ∧
      ‖vz 𝒢 z' (i, true, ⟨Rank.r, by omega⟩) + ∏ a ∈ firstBlock Rank.r, (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l) -
        (𝒢.ρ fun n => (φ n)⁻¹).val.det‖ < 1
def SdCCOf : Prop := IntPt → ResidualCentralCharacter → CentralElementsAction → PrincipalSplitPrimeExists → RayClassFieldExists → ConeLimitFiniteOverWeightSpace → WeightSpaceBounds.SiegelStratumBound → WeightSpaceBounds.MonomialFiltrationData → CentralActsByCoefficients → BlockProductCloseToFrobeniusDet
end SmallDeterminantSupportPoint
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SmallDeterminantFromSupportPoint
open T UnitTorsionStatements SmallGenerators ResidualTorusValues BlockSymmetricValues SmallDeterminantSupportPoint
theorem small_of_two {K : Type} [NormedField K] [IsUltrametricDist K] (v a c : K) (h₁ : ‖v + a - c‖ < 1)
    (h₂ : ‖a - c‖ < 1) : ‖v‖ < 1 := by
  have e : v = (v + a - c) + -(a - c) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h₁ ?_)
  rwa [norm_neg]
theorem blockDeterminantSmall_of (h : BlockProductCloseToFrobeniusDet) : BlockDeterminantSmall := by
  intro _ l _ E L _ _ q U _ _ F Z hF₀ hZ₀ hZ 𝒢 hG M s hs o Φ hΦ j z' h₁ h₂ i
  obtain ⟨φ, hφ, hv⟩ := h l E L q U F Z hF₀ hZ₀ hZ 𝒢 hG M s hs o Φ hΦ j z' h₁ h₂ i
  exact small_of_two _ _ _ hv (hG.det i φ hφ)
theorem blockDeterminantSmallOfFinite_of (h : SdCCOf) : SmallDeterminantReduction.BlockDeterminantSmallOfFinite := fun a b c d e f g k m => blockDeterminantSmall_of (h a b c d e f g k m)
end SmallDeterminantFromSupportPoint
end Classicality
end
end
