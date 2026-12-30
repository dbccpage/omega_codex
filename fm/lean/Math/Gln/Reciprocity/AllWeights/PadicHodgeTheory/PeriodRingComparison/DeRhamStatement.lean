import Gln.Reciprocity.FontaineMazur.DeRham.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs

open NumberField

namespace ReciprocityAllWeights.LocalGlobalCompatibility

def DeRhamDefinitionsAgree : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ →
    let IsLocal (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (H : Subgroup (PadicHodge.Γ ℓ)) (L : PadicHodge.LRep ℓ r) : Prop :=
      (∀ g, g ∈ H ↔ ∀ x : F, g (e (algebraMap F _ x)) = e (algebraMap F _ x)) ∧
        ∀ (g : PadicHodge.Γ ℓ) (s : Gal(AlgebraicClosure F/F)), (∀ x, e (s x) = g (e x)) → L g = ρ s
    (∀ e, ∃ H L, IsLocal e H L) ∧ (FontaineMazurTheory.IsDeRham ρ ↔ ∀ e H L, IsLocal e H L → PadicHodge.DeR H L)

def RingsAgree : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ f : PadicHodge.BdR ℓ ≃+* FontaineMazurTheory.DeRhamPeriods ℓ,
    (∀ c : ℤ_[ℓ], f (algebraMap _ _ c) = algebraMap ℚ_[ℓ] _ c) ∧
    (∀ (g : PadicHodge.Γ ℓ) φ, PeriodRingTheory.IsLift ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (MulSemiringAction.toRingHom _ _ g) φ ↔ ∀ x, φ (f x) = f (PadicHodge.σD g x)) ∧
    f '' Set.range (algebraMap (PadicHodge.BdRPlus ℓ) (PadicHodge.BdR ℓ)) = Set.range (PeriodRingTheory.toB ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]))

end ReciprocityAllWeights.LocalGlobalCompatibility
