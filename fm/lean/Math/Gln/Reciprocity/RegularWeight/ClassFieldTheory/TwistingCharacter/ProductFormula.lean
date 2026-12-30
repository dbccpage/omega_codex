import Gln.Reciprocity.RegularWeight.ClassFieldTheory.TwistingCharacter.ConjugatePlaces

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)

noncomputable section
namespace NonPolarizableAndCovers.TwistCharacterProductFormula

def ChiRat : Prop := ∀ [IwahoriModel.Rank] (l : ℕ) [Fact l.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L] (Lc : Classicality.LocalDataAtPrime l O E) (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v))
  (Gl : Classicality.Glob Lc pv κ) (j : ℤ), Classicality.IsLoc Lc pv κ → ∀ γ : GL (Fin IwahoriModel.Rank.r) L,
    NonPolarizableAndCovers.LocalComponentValuation.nuH l (ArithmeticGroupCohomology.rationalToAdelicGL₅ L IwahoriModel.Rank.r γ) ^ j *
      NonPolarizableAndCovers.UnitPartCharacter.unitNormDetCharacter Lc.dbl IwahoriModel.Rank.r (Classicality.shJ j) (Gl.jG (ArithmeticGroupCohomology.rationalToAdelicGL₅ L IwahoriModel.Rank.r γ)) = 1

def ChiRatOf : Prop := NonPolarizableAndCovers.UniformiserNorm.NormHat → NonPolarizableAndCovers.UniformiserNorm.NormPos → NonPolarizableAndCovers.UniformiserNorm.NormProd → NonPolarizableAndCovers.UniformiserNorm.BlockDeterminants → ChiRat

end NonPolarizableAndCovers.TwistCharacterProductFormula

end
