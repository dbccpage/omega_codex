import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.DeligneConjecture
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.PlacesDefs

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

def OverNumberFields : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
    (∃ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ) ∧
    ∀ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ → IsPureAway ρ i ∧
      ∀ ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k, FontaineMazurTheory.IsDeRham (ρ.comp ι.autCongr.symm.toMonoidHom) → IsPureAbove ρ i

def SemisimplificationIsPure : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ)
    (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ →
    (∃ ρ', IsSemisimplification ρ ρ') ∧ ∀ ρ', IsSemisimplification ρ ρ' → IsPureAway ρ' i ∧ IsPureAbove ρ' i

def WeightMonodromyForVarieties : Prop :=
  LocalConstancy ∧ (DelignePurity → OverNumberFields ∧ OverPAdicFields ∧ (ArithmeticRepresentationsAreDeRham → SemisimplificationIsPure))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
