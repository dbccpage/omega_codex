import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.Defs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.GoodModel

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory FontaineMazurTheory.Automorphy.CMFields

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

def AtGoodPlaces : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ)
    (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ → ∀ v : HeightOneSpectrum (𝓞 k), (ℓ : 𝓞 k) ∈ v.asIdeal →
    HasGoodModel d f (WeilDeligneTheory.ptV k v).P → IsPotentiallySemistable ρ v

def AtAllPlaces : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ)
    (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ → IsEachPure ρ i

def WeightMonodromyAtP : Prop :=
  ExistenceIsLocal ∧ AtGoodPlaces ∧ (ArithmeticRepresentationsAreDeRham → EachIsPure ∧ (DelignePurity → AtAllPlaces))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
