import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

def DeRhamOverPAdicFields : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∀ i : ℕ,
    (∃ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl p)) (L : PadicHodge.LRep p r),
      IsCohomology f i ρ ∧ ∀ g : Gal(PadicAlgCl p/F), L (g.restrictScalars ℚ_[p]) = ρ g) ∧
    ∀ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl p)) (L : PadicHodge.LRep p r),
      IsCohomology f i ρ → (∀ g : Gal(PadicAlgCl p/F), L (g.restrictScalars ℚ_[p]) = ρ g) →
      PadicHodge.DeR F.fixingSubgroup L

def PotentiallySemistableOverPadicFields : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f →
    ∀ (i r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl p)) (L : PadicHodge.LRep p r),
      IsCohomology f i ρ → (∀ g : Gal(PadicAlgCl p/F), L (g.restrictScalars ℚ_[p]) = ρ g) → ∃ H ≤ F.fixingSubgroup, PadicHodge.SSt H L

def DeRhamOverNumberFields : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
    (∃ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ) ∧
    ∀ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ →
      ∀ ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k, FontaineMazurTheory.IsDeRham (ρ.comp ι.autCongr.symm.toMonoidHom)

def PureAtAllPlaces : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ)
    (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ → IsPureAway ρ i ∧ IsPureAbove ρ i

def CohomologyIsDeRham : Prop :=
  DeRhamOverPAdicFields ∧ PotentiallySemistableOverPadicFields ∧ DeRhamOverNumberFields ∧ (DelignePurity → PureAtAllPlaces)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
