import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

def FaltingsDeRham : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∀ i : ℕ,
    (∃ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl p)) (L : PadicHodge.LRep p r),
      IsCohomology f i ρ ∧ ∀ g : Gal(PadicAlgCl p/F), L (g.restrictScalars ℚ_[p]) = ρ g) ∧
    ∀ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl p)) (L : PadicHodge.LRep p r),
      IsCohomology f i ρ → (∀ g : Gal(PadicAlgCl p/F), L (g.restrictScalars ℚ_[p]) = ρ g) →
      PadicHodge.DeR F.fixingSubgroup L

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
