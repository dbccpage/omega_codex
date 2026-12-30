import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.LocalPurity
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

def OverPAdicFields : Prop :=
  ∀ (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime], ℓ ≠ p → ∀ (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∀ i : ℕ,
    (∃ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ) ∧
    ∀ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ → IsLocallyPure F ρ i

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
