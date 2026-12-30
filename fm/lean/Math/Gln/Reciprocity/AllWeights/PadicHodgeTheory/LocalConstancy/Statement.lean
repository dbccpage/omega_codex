import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory TensorProduct

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

def LocalConstancyAtP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∀ (i : ℕ) (ε : CharactersWithLocalConditions.Qb →+* PadicAlgCl p),
    (∃ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl p)), IsCohomology f i ρ) ∧
    ∀ (r : ℕ) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl p)), IsCohomology f i ρ →
      ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (X₀ : Scheme.{0}) (f₀ : X₀ ⟶ Spec (.of k)) (ρ₀ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl p))
        (τ : GL (Fin r) (PadicHodge.Bcris p)), (∀ g : PadicHodge.Γ p, g ∈ F.fixingSubgroup ↔ ∀ x ∈ k, g (ε x) = ε x) ∧ IsVariety d f₀ ∧
        IsCohomology f₀ i ρ₀ ∧ τ.val.map PadicHodge.φB = τ.val ∧
        ∀ (g : Gal(PadicAlgCl p/F)) (σ : Gal(CharactersWithLocalConditions.Qb/k)), (∀ x, ε (σ x) = g (ε x)) →
          (ρ g).val.map (· ⊗ₜ[ℤ_[p]] (1 : PadicHodge.Bcris p)) * τ.val.map (fun z => (1 : PadicAlgCl p) ⊗ₜ[ℤ_[p]] PadicHodge.σB (g.restrictScalars ℚ_[p]) z) =
            τ.val.map (fun z => (1 : PadicAlgCl p) ⊗ₜ[ℤ_[p]] z) * (ρ₀ σ).val.map (· ⊗ₜ[ℤ_[p]] (1 : PadicHodge.Bcris p))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
