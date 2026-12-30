import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

def IsCohomology {ℓ r : ℕ} [Fact ℓ.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (i : ℕ)
    (ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  ∃ b : Module.Basis (Fin r) ℚ_[ℓ] ((EtaleCohomologyTheory.W ℓ).H (bc f (algebraMap K Ω)) i), ∀ g : Gal(Ω/K), (ρ g).val =
    (LinearMap.toMatrix b b ((EtaleCohomologyTheory.W ℓ).pull (galMap f (algebraMap K Ω) (g : Ω →+* Ω)) i)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))

def DelignePurity : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ → HasWeight ρ i

def LocalConstancy : Prop :=
  ∀ (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime], ℓ ≠ p → ∀ (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∀ (i : ℕ) (ε : CharactersWithLocalConditions.Qb →+* PadicAlgCl p),
    ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (X₀ : Scheme.{0}) (f₀ : X₀ ⟶ Spec (.of k)), (∀ x ∈ k, ε x ∈ F) ∧ IsVariety d f₀ ∧
      ∃ c : (EtaleCohomologyTheory.W ℓ).H (bc f (algebraMap F (PadicAlgCl p))) i ≃ₗ[ℚ_[ℓ]] (EtaleCohomologyTheory.W ℓ).H (bc f₀ (algebraMap k CharactersWithLocalConditions.Qb)) i,
        ∀ (g : Gal(PadicAlgCl p/F)) (σ : Gal(CharactersWithLocalConditions.Qb/k)), (∀ x, ε (σ x) = g (ε x)) →
          (EtaleCohomologyTheory.W ℓ).pull (galMap f₀ (algebraMap k CharactersWithLocalConditions.Qb) (σ : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)) i =
            c.conj ((EtaleCohomologyTheory.W ℓ).pull (galMap f (algebraMap F (PadicAlgCl p)) (g : PadicAlgCl p →+* PadicAlgCl p)) i)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
