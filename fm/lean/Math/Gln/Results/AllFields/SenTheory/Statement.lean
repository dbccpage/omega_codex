import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.Statement
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.NumberFieldStatement

set_option autoImplicit false

open NumberField

namespace SectionsAndComplements.Close.SenTheory
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Ring

section
variable {F : Type} [Field F] {ℓ n : ℕ} [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ))
def FinitelyRamified : Prop := {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
  ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite
def FiniteInertia : Prop := ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → (ℓ : 𝓞 (AlgebraicClosure F)) ∈ 𝔓 →
  (ρ '' 𝔓.inertia Gal(AlgebraicClosure F/F)).Finite
end

def Local : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (K : PadicHodge.PadicCoeffField p) (r : PadicHodge.Γ p → GL (Fin n) (PadicHodge.Qp p)), IsRep K r →
  [(r '' {g | g ∈ K.fixingSubgroup ∧ HasDegree g 0 0}).Finite,
    ∀ τ, PadicHodge.HasHT K.fixingSubgroup r τ (Multiset.replicate n 0),
    IsDeRham K r ∧ ∀ τ a, gradedPieceDim (deRhamEmbeddingPart K r τ) a = (Multiset.replicate n 0).count a].TFAE

def EveryField : Prop := ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), Continuous ρ →
  Nonempty (AlgebraicClosure F →+* PadicAlgCl ℓ) ∧ (∀ e, ∃ K r, IsLocal ρ e K r) ∧
  [FiniteInertia ρ,
    ∀ e, FontaineMazurTheory.HasSignedWeights ρ e (Multiset.replicate n 0),
    ∀ e K r, IsLocal ρ e K r → ∀ τ, PadicHodge.HasHT K.fixingSubgroup r τ (Multiset.replicate n 0),
    FontaineMazurTheory.IsDeRham ρ ∧ ∀ e K r, IsLocal ρ e K r → ∀ a, gradedPieceDim (deRhamEmbeddingPart K r 1) a = (Multiset.replicate n 0).count a].TFAE ∧
  ((Set.range ρ).Finite ↔ FinitelyRamified ρ ∧ ∀ e, FontaineMazurTheory.HasSignedWeights ρ e (Multiset.replicate n 0)) ∧
  ((Set.range ρ).Finite → IsSemisimple ρ)

def ContinuousRepresentationEquivalences : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ n : ℕ) [Fact ℓ.Prime],
  Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) ∧ Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ Nonempty (CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) ∧
  ∀ (i : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (τ : FunctorialOperations.Rep k ℓ n), Continuous τ →
    [∃ A, FunctorialOperations.Corresponds i σ τ A ∧ AutomorphicTensorProduct.Unit A ∧ Artin.IsArtinType A,
      ∃ ρ A, τ = Formal.adicRepOfComplex ρ σ ∧ Formal.Corresponds ρ A,
      (Set.range τ).Finite,
      FinitelyRamified τ ∧ ∀ e, FunctorialOperations.Weights i τ e (Multiset.replicate n 0)].TFAE

def Result : Prop := Local ∧ SenTheory.EveryField ∧ ContinuousRepresentationEquivalences

end SectionsAndComplements.Close.SenTheory
