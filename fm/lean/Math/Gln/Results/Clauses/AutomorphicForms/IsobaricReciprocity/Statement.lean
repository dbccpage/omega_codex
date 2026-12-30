import Gln.Results.Clauses.GaloisRepresentations.IsobaricSums.Defs

set_option autoImplicit false

open NumberField

namespace MainClauses.ArithmeticGeometry

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) in
structure IsobaricReciprocityFor : Prop where
  components : ∀ π : AutomorphicTensorProduct.CF F, (∀ v, π.f.IsLoc v (π.f.loc v)) ∧ (∀ v, AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) π.f.1 (π.f.parR v)) ∧ ∀ v, AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) π.f.1 (π.f.parC v)
  galois : ∀ A : AutomorphicTensorProduct.Isob F, IsLAlgebraic A →
    ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin (AutomorphicTensorProduct.rank A)) (PadicAlgCl ℓ), IsGeometric ρ ∧ IsSemisimple ρ ∧ Matches σ ρ A
  automorphic : ∀ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsGeometric ρ → IsSemisimple ρ →
    ∃ A, IsLAlgebraic A ∧ Matches σ ρ A
  form_unique : ∀ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) A A₁, Matches σ ρ A → Matches σ ρ A₁ → A = A₁
  rank : ∀ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) A, Matches σ ρ A → AutomorphicTensorProduct.rank A = r
  representation_unique : ∀ (r : ℕ) (ρ ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) A, Continuous ρ → IsSemisimple ρ →
    Continuous ρ₁ → IsSemisimple ρ₁ → Matches σ ρ A → (Matches σ ρ₁ A ↔ ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic ρ ρ₁)
  compatible : ∀ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) A, IsGeometric ρ → IsSemisimple ρ → Matches σ ρ A →
    IsLAlgebraic A ∧ (IsIrreducible ρ ↔ A.card = 1) ∧ ∃ wt, IsExact σ (ρ.comp i.autCongr.toMonoidHom) A wt
  frobenius : ∀ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsGeometric ρ → IsSemisimple ρ →
    ∀ v V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V → V.IsFrobeniusSemisimple

def IsobaricReciprocity : Prop :=
  AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ),
    IsobaricReciprocityFor i σ

def IsobaricIndependence : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ ℓ₁ : ℕ) [Fact ℓ.Prime] [Fact ℓ₁.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
    (σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁)) (A : AutomorphicTensorProduct.Isob F),
    IsGeometric ρ → IsSemisimple ρ → IsGeometric ρ₁ → IsSemisimple ρ₁ → Matches σ ρ A → Matches σ₁ ρ₁ A →
    ∀ v V V₁, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V → ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ₁.comp i.autCongr.toMonoidHom) v V₁ →
      (V.map σ.toRingHom).Iso (V₁.map σ₁.toRingHom)

end MainClauses.ArithmeticGeometry
