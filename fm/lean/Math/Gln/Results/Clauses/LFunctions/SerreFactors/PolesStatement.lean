import Gln.Results.Clauses.LFunctions.SerreFactors.Statement
import Gln.Results.Clauses.LFunctions.Poles.Statement

set_option autoImplicit false

open NumberField

namespace MainClauses.ArithmeticGeometry

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime]

def IsTateMultiplicity (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ) (m : ℕ) : Prop :=
  (Odd w → m = 0) ∧ ∀ j : ℤ, w = 2 * j → Occurs ρ (tateCharacter F ℓ j) m

def HasSerreLFunctionWithPoles (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ) (m : ℕ) : Prop :=
  (∃! D, IsSerreFactors σ R D w) ∧ ∀ D, IsSerreFactors σ R D w → ∃ C η Λ, IsCompleted D w (Multiset.replicate m 0) C η Λ

def SerrePolesOfExact : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (A : AutomorphicTensorProduct.Isob F) (w : ℤ), IsExact σ R A (fun _ => w) →
    Continuous ρ → IsLAlgebraic A → Matches σ ρ A → ∃ m, IsTateMultiplicity ρ w m ∧ HasSerreLFunctionWithPoles σ R w m

def SerrePoles : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), 0 < r → ReciprocityAllWeights.GaloisAwayFromEll.IsIrreducibleGeometric ρ →
    ∃ w m, HasSerreLFunctionWithPoles σ (ρ.comp i.autCongr.toMonoidHom) w m ∧ m ≤ 1 ∧
      (m = 1 ↔ ∃ j : ℤ, w = 2 * j ∧ ∀ g, (ρ g).val = tateCharacter F ℓ j g • 1)

end MainClauses.ArithmeticGeometry
