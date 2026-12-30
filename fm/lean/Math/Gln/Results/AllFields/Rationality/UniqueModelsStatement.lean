import Gln.Results.AllFields.Rationality.Statement

set_option autoImplicit false

open NumberField Filter

noncomputable section
namespace SectionsAndComplements.Close.RationalityOfParameters
open AutomorphicComparison (Rp GLv)
open AutomorphicTensorProduct (Isob Pl satI)

def HasUniqueModels {H : Type} [Group H] (ρ : Rp H) : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) (I I' : Type) (b : Module.Basis I ℂ ρ.Y) (b' : Module.Basis I' ℂ ρ.Y),
    (∀ g i j, b.repr (ρ.π g (b i)) j ∈ E) → (∀ g i j, b'.repr (ρ.π g (b' i)) j ∈ E) →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, (∀ j, b'.repr y j ∈ E) ↔ ∀ j, b.repr (c • y) j ∈ E

def UniqueModels : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (n : ℕ),
  (∀ (v : Pl F) (σ : Rp (GLv (Fin n) v)), σ.Good → HasUniqueModels σ) ∧ ∀ ρ : Rp (AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom (K := F) ∅ n), ρ.Good → HasUniqueModels ρ

def ConverseTraces : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (A : Isob F), MainClauses.ArithmeticGeometry.IsLAlgebraic A ↔
  ∃ (E : IntermediateField ℚ ℂ) (m b : ℕ), FiniteDimensional ℚ E ∧
    (∀ᶠ v : Pl F in cofinite, (satI A v).sum ∈ E ∧ IsIntegral ℤ ((Ideal.absNorm v.asIdeal : ℂ) ^ m * (satI A v).sum) ∧
      ∀ γ : ℂ ≃+* ℂ, ‖γ (satI A v).sum‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ b) ∧
    ∀ j : E →+* PadicAlgCl ℓ, ∃ σ : PadicAlgCl ℓ ≃+* ℂ, (∀ a, σ (j a) = a) ∧ HasGaloisRepresentation A σ

def UniqueModelsAndConverse : Prop := UniqueModels ∧ ConverseTraces

end SectionsAndComplements.Close.RationalityOfParameters
