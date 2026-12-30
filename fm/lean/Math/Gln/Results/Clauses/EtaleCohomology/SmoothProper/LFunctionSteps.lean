import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionStatement
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.EulerCharacteristicSteps
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DirectSummandSteps
import Gln.Results.Clauses.Motives.Projectors.PureFrobeniusSystem

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Proper

def IsPureGeometric {k : CharactersWithLocalConditions.Fld} [NumberField k] {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℕ) : Prop :=
  (∀ c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k, IsGeometric (ρ.comp c.autCongr.symm.toMonoidHom)) ∧ ∀ᶠ v in cofinite, ∀ g, Projector.IsFrobenius v g →
    ∀ α, (ρ g⁻¹).val.charpoly.IsRoot α → ∀ σ : PadicAlgCl ℓ ≃+* ℂ, ‖σ α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ w

def St_Motive : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsSmoothProper d f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
  (∃ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ) ∧
  ∀ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ → IsPureGeometric ρ i ∧ (2 * d < i → r = 0)

def St_Frobenius : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsSmoothProper d f → ∀ i : ℕ,
  ∃ P : HeightOneSpectrum (𝓞 k) → Polynomial ℤ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ r) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ →
    Projector.Has σ ρ fun v => (P v).map (algebraMap ℤ ℂ)

def St_System : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (w b : ℕ) (P : HeightOneSpectrum (𝓞 k) → Polynomial ℤ)
  (M : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)) → Prop), (∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ ρ, M ℓ ρ) →
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (ρ), M ℓ ρ → IsPureGeometric ρ w) → (∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ ρ), M ℓ ρ → Projector.Has σ ρ fun v => (P v).map (algebraMap ℤ ℂ)) →
  ∃ S A U D m, IsLFunction (b := b) S P w A U D m ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c σ ρ), M ℓ ρ → IsGaloisSide S P w A U D m c σ ρ

end MainClauses.ArithmeticGeometry.Proper
