import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.VariableElimination
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.VariableInduction

noncomputable section

open Function

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p


theorem exists_restrict {Q : Type} [Field Q] [IsAlgClosed Q] [CharZero Q] [Algebra.IsAlgebraic ℚ Q] (ε : Q →+* 𝕂) (g : Gal(𝕂/ℚ_[p])) :
    ∃ σ : Q ≃+* Q, ∀ x, ε (σ x) = g (ε x) :=
  Induction.exists_restrict ε g

theorem Family.exists_algebraic {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A] (𝓕 : Family ℓ A)
    (ne : ℓ ≠ p) {Q : Type} [Field Q] [IsAlgClosed Q] [CharZero Q] [Algebra.IsAlgebraic ℚ Q] (ε : Q →+* 𝕂) (a : A →+* 𝕂) :
    ∃ (b : A →+* Q) (e : 𝓕.T a ≃ₗ[ℤ_[ℓ]] 𝓕.T b), ∀ (g : Gal(𝕂/ℚ_[p])) (σ : Q →+* Q), (∀ x, ε (σ x) = g (ε x)) →
      𝓕.Matches e (g : 𝕂 →+* 𝕂) σ :=
  Induction.exists_algebraic 𝓕 (fun _ _ _ _ _ _ _ _ ι _ _ h _ c => 𝓕.exists_step ne ι h c) ε a

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
