import Gln.Motives.Weights.Statement
import Gln.Motives.AbelianVarieties.ArithmeticSquare.Galois.CharacterCoefficient

noncomputable section
namespace Weights
open Weights.Statement

variable (ℓ : ℕ) [Fact ℓ.Prime]

def cyc : AbsoluteGaloisGroupOfRationals →* ℤ_[ℓ] :=
  (Units.coeHom _).comp ((cyclotomicCharacter (AlgebraicClosure ℚ) ℓ).comp
    (MulSemiringAction.toRingAut AbsoluteGaloisGroupOfRationals (AlgebraicClosure ℚ)))

theorem coe_cyc (σ : AbsoluteGaloisGroupOfRationals) : (cyc ℓ σ : ℚ_[ℓ]) = χ ℓ σ := rfl

def cycPow (k : ℕ) : AbsoluteGaloisGroupOfRationals →* ℚ_[ℓ] := (PadicInt.Coe.ringHom (p := ℓ)).toMonoidHom.comp (cyc ℓ ^ k)

theorem cycPow_apply (k : ℕ) (σ : AbsoluteGaloisGroupOfRationals) : cycPow ℓ k σ = χ ℓ σ ^ k := rfl

def ClassFunctionTheorem : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] AbsoluteGaloisGroupOfRationals V) (f : Module.End ℚ_[ℓ] V →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (a : ℕ → ℤ) (θ : ℝ) (γ : ℚ_[ℓ]),
    IsGaloisRep ρ → (∀ σ τ, f (ρ (σ * τ)) = f (ρ (τ * σ))) → SmallValues (fun σ => f (ρ σ)) a θ →
    Motives.Galois.Coeff (cycPow ℓ ⌊θ⌋₊) (fun σ => f (ρ σ)) γ → ∃ r : ℚ, γ = r ∧ Cancels a θ r

end Weights
