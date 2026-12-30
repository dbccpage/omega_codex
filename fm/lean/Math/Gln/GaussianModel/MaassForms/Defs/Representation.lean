import Gln.GaussianModel.Foundations.Statement.FieldOfIntegers

namespace Maass
open GaussianFoundations GaussianFoundations.Integers Filter Topology

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow}

def FrobeniusObeys (N : Cover Θ Z) (Q : ℕ → Z → Prop) : Prop :=
  Tendsto (fun p : Nat.Primes => placesOver Θ.primes p {v | ¬∃ u ∈ N.act.periods v, Z.pos u = Real.log p ∧ Q p u}) cofinite (𝓝 0)

variable (Θ)

def HasAngles (a : ℕ → ℝ) : Prop := ∃ (Z : Flow) (N : Cover Θ Z) (d : ℕ) (ρ : Z →ₜ* Matrix (Fin d) (Fin d) ℝ),
  0 < d ∧ (∀ u, ρ u⁻¹ = (ρ u).transpose) ∧ FrobeniusObeys N fun p u => ρ u + ρ u⁻¹ = a p • 1

def HasRepresentation (a : ℕ → ℝ) : Prop := ∃ (Z : Flow) (N : Cover Θ Z) (τ : Z →ₜ* Matrix (Fin 2) (Fin 2) ℂ),
  Z.Lie ∧ (∀ u, τ u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧ (∀ t, τ (Z.real t) = 1) ∧ Submodule.span ℂ (Set.range τ) = ⊤ ∧
    FrobeniusObeys N fun p u => (τ u).trace = a p

end Maass
