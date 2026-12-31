import Gln.GaussianModel.Foundations.SlidingFunctions.Defs
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Polynomial

class IntegerFacts : Prop where
  traces : IntegerTraces
  charpoly_pow {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {p j σ} : S.Good p → IsFrobMod p σ →
    ∀ h : σ ^ j ∈ k.fixingSubgroup, ∃ Q : ℤ[X], (S.ρ ⟨_, h⟩).charpoly = Q.map (Int.castRingHom _) ∧
      ∀ β, SmallTraces S.ρ β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ ((p : ℝ) ^ β) ^ (j : ℕ)
  f_pow {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {p σ} : S.Good p → IsFrobMod p σ →
    ∀ j : ℕ, ∃ a : ℤ, S.f (σ ^ j) = a ∧ ∀ β, SmallTraces S.ρ β → |(a : ℝ)| ≤ S.r * ((p : ℝ) ^ β) ^ j
  induced {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {p σ} {I n : Type} [Fintype I] [Fintype n]
    [DecidableEq n] (g : I → GalQ) {A : Matrix n n ℚ_[ℓ]} : S.Good p → IsFrobMod p σ → (∀ j : ℕ, (A ^ j).trace = ∑ i, S.f (g i * σ ^ j * (g i)⁻¹)) →
      ∃ Q : ℤ[X], A.charpoly = Q.map (Int.castRingHom _) ∧ ∀ β, SmallTraces S.ρ β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ (p : ℝ) ^ β
  integral_of {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {M : Coefs ℓ} :
    M.IsModuleOfSystem S → M.IsIntegral M.f → M.Integral
  integral {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {M : Coefs ℓ} : M.IsModuleOfSystem S → M.t = 0 → M.Integral

end GaussianFoundations.SlidingFunctions
