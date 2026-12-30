import Gln.GaussianModel.Foundations.Statement.Representations

namespace QuaternionForms.Cone
open Complex Filter GaussianFoundations.SlidingFunctions

structure WeightTwo (a : ℕ → ℂ) (N : ℕ) : Prop where
  pos : 0 < N
  completed : ∃ (Λ : ℂ → ℂ) (ε B : ℂ) (c : ℝ), Differentiable ℂ Λ ∧ (∀ s, Λ s = ε * Λ (2 - s)) ∧ ∀ s : ℂ, c < s.re →
    HasProd (fun q : Nat.Primes => (1 - a q * (q : ℂ) ^ (-s) + if q.1 ∣ N then 0 else (q : ℂ) ^ (1 - 2 * s))⁻¹) (Λ s / (exp (B * s) * Gamma s))

def HasSteinberg (p : ℕ) : Prop := ∃ (a : ℕ → ℂ) (N : ℕ), WeightTwo a N ∧ p ∣ N ∧ ‖a p‖ = 1 ∧ (∃ᶠ q : ℕ in atTop, q.Prime ∧ ‖a q‖ < q - 1) ∧
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (S : System ⊥ ℓ) (ι : ℚ_[ℓ] →+* ℂ) (U : Motive S ι),
    ∀ᶠ 𝔮 in cofinite, ∀ σ, IsFrobAt 𝔮 σ → ∀ z ∈ (U.ρ σ).charpoly.roots, z ^ 2 - a (normOf 𝔮) * z + normOf 𝔮 = 0

end QuaternionForms.Cone
