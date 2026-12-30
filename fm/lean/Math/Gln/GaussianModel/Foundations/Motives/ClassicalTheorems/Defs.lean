import Gln.GaussianModel.Foundations.Motives.Defs

namespace GaussianFoundations.Motives
open Filter Topology Set Galois Integers

class PrimeWeights : Prop where
  out : ∃ C > 0, ∀ (a b : ℝ) (s : Finset Nat.Primes), a ≤ b → (∀ p : Nat.Primes, Real.log p ∈ Ioo a b → p ∈ s) →
    (∀ p ∈ s, Real.log p ∈ Icc a b) → |∑ p ∈ s, Real.log p / p - (b - a)| ≤ C * Real.exp (-a / 4)

def NearSets (ε : ℝ) (A B : Set ℂ) : Prop := (∀ a ∈ A, ∃ b ∈ B, dist a b < ε) ∧ ∀ b ∈ B, ∃ a ∈ A, dist a b < ε

class AngleFacts : Prop where
  three_primes {ℓ r : ℕ} [Fact ℓ.Prime] (S : System ℓ r) {p : Fin 3 → ℕ} {ε : ℝ} : p.Injective → (∀ a, S.Good (p a)) → 0 < ε →
    ∃ K : ℕ, ∀ᶠ ξ : ℝ in atTop, ∃ k : Fin 3 → ℕ, k 1 ≤ K ∧ k 2 ≤ K ∧ |∑ a, k a * Real.log (p a) - ξ| < ε ∧
      ∀ a, ∀ z ∈ S.angles (p a), dist (z ^ k a) 1 < ε
  dirichlet {ℓ r : ℕ} [Fact ℓ.Prime] (S : System ℓ r) : ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ p, S.Good p → ∃ k : ℕ → ℕ,
    Tendsto (fun i => t i - k i * Real.log p) atTop (𝓝 0) ∧ ∀ z ∈ S.angles p, Tendsto (fun i => z ^ k i) atTop (𝓝 1)
  carries {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {θ : PrimePlace L → Z}
    {ℓ r n : ℕ} [Fact ℓ.Prime] (S : System ℓ r) (π : Z →ₜ* Matrix.unitaryGroup (Fin n) ℂ) : Measurable θ → (∀ x, Z.pos (θ x) = Real.log x.1) →
    (∀ ε > 0, ∀ m : Nat.Primes → ℕ, (∀ p, 1 ≤ m p) →
      HoldsForMostPlaces D fun x => NearSets ε (spectrum ℂ (π (θ x ^ m x.1)).1) ((· ^ m x.1) '' {z | z ∈ S.angles x.1})) → Carries D θ S π

end GaussianFoundations.Motives
