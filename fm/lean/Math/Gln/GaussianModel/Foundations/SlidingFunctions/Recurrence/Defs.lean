import Gln.GaussianModel.Foundations.SlidingFunctions.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Polynomial Matrix
open Integers (placesOver)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (M : Coefs ℓ)

structure Coefs.RecurrenceHypothesis (r : ℕ) (β : ℝ) (Q : ℕ → ℤ[X]) : Prop extends M.Pure r β Q where
  pos : 0 < r
  integral : M.Integral
  trace {p σ} (k : ℕ) : M.Good p → IsFrobenius p σ → ∃ a : ℤ, M.form 0 (σ ^ k) ⬝ᵥ M.f = a ∧ (((Q p).aroots ℂ).map (· ^ k)).sum = a
  near (E : IntermediateField ℚ Qbar) : FiniteDimensional ℚ E → ∀ ε > 0, ∀ ι > 0, ∃ c > 0, ∀ᶠ ξ in atTop,
    c ≤ ∑ᶠ p ∈ {p : ℕ | M.Good p ∧ log p ∈ Ioo ξ (ξ + ι) ∧ (∀ σ, IsFrobenius p σ → σ ∈ E.fixingSubgroup) ∧
      ∀ z ∈ (Q p).aroots ℂ, dist (z / (((p : ℝ) ^ β : ℝ) : ℂ)) 1 < ε}, log p / p

def Frobenius.RecurrenceConclusion (T : Frobenius D Z) (r : ℕ) (β : ℝ) : Prop := ∀ ε > (0 : ℝ), ∃ g : ℝ → Z, Continuous g ∧ (∀ s t, g (s + t) = g s * g t) ∧
  (∀ ξ, Z.pos (g ξ) = ξ) ∧ ∃ δ > 0, ∀ᶠ p : Nat.Primes in cofinite, (∀ᵐ v ∂placesOver D p, dist (T.θ (p, v)) (g (log p)) < δ) →
    ∀ σ, IsFrobenius p σ → (r - ε) * (p : ℝ) ^ β ≤ M.int M.f 0 σ

end GaussianFoundations.SlidingFunctions
