import Mathlib

namespace GaussianFoundations.Statement
open Polynomial NumberField

def EllipticPower : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ m : ℕ, 0 < m ∧ ∃ f : ℂ → ℂ, MeromorphicOn f {s | 1 / 2 < s.re} ∧
  (∀ s : ℂ, 3 / 2 < s.re → f s = E.LSeries s ^ m) ∧ ∀ s : ℂ, 1 / 2 < s.re → s.re ≠ 1 → s ≠ 3 / 2 → AnalyticAt ℂ f s ∧ f s ≠ 0

def EllipticZeros : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (g : ℂ → ℂ), Differentiable ℂ g →
  (∀ s : ℂ, 3 / 2 < s.re → g s = E.LSeries s) → ∀ s : ℂ, 1 / 2 < s.re → s.re < 3 / 2 → g s = 0 → s.re = 1

def GaloisPower : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin r) ℚ_[ℓ]) (β : ℝ) (χ : ℕ → ℤ[X]) (bad : Finset ℕ),
  Continuous ρ → (∀ p : ℕ, p.Prime → p ∉ bad → (∀ z : ℂ, aeval z (χ p) = 0 → ‖z‖ = (p : ℝ) ^ β) ∧
    ∀ 𝔭 : Ideal (𝓞 (AlgebraicClosure ℚ)), 𝔭.IsPrime → 𝔭.under ℤ = Ideal.span {(p : ℤ)} →
      (∀ σ ∈ 𝔭.inertia Gal(AlgebraicClosure ℚ/ℚ), ρ σ = 1) ∧
        ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), IsArithFrobAt ℤ σ 𝔭 → (ρ σ).1.charpoly = (χ p).map (Int.castRingHom _)) →
  ∃ m : ℕ, 0 < m ∧ ∃ f : ℂ → ℂ, MeromorphicOn f {s | β < s.re} ∧
    (∀ s : ℂ, β + 1 < s.re → HasProd (fun p : Nat.Primes => (aeval ((p : ℂ) ^ (-s)) (if p.1 ∈ bad then 1 else (χ p).reverse))⁻¹ ^ m) (f s)) ∧
    ∀ s : ℂ, β < s.re → s.re ≠ β + 1 / 2 → s ≠ β + 1 → AnalyticAt ℂ f s ∧ f s ≠ 0

end GaussianFoundations.Statement
