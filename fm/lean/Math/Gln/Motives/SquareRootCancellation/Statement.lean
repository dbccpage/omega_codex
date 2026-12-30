import Mathlib

noncomputable section
namespace Motives.Statement
open NumberField Filter

abbrev AbsoluteGaloisGroupOfRationals := Gal(AlgebraicClosure ℚ/ℚ)

def IsFrobenius (p : ℕ) (σ : AbsoluteGaloisGroupOfRationals) : Prop :=
  ∃ P : Ideal (𝓞 (AlgebraicClosure ℚ)), P.IsPrime ∧ ↑p ∈ P ∧ ∀ x, σ • x - x ^ p ∈ P

def IsInertia (p : ℕ) (σ : AbsoluteGaloisGroupOfRationals) : Prop :=
  ∃ P : Ideal (𝓞 (AlgebraicClosure ℚ)), P.IsPrime ∧ ↑p ∈ P ∧ ∀ x, σ • x - x ∈ P

def χ (σ : AbsoluteGaloisGroupOfRationals) : ℚ_[2] := (cyclotomicCharacter (AlgebraicClosure ℚ) 2 σ.toRingEquiv : ℤ_[2])

variable {V : Type} [AddCommGroup V] [Module ℚ_[2] V]

structure IsGaloisRep (ρ : Representation ℚ_[2] AbsoluteGaloisGroupOfRationals V) : Prop where
  continuous (v : V) (l : V →ₗ[ℚ_[2]] ℚ_[2]) : Continuous fun σ => l (ρ σ v)
  unramified : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsInertia p σ → ρ σ = 1

def cyclotomicPart (ρ : Representation ℚ_[2] AbsoluteGaloisGroupOfRationals V) (k : ℕ) : Submodule ℚ_[2] V :=
  ⨅ σ, Module.End.eigenspace (ρ σ) (χ σ ^ k)

structure SmallValues (f : AbsoluteGaloisGroupOfRationals → ℚ_[2]) (a : ℕ → ℤ) (θ : ℝ) : Prop where
  nonneg : 0 ≤ θ
  eq : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ → f σ = a p
  bound : ∃ C : ℝ, ∀ p : ℕ, p.Prime → |(a p : ℝ)| ≤ C * (p : ℝ) ^ θ

def Cancels (a : ℕ → ℤ) (θ γ : ℝ) : Prop :=
  ∃ C : ℕ,
    (fun x : ℝ => (∑ p ∈ Nat.primesLE ⌊x⌋₊, a p * Real.log p) - γ * x ^ (⌊θ⌋₊ + 1) / (⌊θ⌋₊ + 1))
      =O[atTop] fun x : ℝ => x ^ (θ + 1 / 2) * Real.log x ^ C

def TraceSquareRootCancellation : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ_[2] V] [FiniteDimensional ℚ_[2] V]
    (ρ : Representation ℚ_[2] AbsoluteGaloisGroupOfRationals V) (a : ℕ → ℤ) (θ : ℝ),
    IsGaloisRep ρ → SmallValues (fun σ => LinearMap.trace ℚ_[2] V (ρ σ)) a θ →
    ∃ m : ℕ, Cancels a θ m ∧
      (ρ.IsSemisimpleRepresentation → m = Module.finrank ℚ_[2] (cyclotomicPart ρ ⌊θ⌋₊))

def ClassFunctionSquareRootCancellation : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ_[2] V] [FiniteDimensional ℚ_[2] V]
    (ρ : Representation ℚ_[2] AbsoluteGaloisGroupOfRationals V) (f : Module.End ℚ_[2] V →ₗ[ℚ_[2]] ℚ_[2])
    (e : Module.End ℚ_[2] V) (a : ℕ → ℤ) (θ : ℝ),
    IsGaloisRep ρ → ρ.IsSemisimpleRepresentation →
    (∀ σ τ, f (ρ (σ * τ)) = f (ρ (τ * σ))) → SmallValues (fun σ => f (ρ σ)) a θ →
    LinearMap.IsProj (cyclotomicPart ρ ⌊θ⌋₊) e → (∀ σ, e * ρ σ = ρ σ * e) →
    ∃ γ : ℚ, f e = γ ∧ Cancels a θ γ

def RootCountSquareRootError : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → Irreducible f → ∃ C : ℕ,
    (fun x : ℝ =>
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, Nat.card {z : ZMod p // Polynomial.aeval z f = 0} * Real.log p) - x)
      =O[atTop] fun x : ℝ => √x * Real.log x ^ C

def shortWeierstrassTrace (A B : ℤ) (p : ℕ) : ℤ := p - Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + A * P.1 + B}

def EllipticMomentsCancellation : Prop :=
  ∀ (n : ℕ) (A B : Fin n → ℤ), (∀ i, 4 * A i ^ 3 + 27 * B i ^ 2 ≠ 0) →
    ∃ m : ℕ, Cancels (fun p => ∏ i, shortWeierstrassTrace (A i) (B i) p) (n / 2) m

end Motives.Statement
