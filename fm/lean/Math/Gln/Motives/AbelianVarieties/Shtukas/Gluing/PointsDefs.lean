import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.AlgebraicPrimes
import Gln.Motives.AbelianVarieties.Shtukas.Fibre.Index

noncomputable section
namespace ShtukaTheory.Gluing
open Filter

variable {m : ℕ}

def Close (v : AlgebraicPrime) (Δ : ℝ) (x y : Fin m → Qbar) : Prop :=
  ∀ k, v.abs (x k) ≤ 1 ∧ v.abs (y k) ≤ 1 ∧ v.abs (x k - y k) ≤ Real.exp (-Δ)

def height (x : Fin m → Qbar) : ℝ := 1 + ∑ k, NumberField.absLogHeight₁ (x k)

def zeros (J : Ideal (MvPolynomial (Fin m) ℚ)) : Set (Fin m → Qbar) := {x | ∀ f ∈ J, MvPolynomial.aeval x f = 0}

structure Passage (X : Set (Fin m → Qbar)) (p₀ : ℕ) (P : Finset ℕ) (y : ℕ → Fin m → ℤ) (ν G : ℝ) where
  Q : Finset ℕ
  subset : Q ⊆ P
  nonempty : Q.Nonempty
  Z : Finset (Fin m → Qbar)
  Z₀ : Finset (Fin m → Qbar)
  mem : ∀ z ∈ Z, z ∈ X
  mem₀ : ∀ z ∈ Z₀, z ∈ X
  stable (σ : GalQ) : ∀ z ∈ Z, σ ∘ z ∈ Z
  stable₀ (σ : GalQ) : ∀ z ∈ Z₀, σ ∘ z ∈ Z₀
  gain : G * ∑ z ∈ Z, height z ≤ Q.card
  small : ∑ z ∈ Z₀, height z ≤ ν
  near (v : AlgebraicPrime) : v.p ∈ Q → ∃ z ∈ Z, Close v ν⁻¹ (fun k => y v.p k) z
  α : ℕ
  prime : α.Prime
  le : p₀ ≤ α
  deep (v : AlgebraicPrime) : v.p = α → ∀ z ∈ Z, ∃ z₀ ∈ Z₀, Close v G z z₀
  S : Finset ℕ
  sum_log : ∑ p ∈ S, Real.log p ≤ ν
  good (v : AlgebraicPrime) : v.p.Prime → v.p ∉ S → ∀ z ∈ Z₀, (∀ k, v.abs (z k) ≤ 1) ∧ ∀ σ, v.IsInertia σ → σ ∘ z = z

structure ManyPrimes (I : Index) (P : I → Finset ℕ) : Prop where
  prime (i) : ∀ p ∈ P i, p.Prime
  le : ∃ C : ℝ, ∀ᶠ i in I.𝒰, ∀ p ∈ P i, (p : ℝ) ≤ Real.exp (C * I.U i)
  many : ∃ ε > 0, ∀ᶠ i in I.𝒰, Real.exp (ε * I.U i) ≤ (P i).card

class PointsThroughPrimes : Prop where
  out {m : ℕ} (J : Ideal (MvPolynomial (Fin m) ℚ)) (p₀ : ℕ) {I : Index} {P : I → Finset ℕ} (y : I → ℕ → Fin m → ℤ) :
    ManyPrimes I P → (∀ᶠ i in I.𝒰, ∀ p ∈ P i, ∃ v : AlgebraicPrime, v.p = p ∧ ∃ x ∈ zeros J, ∀ k, v.abs (x k - y i p k) < 1) →
    ∃ ε > 0, ∃ ν, I.Negligible ν ∧ (∀ i, 1 ≤ ν i) ∧
      ∀ᶠ i in I.𝒰, Nonempty (Passage (zeros J) p₀ (P i) (y i) (ν i) (Real.exp (ε * I.U i)))

end ShtukaTheory.Gluing
