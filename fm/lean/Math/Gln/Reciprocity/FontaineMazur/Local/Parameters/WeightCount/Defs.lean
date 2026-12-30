import Gln.Reciprocity.FontaineMazur.Local.Parameters.HaarMean

noncomputable section

open Filter Topology MeasureTheory
open scoped ComplexConjugate Classical

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p}

def special (p i j : ℕ) : ℂ := (∑ m ∈ .range (i + 1), ((p : ℂ) ^ j) ^ m) / (√p : ℝ) ^ (j * i)

structure IsWeilFunction (t : ℕ → 𝔓.group → ℂ) : Prop where
  smooth : ∀ᶠ ι in 𝓝 1, HasDegree 0 ι → ∀ j φ, 0 < j → HasDegree j φ → t j (φ * ι) = t j φ
  comm : ∀ {i j φ ψ}, 0 < i + j → HasDegree i φ → HasDegree j ψ → t (i + j) (φ * ψ) = t (i + j) (ψ * φ)

structure HasEigenvalues (t : ℕ → 𝔓.group → ℂ) (n j : ℕ) (φ : 𝔓.group) (E : Multiset ℂ) : Prop where
  card_eq : E.card = n
  pow_eq : ∀ m > 0, t (j * m) (φ ^ m) = (E.map (· ^ m)).sum

structure IsTemperedCharacter (t : ℕ → 𝔓.group → ℂ) (n : ℕ) : Prop extends IsWeilFunction t where
  eigenvalues : ∀ {j φ}, 0 < j → HasDegree j φ → ∃ E, HasEigenvalues t n j φ E ∧
    E.map (fun β => (conj β)⁻¹) = E ∧ ∀ β ∈ E, ∃ k : ℤ, ‖β‖ = (√(p : ℕ) ^ j) ^ k

def Parameter.Dominates [IsGalois ℚ Ω] {𝔔 : ∀ p, PrimeAbove Ω p} (R : Parameter 𝔔) (p) (t : ℕ → (𝔔 p).group → ℂ) : Prop :=
  ∃ M : Multiset ℂ, (∀ j > 0, ∫ φ, t j φ ∂(𝔔 p).measure j = (M.map (· ^ j)).sum) ∧
    ∀ ω : ℂ, ‖ω‖ = 1 → M.count ω ≤ M.count (ω / (p : ℕ)) + (R.roots p).count ω

end FontaineMazurTheory.Local.Parameters
