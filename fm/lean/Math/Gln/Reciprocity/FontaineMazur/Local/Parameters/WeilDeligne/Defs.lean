import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeightCount.Defs

noncomputable section

open Filter Topology Matrix

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p} {k n : Type} [Field k] [Fintype n] [DecidableEq n]

variable (𝔓 k n) in
structure WeilDeligne where
  act : ℕ → 𝔓.group → Matrix n n k
  act_mul : ∀ {i j φ ψ}, HasDegree i φ → HasDegree j ψ → act (i + j) (φ * ψ) = act i φ * act j ψ
  N : Matrix n n k
  shifts : ∀ {j φ}, 0 < j → HasDegree j φ → N * act j φ = ((p : ℕ) : k) ^ j • (act j φ * N)
  smooth : ∀ᶠ ι in 𝓝 1, HasDegree 0 ι → ∃ X, Commute X N ∧ act 0 ι = 1 + X * N

def normalise (σ : k →+* ℂ) (w : ℕ) (t : ℕ → 𝔓.group → k) (j : ℕ) (φ : 𝔓.group) : ℂ := σ (t j φ) / (√(p : ℕ) : ℝ) ^ (j * w)

namespace WeilDeligne

variable (W : WeilDeligne 𝔓 k n)

def trace (j : ℕ) (φ : 𝔓.group) : k := (W.act j φ).trace

def HasMultiplicity (α : k) (μ : ℕ) : Prop :=
  ∃ (m : ℕ) (x : Fin μ → n → k), LinearIndependent k x ∧ ∀ i, W.N *ᵥ x i = 0 ∧
    (∀ ι, HasDegree 0 ι → W.act 0 ι *ᵥ x i = x i) ∧ ∀ φ, HasDegree 1 φ → (W.act 1 φ - α • 1) ^ m *ᵥ x i = 0

end WeilDeligne

end FontaineMazurTheory.Local.Parameters
