import Gln.Reciprocity.FontaineMazur.Character.Trace.Defs
import Gln.Reciprocity.FontaineMazur.Primes.AbsoluteFrobenius

noncomputable section

open NumberField Filter Topology

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [Fact ℓ.Prime]

variable (Ω) in
def inertiaOutside (bad : Finset ℕ) : Subgroup Gal(Ω/ℚ) :=
  (Subgroup.closure {σ | ∃ p ∉ bad, p.Prime ∧ ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ (p : 𝓞 Ω) ∈ 𝔓 ∧
    σ ∈ 𝔓.inertia Gal(Ω/ℚ)}).topologicalClosure

structure IsGoodFrobenius (bad : Finset ℕ) (p : ℕ) (φ : Gal(Ω/ℚ)) : Prop where
  prime : p.Prime
  good : p ∉ bad
  isFrobenius : Primes.IsFrobenius p φ

structure IsPure (q : ℕ) (α : PadicAlgCl ℓ) : Prop where
  isIntegral : IsIntegral ℤ α
  norm_sq : ∀ σ : PadicAlgCl ℓ →+* ℂ, ‖σ α‖ ^ 2 = q

structure IsPureTrace (bad : Finset ℕ) (H : Subgroup Gal(Ω/ℚ)) (w : ℕ)
    (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) : Prop where
  ell_mem : ℓ ∈ bad
  isOpen : IsOpen (H : Set Gal(Ω/ℚ))
  inertia_le : inertiaOutside Ω bad ≤ H
  isTrace : IsTrace H τ
  continuous : Continuous τ
  unramified : ∀ σ ∈ inertiaOutside Ω bad, ∀ g, τ (g * σ) = τ g
  pure : ∀ {p φ}, IsGoodFrobenius bad p φ → ∀ i : ℕ, φ ^ i ∈ H →
    ∀ α ∈ eigenvalues τ (φ ^ i), IsPure (p ^ (i * w)) α

structure IsArithmetic (bad : Finset ℕ) (H : Subgroup Gal(Ω/ℚ)) (w : ℕ)
    (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) : Prop extends IsPureTrace bad H w τ where
  rational : ∃ E : IntermediateField ℚ (PadicAlgCl ℓ), FiniteDimensional ℚ E ∧
    ∀ {p φ}, IsGoodFrobenius bad p φ → ∀ i : ℕ, τ (φ ^ i) ∈ E

def HasMean (a : ℕ → ℂ) (m : ℂ) : Prop :=
  ∀ D : ℝ → ℝ, Continuous D → HasCompactSupport D →
    Tendsto (fun x => ∑' p : ℕ, if p.Prime then (Real.log p / p * D (x - Real.log p)) • a p else 0)
      atTop (𝓝 ((∫ u, D u) • m))

def eulerProduct (b : ℕ → ℕ → ℂ) (s : ℂ) : ℂ :=
  Complex.exp (∑' (p : Nat.Primes) (j : ℕ), b p (j + 1) * ((p : ℕ) : ℂ) ^ (-((j + 1) * s)) / (j + 1))

def Continues (b : ℕ → ℕ → ℂ) (m : ℕ) : Prop :=
  ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ {s | 0 < s.re} ∧ (∀ s, 0 < s.re → Λ s = 0 → s.re = 1 / 2) ∧
    ∀ s, 1 < s.re → Λ s = (s - 1) ^ m * eulerProduct b s

structure IsPowerSums (σ : PadicAlgCl ℓ →+* ℂ) (bad : Finset ℕ) (H : Subgroup Gal(Ω/ℚ)) (w : ℕ)
    (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (b : ℕ → ℕ → ℂ) : Prop where
  bounded : ∃ C, ∀ p, p.Prime → ∀ j > 0, ‖b p j‖ ≤ C
  eq : ∀ {p φ}, IsGoodFrobenius bad p φ → ∀ j > 0, b p j = σ (ind H τ (φ ^ j)) / (√p : ℝ) ^ (j * w)

end FontaineMazurTheory.Character
