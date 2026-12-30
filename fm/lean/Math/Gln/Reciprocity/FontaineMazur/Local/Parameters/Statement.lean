import Gln.Reciprocity.FontaineMazur.Local.Parameters.Defs

noncomputable section

open NumberField Filter Topology Matrix Polynomial

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ r : ℕ} [Fact ℓ.Prime] {𝔔 : ∀ p, PrimeAbove Ω p}
  (σ : PadicAlgCl ℓ →+* ℂ) (ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℕ)

structure IsIrreducibleArithmetic : Prop where
  continuous : Continuous ρ
  pos : 0 < r
  irreducible : ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤
  polynomials : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ),
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (𝔓 : PrimeAbove Ω p) (φ : 𝔓.group), (HasDegree 0 φ → ρ φ = 1) ∧
      (HasDegree 1 φ → ∃ f : E[X], (ρ φ).val.charpoly = f.map j ∧ (∀ n, IsIntegral ℤ (f.coeff n)) ∧
        ∀ e : E →+* ℂ, ∀ α ∈ (f.map e).roots, ‖α‖ = √(p : ℕ) ^ w)

def Parameter.MatchesAlmostEverywhere (P : Parameter 𝔔) : Prop :=
  ∀ᶠ p in cofinite, P.HasTraces p w fun g => σ (ρ g).val.trace

def MatchesAll (𝒮 : Set (Parameter 𝔔)) : Prop :=
  ∀ (r w : ℕ) (ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)), IsIrreducibleArithmetic ρ w →
    ∃ P ∈ 𝒮, P.MatchesAlmostEverywhere σ ρ w

def monodromyKernel {p} (𝔓 : PrimeAbove Ω p) (k : ℕ) : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ) :=
  .span _ {v | ∀ᶠ τ : 𝔓.group in 𝓝 1, HasDegree 0 τ → ((ρ τ).val - 1) ^ k *ᵥ v = 0}

structure Parameter.MatchesAt (P : Parameter 𝔔) (p : Nat.Primes) : Prop where
  tempered : ∀ a ∈ P.finite p, a.shift.re = 0
  trace_eq : ∀ (k j : ℕ) (φ : (𝔔 p).group), 0 < j → HasDegree j φ →
    ∃ keeps : ∀ v ∈ monodromyKernel ρ (𝔔 p) k, (ρ φ).val.mulVecLin v ∈ monodromyKernel ρ (𝔔 p) k,
      P.traceOn p k j φ = σ (LinearMap.trace _ _ ((ρ φ).val.mulVecLin.restrict keeps)) / (√(p : ℕ) : ℝ) ^ (j * w)

structure Parameter.IsAlgebraic (P : Parameter 𝔔) : Prop where
  shift_eq : ∀ a ∈ P.real, a.2 = 0
  angles : ∀ k ∈ P.angles, ∃ a b : ℕ, a + b = w ∧ k = a - b
  sign : ∀ (e : Ω →+* ℂ) (c : Gal(Ω/ℚ)), ComplexEmbedding.IsConj e c →
    σ (ρ c).val.trace = Complex.I ^ w * (P.real.map (·.1.sign)).sum

def MatchAwayFromEll : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (𝔔 : ∀ p, PrimeAbove Ω p) (𝒮 : Set (Parameter 𝔔))
    (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ), IsSystem 𝒮 → MatchesAll σ 𝒮 →
    ∀ (r w : ℕ) (ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)), IsIrreducibleArithmetic ρ w →
    ∀ P ∈ 𝒮, P.MatchesAlmostEverywhere σ ρ w →
      (∀ p : Nat.Primes, (p : ℕ) ≠ ℓ → P.MatchesAt σ ρ w p) ∧ P.IsAlgebraic σ ρ w

end FontaineMazurTheory.Local.Parameters
