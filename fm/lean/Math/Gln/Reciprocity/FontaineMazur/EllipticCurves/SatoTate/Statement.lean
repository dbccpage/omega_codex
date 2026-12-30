import Mathlib

noncomputable section

open NumberField IsDedekindDomain Filter Topology Real

namespace FontaineMazurTheory

namespace Elliptic

variable {K : Type} [Field K] [NumberField K]

def deviation (W : WeierstrassCurve (𝓞 K)) (𝔭 : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ((Ideal.absNorm 𝔭.asIdeal : ℝ) + 1 - Nat.card (W.map (Ideal.Quotient.mk 𝔭.asIdeal)).toAffine.Point) / √(Ideal.absNorm 𝔭.asIdeal)

def HasDensity (S : Set (HeightOneSpectrum (𝓞 K))) (c : ℝ) : Prop :=
  Tendsto (fun X : ℕ => ({𝔭 ∈ S | Ideal.absNorm 𝔭.asIdeal ≤ X}.ncard : ℝ) /
    {𝔭 : HeightOneSpectrum (𝓞 K) | Ideal.absNorm 𝔭.asIdeal ≤ X}.ncard) atTop (𝓝 c)

def HasComplexMultiplier (W : WeierstrassCurve ℂ) (α : ℂ) : Prop :=
  (∀ n : ℤ, α ≠ n) ∧ ∃ L : PeriodPair, L.g₂ = W.c₄ / 12 ∧ L.g₃ = W.c₆ / 216 ∧ ∀ ω ∈ L.lattice, α * ω ∈ L.lattice

end Elliptic

open Elliptic

def SatoTateForEllipticCurves : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve (𝓞 K)), W.Δ ≠ 0 →
    (∀ (e : K →+* ℂ) (α : ℂ), ¬HasComplexMultiplier ((W.baseChange K).map e) α) →
    ∀ a b : ℝ, -2 ≤ a → a ≤ b → b ≤ 2 →
      HasDensity {𝔭 | deviation W 𝔭 ∈ Set.Icc a b} (∫ t in a..b, √(4 - t ^ 2) / (2 * π))

def SatoTateWithComplexMultiplication : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve (𝓞 K)), W.Δ ≠ 0 →
    ∀ (e : K →+* ℂ) (α : ℂ), HasComplexMultiplier ((W.baseChange K).map e) α →
    ∀ a b : ℝ, -2 ≤ a → a ≤ b → b ≤ 2 →
      (α ∈ Set.range e → HasDensity {𝔭 | deviation W 𝔭 ∈ Set.Icc a b} ((arcsin (b / 2) - arcsin (a / 2)) / π)) ∧
      (α ∉ Set.range e → HasDensity {𝔭 | deviation W 𝔭 ∈ Set.Icc a b}
        ((arcsin (b / 2) - arcsin (a / 2)) / (2 * π) + if a ≤ 0 ∧ 0 ≤ b then 1 / 2 else 0))

end FontaineMazurTheory
