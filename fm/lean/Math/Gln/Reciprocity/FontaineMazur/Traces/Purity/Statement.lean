import Mathlib

open NumberField IsDedekindDomain Filter Matrix

namespace FontaineMazurTheory

def IntegralTracesImplyPurity : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (r : ℕ) (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ))
    (exceptions : Set (HeightOneSpectrum (𝓞 K))),
    let IsFrobenius (𝔭 : HeightOneSpectrum (𝓞 K)) (σ : Gal(AlgebraicClosure K/K)) : Prop :=
      ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭.asIdeal ∧
        ∀ x : 𝓞 (AlgebraicClosure K), σ⁻¹ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓
    Continuous ρ →
    {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), ρ σ ≠ 1}.Finite →
    (∃ c < (1 : ℝ), ∀ᶠ X : ℝ in atTop,
      ({𝔭 ∈ exceptions | (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ X}.ncard : ℝ) ≤ X ^ c) →
    (∀ ε > (0 : ℝ), ∀ᶠ 𝔭 in cofinite, 𝔭 ∉ exceptions → ∀ σ, IsFrobenius 𝔭 σ → ∃ a : 𝓞 E,
      j a = (ρ σ).val.trace ∧ house (a : E) ≤ Real.exp ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ε)) →
    ∀ (s s' : ℕ) (π : Gal(AlgebraicClosure K/K) →* GL (Fin s) (PadicAlgCl ℓ))
      (π' : Gal(AlgebraicClosure K/K) →* GL (Fin s') (PadicAlgCl ℓ)), 0 < s →
      (∀ W : Submodule (PadicAlgCl ℓ) (Fin s → PadicAlgCl ℓ),
        (∀ σ, ∀ v ∈ W, (π σ).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∀ σ, (ρ σ).val.trace = (π σ).val.trace + (π' σ).val.trace) →
      ∃ w : ℕ, ∀ᶠ 𝔭 in cofinite, ∀ σ, IsFrobenius 𝔭 σ → ∀ α ∈ (π σ).val.charpoly.roots,
        IsIntegral ℤ α ∧ ∀ z ∈ (minpoly ℚ α).aroots ℂ, ‖z‖ ^ 2 = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ w

end FontaineMazurTheory
