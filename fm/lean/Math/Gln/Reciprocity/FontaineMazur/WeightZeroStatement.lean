import Mathlib

open NumberField

namespace FontaineMazurTheory

def WeightZeroImpliesFiniteImage : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)),
    Continuous ρ →
    {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), ρ σ ≠ 1}.Finite →
    (∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal → (ℓ : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 →
      (ρ '' 𝔓.inertia Gal(AlgebraicClosure K/K)).Finite) →
    (Set.range ρ).Finite

end FontaineMazurTheory
