import Gln.Reciprocity.FontaineMazur.Character.Defs

open NumberField Matrix

namespace FontaineMazurTheory.Local

def EigenvalueBound (Ω : Type) [Field Ω] [CharZero Ω] (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ ⦃bad : Finset ℕ⦄ ⦃w r : ℕ⦄ (ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)), Continuous ρ →
    Submodule.span (PadicAlgCl ℓ) (Set.range ρ) = ⊤ → Character.IsArithmetic bad ⊤ w (fun g => (ρ g).trace) →
    ∀ ⦃q : ℕ⦄ ⦃𝔔 : Ideal (𝓞 Ω)⦄ ⦃φ : Gal(Ω/ℚ)⦄, q.Prime → q ≠ ℓ → 𝔔.IsMaximal → (q : 𝓞 Ω) ∈ 𝔔 →
    (∀ x : 𝓞 Ω, φ⁻¹ • x - x ^ q ∈ 𝔔) →
    ∀ ⦃α : PadicAlgCl ℓ⦄ ⦃v : Fin r → PadicAlgCl ℓ⦄, v ≠ 0 → (∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), ρ ι *ᵥ v = v) →
    ρ φ *ᵥ v = α • v → IsIntegral ℤ α ∧ ∀ σ : PadicAlgCl ℓ →+* ℂ, ‖σ α‖ ^ 2 ≤ (q : ℝ) ^ w

end FontaineMazurTheory.Local
