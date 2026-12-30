import Mathlib

open Matrix Topology

namespace FontaineMazurTheory

variable {ℓ r : ℕ} [Fact ℓ.Prime] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ))

def HasTateWeights (e : Ω →+* PadicAlgCl ℓ) (h : Multiset ℕ) : Prop :=
  ∃ (x : Module.Basis (Fin r) ℂ_[ℓ] (Fin r → ℂ_[ℓ])) (a : Fin r → ℕ), Finset.univ.val.map a = h ∧
    ∀ᶠ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) in 𝓝 1, ∃ σ : Gal(Ω/F), (∀ y, e (σ y) = g (e y)) ∧ ∀ j,
      (ρ σ).val.map (algebraMap _ ℂ_[ℓ]) *ᵥ (fun i => UniformSpace.Completion.map g (x j i)) =
        (algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomicCharacter (PadicAlgCl ℓ) ℓ g.toRingEquiv).val)⁻¹ ^ a j • x j

def HasTotalWeights [NumberField F] (h : Multiset ℕ) : Prop :=
  ∃ k : (F →+* PadicAlgCl ℓ) → Multiset ℕ, (∀ e, HasTateWeights ρ e (k (e.comp (algebraMap F Ω)))) ∧ h = ∑ τ, k τ

end FontaineMazurTheory
