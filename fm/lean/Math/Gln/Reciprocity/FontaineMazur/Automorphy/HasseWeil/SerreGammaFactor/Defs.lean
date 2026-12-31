import Mathlib

open NumberField Matrix

namespace FontaineMazurTheory

noncomputable def serreGamma (w : ℕ) (hodge : Multiset ℕ) (plus minus : ℕ) (s : ℂ) : ℂ :=
  Complex.Gammaℝ s ^ plus * Complex.Gammaℝ (s + 1) ^ minus *
    ((hodge.filter (2 * · < w)).map fun a : ℕ => Complex.Gammaℂ (s + (w : ℂ) / 2 - a)).prod

def IsConjugationOver {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (φ : F →+* ℝ) (c : Gal(Ω/F)) : Prop :=
  ∃ e : Ω →+* ℂ, (∀ x, e (algebraMap F Ω x) = φ x) ∧ ∀ y, e (c y) = starRingEnd ℂ (e y)

def HasTateMultiplicity {F : Type} [Field F] {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (w m : ℕ) : Prop :=
  (Odd w → m = 0) ∧
  ∀ (k n : ℕ) (W : ℕ → Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ)),
    w = 2 * k → W 0 = ⊥ → W n = ⊤ →
    (∀ i < n, Minimal (fun U => W i < U ∧ ∀ σ, ∀ v ∈ U, (ρ σ).val *ᵥ v ∈ U) (W (i + 1))) →
    m = Set.ncard {i | i < n ∧ ∀ σ, ∀ v ∈ W (i + 1), (ρ σ).val *ᵥ v -
      algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
        (cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv) ^ (-(k : ℤ)) • v ∈ W i}

end FontaineMazurTheory
