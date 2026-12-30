import Mathlib

open NumberField IsDedekindDomain Polynomial Matrix
open scoped ComplexConjugate

namespace FontaineMazurTheory

def HasseWeilForPureRepresentations : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (ι : E →+* ℂ) (w r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
    Continuous ρ →
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      (∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ σ = 1) ∧
      ∀ σ : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        (ρ σ⁻¹).val.charpoly = (P 𝔭).map j) →
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) →
    (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) →
    ∀ M : ℕ, 0 < M → ℓ ∣ M → NumberField.discr F ∣ M → (∀ 𝔭, 𝔭 ∈ S ↔ (M : 𝓞 F) ∈ 𝔭.asIdeal) →
    ∃ (m N : ℕ) (shifts : Multiset ℂ) (bad : ℕ → Multiset ℂ) (ε : ℂ) (ξ : ℂ → ℂ),
      (0 < N ∧ N.primeFactors ⊆ M.primeFactors) ∧
      (shifts.card = r * Module.finrank ℚ F ∧ ∀ μ ∈ shifts, 0 ≤ μ.re) ∧
      (∀ p ∈ M.primeFactors, (bad p).card ≤ r * Module.finrank ℚ F ∧ ∀ β ∈ bad p, ‖β‖ ≤ 1) ∧
      Differentiable ℂ ξ ∧
      (∀ s : ℂ, 1 < s.re → ∃ L : ℂ, HasProd
        (fun 𝔭 : {𝔭 // 𝔭 ∉ S} => (((P 𝔭.1).map ι).roots.map fun α =>
          (1 - α * (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (-((w : ℂ) / 2) - s))⁻¹).prod) L ∧
        ξ s = (s * (s - 1)) ^ m * (N : ℂ) ^ (s / 2) * (shifts.map fun μ => Complex.Gammaℝ (s + μ)).prod *
          (∏ p ∈ M.primeFactors, ((bad p).map fun β => (1 - β * (p : ℂ) ^ (-s))⁻¹).prod) * L) ∧
      (‖ε‖ = 1 ∧ ∀ s, ξ s = ε * conj (ξ (1 - conj s))) ∧
      (∀ s, ξ s = 0 → s.re = 1 / 2) ∧
      (Odd w → m = 0) ∧
      ∀ (k n : ℕ) (W : ℕ → Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ)),
        w = 2 * k → W 0 = ⊥ → W n = ⊤ →
        (∀ i < n, Minimal (fun U => W i < U ∧ ∀ σ, ∀ v ∈ U, (ρ σ).val *ᵥ v ∈ U) (W (i + 1))) →
        m = Set.ncard {i | i < n ∧ ∀ σ, ∀ v ∈ W (i + 1), (ρ σ).val *ᵥ v -
          algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
            (cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv) ^ (-(k : ℤ)) • v ∈ W i}

end FontaineMazurTheory
