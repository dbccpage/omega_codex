import Mathlib

open NumberField IsDedekindDomain Polynomial Matrix
open scoped ComplexConjugate

namespace FontaineMazurTheory

def fixedVectors {G L : Type} [Group G] [Field L] {r : ℕ} (ρ : G →* GL (Fin r) L) (I : Subgroup G) : Submodule L (Fin r → L) where
  carrier := {v | ∀ τ ∈ I, (ρ τ).val *ᵥ v = v}
  zero_mem' _ _ := mulVec_zero _
  add_mem' h k τ mem := by rw [mulVec_add, h τ mem, k τ mem]
  smul_mem' c _ h τ mem := by rw [mulVec_smul, h τ mem]

def HasCharpolyOn {L : Type} [Field L] {r : ℕ} (M : Matrix (Fin r) (Fin r) L) (U : Submodule L (Fin r → L)) (Q : L[X]) : Prop :=
  ∃ keeps : ∀ v ∈ U, M.mulVecLin v ∈ U, (M.mulVecLin.restrict keeps).charpoly = Q

def HasseWeilWithTrueFactors : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (ι : PadicAlgCl ℓ →+* ℂ) (w r : ℕ)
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
    ∃ (Q : HeightOneSpectrum (𝓞 F) → (PadicAlgCl ℓ)[X]) (β : Multiset ℂ) (μ : Multiset ℕ) (N m : ℕ) (ε : ℂ) (ξ : ℂ → ℂ),
      (∀ (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 (AlgebraicClosure F))) (σ : Gal(AlgebraicClosure F/F)),
        𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        HasCharpolyOn (ρ σ⁻¹).val (fixedVectors ρ (𝔓.inertia Gal(AlgebraicClosure F/F))) (Q 𝔭)) ∧
      (β.card ≤ r * Module.finrank ℚ F ∧ ∀ α ∈ β, ‖α‖ ≤ 1) ∧
      (μ.card = r * Module.finrank ℚ F ∧ ∀ k ∈ μ, k ≤ w + 2 ∧ k % 2 = w % 2) ∧ 0 < N ∧ ‖ε‖ = 1 ∧
      Differentiable ℂ ξ ∧
      (∀ s : ℂ, 1 < s.re → ∃ L : ℂ, HasProd
        (fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 F) // (ℓ : 𝓞 F) ∉ 𝔭.asIdeal} => (((Q 𝔭.1).map ι).roots.map fun α =>
          (1 - α * (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (-((w : ℂ) / 2) - s))⁻¹).prod) L ∧
        ξ s = (s * (s - 1)) ^ m * (N : ℂ) ^ (s / 2) * (μ.map fun k : ℕ => Complex.Gammaℝ (s + (k : ℂ) / 2)).prod *
          (β.map fun α => (1 - α * (ℓ : ℂ) ^ (-s))⁻¹).prod * L) ∧
      (∀ s : ℂ, ξ s = ε * conj (ξ (1 - conj s))) ∧
      (∀ s : ℂ, ξ s = 0 → s.re = 1 / 2) ∧
      (Odd w → m = 0) ∧
      ∀ (k n : ℕ) (W : ℕ → Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ)),
        w = 2 * k → W 0 = ⊥ → W n = ⊤ →
        (∀ i < n, Minimal (fun U => W i < U ∧ ∀ σ, ∀ v ∈ U, (ρ σ).val *ᵥ v ∈ U) (W (i + 1))) →
        m = Set.ncard {i | i < n ∧ ∀ σ, ∀ v ∈ W (i + 1), (ρ σ).val *ᵥ v -
          algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
            (cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv) ^ (-(k : ℤ)) • v ∈ W i}

end FontaineMazurTheory
