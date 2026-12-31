import Gln.Reciprocity.FontaineMazur.DeRham.StatementNonnegativeWeights

open NumberField IsDedekindDomain Polynomial Matrix TensorProduct

namespace FontaineMazurTheory

def HasWeightsAtMost {ℓ : ℕ} [Fact ℓ.Prime] {F : Type} [Field F] {r : ℕ}
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℕ) : Prop :=
  ∀ (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (d : DeRhamPeriods ℓ ⊗[ℚ_[ℓ]] (Fin r → PadicAlgCl ℓ)),
    (∃ (n : ℕ) (a : Fin n → PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ])) (v : Fin n → Fin r → PadicAlgCl ℓ),
      (∀ i, a i ∈ PeriodRingTheory.fil ℓ _ (w + 1)) ∧ d = ∑ i, PeriodRingTheory.toB ℓ _ (a i) ⊗ₜ v i) →
    (∀ (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (σ : Gal(AlgebraicClosure F/F))
      (φ : DeRhamPeriods ℓ →ₐ[ℚ_[ℓ]] DeRhamPeriods ℓ), (∀ x, e (σ x) = g (e x)) →
      PeriodRingTheory.IsLift ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (MulSemiringAction.toRingHom _ _ g) φ.toRingHom →
      TensorProduct.map φ.toLinearMap ((ρ σ).val.mulVecLin.restrictScalars ℚ_[ℓ]) d = d) →
    d = 0

def HodgeTateRangeForPureRepresentations : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (w r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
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
    (∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ σ, ∀ v ∈ W, (ρ σ).val *ᵥ v ∈ W) →
      ∃ W' : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ σ, ∀ v ∈ W', (ρ σ).val *ᵥ v ∈ W') ∧ IsCompl W W') →
    IsDeRham ρ → HasNonnegativeWeights ρ ∧ HasWeightsAtMost ρ w

end FontaineMazurTheory
