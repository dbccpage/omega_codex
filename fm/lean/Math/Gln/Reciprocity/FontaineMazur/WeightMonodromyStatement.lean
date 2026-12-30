import Mathlib

open NumberField IsDedekindDomain Polynomial Matrix Topology

namespace FontaineMazurTheory

noncomputable def weightSpace {L : Type} [Field L] [CharZero L] {r : ℕ} (Φ : Matrix (Fin r) (Fin r) L)
    (q : ℕ) (k : ℤ) : Submodule L (Fin r → L) :=
  ⨆ (α : L) (_ : IsIntegral ℤ α ∧ ∀ z ∈ (minpoly ℚ α).aroots ℂ, ‖z‖ = (q : ℝ) ^ ((k : ℝ) / 2)),
    Module.End.maxGenEigenspace Φ.mulVecLin α

def WeightMonodromyForPureRepresentations : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (w r : ℕ)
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
    ∀ (𝔮 : HeightOneSpectrum (𝓞 F)) (𝔔 : Ideal (𝓞 (AlgebraicClosure F))) (σ : Gal(AlgebraicClosure F/F)),
      (ℓ : 𝓞 F) ∉ 𝔮.asIdeal → 𝔔.IsMaximal → 𝔔.LiesOver 𝔮.asIdeal →
      (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔮.asIdeal ∈ 𝔔) →
      let V (i : ℤ) := weightSpace (ρ σ⁻¹).val (Ideal.absNorm 𝔮.asIdeal) (w + i)
      ⨆ i, V i = ⊤ ∧
      ∃ N : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ), IsNilpotent N ∧
        (∃ τ ∈ 𝔔.inertia Gal(AlgebraicClosure F/F), (ρ τ).val = IsNilpotent.exp N) ∧
        (∀ᶠ τ in 𝓝 1, τ ∈ 𝔔.inertia Gal(AlgebraicClosure F/F) →
          ∃ c : PadicAlgCl ℓ, (ρ τ).val = IsNilpotent.exp (c • N)) ∧
        ∀ i : ℕ, Set.BijOn (N ^ i).mulVec (V i) (V (-i))

end FontaineMazurTheory
