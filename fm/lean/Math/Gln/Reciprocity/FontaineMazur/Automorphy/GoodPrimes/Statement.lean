import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement

open NumberField IsDedekindDomain Polynomial Matrix Filter

namespace FontaineMazurTheory

def PureRepresentationsMatchAtGoodPrimes (F : Type) [Field F] [NumberField F] (property : RamanujanSelberg.Form F → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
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
    ∃ π : RamanujanSelberg.RealIsobaricSum F, π.Unitary ∧ (∀ i, property (π.f i)) ∧
      (∀ 𝔭 ∉ S, (ℓ : 𝓞 F) ∉ 𝔭.asIdeal → π.HasIsobaricSatakeParameters 𝔭 (((P 𝔭).map ι).roots.map fun α : ℂ =>
        α / ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2) : ℝ))) ∧
      (π.r = 1 ↔ 0 < r ∧ ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ),
        (∀ σ, ∀ v ∈ W, (ρ σ).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)

end FontaineMazurTheory
