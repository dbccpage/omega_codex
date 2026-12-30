import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement

open NumberField IsDedekindDomain Polynomial Matrix Filter

namespace ReciprocityAllWeights.GaloisAwayFromEll

def AlgebraicFormsHaveRepresentations (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (f : RamanujanSelberg.Form F) (x : ℝ), (∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a) →
    (∀ e : F →+* ℂ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter e f.φ l ∧ ∀ z ∈ l, ∃ a : ℤ, z + x = a) →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ),
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ) (w : ℕ)
      (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin f.n) (PadicAlgCl ℓ)) (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
      Continuous ρ ∧
      (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
        (∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g = 1) ∧
        ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
          (ρ g⁻¹).val.charpoly = (P 𝔭).map j) ∧
      (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
      (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) ∧
      ∀ 𝔭 ∉ S, RamanujanSelberg.Sat 𝔭 f.φ (((P 𝔭).map (σ.toRingHom.comp j)).roots.map fun α : ℂ => α / ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2) : ℝ))

end ReciprocityAllWeights.GaloisAwayFromEll
