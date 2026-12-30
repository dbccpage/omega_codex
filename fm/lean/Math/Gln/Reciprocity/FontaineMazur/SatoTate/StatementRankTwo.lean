import Mathlib

noncomputable section

open NumberField IsDedekindDomain Polynomial Matrix Filter Topology Real

namespace FontaineMazurTheory

namespace SatoTate

variable {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime]

def HasNaturalDensity (S : Set (HeightOneSpectrum (𝓞 F))) (c : ℝ) : Prop :=
  Tendsto (fun X : ℕ => ({𝔭 ∈ S | Ideal.absNorm 𝔭.asIdeal ≤ X}.ncard : ℝ) /
    {𝔭 : HeightOneSpectrum (𝓞 F) | Ideal.absNorm 𝔭.asIdeal ≤ X}.ncard) atTop (𝓝 c)

def KeepsLine {G k : Type} [Group G] [Field k] (ρ : G →* GL (Fin 2) k) (H : Subgroup G) : Prop :=
  ∃ v : Fin 2 → k, v ≠ 0 ∧ ∀ σ ∈ H, ∃ c : k, (ρ σ).val *ᵥ v = c • v

def HasNormalisedTraces (w : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) (PadicAlgCl ℓ))
    (t : HeightOneSpectrum (𝓞 F) → ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ) (ι : E →+* ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
    Continuous ρ ∧
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      (∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ σ = 1) ∧
      ∀ σ : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        (ρ σ⁻¹).val.charpoly = (P 𝔭).map j) ∧
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
    (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) ∧
    ∀ 𝔭 ∉ S, (P 𝔭).map ι =
      X ^ 2 - C ((t 𝔭 * √(Ideal.absNorm 𝔭.asIdeal) ^ w : ℝ) : ℂ) * X + C ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ w)

end SatoTate

open SatoTate

def SemicircleLawInRankTwo : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (w : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) (PadicAlgCl ℓ)) (t : HeightOneSpectrum (𝓞 F) → ℝ),
    HasNormalisedTraces w ρ t → (∀ H, H.FiniteIndex → ¬KeepsLine ρ H) →
    ∀ a b : ℝ, -2 ≤ a → a ≤ b → b ≤ 2 →
      HasNaturalDensity {𝔭 | t 𝔭 ∈ Set.Icc a b} (∫ x in a..b, √(4 - x ^ 2) / (2 * π))

def ArcsineLawsInRankTwo : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (w : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) (PadicAlgCl ℓ)) (t : HeightOneSpectrum (𝓞 F) → ℝ),
    HasNormalisedTraces w ρ t → (∃ H, H.FiniteIndex ∧ KeepsLine ρ H) → Odd w ∨ (Set.range t).Infinite →
    ∀ a b : ℝ, -2 ≤ a → a ≤ b → b ≤ 2 →
      (KeepsLine ρ ⊤ → HasNaturalDensity {𝔭 | t 𝔭 ∈ Set.Icc a b} ((arcsin (b / 2) - arcsin (a / 2)) / π)) ∧
      (¬KeepsLine ρ ⊤ → HasNaturalDensity {𝔭 | t 𝔭 ∈ Set.Icc a b}
        ((arcsin (b / 2) - arcsin (a / 2)) / (2 * π) + if a ≤ 0 ∧ 0 ≤ b then 1 / 2 else 0))

end FontaineMazurTheory
