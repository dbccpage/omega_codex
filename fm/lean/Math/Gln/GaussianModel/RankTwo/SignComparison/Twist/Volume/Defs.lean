import Gln.GaussianModel.RankTwo.SignComparison.Defs

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Points Descent Filter Topology Real
open scoped RealInnerProductSpace
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}

structure HasSteps (φ : Lattices.Lat → ℝ) (M : ℝ) : Prop where
  le (Λ) : |φ Λ| ≤ M
  out : ∀ ε > 0, ∃ (t : Finset ℚ) (c : ℚ → ℝ), 0 ≤ c ∧ ∑ q ∈ t, c q ≤ M ∧ ∀ Λ, |φ Λ - ∑ q ∈ t, c q * centred {Λ | q < φ Λ} Λ| ≤ ε

def HasMixtures (B : Shallow S) : Prop := ∀ ⦃φ η X α d⦄ ⦃M m γ ε : ℝ⦄, NearAt φ B η → HasSteps φ M → 0 < γ → 4 * M * γ < m →
  B.coeff.surf.V.family.Line X → B.coeff.surf.Approaches X α → 6 ≤ d 0 → 6 / exp B.ξ ≤ d 1 → 0 < ε →
  ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set Lattices.Lat) (c : ι → ℝ), (∀ i, MeasurableSet (U i)) ∧ (∀ i, 0 ≤ c i) ∧
    (∀ Λ, m + γ * φ Λ < ∑ i, c i * (2 - (U i).indicator 1 Λ)) ∧ ∀ Λ > 0, ∀ᶠ e in 𝓝[>] 0, ∀ᶠ A in atTop, ∀ᶠ p in late,
      ∃ W : ι → _, (∀ i, B.Q.Typed B.sides (W i) (U i) A p e) ∧ ∃ δ > 0, ∀ s, Member.total s ≤ δ → ∀ᶠ n in hyperfilter ℕ,
        ∑ i, c i * (B.coeff.surf.V.hull (X n * (W i * sysOver S B.f (S.prod s))) d Λ - ((α.1 0 + d 0) * (α.1 1 + d 1) - ‖α.2‖ ^ 2)) ≤
          m * (α.1 1 + d 1) + 10 * m * (α.1 0 + d 0 + 1) / exp B.ξ + 2 * γ / exp (B.ξ / 2) * ⟪α.2, η⟫ + ε

end RankTwoForms.Same.Twist
