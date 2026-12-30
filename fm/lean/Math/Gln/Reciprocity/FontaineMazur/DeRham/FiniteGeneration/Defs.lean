import Gln.Reciprocity.FontaineMazur.Traces.Model

noncomputable section

open Finset Real Filter CatZeroCone EuclideanCone
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Traces.Model

variable {Ω : Type} [Finite Ω] [Nonempty Ω] (M : Model) (σ : ∀ p, M.Place p → Equiv.Perm Ω)

def markTerms (x : M.Point Ω) (s : Finset ℕ) (A : ℝ) (y : M.Point Ω) : ℝ :=
  M.integral s fun p v => (M.atDepth v (A / p)).pair y (M.relabel (σ p v) x)

def Bezout (e θ P : ℝ) (x x' : M.Point Ω) : Prop :=
  ∀ ⦃b μ : ℝ⦄, 0 < b → P ≤ μ →
    (∀ p : ℕ, p.Prime → μ ≤ 2 * p → p ≤ 2 * μ → ∀ v, -e ≤ ⟪x', M.relabel (σ p v) x⟫) →
    ∀ᶠ X in atTop, -e ≤ M.markTerms σ x' (window (1 / 4) (X / μ)) (θ * b * X) (M.eta σ x (1 / 4) b X)

def Cancels (e μ : ℝ) (x x' : M.Point Ω) : Prop :=
  ∀ ⦃b : ℝ⦄, 0 < b → ∀ᶠ X in atTop, ‖M.eta σ x (1 / 4) b X‖ ^ 2 +
    M.markTerms σ x' (window (1 / 4) (X / μ)) (b * X) (M.eta σ x (1 / 4) b X) ≤ e

end FontaineMazurTheory.Traces.Model
