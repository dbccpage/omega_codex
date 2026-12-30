import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.SmallOperators

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity.Capelli (Weights)
open Mean (stretch point)
open Real

variable {k : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]

def tr (e : Bool) : Module.End ℂ (Weights (k + 2)) := rightF e 0 0 + rightF e 1 1

def centre (k : ℕ) : Subalgebra ℂ (Module.End ℂ (Weights (k + 2))) :=
  Algebra.adjoin ℂ {D | D = stretch (2 * π * .I) ∨ ∃ e, D = tr e ∨ D = block (rightF e) 0}

def Vanishes (σ : ℝ) (μ : Bool → Fin (k + 2) → ℂ) (K : ℕ) (D : Module.End ℂ (Weights (k + 2))) : Prop :=
  D ∈ centre k ∧ ∃ N, ∀ ⦃κ : Type⦄ ⦃u : κ → _⦄, IsCoef σ μ N u → ∃ C ≥ 0, ∀ i, ∀ t ≥ 0, ∀ l ≥ 0, ‖D (u i) (point t l)‖ ≤ C * exp (-K * l)

structure ActsAsBlockOperators (ρ : A →ₐ[ℂ] Module.End ℂ (Weights (k + 2))) (t d : Bool → A) (z : A) : Prop where
  trace (e) : ρ (t e) = tr e
  det (e) : ρ (d e) = block (rightF e) 0
  unit : ρ z = stretch (2 * π * .I)

end FormsAsCovers.Summit.Tempered.Coef
