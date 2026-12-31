import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.PolytopeVertices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Defs

namespace FormsAsCovers.Summit.Robustness.Degrees

open QuaternionForms Grand.Variety Filter Summit.Prime

variable {B : Ground} {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter}

def HasUnits (R : ι → Inner Y H A) (𝓐 : Set X.F) (rows : ℕ → Set (Deg H)) (e : ℕ → Deg H) (η : ℝ) : Prop := ∀ᶠ m in atTop, ∃ y ∈ 𝓐 ∩ Link.monomials X (e m),
  ∀ i (box : B.Cell tripleUltrafilter), (∀ x, ‖box.ρ m x‖ = B.rank tripleUltrafilter m x) → ∀ a ∈ rows m, ∀ b ∈ [a, a + e m],
    Mx.rk ((R i).act b b 1) ≤ Mx.rk ((R i).on box m a (a + e m) fun _ => Transport.fixed Y y) + η

end FormsAsCovers.Summit.Robustness.Degrees
