import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.Uniformity

namespace FormsAsCovers.Summit.Prime.Inner
open Filter
local notation "Cv" => Grand.Limit.IsConvex
variable {B : Ground} {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter}

structure IsSlim (R : Inner Y H A) (G Ψ : Deg H) (V θ ε : ℝ) : Prop where
  length {a : Deg H} : Cv a.1 → Cv (G - a).1 → R.length a ≤ V ∧ R.length (a + θ • G) ≤ R.length a + ε
  loses : ∀ᶠ m : ℕ in atTop, ∀ box : B.Cell tripleUltrafilter, (∀ x, ‖box.ρ m x‖ = B.rank tripleUltrafilter m x) → ∀ a : Deg H, Cv a.1 → Cv (G - a).1 → R.Loses box m a (θ • (G + m • Ψ)) ε

end FormsAsCovers.Summit.Prime.Inner
