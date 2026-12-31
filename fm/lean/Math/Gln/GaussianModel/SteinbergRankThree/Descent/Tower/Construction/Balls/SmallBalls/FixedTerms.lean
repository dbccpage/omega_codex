import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.FixedTerms
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.ErrorCalculus

namespace RankTwoForms.Balls
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass

variable {K L : Ground} {u : ℕ → ℕ} {X Y : ℕ → SubsystemClass (Fun L.k)} {f : K.Hom L} {σ : ℝ}

theorem Moves.error_eq₃ (h : Moves X Y) (O : Origin₃ K) (z B u) : O.error z B u X = O.error z B u Y := eq_of_forall_dist_le fun ε e =>
  le_of_tendsto ((O.tendsto_error z B u h.1).dist (O.tendsto_error z B u h.2)) (by filter_upwards [h.1, h.2, h.3 ε e] with n x y h using h.spot x y _)

end RankTwoForms.Balls
