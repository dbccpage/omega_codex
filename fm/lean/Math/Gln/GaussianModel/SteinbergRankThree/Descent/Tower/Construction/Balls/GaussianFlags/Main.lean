import Gln.GaussianModel.RankTwo.Multipliers.Balls.Gauss.PointwiseVariation
import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.Main
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.Generic.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.Main

namespace RankTwoForms.Origin₃
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass

theorem eventually_variation_gauss {K : Ground} (O : Origin₃ K) {Y : (Fun K.k).Sub Unit} {ε : ℝ} (y : K.S.V.field Y) (e : 0 < ε) : ∀ᶠ B in atTop,
    ∀ (u d : ℕ → ℕ) (G : ℕ → (Fun K.k).Sub Unit), ∀ ρ ≥ 1, Tendsto u (hyperfilter ℕ) atTop →
      (∀ᶠ n in hyperfilter ℕ, u n ^ 2 ≤ d n ∧ IsGauss K.S.V.const (.ind Y) (d n) ρ (G n)) → O.variation B u (fun n => sys ⊤ (G n)) ≤ ε := by
  filter_upwards [O.eventually_small, O.eventually_share_gauss y e] with B h small u d G ρ r t g
  have one := ((tendsto_natCast_atTop_atTop.comp t).const_mul_atTop B.pos).eventually_ge_atTop 1
  have inside := O.tendsto_error K.centre B u (.of_forall fun n => (O.fixed_hamming K.centre B (1 * u n)).isOver)
  rw [h.error_hamming _ t le_rfl one_pos] at inside
  refine le_of_tendsto (O.tendsto_error _ B u ?_) ?_
  · filter_upwards [g, t.eventually_gt_atTop 0] with n ⟨big, g⟩ p
    have := g.rk_ind_le ((pow_pos p 2).trans_le big) r
    exact Centre.over_vanishing _ (Sys.over_sys.2 ⟨Class.top _, g.mem_ind (by linarith) (fun _ h => K.S.V.le h) (K.S.V.field.perm_mem · y), by simp [exc]; linarith⟩)
  · filter_upwards [g, one, inside.eventually_le_const B.pos] with n g one i
    exact small _ _ (u n) one (by simpa using i) _ g.1 ρ r _ g.2

end RankTwoForms.Origin₃
