import Gln.GaussianModel.RankTwo.Multipliers.Balls.Gauss.PointwiseVariation
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.ExactPoints
import Gln.GaussianModel.RankTwo.Multipliers.Balls.ExactPoints.Main
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Proportions
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.Divisor.ExactPoints
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.GaussianFlags.Pointwise

namespace RankTwoForms.Origin₃
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass

theorem eventually_localShare_gauss {K : Ground} (O : Origin₃ K) {Y : (Fun K.k).Sub Unit} {ε : ℝ} (y : K.S.V.Subsheaf Y) (e : 0 < ε) : ∀ᶠ B : Ball in atTop,
    ∀ {L : Ground} (z : Centre K L), ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ d ≥ n ^ 2, ∀ ρ ≥ 1, ∀ G, IsGauss K.S.V.const (.ind Y) d ρ G →
      L.S.localShare (O.ideal z B n) (z.vanishing (sys ⊤ G)) ≼ ε • L.S.div (O.ideal z B n) + (δ * n : ℝ) • (1, 0) := by
  obtain ⟨B', small⟩ := (O.eventually_share_gauss y.1 e).exists
  filter_upwards [O.eventually_proper, eventually_ge_atTop (⟨B'.members, _, half_pos B'.pos⟩ : Ball)] with B h l L z δ p
  filter_upwards [h.localShare_ideal_ham z (B' := B') l.1 (l.2.trans_lt (half_lt_self B'.pos)) (mul_pos B'.pos p),
    (tendsto_natCast_atTop_atTop.const_mul_atTop B'.pos).eventually_ge_atTop 1] with n inside one d big ρ r G g
  refine .of_forall_nef fun ξ nef => ?_
  have s : K.S.V.Subsheaf G := g.mem_ind (by linarith) (fun _ => subsheaf_const) (by simpa)
  have rank := g.rk_ind_le (big.trans_lt' (pow_pos (Nat.pos_of_ne_zero (by rintro rfl; norm_num at one)) 2)) r
  have x := z.fixed_vanishing (X := sys ⊤ G) (fixed_sys.2 ⟨Class.top _, s.1, by simp [exc]; linarith, by simpa⟩)
  have a : 0 ≤ dot ξ (L.S.div (O.ideal z B n)) := by simpa using (div_nonneg (O.isIdeal z B n).1).dot nef
  have b := nef.dot_nonneg (nef_rulings _ zero_le_one)
  replace inside := inside.dot nef
  rw [(O.isIdeal z B n).isExact nef (O.fixed_hamming ..), dot_smul_right] at inside
  rw [(O.isIdeal z B n).isExact nef x, dot_add_right, dot_smul_right, dot_smul_right]
  obtain c | c := le_total ((L.S.exact ξ (O.ideal z B n)).share (O.ham z B' n)) B'.radius
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (small z _ n one c d big ρ r G g) a) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ((mul_le_of_le_one_left a (Spot.share_le_one _ x.isOver)).trans (le_of_mul_le_mul_left ?_ B'.pos))
    linarith [mul_le_mul_of_nonneg_right c a]

end RankTwoForms.Origin₃
