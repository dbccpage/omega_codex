import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.RandomWalk
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.StableRadius

namespace SteinbergRankThree.Hodge.Family
open GaussianFoundations GaussianFoundations.Galois Maass Filter Minkowski

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓢} {𝓕 : Family V 𝓢} {X Y : ℕ → Sys Ω} {a b : ℝ}

theorem le_hull_mul (sharp : V.IsSharp) (tame : V.IsTame) (x : 𝓕.Over X) (y : 𝓕.Over Y)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ha : a ^ 2 ≤ 𝓕.hull X (a ^ 2)) (hb : b ^ 2 ≤ 𝓕.hull Y (b ^ 2)) : (a + b) ^ 2 ≤ 𝓕.hull (X * Y) ((a + b) ^ 2) := by
  obtain rfl | a0 := a0.eq_or_lt
  · rw [zero_add, mul_comm]; exact hb.trans (hull_le_mul y x (sq_nonneg b))
  obtain rfl | b0 := b0.eq_or_lt
  · rw [add_zero]; exact ha.trans (hull_le_mul x y (sq_nonneg a))
  refine le_ciInf fun ⟨W, W0⟩ => le_of_forall_lt_imp_le_of_dense fun c lt => ?_
  obtain ⟨c', lo, hi⟩ := exists_between lt
  obtain ⟨δ, d0, v, v0, add⟩ := exists_le_fill_mul sharp tame a0 b0 W0 hi
  have low {X} {a : ℝ} (x : 𝓕.Over X) (h : a ^ 2 ≤ 𝓕.hull X (a ^ 2)) :
      ∀ᶠ n in 𝓕.𝒰, (a ^ 2 - δ) * (X n).rank ≤ fill (V := V) ⟨_, 𝓕.unit_pos n⟩ v (X n) (a ^ 2) := by
    filter_upwards [eventually_lt_term x.sourced v0 (sq_nonneg a) ((sub_lt_self _ d0).trans_le h), x] with n h x
    refine ge_of_tendsto (Minkowski.tendsto_hull x.source (sq_nonneg a) v) (saturating_pads_le_pads _ v0 (eventually_map.2 (h.mono fun p h => ?_)))
    exact (mul_comm ..).trans_le (mul_le_mul_of_nonneg_left h.le x.pos.le)
  refine le_hullAt_of_frequently (x.mul y).sourced W0 (sq_nonneg _) ?_
  filter_upwards [low x ha, low y hb, x, y] with n ha hb x y
  have o := x.mul y
  refine (frequently_map.1 (((Minkowski.tendsto_hull o.source (sq_nonneg _) W).eventually_const_lt
    ((mul_lt_mul_of_pos_right lo o.pos).trans_le (add x y ha hb))).frequently.filter_mono (saturating_pads_le_pads _ W0))).mono fun p h => ?_
  exact le_of_mul_le_mul_left ((mul_comm ..).trans_le h.le) o.pos

theorem _root_.SteinbergRankThree.Hodge.Variety.IsSharp.radiiAdd (sharp : V.IsSharp) (tame : V.IsTame) : (single sharp).RadiiAdd :=
  fun _ _ _ _ => le_hull_mul sharp tame

end SteinbergRankThree.Hodge.Family
