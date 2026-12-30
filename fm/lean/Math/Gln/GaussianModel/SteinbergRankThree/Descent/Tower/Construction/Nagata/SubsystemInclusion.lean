import Gln.GaussianModel.RankTwo.Multipliers.Nagata.SubsystemInclusion
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.ErrorCalculus

namespace RankTwoForms.Nagata
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {K L : Ground} {u : ℕ → ℕ} {σ : ℝ}

section
variable {C N A N' A' : ℕ → (Fun L.k).Sub Unit}

namespace Move
variable (m : Move N A N' A')
include m

variable (O : Origin₃ K) (z : Centre K L) (B : Ball) (v : ℕ → ℕ) (c : (fam L u).IsSubsystem N A C σ)
include c

theorem error_le₃ : O.error z B v (fun n => subsystemClassMk (C n) (N' n) (A' n)) ≤ O.error z B v fun n => subsystemClassMk (C n) (N n) (A n) := by
  have x := Nagata.overSub m.first c
  have t := (m.ratio.mul (O.tendsto_error z B v x)).add m.kernel
  rw [one_mul, add_zero] at t
  refine le_of_tendsto_of_tendsto (O.tendsto_error z B v (Nagata.overSub m.second (m.isSubsystem c))) t ?_
  filter_upwards [x, m.overSub c, Nagata.overSub m.second (m.ideal u)] with n x y i
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀' (SubsystemClass.over_subsystemClassMk.1 i).2.2.2.2]
  grw [(Spot.share_between _ y i).1, Spot.share_move _ y x, excess_le_dist₂ (N n ⊓ A n) (N n ⊓ A' n) |>.trans' (excess_mono₃ le_rfl inf_le_right)]

theorem error_eq₃ (g : O.error z B v (fun n => subsystemClassMk (N n) (N' n) (A' n)) = 1) :
    O.error z B v (fun n => subsystemClassMk (C n) (N n) (A n)) = O.error z B v fun n => subsystemClassMk (C n) (N' n) (A' n) := by
  rw [← O.error_between z B v (m.overSub c) (Nagata.overSub m.second (m.ideal u)) g]
  refine eq_of_forall_dist_le fun ε e => O.abs_error_sub_le z B v (Nagata.overSub m.first c) (m.overSub c) ?_
  filter_upwards [(m.tendsto_dist (u := u) (Varieties.Over.isSubsystem m.first) m.ratio one_pos).eventually_le_const e, m.first] with n h o
  exact (div_le_iff₀ (Sys.over_sys.1 o).2.2).1 h

end Move
end
end RankTwoForms.Nagata
