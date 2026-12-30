import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs

set_option maxHeartbeats 200000

noncomputable section

open PadicHodge

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {p : ℕ} [Fact p.Prime] {g h : Γ p} {a b c d : ℕ}

namespace PadicPowerNormBounds

theorem sub_lt {x y z : Qp p} (h : ‖x - y‖ < 1) (k : ‖y - z‖ < 1) : ‖x - z‖ < 1 := by
  rw [← sub_add_sub_cancel x y z]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)

theorem pow_le {x : Qp p} (h : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg x) h

theorem pow_sub_lt {x y : Qp p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) (n : ℕ) : ‖x ^ n - y ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine sub_lt (y := y * x ^ n) ?_ ?_
    · rw [pow_succ', ← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le hx n)).trans_lt h
    · rw [pow_succ', ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans_lt ih

end PadicPowerNormBounds

open PadicPowerNormBounds

theorem deg_one : Deg (1 : Γ p) 0 0 := fun x _ => by
  rw [AlgEquiv.one_apply, sub_self, norm_zero]
  exact one_pos

theorem deg_mul (hg : Deg g a b) (hh : Deg h c d) : Deg (g * h) (a + c) (b + d) := fun x hx => by
  have le := (norm_gal h x).trans_le hx
  have le' := (norm_gal g (h x)).trans_le le
  have u := pow_sub_lt (pow_le le' _) (pow_le le _) (hg _ le) (p ^ d)
  have v := pow_sub_lt (pow_le le _) (pow_le hx _) (hh _ hx) (p ^ a)
  simp only [← pow_mul, ← pow_add] at u v
  rw [add_comm d a, add_comm c a] at v
  exact sub_lt u v

theorem deg_inv (hg : Deg g a b) : Deg g⁻¹ b a := fun x hx => by
  have u := hg _ ((norm_gal g⁻¹ x).trans_le hx)
  rwa [show g (g⁻¹ x) = x from g.apply_symm_apply x, norm_sub_rev] at u

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
