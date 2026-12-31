import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Defs

namespace RankTwoForms.Hybrid
open Filter Topology

theorem eventually_count {r : ℝ} {P : ℕ → Prop} (m : r ∈ Set.Ioo 0 1) (p : ∀ᶠ n in atTop, P n) (a c : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∃ n, P n ∧ b ^ 7 * r ^ n ≤ 1 ∧ n ^ c + a * n ≤ b := by
  obtain ⟨k, k0, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_pow_atTop_nhds_zero_of_lt_one m.1.le m.2).eventually_le_const (by positivity : 0 < (4⁻¹ ^ 7 : ℝ)))).exists
  have t c := tendsto_pow_const_div_const_pow_of_one_lt c one_lt_two
  have slow := (((t c).const_mul (k ^ c : ℝ)).add ((t 1).const_mul (a * k : ℝ))).eventually_le_const (by simp : _ < (1 : ℝ))
  have log : Tendsto (Nat.log 2) atTop atTop := Nat.log_monotone.tendsto_atTop_atTop fun l => ⟨2 ^ l, (Nat.log_pow one_lt_two l).ge⟩
  filter_upwards [log.eventually (slow.and (((tendsto_id.const_mul_atTop' k0).eventually p).and (eventually_gt_atTop 0))), eventually_ne_atTop 0] with b ⟨slow, p, l⟩ b0
  refine ⟨k * Nat.log 2 b, p, ?_, le_trans ?_ (Nat.pow_log_le_self 2 b0)⟩
  · have : (b : ℝ) ≤ (2 ^ 2) ^ Nat.log 2 b := by rw [← pow_mul]; exact mod_cast (Nat.lt_pow_of_log_lt one_lt_two (by omega)).le
    have := m.1
    rw [pow_mul]
    calc _ ≤ (((2 : ℝ) ^ 2) ^ Nat.log 2 b) ^ 7 * (4⁻¹ ^ 7) ^ Nat.log 2 b := by gcongr
      _ = _ := by rw [pow_right_comm _ _ 7, ← mul_pow]; norm_num
  · rw [← Nat.cast_le (α := ℝ), ← div_le_one (by positivity)]; push_cast; linear_combination slow

end RankTwoForms.Hybrid
