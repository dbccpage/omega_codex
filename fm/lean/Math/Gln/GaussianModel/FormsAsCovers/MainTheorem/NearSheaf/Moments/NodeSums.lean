import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.NodeSums
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.BadPrimePeriodAvoidance

namespace FormsAsCovers.Summit.Near

open Filter Topology Real Finset
open GaussianFoundations.Ideles (Place pnorm DegOne)

theorem tendsto_nodes {F : Type} [Field F] [NumberField F] {s : ℝ → Finset (Place F)} {j : ℝ → Place F → ℕ} {b : Place F → ℕ → ℝ} {Ψ : ℝ → ℝ} {r B : ℝ}
    (cont : Continuous Ψ) (near : ∀ t, Ψ t ≠ 0 → |t| ≤ r) (small : r ≤ 1) (hB : 0 ≤ B) (le : ∀ 𝔭 j, |b 𝔭 j| ≤ B)
    (h : ∀ L > r, (∀ 𝔭 ∈ s L, |j L 𝔭 * log (pnorm 𝔭) - L| ≤ r) ∧ ∀ 𝔭 (j : ℕ), |j * log (pnorm 𝔭) - L| ≤ r → 𝔭 ∈ s L) :
    Tendsto (fun L => ∑ 𝔭 ∈ s L, exp (-L) * log (pnorm 𝔭) * (b 𝔭 (j L 𝔭) * Ψ (j L 𝔭 * log (pnorm 𝔭) - L)) - meanAt (b · 1) (fun t => exp t * Ψ t) L) atTop (𝓝 0) := by
  classical
  obtain ⟨G, hG, bound⟩ := ((isCompact_closedBall (0 : ℝ) r).image cont).isBounded.exists_pos_norm_le
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt pos (B * G)
  filter_upwards [eventually_higher F hδ, eventually_gt_atTop 3] with L higher large
  obtain ⟨period, all⟩ := h L (by linarith)
  have main : ∑ 𝔭 ∈ s L with j L 𝔭 = 1 ∧ (pnorm 𝔭).Prime, exp (-L) * log (pnorm 𝔭) * (b 𝔭 (j L 𝔭) * Ψ (j L 𝔭 * log (pnorm 𝔭) - L)) =
      meanAt (b · 1) (fun t => exp t * Ψ t) L := by
    rw [← filter_filter, ← sum_subtype_eq_sum_filter]
    refine (sum_congr rfl fun v m => ?_).trans (tsum_eq_sum fun v out => ?_).symm
    · have q : (0 : ℝ) < pnorm v.1 := Nat.cast_pos.2 v.2.pos
      simp only [(mem_filter.1 (mem_subtype.1 m)).2, Nat.cast_one, one_mul, exp_sub, exp_log q, exp_neg, Close.weight]; field_simp
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (not_imp_comm.1 (near _) fun l => out ?_))
    have m := all v 1 (by simpa using l)
    have x := abs_le.1 (period _ m)
    have z := log_natCast_nonneg (pnorm v.1)
    rw [abs_le] at l
    refine mem_subtype.2 (mem_filter.2 ⟨m, le_antisymm (Nat.le_of_lt_succ ?_) (Nat.succ_le_of_lt ?_)⟩) <;>
      refine Nat.cast_lt.1 (lt_of_mul_lt_mul_right ?_ z) <;> push_cast <;> linarith
  rw [← sum_filter_add_sum_filter_not (s L) fun 𝔭 => j L 𝔭 = 1 ∧ (pnorm 𝔭).Prime, main, add_sub_cancel_left, dist_zero_right]
  refine ((norm_sum_le_of_le (n := fun 𝔭 => exp (-L) * log (pnorm 𝔭) * (B * G)) _ fun 𝔭 m => ?_).trans ?_).trans_lt lt
  · exact norm_mul_le_of_le (norm_of_nonneg (by positivity)).le
      (norm_mul_le_of_le (le ..) (bound _ ⟨_, mem_closedBall_zero_iff.2 (period 𝔭 (mem_filter.1 m).1), rfl⟩))
  · grw [← sum_mul, higher _ (j L) fun 𝔭 m => ⟨(period 𝔭 (mem_filter.1 m).1).trans small, mt And.symm (mem_filter.1 m).2⟩, mul_comm]

end FormsAsCovers.Summit.Near
