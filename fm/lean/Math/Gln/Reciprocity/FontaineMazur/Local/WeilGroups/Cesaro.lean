import Mathlib

open Filter Topology

namespace FontaineMazurTheory.Local.Groups

theorem norm_cesaro_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → E} {M : ℝ} (le : ∀ k, ‖f k‖ ≤ M) (n : ℕ) :
    ‖(n⁻¹ : ℝ) • ∑ k ∈ Finset.range n, f k‖ ≤ M := by
  grw [norm_smul, norm_sum_le_of_le _ fun k _ => le k]
  obtain rfl | ne := eq_or_ne n 0
  · simpa using (norm_nonneg _).trans (le 0)
  · simp [ne]

theorem tendsto_cesaro_pow {x : ℂ} (le : ‖x‖ ≤ 1) :
    Tendsto (fun n : ℕ => (n⁻¹ : ℝ) • ∑ k ∈ Finset.range n, x ^ k) atTop (𝓝 (if x = 1 then 1 else 0)) := by
  split_ifs with h
  · simpa only [h, one_pow] using (tendsto_const_nhds (x := (1 : ℂ))).cesaro_smul
  · refine tendsto_inv_atTop_nhds_zero_nat.zero_smul_isBoundedUnder_le (isBoundedUnder_of ⟨(1 + 1) / ‖x - 1‖, fun n => ?_⟩)
    rw [Function.comp, geom_sum_eq h, norm_div]
    gcongr
    exact norm_sub_le_of_le (by grw [norm_pow, le, one_pow]) norm_one.le

end FontaineMazurTheory.Local.Groups
