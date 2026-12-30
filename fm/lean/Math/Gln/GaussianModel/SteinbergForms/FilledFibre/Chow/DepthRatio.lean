import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section

namespace SteinbergForms.Filling.Chow
open Filter Topology

variable (m : ℕ) (ε : ℝ)

theorem exists_thickening : ∃ η : ℝ, 0 < η ∧ (0 < ε → η < 1 ∧ ((1 + η) * (1 + η)) ^ (2 * m + 1) < 1 + ε / 2) := by
  by_cases e : 0 < ε; swap; · exact ⟨1, one_pos, (e · |>.elim)⟩
  have up : Tendsto (fun x : ℝ => ((1 + x) * (1 + x)) ^ (2 * m + 1)) (𝓝 0) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  simpa [e] using ((gt_mem_nhds one_pos).and (up.eventually_lt_const (lt_add_of_pos_right _ (half_pos e)))).exists_gt

def overshoot : ℝ := Real.exp (16 / (min ε 1 * (exists_thickening m (min ε 1 / 20)).choose))

variable {ε} in
theorem one_le_overshoot (p : 0 < ε) : 1 ≤ overshoot m ε :=
  have := (exists_thickening m (min ε 1 / 20)).choose_spec.1; Real.one_le_exp (by positivity)

end SteinbergForms.Filling.Chow
