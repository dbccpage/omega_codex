import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace GaussianVarieties.Class
open Module

private theorem exists_frame_normed (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ f : V ≃ₗ[ℝ] Fin (finrank ℝ V) → ℝ, ∀ x, ‖f x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ finrank ℝ V * ‖f x‖ := by
  let b₀ := finBasis ℝ V
  let b := b₀.unitsSMul fun i => .mk0 ‖b₀ i‖⁻¹ (by simp [b₀.ne_zero])
  have hb : ⇑b ∈ Metric.closedBall 0 1 := mem_closedBall_zero_iff.2 <| (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    simp [b, Basis.unitsSMul_apply, norm_smul, b₀.ne_zero]
  obtain ⟨v, hv, m⟩ := (isCompact_closedBall (0 : Fin (finrank ℝ V) → V) 1).exists_isMaxOn ⟨_, hb⟩ (f := fun v => |b.det v|)
    b.continuous_toMatrix.matrix_det.abs.continuousOn
  have one : 1 ≤ |b.det v| := by simpa [Basis.det_self] using m hb
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hv
  obtain ⟨li, sp⟩ := b.is_basis_iff_det.2 (abs_pos.1 (one_pos.trans_le one)).isUnit
  let c := Basis.mk li sp.ge
  refine ⟨c.equivFun, fun x => ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_, ?_⟩⟩
  · obtain rfl | x0 := eq_or_ne x 0
    · simp
    have h : |b.det (Function.update v i (‖x‖⁻¹ • x))| ≤ |b.det v| := m <| mem_closedBall_zero_iff.2 <| (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
      by_cases h : j = i <;> simp [h, hv, norm_smul, x0]
    have := LinearMap.congr_fun (b.det_smul_mk_coord_eq_det_update li sp.ge i) (‖x‖⁻¹ • x)
    rw [← show b.det v * c.coord i (‖x‖⁻¹ • x) = b.det _ from this, abs_mul, mul_le_iff_le_one_right (one_pos.trans_le one)] at h
    simpa [abs_mul, inv_mul_le_one₀ (norm_pos_iff.2 x0)] using h
  · conv_lhs => rw [← c.sum_equivFun x]
    refine (norm_sum_le_of_le _ (n := fun _ => ‖c.equivFun x‖) fun i _ => ?_).trans (by simp)
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by simpa [c] using hv i)).trans (norm_le_pi_norm ..)

theorem exists_frame {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (p : Seminorm ℝ V) (h : ∀ x, p x = 0 → x = 0) :
    ∃ f : V ≃ₗ[ℝ] Fin (finrank ℝ V) → ℝ, ∀ x, ‖f x‖ ≤ p x ∧ p x ≤ finrank ℝ V * ‖f x‖ :=
  letI := AddGroupNorm.toNormedAddCommGroup ⟨p.toAddGroupSeminorm, h⟩
  letI : NormedSpace ℝ V := ⟨fun c x => (map_smul_eq_mul p c x).le⟩
  exists_frame_normed V

end GaussianVarieties.Class
