import Gln.Results.AllFields.ZerosAndPoles.Steps
import Gln.Results.AllFields.ZerosAndPoles.HadamardFactorisation

set_option autoImplicit false

open Complex Filter Topology

namespace MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles

theorem s_zeros : St_zeros := by
  intro f hf h0 hb
  obtain ⟨C, hC⟩ := hb 0 0 0
  obtain ⟨D, hD⟩ := hb 1 0 0
  have him : ∀ t : ℝ, ‖f (t * I)‖ ≤ C := fun t => by simpa using hC (t * I) (by simp) (by simp)
  have ht : Tendsto (fun t : ℝ => ‖f (t * I)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_gt_atTop 0).mono fun t ht => ?_)
      (tendsto_const_nhds (x := D).div_atTop tendsto_id)
    have h := hD (t * I) (by simp) (by simp)
    rw [id, le_div_iff₀' ht]
    simpa [abs_of_pos ht] using h
  refine ⟨fun ho => ?_, fun ⟨δ, K, hδ, hK⟩ => h0 (funext fun z => ?_)⟩
  · obtain ⟨K, hK⟩ := ho (1 / 2) (by norm_num)
    refine infinite_zeros (K := K) hf h0 (fun z => by simpa only [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num] using hK z) ?_
    refine squeeze_zero (fun _ => by positivity) (fun t => ?_) (by simpa using ht.mul_const C)
    exact mul_le_mul_of_nonneg_left (by simpa using him (-t)) (norm_nonneg _)
  · have h : Tendsto (fun _ : ℝ => ‖f z‖) atTop (𝓝 0) :=
      ht.congr fun t => by rw [const_of_order_lt_one hf hδ hK him (t * I) z]
    exact norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h)

end MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles
