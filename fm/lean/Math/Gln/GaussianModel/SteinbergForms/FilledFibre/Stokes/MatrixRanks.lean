import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.ReadingsTheorem

namespace SteinbergForms.Filling.Annulus
open GaussianFoundations Maass RankTwoForms ValuedField Finset Filter Topology Filling.Stokes
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {A : Annulus Y}

theorem Stokes.rk_eq (h : A.Stokes) (a : A.Matrix) : rk (A.map a 0).range / (Y 0).unit = rk (A.map a 1).range / (Y 1).unit := by
  refine eq_of_forall_dist_le fun ε p => le_of_tendsto_of_tendsto ((tendsto_len A a 0).dist (tendsto_len A a 1))
    (by simpa using (tendsto_id.const_div_atTop 2).const_add ε : Tendsto (fun θ : ℝ => ε + 2 / θ) atTop _) ?_
  filter_upwards [h {a} (by simp) ε p, eventually_gt_atTop 0] with θ h q
  obtain ⟨Q, m, k, l⟩ := h {a} (by simp) 1 one_pos
  have u (p) := abs_le.1 ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun j m => k.near p j (mem_range.1 m) a rfl))
  simp only [sum_sub_distrib, one_mul, sum_const, card_range, nsmul_eq_mul] at u
  have e : Q.len a 0 0 Q.steps = Q.len a 1 0 Q.steps := by simp only [Ring.Module.len, Q.top, Q.bot]
  have v (p) := Q.sum_le a k.twist_le p Q.steps
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos q, div_le_iff₀ q, add_mul, div_mul_cancel₀ _ q.ne', abs_le]
  constructor <;> refine le_of_mul_le_mul_left ?_ (mul_pos (Nat.cast_pos.2 k.steps_pos) k.mass_pos) <;> linarith [u 0, u 1, v 0, v 1, l 0 a rfl, l 1 a rfl]

end SteinbergForms.Filling.Annulus
