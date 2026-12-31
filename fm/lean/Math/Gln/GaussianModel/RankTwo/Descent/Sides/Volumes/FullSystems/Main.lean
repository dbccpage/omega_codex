import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.FullSystems.KernelSlopes
import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.FullSystems.TargetSlope

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology RankTwoForms.Descent.Full
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ}

theorem Rational.even_of_full (x : 𝓕.Rational X) (a0 : ∀ i, 0 < a i) (deg : ∀ i, 𝓕.deg X i ≤ a i) (full : ∏ i, a i ≤ 𝓕.hull X (∏ i, a i)) : 𝓕.Even X a := by
  have fibre := le_fibre x a0 deg full
  have eq (i) := (deg i).antisymm ((fibre i).trans (x.hullOver_le_deg i (a0 i).le))
  obtain ⟨b, y⟩ := exists_upperLe x fun i => eq i ▸ fibre i
  refine ⟨x.over, fun i ε e => ?_⟩
  obtain ⟨N, A, rfl⟩ := Norms.exists_reps X
  obtain ⟨B, best⟩ := x.exists_isBest i
  have p := (a0 i).le
  have up := best.tails true p
  have low := best.tails false (half_pos e).le
  rw [sideTail_true, (upper_nonpos y (a0 i) (deg i) (fibre i)).antisymm (x.upper_nonneg i p)] at up
  rw [sideTail_false, (lower_nonpos y (a0 i) (deg i) (fibre i) (half_pos e)).antisymm (x.lower_nonneg i (half_pos e).le)] at low
  filter_upwards [x.over, best.subq, ((low.div_const (ε / 2)).add best.near).eventually_le_const (u := ε) (by simpa),
    (((((up.const_mul 2).add ((best.mass x.over).const_mul (a i))).sub best.ht).add (low.const_mul 3)).add ((low.div_const (ε / 2)).const_mul (a i))).eventually_le_const
      (u := ε) (by simpa [eq])] with n o q near mean
  obtain ⟨k, f, r⟩ := Sys.over_sys.1 o
  have u := 𝓕.unit_pos n
  simp only [Norms.tailHt, Bool.cond_true, Bool.cond_false, div_mul_eq_mul_div] at near mean
  refine (Height.even_sys _ k f).2 (isEven_of_tails q (Height.neutral _ k) (by positivity) (by positivity) ?_ ?_) <;>
    rw [((𝓕.term n).height i).emb.exc_apply_apply ((𝓕.term n).le k) f]
  · exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_right near r.le)
  · exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mean u.le) r.le)

end Maass.Varieties
