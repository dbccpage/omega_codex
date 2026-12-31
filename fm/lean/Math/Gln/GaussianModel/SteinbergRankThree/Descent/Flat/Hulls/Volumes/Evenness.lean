import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.FullSystems.Basic

namespace SteinbergRankThree.Descent.Pads
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Varieties Filter Topology RankTwoForms.Descent.Full

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X : ∀ n, Sys (Ω n)}

theorem degree_pos (f : Full 𝓕 X) (i) : 0 < 𝓕.deg X i := (deg_nonneg X i).lt_of_ne' <|
  Finset.prod_ne_zero_iff.1 (f.pos.trans_le (Full.vol_le_of_deg f.rational fun _ => le_rfl)).ne' i (Finset.mem_univ i)

theorem even_of_full (f : Full 𝓕 X) : 𝓕.Even X (𝓕.deg X) := by
  have x := f.rational
  obtain ⟨b, y⟩ := exists_upperLe x f.le_fibre
  refine ⟨x.over, fun i ε e => ?_⟩
  obtain ⟨N, A, rfl⟩ := Norms.exists_reps X
  obtain ⟨B, best⟩ := x.exists_isBest i
  have p := (degree_pos f i).le
  have up := best.tails true p
  have low := best.tails false (half_pos e).le
  rw [sideTail_true, (upper_nonpos y (degree_pos f i) le_rfl (f.le_fibre i)).antisymm (x.upper_nonneg i p)] at up
  rw [sideTail_false, (lower_nonpos y (degree_pos f i) le_rfl (f.le_fibre i) (half_pos e)).antisymm (x.lower_nonneg i (half_pos e).le)] at low
  filter_upwards [x.over, best.subq, ((low.div_const (ε / 2)).add best.near).eventually_le_const (u := ε) (by simpa),
    (((((up.const_mul 2).add ((best.mass x.over).const_mul (𝓕.deg (fun n => sys (N n) (A n)) i))).sub best.ht).add (low.const_mul 3)).add
      ((low.div_const (ε / 2)).const_mul (𝓕.deg (fun n => sys (N n) (A n)) i))).eventually_le_const
      (u := ε) (by simpa)] with n o q near mean
  obtain ⟨k, f, r⟩ := Sys.over_sys.1 o
  have u := 𝓕.unit_pos n
  simp only [Norms.tailHt, Bool.cond_true, Bool.cond_false, div_mul_eq_mul_div] at near mean
  refine (Height.even_sys _ k f).2 (isEven_of_tails q (Height.neutral _ k) (by positivity) (by positivity) ?_ ?_) <;>
    rw [((𝓕.term n).height i).emb.exc_apply_apply ((𝓕.term n).le k) f]
  · exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_right near r.le)
  · exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mean u.le) r.le)

end SteinbergRankThree.Descent.Pads
