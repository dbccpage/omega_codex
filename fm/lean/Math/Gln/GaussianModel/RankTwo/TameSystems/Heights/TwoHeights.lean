import Gln.GaussianModel.RankTwo.TameSystems.Heights.NormComparison
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.SlopeBounds

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {Y : ∀ n, (Ω n).Sub Unit} {q : ℝ}

@[irreducible] def heightsConst : ℝ := 4 * stepsConst

theorem heightsConst_pos : 0 < heightsConst := by simp [heightsConst, stepsConst_pos]

theorem Subsheaf.squaresLe_tail (y : 𝓕.Subsheaf Y) (h : SquaresLe (𝓕.slack 𝓕.rulings Y) q) :
    SquaresLe (fun u => 𝓕.corank Y * 𝓕.tail (quot Y) u) (heightsConst * q) := fun R r => by
  have each (i) := y.squaresLe_tilt i (TwoHeights.squaresLe_ruling y h i) R r
  have int (i) : IntervalIntegrable (fun u => 𝓕.corank Y * (𝓕.deg (quot Y) i - 𝓕.tilt (quot Y) i u)) MeasureTheory.volume 0 R := by
    refine TwoHeights.integrable (fun _ p _ _ l => ?_) le_rfl r
    obtain w | w := (corank_nonneg (𝓕 := 𝓕) Y).eq_or_lt
    exacts [by simp [← w], mul_le_mul_of_nonneg_left (sub_le_sub_left ((y.rational w).over.tilt_mono i p l) _) w.le]
  simp only [tail, Fin.sum_univ_two, mul_add, intervalIntegral.integral_add (int 0) (int 1), heightsConst]
  linarith [each 0, each 1]

end
end Maass.Varieties
