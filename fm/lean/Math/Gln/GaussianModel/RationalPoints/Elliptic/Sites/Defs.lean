import Gln.GaussianModel.RationalPoints.Elliptic.Sites.EmbeddingsAndPermutations
import Gln.GaussianModel.RationalPoints.Elliptic.Sites.HeightsAndLimits
import Gln.GaussianModel.RationalPoints.Elliptic.Sites.RankPreservation

namespace GaussianFoundations.Points.Point
open Module
variable {k : Type} [Field k] [Ground k] {ι : Type} [Finite ι] {L : Lin} [Module k L.M] [Linear k L] [Ranked L] (P : Point k L)

theorem rk_eq {E : M k → Submodule k (ι → k)} (h : Subbundle E) (p : M k) : rk (P E) = finrank k (E p) := by simpa using P.toL.rk_eq h p

@[simp] theorem rk_line : rk (P line) = 1 := by rw [P.rk_eq .line 0, line, finrank_span_singleton] <;> simp

end GaussianFoundations.Points.Point
