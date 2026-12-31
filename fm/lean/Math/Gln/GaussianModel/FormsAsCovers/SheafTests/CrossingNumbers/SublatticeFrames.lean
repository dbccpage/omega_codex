import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.NestedLattices

namespace FormsAsCovers.Tests.Global
open Grand Grand.𝔸 FormsAsCovers.Tube NumberField
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

structure IsSub (N : ℕ) (M : Matrix (Fin (frank n)) (Fin (frank n)) (𝓞 (Fld n))) (y : Frame n) : Prop where
  mem : y ∈ frames n
  real : y.1.1 = (toInt (coords n).vec M).map Int.cast
  finite (i j) : (y.2.1 i j).1 - toInt (coords n).vec M i j ∈ multiples N

theorem IsSub.spot {N j : ℕ} [NeZero N] {M} {y : Frame n} {ϖ} (h : IsSub N M y) (a : Associated M.det (ϖ ^ j)) :
    spot (span N y) = -(j * Real.log |(Algebra.norm ℤ ϖ : ℝ)|) := by
  rw [spot_span, h.real, ← Int.cast_det, det_toInt]
  rcases Int.associated_iff.1 (a.map (Algebra.norm ℤ)) with e | e <;> simp [e]

end FormsAsCovers.Tests.Global
