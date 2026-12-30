import Gln.Motives.AbelianVarieties.Comparison.Chebotarev.NumberFieldBound
import Gln.GaussianModel.Foundations.MotivesFromCodes

namespace AbelianMotives.ModelBaseHypothesis

theorem windowBounds : WindowBounds := by
  obtain ⟨L, _, _, _, Θ, F, -, a, -⟩ := GaussianFoundations.Fourth.main
  obtain ⟨_, h⟩ := a.numberFields
  obtain ⟨Z, N, -⟩ := h ℚ
  obtain ⟨_, M, ⟨T, -⟩, -⟩ := a.composita (fun _ => Z) fun _ => N
  exact windowBounds_of T

end AbelianMotives.ModelBaseHypothesis
