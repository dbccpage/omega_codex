import Gln.Motives.AbelianVarieties.Main
import Gln.Motives.AbelianVarieties.Model.Main
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RestrictionTheorem

namespace AbelianMotives
open ShtukaTheory

theorem modelExists_of_comparison (h : ModelBaseHypothesis) : ModelExists := by
  obtain ⟨B⟩ := h
  obtain ⟨S, 𝒲, I, -, scaling, -, counts⟩ := B.exists_placeSystem_scaling_counts (P := fun _ => True) (.of_forall fun _ => trivial)
  exact ⟨𝒲, scaling, counts, Positive.Cover.covered B I⟩

theorem mainTheoremB_two_of_comparison (h : ModelBaseHypothesis) (K : Abelian.AbelianVarietyHypotheses) : Abelian.TheoremB 2 := theoremB_of_model (modelExists_of_comparison h) K

end AbelianMotives
