import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.HodgeTateAffinoid
import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.RationalCover
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.AxTate
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.CoveringCriterion

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem IsModel.hasWeights {d N : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} (h : IsModel d N f) (k i : ℕ) :
    HasWeights (Finset.Ico (-i : ℤ) k) (PeriodSheafCohomology f k i) := by
  obtain ⟨Y, v, onto, hR⟩ := h.exists_cover
  refine hasWeights_of_cover axTate v onto (fun a q => ?_) k i
  obtain ⟨R, _, _, w, fr, bij⟩ := hR a
  exact w.hasTwist bij (fr.hasTwist q)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
