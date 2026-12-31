import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.SiteCoefficients
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.NormsToCongruences
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem axTate : (AinfSetting p).AxTate := AxTateTraces.axTate_of _ (fun _ _ => rfl) (fun _ => rfl) rfl

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
