import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.DeRhamQuotient
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.BergerSemistablePeriodsSummand
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.ComparisonMaps
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Semistable

set_option maxHeartbeats 200000

noncomputable section

open FontaineMazurTheory.Checks.DeRhamExamples

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {H : Subgroup (PadicHodge.Γ p)} {L : PadicHodge.LRep p r}

theorem Summand.sst (h : Summand (action (ℓ := p)) (H : Set (PadicHodge.Γ p)) L) (op : IsOpen (H : Set (PadicHodge.Γ p))) : ∃ H' ≤ H, PadicHodge.SSt H' L :=
  (LocalGlobalCompatibility.exists_toFontaine p).elim fun _ k => BergerDeRhamPotSemistable.sst h (h.isRepL op) k

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
