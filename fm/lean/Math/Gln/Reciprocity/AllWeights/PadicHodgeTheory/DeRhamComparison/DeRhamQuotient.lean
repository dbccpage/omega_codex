import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.PeriodMatrices
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.QuotientPeriods
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.DeRham

set_option maxHeartbeats 200000

noncomputable section

open FontaineMazurTheory.Checks.DeRhamExamples

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {H : Subgroup (PadicHodge.Γ p)} {L : PadicHodge.LRep p r}

theorem Summand.isRepL (h : Summand (action (ℓ := p)) (H : Set (PadicHodge.Γ p)) L) (op : IsOpen (H : Set (PadicHodge.Γ p))) : PadicHodge.IsRepL H L :=
  DeR.isRepL h op

theorem Summand.deR (h : Summand (action (ℓ := p)) (H : Set (PadicHodge.Γ p)) L) (op : IsOpen (H : Set (PadicHodge.Γ p))) : PadicHodge.DeR H L :=
  (LocalGlobalCompatibility.DeRham.exists_equiv p).elim fun f k => ⟨h.isRepL op, DeR.adm h f k.1 k.2.1⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
