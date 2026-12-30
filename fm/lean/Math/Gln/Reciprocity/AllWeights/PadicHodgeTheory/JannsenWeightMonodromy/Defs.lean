import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurityDefs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs

set_option maxHeartbeats 200000

noncomputable section

open Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

def IsPureAtP {p r : ℕ} [Fact p.Prime] (H : Subgroup (PadicHodge.Γ p)) (L : PadicHodge.LRep p r) (w : ℕ) : Prop :=
  PadicHodge.DeR H L ∧ (∃ D N, PadicHodge.IsWeilDeligneRepOf H L D N) ∧ ∀ D N, PadicHodge.IsWeilDeligneRepOf H L D N → ∀ Φ ∈ H, ∀ j : ℕ, 0 < j → PadicHodge.Deg Φ 0 j →
    N * D Φ = (p : PadicAlgCl p) ^ j • (D Φ * N) ∧ ReciprocityAllWeights.WeightMonodromy₂.IsPure (D Φ) N (p ^ j) w

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
