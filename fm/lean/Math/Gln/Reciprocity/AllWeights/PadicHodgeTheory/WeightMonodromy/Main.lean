import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.FromCrystallineComparison
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.ComparisonMaps
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems

noncomputable section

open NumberField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem weightMonodromyAtP : WeightMonodromyAtP :=
  weightMonodromyAtP_of (fun ℓ _ => PerfectRingCohomology.cris' ℓ _ (EtaleCohomologyTheory.weilCoh ℓ) (EtaleCohomologyTheory.etIn ℓ)) fun ℓ _ => ReciprocityAllWeights.LocalGlobalCompatibility.exists_fromFontaine ℓ

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
