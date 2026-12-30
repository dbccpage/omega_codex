import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.PadicFields
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.BergerMonodromy

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison



theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.semistableOverPAdicFields : PotentiallySemistableOverPadicFields := semistable_of overQp fun _ _ _ _ _ h op => h.sst op

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
