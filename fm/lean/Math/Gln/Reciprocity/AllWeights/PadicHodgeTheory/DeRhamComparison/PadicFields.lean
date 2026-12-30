import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.FiniteExtensions
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.LatticeWeights
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.DeRhamQuotient

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison



theorem overQp (p : ℕ) [Fact p.Prime] : SimpleWeightsOverQp p := fun h i => exists_hasWeights h i

theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.deRhamOverPAdicFields_holds : DeRhamOverPAdicFields := deRham_of overQp fun _ _ _ _ _ h op => h.deR op

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
