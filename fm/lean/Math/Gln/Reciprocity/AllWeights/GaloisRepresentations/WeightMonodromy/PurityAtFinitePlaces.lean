import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurityFromDeRham
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Main

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison



theorem pure_of (h : DeRhamOverNumberFields) (del : DelignePurity) : PureAtAllPlaces :=
  pure_of_clauses h (weightMonodromyForVarieties.2 del).1

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
