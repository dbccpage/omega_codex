import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.NumberFieldsOfPurity
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.WeilDeligneComparison
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.DeRham

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem jannsenOverNumberFields_of_deRham (h : CohomologyIsDeRham) (del : DelignePurity) : JannsenOverNumberFields :=
  jannsenOverNumberFields_of weilDeligneDefinitionsAgree_holds LocalGlobalCompatibility.deRhamAgrees h.2.2.1 (h.2.2.2 del)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
