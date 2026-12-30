import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.Main
import Gln.Reciprocity.AllWeights.Assembly.WeightMonodromy.JannsenPadicFields
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.NumberFieldsOfDeRham

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem jannsenWeightMonodromy_of (h : CohomologyIsDeRham) : JannsenWeightMonodromy := fun del =>
  have number := jannsenOverNumberFields_of_deRham h del
  ⟨number, jannsenOverPAdicFields_of localConstancyAtP h.1 number.2⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
