import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.Main
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Main

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.WeightMonodromyCohomology

theorem pureAtAllPlaces : PureAtAllPlaces := cohomologyIsDeRham.2.2.2 delignePurity

theorem jannsen : JannsenOverNumberFields ∧ JannsenOverPAdicFields := jannsenWeightMonodromy delignePurity

theorem whole : OverPAdicFields ∧ JannsenOverPAdicFields ∧ PureAtAllPlaces ∧ JannsenOverNumberFields ∧
    DeRhamOverPAdicFields ∧ PotentiallySemistableOverPadicFields :=
  ⟨(weightMonodromyForVarieties.2 delignePurity).2.1, jannsen.2, pureAtAllPlaces, jannsen.1, deRhamOverPAdicFields_holds, semistableOverPAdicFields⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.WeightMonodromyCohomology
