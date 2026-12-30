import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Main
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Main
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.Main
import Gln.PadicHodgeTheory.DeRham.Global.Main

noncomputable section

open AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Closing

theorem eleven : ArithmeticRepresentationsAreDeRham := GlobalDeRham.arithmeticRepresentationsAreDeRham

theorem overPAdicFields : OverPAdicFields := (weightMonodromyForVarieties.2 delignePurity).2.1

theorem overNumberFields : OverNumberFields := (weightMonodromyForVarieties.2 delignePurity).1

theorem semisimplified : SemisimplificationIsPure := (weightMonodromyForVarieties.2 delignePurity).2.2 eleven

theorem atAllPlaces : AtAllPlaces := (weightMonodromyAtP.2.2 eleven).2 delignePurity

theorem whole : DelignePurity ∧ LocalConstancy ∧ OverPAdicFields ∧ OverNumberFields ∧ SemisimplificationIsPure ∧
    ExistenceIsLocal ∧ AtGoodPlaces ∧ EachIsPure ∧ AtAllPlaces :=
  ⟨delignePurity, localConstancy, overPAdicFields, overNumberFields, semisimplified, weightMonodromyAtP.1, weightMonodromyAtP.2.1,
    (weightMonodromyAtP.2.2 eleven).1, atAllPlaces⟩

end Closing

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
