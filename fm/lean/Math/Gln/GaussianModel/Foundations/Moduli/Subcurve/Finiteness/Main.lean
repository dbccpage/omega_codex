import Gln.GaussianModel.Foundations.Moduli.Subcurve.Finiteness.Conditions
import Gln.GaussianModel.Foundations.Moduli.Subcurve.Swaps
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.Main
import Gln.GaussianModel.Foundations.Galois.Main

namespace GaussianFoundations.Moduli

instance finiteness : Finiteness where
  out c _ h := Integers.FinitenessCriterion.out h.le (c.hasPackings.mono h.consts_le) (c.swaps_field.mono c.consts_le le_rfl) h.finiteDegreeCondition_of_flowing h.condB

end GaussianFoundations.Moduli
