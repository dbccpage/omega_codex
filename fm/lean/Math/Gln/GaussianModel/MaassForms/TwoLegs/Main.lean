import Gln.GaussianModel.MaassForms.TwoLegs.Theta.Main
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Flow.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.Existence
import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Square.Main
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.Main

namespace Maass.Legs

example : ExactLines ∧ Boxes ∧ HasFlows ∧ Unstable ∧ Squares ∧ Frozen ∧ ConstantOrbits := by and_intros <;> infer_instance

end Maass.Legs
