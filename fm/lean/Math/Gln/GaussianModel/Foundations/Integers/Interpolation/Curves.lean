import Gln.GaussianModel.Foundations.Integers.Interpolation.Main
import Gln.GaussianModel.Foundations.MovingDivisors.Main
import Gln.GaussianModel.Foundations.Fibres.Main
import Gln.GaussianModel.Foundations.Graphs.Main
import Gln.GaussianModel.Foundations.CurveSquare.Main

namespace GaussianFoundations.Integers

instance curveGraphs : CurveGraphs := ⟨fun c => ⟨c.reg_le_alg, inferInstance, inferInstance, inferInstance⟩⟩

end GaussianFoundations.Integers
