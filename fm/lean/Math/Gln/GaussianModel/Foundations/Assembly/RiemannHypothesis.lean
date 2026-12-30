import Gln.GaussianModel.Foundations.Assembly.CurveTheorems
import Gln.GaussianModel.Foundations.PlanarCrossing.Main
import Gln.GaussianModel.Foundations.Cube.Main
import Gln.GaussianModel.Foundations.ChargedBits.Main
import Gln.GaussianModel.Foundations.Theta.Main
import Gln.GaussianModel.Foundations.MovingDivisors.Main
import Gln.GaussianModel.Foundations.Fibres.Main
import Gln.GaussianModel.Foundations.Graphs.Main
import Gln.GaussianModel.Foundations.Hecke.Main
import Gln.GaussianModel.Foundations.CategoriesAndStructures.Example

namespace GaussianFoundations

instance : FirstChargedBitModelsExist := Cube.initialChargedBitModelsExist_of_seedClaim Seed.claim

instance : CurvesHaveGraphs := ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩⟩

theorem Join.weilBound (K : Type) [Field K] [NumberField K] : WeilBound K := Theta.weilBound K

end GaussianFoundations
