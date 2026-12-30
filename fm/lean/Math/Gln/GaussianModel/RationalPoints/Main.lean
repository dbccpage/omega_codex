import Gln.GaussianModel.RationalPoints.Theorems
import Gln.GaussianModel.RationalPoints.Construction.Main
import Gln.GaussianModel.RationalPoints.Isotropic.Main
import Gln.GaussianModel.RationalPoints.HardConstants.Main

namespace GaussianFoundations.Points

theorem zerosArePoints : ZerosArePoints := Isotropic.zerosArePoints_of Construction.zerosAreIsotropic

theorem main : PointsAreZeros ∧ ZerosArePoints ∧ HardExampleExists := ⟨pointsAreZeros, zerosArePoints, hardExampleExists⟩

end GaussianFoundations.Points

