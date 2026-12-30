import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.ProbabilityLaw
import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.ScatteredDirections
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.Main

namespace RankTwoForms.Points
open GaussianFoundations Maass Planes

theorem scattered {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Coordinate W) : Scattered Y.toRules := .of_generic Y.hasGeneric

end RankTwoForms.Points
