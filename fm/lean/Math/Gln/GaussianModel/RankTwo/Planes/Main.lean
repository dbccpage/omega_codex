import Gln.GaussianModel.RankTwo.Planes.Markings.Main
import Gln.GaussianModel.RankTwo.Planes.Codes.Main
import Gln.GaussianModel.RankTwo.Planes.BoundedLines.Main
import Gln.GaussianModel.RankTwo.Planes.Words.Main
import Gln.GaussianModel.RankTwo.Planes.States.FaithfulCoordinate
import Gln.GaussianModel.RankTwo.Planes.Degree.Main
import Gln.GaussianModel.RankTwo.Points.Separation.RescalingStability
import Gln.GaussianModel.MaassForms.HardSubspace.Existence
import Gln.GaussianModel.MaassForms.HardSubspace.Main

namespace RankTwoForms.Planes
open GaussianFoundations GaussianFoundations.Galois Maass
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

theorem exists_coordinate [HasCopies L] (h : HasMarks L) (t : Site) : ∃ Y : Coordinate W, Y.Faithful ∧ Y.HasDegree ∧ Y.sites = {t} :=
  let ⟨Y, f, s⟩ := States.exists_faithful W h t
  ⟨Y.coordinate, f, Y.coordinate.hasDegree f.moves, s⟩

end RankTwoForms.Planes
