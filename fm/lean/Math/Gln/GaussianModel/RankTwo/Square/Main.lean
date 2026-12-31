import Gln.GaussianModel.RankTwo.Square.Kernels.Main
import Gln.GaussianModel.RankTwo.Square.Kernels.Existence
import Gln.GaussianModel.RankTwo.Square.Crossings.Orbit
import Gln.GaussianModel.RankTwo.Square.Division.Main
import Gln.GaussianModel.RankTwo.Square.Margins.Main
import Gln.GaussianModel.RankTwo.Square.FunctionField.Main
import Gln.GaussianModel.RankTwo.Square.FarImages.Main
import Gln.GaussianModel.RankTwo.Square.Interpolation.Main
import Gln.GaussianModel.RankTwo.Square.Reciprocity.Main
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Main
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Main

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Integers

variable {L : Lin} [World L] [HasCopies L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ)

theorem rules : Q.Kernels ∧ Q.OneOrbit ∧ Q.Division ∧ Q.Margins ∧ Q.Functions ∧ Q.Interpolation ∧ Q.FarImages ∧ Q.Taylor ∧ Q.Reciprocity ∧
    Q.Moderate ∧ Q.Rationals ∧ Q.Smoothing := by
  and_intros <;> infer_instance

end RankTwoForms.Square
