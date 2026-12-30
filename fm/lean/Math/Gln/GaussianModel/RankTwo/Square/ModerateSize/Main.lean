import Gln.GaussianModel.RankTwo.Square.ModerateSize.RationalFunctions
import Gln.GaussianModel.RankTwo.Square.ModerateSize.SectionReplacement
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Gluing.Main
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Pointwise.Main

namespace RankTwoForms.Square
open GaussianFoundations

example {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Kernels] [Q.Crossings] [Q.FarImages] [Q.Taylor]
    [Q.Interpolation] : Q.Moderate ∧ Q.Rationals ∧ Q.Smoothing := ⟨inferInstance, inferInstance, inferInstance⟩

end RankTwoForms.Square
