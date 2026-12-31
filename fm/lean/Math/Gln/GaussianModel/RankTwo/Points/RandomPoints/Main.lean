import Gln.GaussianModel.RankTwo.Points.RandomPoints.Generic
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Translation
import Gln.GaussianModel.RankTwo.Points.RandomPoints.FixedRatioExcess
import Gln.GaussianModel.RankTwo.Points.RandomPoints.ConstantOnRows

namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} (Y : Coordinate W)

theorem sameMeans : SameMeans Y.toRules := sameMeans_of (nonempty_smallNumbers W).some (scattered Y)

theorem typical_invariant : ∀ᶠ F in typicalFar W, F.Invariant Y.toRules := typical_invariant_of (nonempty_smallNumbers W).some (scattered Y)

variable {Y} in
theorem typical_isGeneric (R : S.Realises Y) : ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → (F.sample R f).IsGeneric F.w := typical_generic_of R (sameMeans Y)

end RankTwoForms.Points
