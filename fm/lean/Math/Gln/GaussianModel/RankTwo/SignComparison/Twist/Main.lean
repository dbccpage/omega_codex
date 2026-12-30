import Gln.GaussianModel.RankTwo.SignComparison.Twist.SmallDegree
import Gln.GaussianModel.RankTwo.SignComparison.Twist.LocalBound.Main
import Gln.GaussianModel.RankTwo.SignComparison.Twist.LocalBound.UnscaledSides
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Width.Main
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Volume.Main
import Gln.GaussianModel.RankTwo.SignComparison.Twist.GenericSolutions.Main
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Main
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.AbsorptionInvariance

namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Heights
variable {τ : _} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ}
  [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y}
  {j : SitedFieldEmbedding S.const.lin E} {𝒢 : Heights.Ground Q R j} {F : Far W} {𝒜 : 𝒢.AtPrime F}

theorem hasTwists (h : 𝒜.Ready) : HasTwists 𝒜.good (h.fits one_pos).frames :=
  have f := h.fits one_pos
  RatioCountHypotheses.hasTwists (l := seeded (h.legs one_pos).toHuge) ⟨f.fits, Scale.pad_of_isAlg f, after_le_tamePairs f,
    fun t => have g := h.near.fits_turn t; (hasWidths f g).hasLocal (seeded_le_frames_filter f) g.separate g.shallow, hasSolutions f, fun _ => hasMixtures _, bridge _⟩ fun _ => exists_hasSteps

end RankTwoForms.Same.Twist
