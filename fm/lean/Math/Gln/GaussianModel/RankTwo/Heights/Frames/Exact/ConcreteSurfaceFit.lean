import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Defs
import Gln.GaussianModel.RankTwo.Heights.Sizes.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Frames.FarSurface
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.Main

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  {𝒢 : Ground Q R j} {F : Far W}

theorem Ground.AtPrime.fits (𝒜 : 𝒢.AtPrime F) (h : F.surface.Fits (F.sample R ((𝒜.emb 0).comp j))) : (𝒜.huge h.gauss).Fits F.surface :=
  ⟨rfl, rfl, rfl, h, F.sample_steady R _⟩

end RankTwoForms.Heights
