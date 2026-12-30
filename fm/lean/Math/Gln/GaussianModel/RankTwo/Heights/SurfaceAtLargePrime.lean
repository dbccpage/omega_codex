import Gln.GaussianModel.RankTwo.Congruence.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Frames.FarSurface
import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.NearModuleApproximation

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points
variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y}
  {j : SitedFieldEmbedding S.const.lin E} {𝒢 : Ground Q R j} {F : Far W}

abbrev Ground.AtPrime.withFrames (𝒜 : 𝒢.AtPrime F) (𝓕 : Heights.Complete.Frames F.surface) : Congruence.Huge L S :=
  { K := F.K, old := Thick.near 𝒜, f := (𝒜.emb 0).comp j, Q := F.sample R _, surface := F.surface, frames := 𝓕, generic := 𝒜.good.generic_gauss }

end RankTwoForms.Heights
