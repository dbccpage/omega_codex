import Gln.GaussianModel.RankTwo.Heights.Frames.BaseExtensionFactor
import Gln.GaussianModel.RankTwo.Heights.Frames.FinerBases
import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.Main
import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.NewtonInequality
import Gln.GaussianModel.RankTwo.Heights.Frames.Links.Main
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Main

namespace RankTwoForms.Heights.Legs
open GaussianFoundations GaussianFoundations.Galois
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [Maass.IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {𝓛 : Legs S j} {𝓢 : Component.Surface 𝓛.K 𝓛.Q.P} (F : 𝓛.Fits 𝓢) (B : 𝓛.HasBases)
include F B

theorem hasFrames : 𝓛.HasFrames := (hasBlocks F).hasFrames (plainFlat S j) (hasWidths B)

theorem hasMultipliers : 𝓛.HasMultipliers := (hasRoofs B).hasMultipliers (hasFrames F B) B (seesPoints F)

theorem hasSpectators : 𝓛.HasSpectators := (hasFrames F B).hasSpectators B (seesPoints F) fun _ => tendsto_unit S j

end RankTwoForms.Heights.Legs
