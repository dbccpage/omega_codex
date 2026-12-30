import Gln.GaussianModel.RankTwo.MainComponent.Main
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.LatticeBases
import Gln.GaussianModel.RankTwo.Heights.Frames.Main
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.ExactFrames.Main
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Products.Main
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Transfer.Main

namespace RankTwoForms.Heights.Legs
open GaussianFoundations GaussianFoundations.Galois

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [Maass.IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {𝓛 : Legs S j} {𝓢 : Component.Surface 𝓛.K 𝓛.Q.P}

theorem hasKits (F : 𝓛.Fits 𝓢) (B : 𝓛.HasBases) : Lift.HasBoundedDegreeFamilies 𝓛 :=
  (hasModels (hasFrames F B) ((hasBlocks F).base_frames (hasWidths B)) (hasMultipliers F B) (hasSpectators F B) (seesPoints F) <|
    HasExactFrames.hasExact (hasExactFrames F) F fun _ 𝒰 _ => let ⟨_, a, b, _, c⟩ := Component.claims 𝓢 𝒰; ⟨a, b, c⟩).hasKits 𝓛.hasCuts

end RankTwoForms.Heights.Legs
