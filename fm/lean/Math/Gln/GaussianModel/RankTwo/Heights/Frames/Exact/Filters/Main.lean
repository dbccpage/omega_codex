import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.ExactFrames
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.CuttingBlocks
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.FrameExactness

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Points Component ExactFrameFilter

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}

namespace Huge.Fits
variable {ℋ : Huge S j} {𝓢 : Surface ℋ.K ℋ.Q.toSample.P} (F : ℋ.Fits 𝓢)

abbrev frames : Complete.Frames 𝓢 := ExactFrameFilter.frames F (knives_neBot F)

theorem frames_algebraic : F.frames.Algebraic ℋ.Q.toSample := ExactFrameFilter.frames_algebraic ..

theorem frames_blocks : F.frames.Blocks := ExactFrameFilter.frames_blocks F _

include F in
theorem exactFrameFilterProperties_holds : ExactFrameFilterProperties 𝓢 := (ready F (knives_neBot F)).exactFrameFilterProperties_of_flat

end Huge.Fits

theorem Legs.hasExactBlocks {𝓛 : Legs S j} {𝓢 : Surface 𝓛.K 𝓛.Q.toSample.P} (F : 𝓛.Fits 𝓢) (h : 𝓛.HasFrames) : 𝓛.HasExactBlocks F.frames :=
  ExactFrameFilter.hasExactBlocks F h fun _ _ => rfl

end RankTwoForms.Heights
