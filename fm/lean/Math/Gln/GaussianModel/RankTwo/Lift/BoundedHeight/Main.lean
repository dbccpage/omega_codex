import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Construction
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.Main

namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Heights

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

theorem TwistedBlocks.hasTwisted (h : TwistedBlocks) (kits : HasBoundedDegreeFamilies 𝓛) (frames : 𝓛.HasFrames) (pages : 𝓛.HasSeparatingSections) {C} (sections : 𝓛.Sections C) :
    HasTwisted 𝓛 := Lift.hasTwisted (hasRecipes 𝓛) h kits frames pages sections

end RankTwoForms.Lift
