import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Defs
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Rank

namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Points
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K}

def InPiece (Q : Sample S f) (w : Weight Q.P) (ξ b : ℝ) (X : Samp K Q.P) : Prop := ∃ s t O, ∃ σ > 0, Q.IsPiece w.ae s O ∧
  O.HasRank w (σ * (1 / 2) ^ s.card) ∧ Member.degree s 1 ≤ ξ * σ ∧ Member.degree t 1 ≤ b ∧ (O * Q.plain t).Iso X

end RankTwoForms.Leaf.Near
