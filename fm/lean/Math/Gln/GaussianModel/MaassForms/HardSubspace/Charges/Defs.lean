import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Main
import Gln.GaussianModel.MaassForms.HardSubspace.Separating

namespace Maass
open GaussianFoundations GaussianFoundations.Motives

class HasSeparatingModel : Prop where
  out : ∃ (L : Lin) (_ : World L) (_ : AllFields .factorial L), (Neutral : Class L).HasSwaps ∧ HasReadings L ∧ HardSubspace₂.Separating (Neutral : Class L) ∧
    ∃ (B : GaussianFoundations.Statement.BitPermutationGraphs L) (C : ℝ), ∀ ξ, TestsBoundedBy.HasKurtosisBound C (B.q ξ)

end Maass
