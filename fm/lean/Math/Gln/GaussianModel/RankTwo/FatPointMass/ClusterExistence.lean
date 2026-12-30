import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.Main
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Main
import Gln.GaussianModel.RankTwo.Points.Statement

namespace RankTwoForms.Mass
open GaussianFoundations Maass Planes Points

theorem HasClusters.of_quadrics {τ : Scale} {Ω L : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} [World L] [Sheaves L] [Places L] [HasCopies L]
    {W : AllFields τ L} {Y : Coordinate W} {R : S.Realises Y} (q : HasQuadrics R) (s : Symmetries R) : HasClusters S :=
  hasClusters (sameMeans Y) s (q.mono fun _ h => h.imp fun _ h => ⟨h.embeds, h.generic⟩)

end RankTwoForms.Mass
