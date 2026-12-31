import Gln.GaussianModel.Foundations.PlanarCrossing.ApproximateSpans
import Gln.GaussianModel.Foundations.PlanarCrossing.Compression.Diagonal
import Gln.GaussianModel.Foundations.PlanarCrossing.Trees.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.PlanarityCertificate.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.Division.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.Cut.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.Drawing.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.Circuit.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.SortingNetworks.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.Packing.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.Surface.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.UniversalSystem.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.RibbonCutting.Main

namespace GaussianFoundations.Seed

theorem claim : Claim :=
  Round.claim_of
    (Round.roundClaim treesClaim (Cut.cutClaim labelledPlaneGraphStatement_holds Division.divisionClaim Draw.contract) Draw.draw)
    (Circ.machineClaim Draw.draw) sortClaim packClaim universalClaim (Narrow.narrow surfaceClaim Division.piecesClaim)

end GaussianFoundations.Seed
