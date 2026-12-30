import Gln.ZilberPink.SiegelEffective.PointCount.Count
import Gln.ZilberPink.SiegelEffective.RegularZeros.Chains
import Gln.ZilberPink.Siegel.AxSchanuel.Lemmas.SiegelSpace.ComplexStructure
import Gln.ZilberPink.Siegel.AxSchanuel.Lemmas.SiegelSpace.SymplecticAction
import Gln.ZilberPink.Siegel.AxSchanuel.Lemmas.SiegelSpace.Equivariance
import Gln.ZilberPink.Siegel.AxSchanuel.ThetaModel.ExponentialSums
import Gln.ZilberPink.Siegel.AxSchanuel.ThetaModel.ThetaSeries
import Gln.ZilberPink.Siegel.AxSchanuel.ThetaModel.ThetaModerateGrowth
import Gln.ZilberPink.ModularEffective.Relations.LowCase
import Gln.ZilberPink.ModularEffective.Relations.GenericPoint
import Gln.ZilberPink.ModularEffective.Relations.Relation
import Gln.ZilberPink.ModularEffective.Counting.Constants
import Gln.ZilberPink.ModularEffective.Counting.Descent

set_option autoImplicit false
namespace SiegelEffective.C

theorem pointCount_holds : ModularEffective.EffectivePointCount :=
  have h := KhovanskiiBound.Final.leaves
  ModularEffective.cnt_holds h.alg (ModularEffective.cst_holds h.alg h.reg) (ModularEffective.low_holds h.alg
    (h.hyp h.alg (h.lowDimApproximation₂ h.alg (h.step h.alg h.exit h.lan)) h.det h.reg) (ModularEffective.fork_holds ModularEffective.rel_holds ModularEffective.lift_holds))

theorem cnt_holds : PointCountBound :=
  cnt_of AV.complexFunctionCalculus_holds pointCount_holds (SiegelZilberPink.AxSchanuelOnArc.thetaModerateGrowthImplication_holds (SiegelZilberPink.AxSchanuelOnArc.thetaSeriesAnalyticImplication_holds SiegelZilberPink.AxSchanuelOnArc.analyticAt_exponential_sum))
    (SiegelZilberPink.AxSchanuelOnArc.J3_of_holds SiegelZilberPink.AxSchanuelOnArc.U1_holds SiegelZilberPink.AxSchanuelOnArc.J1_holds SiegelZilberPink.AxSchanuelOnArc.J2_holds)

end SiegelEffective.C
