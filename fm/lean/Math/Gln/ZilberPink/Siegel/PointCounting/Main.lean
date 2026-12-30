import Gln.ZilberPink.Siegel.PointCounting.ThetaConstants
import Gln.ZilberPink.Siegel.PointCounting.ChartCount
import Gln.ZilberPink.Siegel.PointCounting.SimplicialCones
import Gln.ZilberPink.Siegel.PointCounting.MonomialSeries

set_option autoImplicit false

namespace SiegelZilberPink.Count

theorem thetaPointCount_holds : SiegelZilberPink.ThetaPointCount := CountImplication chartCountUniform_holds simplicialConeCover_holds monomialSeriesAnalytic_holds

end SiegelZilberPink.Count
