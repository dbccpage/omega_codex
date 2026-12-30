import Gln.Results.AllFields.DeRham.CompactSupportReduction
import Gln.Results.AllFields.DeRham.MayerVietoris
import Gln.Results.AllFields.DeRham.ClosedCoverDescent
import Gln.Results.AllFields.DeRham.ClosedPieces
import Gln.Results.AllFields.DeRham.Subquotients
import Gln.Results.AllFields.DeRham.BarComplexes
import Gln.Results.AllFields.DeRham.PeriodSheafWeights
import Gln.Results.AllFields.DeRham.BlowupCharts
import Gln.Results.AllFields.DeRham.FramedStrata
import Gln.Results.AllFields.DeRham.Points
import Gln.Results.AllFields.DeRham.FramedCover
import Gln.Results.AllFields.DeRham.UnionBaseChange
import Gln.Results.AllFields.DeRham.Finiteness
import Gln.Results.AllFields.DeRham.IntegralModels
import Gln.Results.AllFields.DeRham.LatticeWeights
import Gln.Results.AllFields.DeRham.Unions
import Gln.Results.AllFields.DeRham.Double
import Gln.Results.AllFields.DeRham.InjectionIntoDouble

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Mixed

theorem compact_support_isDeRham : St_Core :=
  Dr.core Dr.glue Dr.kernel Dr.sum Dr.charts Dr.points Dr.descent Dr.patch Dr.cover Dr.weights Dr.stable Dr.fin Dr.model Dr.overQp Dr.union Dr.double
    Dr.into Dr.under

end MainClauses.ArithmeticGeometry.Mixed
