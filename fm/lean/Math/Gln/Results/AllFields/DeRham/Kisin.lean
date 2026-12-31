import Gln.Results.AllFields.WeightFiltration.Assembly
import Gln.Results.AllFields.NormalCone.Conic
import Gln.Results.AllFields.NormalCrossings.Resolution
import Gln.Results.AllFields.NormalCone.Deformation
import Gln.Results.AllFields.NormalCone.Existence
import Gln.Results.AllFields.DeRham.CohomologyOfPairs
import Gln.Results.AllFields.DeRham.CompactSupport
import Gln.Results.AllFields.NormalCone.Fibre
import Gln.Results.AllFields.MultiplicativeGroup.Main
import Gln.Results.AllFields.MultiplicativeGroup.KummerClass
import Gln.Results.AllFields.MultiplicativeGroup.Supports
import Gln.Results.AllFields.NormalCone.Restriction
import Gln.Results.AllFields.NormalCone.RemovingDivisor
import Gln.Results.AllFields.NormalCone.ReductionToSmooth

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Mixed

theorem Base.deRham : KisinDeRhamStatement :=
  have f := deformFibre deform
  Mixed.deRham (toSmooth Base.aff embed Base.shift (crossing SchemeModifications.st_chart) deformExists deform
    (step subs Base.hrs Base.etale_triple_long_exact_sequence Base.chg filt Base.rels deform f (restrict subs Base.hrs f gmVan conic)
      (gm subs Base.chg Base.rels (gmLevel subs Base.hrs Base.chg Base.rels) lift Base.all) Base.all) filt Base.towerLimitLaws_holds Base.rels Base.excOver)
    Base.spaces Resolution.normalCrossings SchemeModifications.st_family compact_support_isDeRham Base.all Base.cont Base.unramified

end MainClauses.ArithmeticGeometry.Mixed
