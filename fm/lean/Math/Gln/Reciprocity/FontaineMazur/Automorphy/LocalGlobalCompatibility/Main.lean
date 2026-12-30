import Gln.Reciprocity.FontaineMazur.Automorphy.LocalGlobalCompatibility.Assembly
import Gln.Reciprocity.FontaineMazur.Automorphy.Main
import Gln.Reciprocity.FontaineMazur.DeRham.Main
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Main
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Main
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Main

namespace FontaineMazurTheory

theorem geometricRepresentationsMatchEverywhere [Automorphy.Borrowed] [Inputs.EllipticCurves] :
    GeometricRepresentationsMatchEverywhere :=
  geometricRepresentationsMatchEverywhere_of geometricRepresentationsAreArithmetic pureRepresentationsAreAutomorphic
    Local.Parameters.matchAwayFromEll Local.Parameters.matchAtEll Local.Hodge.matchOfWeights

end FontaineMazurTheory
