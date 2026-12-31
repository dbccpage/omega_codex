import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.Charts
import Gln.Reciprocity.RegularWeight.Families.Classicality.ZeroFormQuotient
import Gln.Reciprocity.RegularWeight.Families.Classicality.AnnihilatorChain
import Gln.Reciprocity.RegularWeight.Families.WeightFlag.ChangeOfFrame
import Gln.Reciprocity.RegularWeight.Families.WeightFlag.CoordinateDerivatives
import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.FormKernel
import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.HomotopyIdentities
import Gln.Reciprocity.RegularWeight.Families.WeightFlag.MonomialSpan
import Gln.Reciprocity.RegularWeight.Families.WeightFlag.BlockTriangularForm
import Gln.Reciprocity.RegularWeight.Families.Classicality.PartialWeights

namespace PhiModuleTheory.O

theorem weightFlag_of_gauge (hV : VGauge) : PartialFormsFlag := flagDOf formKerD reprD hV jGauge partEx gaugeFlag

theorem partGenV (hV : VGauge) : PartGen := partGenOf formKerD partialDifferentialEquivariant_holds torsD reprD chartD (weightFlag_of_gauge hV)

theorem clEndV (hV : VGauge) : ClEnd :=
  clEndOf (passOneOf (weightFlag_of_gauge hV)) (partGenV hV) formKer torsT0 fHypEx satLev

end PhiModuleTheory.O
