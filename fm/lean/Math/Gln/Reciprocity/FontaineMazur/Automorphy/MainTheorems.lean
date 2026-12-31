import Gln.Reciprocity.FontaineMazur.Automorphy.Conditional.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.LocalGlobalCompatibility

namespace FontaineMazurTheory

open Automorphy Automorphy.Parameters

theorem hasseWeilWithTrueFactors [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity] : HasseWeilWithTrueFactors :=
  hasseWeilWithTrueFactors_of isLocalLanglands

end FontaineMazurTheory
