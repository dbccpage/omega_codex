import Gln.Results.AllFields.SatoTate.Models
import Gln.Results.AllFields.SatoTate.NormalisedFamilies
import Gln.Results.AllFields.SatoTate.GlobalParameters
import Gln.Results.AllFields.SatoTate.Sums
import Gln.Results.AllFields.SatoTate.Groups
import Gln.Results.AllFields.SatoTate.AlgebraicFamilies
import Gln.Results.AllFields.SatoTate.Components

set_option autoImplicit false

namespace SectionsAndComplements.Close.Gb

theorem satoTate : ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], SatoTate ε rec F :=
  glue base s_normal s_twists s_parameters s_sums s_groups s_algebraic s_components

end SectionsAndComplements.Close.Gb
