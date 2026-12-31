import Gln.Results.AllFields.WeightFiltration.Assembly
import Gln.Results.AllFields.Constituents.CharacterBounds
import Gln.Results.AllFields.Constituents.BoundsOverNumberField
import Gln.Results.AllFields.Constituents.BrauerNesbitt
import Gln.Results.AllFields.Constituents.Main
import Gln.Results.AllFields.Constituents.HodgeTateSubquotients
import Gln.Results.AllFields.OpenVarieties.Models
import Gln.Results.AllFields.Constituents.CuspForms
import Gln.Results.AllFields.WeightFiltration.NumberFields
import Gln.Results.AllFields.OpenVarieties.CohomologyLaws

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.FiniteType

theorem result : Result := fun F _ _ => ⟨words move Base.compact F, fun a ε rec L =>
  have w := weightFiltration move Base.all Base.cont (gr filt) Base.strict Base.cls Base.unramified F a ε rec L
  ⟨w, constituents characters (boundOver move (bound Base.spaces Base.devissage (smooth Proper.modification) pd)) (parts characters hodge) F
    (fun X f U h ℓ _ i => (w X f U h).elim fun _ s => (s ℓ i).1) a ε rec L⟩⟩

end MainClauses.ArithmeticGeometry.FiniteType
