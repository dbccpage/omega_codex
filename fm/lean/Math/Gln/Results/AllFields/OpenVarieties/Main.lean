import Gln.Results.AllFields.FiniteOrderAutomorphisms.NagataEquivariantCompactifications
import Gln.Results.AllFields.FiniteOrderAutomorphisms.IsotypicParts
import Gln.Results.AllFields.FiniteOrderAutomorphisms.LefschetzNumbersTrace
import Gln.Results.AllFields.OpenVarieties.Geometric
import Gln.Results.AllFields.DeRham.Kisin
import Gln.Results.AllFields.OpenVarieties.WeightsAndConstituents

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.FiniteType

theorem whole : Whole := ⟨result, fun F _ _ => ⟨geometric move Base.all Base.cont Base.unramified Base.deRham F,
  fun U u ⟨_, _, _⟩ => FlatteningTheory.nagata _ U u, equivariantCompactifications F, traces F, fun a ε rec L =>
  have r := (result F).2 a ε rec L
  isotypicParts characters F a ε rec L r.2 (traces F) fun X f U h ℓ _ i => (r.1 X f U h).elim fun _ s => (s ℓ i).1⟩⟩

end MainClauses.ArithmeticGeometry.FiniteType
