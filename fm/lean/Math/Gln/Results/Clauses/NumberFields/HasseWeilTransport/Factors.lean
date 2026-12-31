import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Steps
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.LocalFactors

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Field
open LocalFactorTransport

theorem st_factors : St_factors := fun _ _ _ _ _ σ => ⟨along_bijective σ, fun D w =>
  ⟨fun h => ⟨along_gamma σ D w h, along_epsInf σ D w h, along_isCompleted σ D w h⟩, along_analytic σ D w⟩⟩

end MainClauses.ArithmeticGeometry.Field
