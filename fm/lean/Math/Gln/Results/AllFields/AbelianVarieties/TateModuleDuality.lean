import Gln.Results.AllFields.AbelianVarieties.GaloisActionOnCohomology
import Gln.Results.AllFields.AbelianVarieties.Steps

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.AbelGeometry

theorem st_comparison (l : St_level) (k : St_kill) : St_comparison := fun F _ _ ℓ _ => Limit.exists_dual F ℓ l k

end MainClauses.ArithmeticGeometry.AbelGeometry
