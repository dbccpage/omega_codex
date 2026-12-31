import Gln.Results.Clauses.EtaleCohomology.SmoothProper.InertiaGoodReduction
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.UnramifiedPlaces
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.ProperBaseChange
import Gln.Results.Clauses.Schemes.Modifications.ProjectiveSpaceComparison

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Proper

theorem goodReduction_of_hasseWeilSerre : HasseWeilSerre → GoodReduction :=
  goodReduction_of (inertia fun _ _ _ _ _ _ u _ f _ => pbc u f) shrink

end MainClauses.ArithmeticGeometry.Proper
