import Gln.Results.AllFields.Lifts.Reduction
import Gln.Results.AllFields.Lifts.LiftComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SectionsAndComplements.Close.FunctorialLifts

theorem st_lift : St_lift := fun _ _ _ _ _ _ _ _ _ h _ _ _ alg => Lifting.lift h alg

end SectionsAndComplements.Close.FunctorialLifts
