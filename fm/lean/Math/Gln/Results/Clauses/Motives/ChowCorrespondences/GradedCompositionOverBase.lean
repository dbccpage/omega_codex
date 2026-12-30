import Gln.Results.Clauses.Motives.ChowCorrespondences.GradedGaloisDescent
import Gln.Results.Clauses.Motives.HomologicalMotives.ChowStatement

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Chow

theorem roofs_of (sheets : SheetsOfFiniteMap) (compose : GradedCorrespondenceComposition) (descent : GradedCorrespondenceDescent) : Roofs :=
  fun k X Y r c => ⟨(descent k X Y r).1 c, fun _ _ c' => GradedGaloisDescent.comp sheets compose descent c c'⟩

end MainClauses.ArithmeticGeometry.Chow
