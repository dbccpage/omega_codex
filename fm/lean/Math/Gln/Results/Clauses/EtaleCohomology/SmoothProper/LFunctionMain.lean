import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Main
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionFromSummand
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.GoodReductionMain

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Proper

theorem lFunctions : SmoothProperLFunctions ∧ GoodReduction :=
  have h := lFunctions_of_summand (summand retraction) modification
  ⟨h, goodReduction_of_hasseWeilSerre h.2.2.2.2.1⟩

end MainClauses.ArithmeticGeometry.Proper
