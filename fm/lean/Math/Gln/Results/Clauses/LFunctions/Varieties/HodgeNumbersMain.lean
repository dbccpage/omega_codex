import Gln.Results.Clauses.LFunctions.Varieties.Main
import Gln.Results.Clauses.LFunctions.Varieties.HodgeNumbers
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Variety

theorem result_hodge : Result ∧ WithHodgeNumbers := ⟨result, withHodgeNumbers_of result.2.2.2.1 hodgeTate.2⟩

end MainClauses.ArithmeticGeometry.Variety
