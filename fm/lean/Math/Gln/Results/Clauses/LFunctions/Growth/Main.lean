import Gln.Results.Clauses.LFunctions.Growth.Families
import Gln.Results.Clauses.LFunctions.Growth.IsobaricSums
import Gln.Results.Clauses.LFunctions.Growth.FunctorialProduct
import Gln.Results.Clauses.LFunctions.Growth.VerticalStrips

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Growth in
theorem MainClauses.ArithmeticGeometry.Growth.result : MainClauses.ArithmeticGeometry.Growth.Result :=
  ⟨MainClauses.ArithmeticGeometry.words, exponents_main, allSums strips, allPairs, fun _ _ => families (moderate strips)⟩
