import Gln.Results.AllFields.TensorInduction.Reciprocity
import Gln.Results.AllFields.LHomomorphisms.ExamplesMain
import Gln.Results.Clauses.LFunctions.Growth.Main

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Rest.TensorInduction₂ in
theorem MainClauses.ArithmeticGeometry.Rest.TensorInduction₂.result : Result :=
  ⟨Ex.result, Growth.result.2.2.1, character, lifts Ex.st, afterTransfers Ex.st, galois Ex.st⟩
