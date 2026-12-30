import Gln.Results.Clauses.GaloisRepresentations.LGroup.ParameterExtension
import Gln.Results.Clauses.GaloisRepresentations.LGroup.CyclicDescent
import Gln.Results.Clauses.GaloisRepresentations.LGroup.CliffordTheory
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Main

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations in
theorem MainClauses.ArithmeticGeometry.descents : Words ∧ Descents :=
  ⟨words, transfers_holds, exactOperations.2, extension transfers_holds isobaricReciprocity operations, cyclicDescent transfers_holds,
    clifford transfers_holds transfers_formal exactOperations.2.2.2.1, otherForms grand_riemann_hypothesis_holds⟩
