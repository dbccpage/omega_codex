import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Steps
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.ExistenceConjugacy

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

theorem st_good : St_Zar → MostowSelfAdjoint → St_SelfAdj → St_Split → St_Image → St_Step → St_Good :=
  fun hZ hM hA hS hI hT _ _ _ H hH => (Good.exists_good hZ hM hA hS hI hT H hH).elim fun _ h => Good.main hZ h

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
