import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.AlgebraicTransfers
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.TensorProduct
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.Restriction
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.CliffordRestriction

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.System

theorem restrictions : Restrictions := fun _ _ _ _ h => ⟨exists_restriction h, fun _ t _ _ _ _ _ g s =>
  ⟨isGeometric_restrict t g, isSemisimple_restrict t s, matches_restrict t g⟩⟩

theorem operations_of (rec : IsobaricReciprocity) : Operations :=
  ⟨tensorProducts, restrictions, algebraicTransfers_of rec tensorProducts restrictions⟩

end MainClauses.ArithmeticGeometry.System
