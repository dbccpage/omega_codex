import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.MixedRepresentations
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.PureRepresentations
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.IntegralRepresentations
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Eigenvalues
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.GeometricRepresentations
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

theorem result : Result :=
  have unitary := st_unitary st_part (st_compact zariskiClosureProperties_holds)
  ⟨pure_of law, integral_of law, polynomials_of unitary (pure_of law), geometric_of law, cohomology_of law,
    isobaric_of isobaricReciprocity unitary (geometric_of law)⟩

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
