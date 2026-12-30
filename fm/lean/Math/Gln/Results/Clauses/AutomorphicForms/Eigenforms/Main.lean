import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Assembly
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.IntegrabilityModuloCentre
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.CasimirEigenvalue
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.LocalTemperedness
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.ArtinRepresentations

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Eigen in
theorem MainClauses.ArithmeticGeometry.Eigen.result : MainClauses.ArithmeticGeometry.Eigen.Result := glue s_centre s_casimir s_local s_artin
