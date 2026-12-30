import Gln.Results.Clauses.EllipticCurves.Modularity.RationalNewform
import Gln.Results.Clauses.AutomorphicForms.Newforms.Main

set_option autoImplicit false

theorem MainClauses.ArithmeticGeometry.Elliptic.st_rational : MainClauses.ArithmeticGeometry.Elliptic.St_rational :=
  MainClauses.ArithmeticGeometry.Elliptic.Rational.glue (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2.free.classical ((GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2.fields ℚ).classical MainClauses.ArithmeticGeometry.newforms
