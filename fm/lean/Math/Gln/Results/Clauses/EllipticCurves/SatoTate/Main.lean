import Gln.Results.Clauses.EllipticCurves.SatoTate.Assembly
import Gln.Results.Clauses.EllipticCurves.SatoTate.Measures
import Gln.Results.Clauses.EllipticCurves.SatoTate.Portmanteau
import Gln.Results.Clauses.EllipticCurves.SatoTate.CompactSubgroupsSL2
import Gln.Results.Clauses.EllipticCurves.SatoTate.InertPrimes
import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.DefinitionFieldOnTorsion
import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.DefinitionFieldTateModule
import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.AutomorphismDefinitionField
import Gln.Results.Clauses.EllipticCurves.SatoTate.ThreeLaws
import Gln.Results.Clauses.EllipticCurves.SatoTate.IndependenceMain
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Law

theorem result : Result ∧ Words :=
  have three := st_three st_measure (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers)
  have special := st_special st_limit
  have curves := curves_of st_measure st_group st_density st_inert st_level st_limit special SatoTateMaximalCompact.result.1 three.1
  ⟨⟨curves, examples_of st_measure special curves three.2, FontaineMazurTheory.satoTateForEllipticCurves, hecke_of st_measure curves, independence⟩, words⟩

end MainClauses.ArithmeticGeometry.Law
