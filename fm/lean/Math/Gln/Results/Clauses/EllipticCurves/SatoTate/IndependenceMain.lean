import Gln.Results.Clauses.EllipticCurves.SatoTate.IndependenceOfEll
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Main
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GaloisMain
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Theorem

set_option autoImplicit false

theorem MainClauses.ArithmeticGeometry.Law.independence : MainClauses.ArithmeticGeometry.Law.Independence :=
  MainClauses.ArithmeticGeometry.Law.independence_of MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.result.2.2.2.1 MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.result.2.2.2.2.2 MainClauses.ArithmeticGeometry.galois_rep_definitions_comparison_holds
    (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers)
