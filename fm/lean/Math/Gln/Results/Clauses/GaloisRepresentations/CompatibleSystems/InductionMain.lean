import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InductionAssembly
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Main

set_option autoImplicit false

theorem MainClauses.ArithmeticGeometry.induction : MainClauses.ArithmeticGeometry.Inductions ∧ MainClauses.ArithmeticGeometry.AlgebraicInduction :=
  ⟨MainClauses.ArithmeticGeometry.System.inductions, MainClauses.ArithmeticGeometry.System.algebraicInduction_of MainClauses.ArithmeticGeometry.isobaricReciprocity⟩
