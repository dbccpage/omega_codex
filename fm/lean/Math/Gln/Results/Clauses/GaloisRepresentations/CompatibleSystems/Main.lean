import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.IsobaricSum
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Main

set_option autoImplicit false

theorem MainClauses.ArithmeticGeometry.compatibleSystems : MainClauses.ArithmeticGeometry.CompatibleSystems :=
  MainClauses.ArithmeticGeometry.System.compatibleSystems_of ReciprocityAllWeights.base.2.2.1 MainClauses.ArithmeticGeometry.isobaricReciprocity MainClauses.ArithmeticGeometry.isobaricIndependence Collection.Top.reciprocity.2.2.2.1
