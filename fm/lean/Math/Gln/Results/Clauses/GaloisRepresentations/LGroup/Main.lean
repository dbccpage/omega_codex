import Gln.Results.Clauses.GaloisRepresentations.LGroup.Representations
import Gln.Results.Clauses.GaloisRepresentations.LGroup.HolomorphicAlgebraic
import Gln.Results.Clauses.GaloisRepresentations.LGroup.ShapiroLemma
import Gln.Results.Clauses.GaloisRepresentations.LGroup.GeometricCriterion
import Gln.Results.Clauses.GaloisRepresentations.LGroup.BuzzardGee
import Gln.Results.Clauses.GaloisRepresentations.LGroup.SatakeParameters
import Gln.Results.Clauses.GaloisRepresentations.LGroup.SerreFactors
import Gln.Results.Clauses.GaloisRepresentations.LGroup.AsaiLifts
import Gln.Results.Clauses.GaloisRepresentations.LGroup.SymmetricExteriorSquares
import Gln.Results.Clauses.AutomorphicForms.Functoriality.PropertiesMain
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Main

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations in
theorem MainClauses.ArithmeticGeometry.lGroups : Words ∧ LGroupGaloisRepresentationsTheorem :=
  have T := transfers_holds
  have ex := exactLifts.2.2.1
  have C := exactLifts.2.2.2.2.2.2.1
  have G := LGroupGaloisRepresentations.geometric representations shapiro
  ⟨words, exactLiftsMore.2, T, functionalEquation, LGroupGaloisRepresentations.algebraic, representations, shapiro, G,
    buzzardGee shapiro G ex isobaricReciprocity fun _ _ _ _ _ _ _ => of_isomorphic, satake C, functorial ex C LGroupGaloisRepresentations.algebraic G,
    serre functionalEquation.2.2.2.2.1 poles_main.2.2.2.2 serreFactorsAreAutomorphic serreFactorsOfExact Collection.Top.langlandsGroup.2.2.rootNumber grand_riemann_hypothesis_holds.2.2.2.1
      fun F _ ℓ n _ ρ => (words.2.2.2.2.2.1.tate F ℓ n ρ).1,
    inductions LGroupGaloisRepresentations.algebraic representations C T.2.2.2.2.2.2.2.2.2.2.2.2.1 T.2.2.2.1,
    asai T C exactOperations.2.2.2.1 poles_main.2.2.2.1 LGroupGaloisRepresentations.algebraic representations, squares exactLiftsMore.2 T poles_main isobaricReciprocity⟩
