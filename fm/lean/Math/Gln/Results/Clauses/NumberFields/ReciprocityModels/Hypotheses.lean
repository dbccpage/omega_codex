import Gln.Results.Clauses.NumberFields.ReciprocityModels.Steps
import Gln.Results.Clauses.AutomorphicForms.Transfer.Main
import Gln.Results.Clauses.GaloisRepresentations.Artin.Main
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Main
import Gln.Results.Clauses.LFunctions.RankinSelberg.Main
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Functoriality
import Gln.Functoriality.Statements.Assembly.CompletedLFunctions.Main
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.DirichletCharacter

set_option autoImplicit false

theorem MainClauses.ArithmeticGeometry.Model.inputs : MainClauses.ArithmeticGeometry.Model.ReciprocityModelsHypotheses :=
  have g := UnitarySimilitudeShimura.galoisRepWeightZeroUnitary_of_cohomology LocalLanglandsCorrespondence.Top.coh
  ⟨AutomorphicRepComparison.automorphicHypotheses_of_assumption g, AutomorphicRepresentation.mainOf g, AutomorphicRepComparison.checks, AutomorphicRepComparison.relUnique, AutomorphicRepComparison.models, CompletedLFunctionResults.completedLFunctions_main g, CompletedLFunctionResults.complementsG g, words, poles_main, pairs, grand_riemann_hypothesis_holds, transfers_holds, artin_correspondence_holds,
    isobaricReciprocity, Collection.Top.langlandsGroup.2.2⟩
