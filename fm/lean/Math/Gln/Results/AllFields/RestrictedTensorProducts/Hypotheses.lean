import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Functoriality
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.FinitePlaces
import Gln.Functoriality.Statements.RealGroups.Casselman.Main
import Gln.Functoriality.Statements.RealGroups.Casselman.Pairing
import Gln.Functoriality.Statements.AutomorphicRepresentations.RankOneQuotientMaps
import Gln.Functoriality.Statements.AutomorphicRepresentations.StableSumOfImages
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.Uniqueness
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems

set_option autoImplicit false

theorem MainClauses.ArithmeticGeometry.FlathDecomposition.inputs : AutomorphicRepresentation.Admissibility ∧ (∃ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec) ∧ AutomorphicRepresentation.AllRec ∧ AutomorphicRepresentation.RecUnique ∧ AutomorphicRepresentation.LocUnique ∧ LanglandsQuotient.StdAll :=
  have g := UnitarySimilitudeShimura.galoisRepWeightZeroUnitary_of_cohomology LocalLanglandsCorrespondence.Top.coh
  ⟨AutomorphicRepComparison.admissible, (AutomorphicRepresentation.mainOf g).1.2.2.1, AutomorphicRepComparison.tAa (AutomorphicRepComparison.automorphicHypotheses_of_assumption g) AutomorphicRepComparison.casselmanJacquetNonvanishing_holds AutomorphicRepComparison.casselmanSubquotientIsQuotient_holds AutomorphicRepComparison.aExC AutomorphicRepComparison.constituent_has_principalSeries_subquotient, (AutomorphicRepComparison.checks2G g).2.1, AutomorphicRepComparison.checks.1, InducedModule.stdAll⟩
