import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.VanishingDegree

noncomputable section
namespace WeightedShifting

theorem topDegreeVanishing_of_geoGL_of_finTop (hG : IntegralDuality.GeneralLinearGeometricData) (hP : IntegralDuality.PartGL) (hS : IntegralDuality.GeometricDatumSLevel) (hF : IntegralDuality.FinTop) : CohomologyVanishesAboveTopDegree := by
  intro L _ _ m l _ E J S E₀ q n Q Y hm hE hJ hFl hT d b j W hj f
  exact IntegralDuality.TaylorWilesLevelVanishing.kill hG hP hS hF hm hJ hT b j W hj f

theorem topDegreeVanishing_holds : CohomologyVanishesAboveTopDegree := topDegreeVanishing_of_geoGL_of_finTop IntegralDuality.generalLinear_geometricData IntegralDuality.partGL IntegralDuality.pullS IntegralDuality.finTop_holds

end WeightedShifting
