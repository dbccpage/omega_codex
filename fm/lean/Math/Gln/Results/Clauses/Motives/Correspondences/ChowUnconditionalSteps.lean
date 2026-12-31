import Gln.Results.Clauses.Motives.ChowGeometry.LinearForms
import Gln.Results.Clauses.Motives.ChowGeometry.DegreeOnFibre
import Gln.Results.Clauses.Motives.ChowGeometry.DimensionBound
import Gln.Results.Clauses.Schemes.ProjectiveSpace.LinearSegreMaps
import Gln.Results.Clauses.Motives.ChowGeometry.JacobianCriterionProjective
import Gln.Results.Clauses.Schemes.ProjectiveSpace.SecantsAndTangents
import Gln.Results.Clauses.Schemes.ProjectiveSpace.ComponentsAndSheets
import Gln.Results.Clauses.Motives.Correspondences.ChowSpreadingOut
import Gln.Results.Clauses.Motives.ChowGeometry.GraphClosure
import Gln.Results.Clauses.Schemes.ProjectiveSpace.SeparableNoetherNormalisation
import Gln.Results.Clauses.Schemes.ProjectiveSpace.FirstOrderChartAgreement
import Gln.Results.Clauses.Motives.TraceMap.IndependenceOfProjection
import Gln.Results.Clauses.Motives.ChowCohomology.LinearMaps
import Gln.Results.Clauses.Motives.Chow.DivisorIntersectionNumbers
import Gln.Results.Clauses.Motives.ChowGeometry.ProjectionFromPoint
import Gln.Results.Clauses.EtaleCohomology.ProjectiveSpace.Cohomology
import Gln.Results.Clauses.Motives.ChowCohomology.GraphClass
import Gln.Results.Clauses.Motives.ChowCohomology.Excision
import Gln.Results.Clauses.Motives.ChowCohomology.CupProduct
import Gln.Results.Clauses.Motives.ChowCohomology.LocalClass
import Gln.Results.Clauses.Motives.ChowCohomology.GenericallyEtaleTrace
import Gln.Results.Clauses.Motives.TraceMap.TopDegreeInjectivity
import Gln.Results.Clauses.Motives.TraceMap.IntegralVariety
import Gln.Results.Clauses.Motives.ChowCohomology.HyperplaneClass
import Gln.Results.Clauses.Motives.ChowCorrespondences.KeyFormula
import Gln.Results.Clauses.Motives.ChowGeometry.SplittingPrincipleGeneral
import Gln.Results.Clauses.Motives.Chow.DiagonalClass
import Gln.Results.Clauses.Motives.Chow.DiagonalIntersection
import Gln.Results.Clauses.Motives.ChowCohomology.PoincareDuality
import Gln.Results.Clauses.Motives.TraceMap.Naturality

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Chow.Leaves

theorem graph : St_graph := st_graph st_maps
theorem keep : St_keep := st_keep graph
theorem proj : St_projection := st_projection st_maps st_etale st_dimension st_forms
theorem model : St_model := st_model st_maps proj
theorem vanish : St_vanish := st_vanish st_cup
theorem space : All SpaceLevel := st_space st_maps
theorem join : All LinearMapsPreserveStableClasses := st_join st_maps vanish space
theorem generic : All Generic := st_generic space
theorem hyper : St_hyper := st_hyper st_cup st_maps vanish space (st_axes space) join
theorem prime : St_prime := st_prime st_cup proj st_degreeAt keep generic (st_injective space generic)
  (st_local graph st_degreeAt (st_match st_maps) space (st_axes space) join st_germ) (st_additive generic)
theorem degree : St_degree := st_degree st_cup st_maps proj st_degreeAt prime
theorem nonzero : St_nonzero := st_nonzero st_cup vanish (st_drop st_maps graph st_etale st_degreeAt proj st_secant st_sheets keep) st_maps prime
theorem formula : St_formula' := st_formula' st_cup st_maps graph st_secant (st_strata st_cup st_maps vanish) (st_key st_cup st_lift (st_graphClass vanish))
theorem split : St_split := st_split st_cup st_maps graph (st_flag' graph) hyper prime degree formula nonzero
theorem core : St_core := st_core st_cup st_maps graph (st_flag' graph) hyper prime degree formula nonzero
theorem duality : St_duality := st_duality st_cup st_sheets hyper prime
theorem natural : St_natural := st_natural st_cup st_sheets prime
theorem commute : St_commute := st_commute st_cup st_sheets natural duality

end MainClauses.ArithmeticGeometry.Chow.Leaves
