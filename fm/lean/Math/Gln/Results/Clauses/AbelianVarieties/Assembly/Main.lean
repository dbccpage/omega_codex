import Gln.Results.Clauses.AbelianVarieties.Assembly.InfinitePlaces
import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.DegreeOnePrimes
import Gln.Results.Clauses.AbelianVarieties.Assembly.AllClauses

set_option autoImplicit false

namespace MainClauses.AbelianCuspForms

theorem bijection_of_premises : GeneralLinearForms.AdelicTransferComparison.Transfers → CitedAbelianVarietyFacts → Weil → ClassicalFacts → TheoremB 2 → CorrespondenceFiniteAllNumberFields :=
  theorem1Finite_of_weil_classicalFacts_theoremB core decompose block_sum

theorem theorem1_of_premises : GeneralLinearForms.AdelicTransferComparison.Transfers → CitedAbelianVarietyFacts → Weil → ClassicalFacts → TheoremB 2 → RealStructure → ShimuraTaniyamaFormula → CorrespondenceAllNumberFields :=
  theorem1_of_realStructure_shimuraTaniyama (infinity (degree_one numberFieldArithmeticProperties_holds MainClauses.IntegralRep.places)) core decompose block_sum

end MainClauses.AbelianCuspForms
