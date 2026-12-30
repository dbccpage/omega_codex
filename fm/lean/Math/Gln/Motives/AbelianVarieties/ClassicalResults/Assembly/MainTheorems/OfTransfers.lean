import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.OfFirstHypotheses
import Gln.Results.Clauses.AbelianVarieties.Assembly.MainFromFaltings
import Gln.Results.Clauses.AbelianVarieties.Assembly.GeometricTheorems
import Gln.Results.Clauses.AbelianVarieties.Assembly.ComparisonOfStatements

namespace AbelianMotives.ClassicalResults₂

theorem theorem1_of_transfers (t : GeneralLinearForms.AdelicTransferComparison.Transfers) (K : Known₁) : MainClauses.AbelianCuspForms.CorrespondenceAllNumberFields :=
  MainClauses.AbelianCuspForms.theorem1_of_faltings MainClauses.AbelianCuspForms.fromFermatFiles t K.faltings (MainClauses.AbelianCuspForms.twoAdic_hypothesis_of_shtuka_formulation (abelianVarieties₁ K).1)

end AbelianMotives.ClassicalResults₂
