import Gln.Results.Clauses.AbelianVarieties.Assembly.Main
import Gln.Results.Clauses.AbelianVarieties.Assembly.HypothesesFromFaltings

set_option autoImplicit false

namespace MainClauses.AbelianCuspForms

theorem theorem1_of_faltings (h : FromFermatFiles) (t : GeneralLinearForms.AdelicTransferComparison.Transfers) (hF : Faltings) (hB : TheoremB 2) : CorrespondenceAllNumberFields :=
  have p := premises_of_faltings h hF
  theorem1_of_premises t p.1 p.2.1 p.2.2.1 hB p.2.2.2.1 p.2.2.2.2

end MainClauses.AbelianCuspForms
