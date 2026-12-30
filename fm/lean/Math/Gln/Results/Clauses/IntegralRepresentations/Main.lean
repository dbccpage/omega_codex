import Gln.Results.Clauses.IntegralRepresentations.Assembly
import Gln.Results.Clauses.IntegralRepresentations.RationalPrimeSum
import Gln.Results.Clauses.IntegralRepresentations.OrderOfGrowth
import Gln.Results.Clauses.IntegralRepresentations.CompletionExistence

set_option autoImplicit false

namespace MainClauses.IntegralRep

theorem main : Main :=
  main_of (raw places (sub_facts places frobenius) finite_change series flag_charpoly split_unique iso_charpoly sub) adicRepresentationSum_holds
    (adicLFunctionGrowth_of_hypotheses infinity_bound places (sub_facts places frobenius) series flag_charpoly split_unique iso_charpoly) adicFamilyCompletion_holds

end MainClauses.IntegralRep
