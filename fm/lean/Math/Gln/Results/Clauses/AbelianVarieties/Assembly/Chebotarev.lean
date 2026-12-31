import Gln.Results.Clauses.AbelianVarieties.Assembly.FinitePlaces
import Gln.Results.Clauses.IntegralRepresentations.Assembly
import Gln.Results.Clauses.IntegralRepresentations.AdmissibleSystems
import Gln.Results.Clauses.IntegralRepresentations.RationalPrimeSum

set_option autoImplicit false

namespace MainClauses.AbelianCuspForms

open MainClauses.IntegralRep in
theorem numberFieldArithmeticProperties_of_adicSum (hraw : IntegerTracesPurityOverSubfields) (hsum : AdicPrimeSum) : NumberFieldArithmeticProperties :=
  have hsub := sub_facts places frobenius
  numberFieldArithmeticProperties_of_steps hraw (polynomial_fields hraw hsub newton trace_pow
      (conjugate_powers hraw hsub (cyclotomic_place places) embedding places series flag_charpoly irred_map split_unique iso_charpoly))
    (prime_sum hsum induce reciprocity (induced_frobenius hsub) high_degree hsub places frobenius series flag_charpoly) («matches» discr) transport

open MainClauses.IntegralRep in
theorem numberFieldArithmeticProperties_holds : NumberFieldArithmeticProperties := numberFieldArithmeticProperties_of_adicSum (raw places (sub_facts places frobenius) finite_change series flag_charpoly split_unique iso_charpoly sub) adicRepresentationSum_holds

theorem theorem1Finite_of_weil_classicalFacts_theoremB (hc : CoreFromPremises) (hd : St_decompose) (hb : St_block_sum) :
    GeneralLinearForms.AdelicTransferComparison.Transfers → CitedAbelianVarietyFacts → Weil → ClassicalFacts → TheoremB 2 → CorrespondenceFiniteAllNumberFields := theorem1Finite_of_premises hc hd hb numberFieldArithmeticProperties_holds

end MainClauses.AbelianCuspForms
