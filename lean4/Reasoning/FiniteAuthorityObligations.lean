import FiniteAuthority
import DegreeSeparation
import ResidualNonCreation

namespace Reasoning.FiniteAuthorityObligations

-- OWE-4591
open FiniteAuthority

theorem counterfeit_status (halted residual surface : Bool) (gates witness : Option Bool) :
    evalCounterfeit halted residual surface gates witness =
      (if !halted then .proposalOnly
       else if residual then (if surface then .counterfeitRefusal else .verifierRefusal)
       else match gates with
         | none => .nonAuthorityHalt
         | some false => if surface then .counterfeitRefusal else .gateRefusal
         | some true => match witness with
           | none => .checklistCertified
           | some false => .counterfeitRefusal
           | some true => .authority) := rfl

-- OWE-4592
theorem halt_status (halted : Bool) (gates witness : Option Bool) :
    evalHalt halted gates witness =
      (if !halted then .proposalOnly
       else match gates with
         | none => .nonAuthorityHalt
         | some false => .refusal
         | some true => match witness with
           | none => .checklistCertified
           | some false => .refusal
           | some true => .authority) := rfl

-- OWE-4593
theorem increase_formula : type_of% @FiniteAuthority.increase_formula :=
  @FiniteAuthority.increase_formula

theorem demo_refined : type_of% @FiniteAuthority.demo_refined :=
  @FiniteAuthority.demo_refined

theorem demo_increase : type_of% @FiniteAuthority.demo_increase :=
  @FiniteAuthority.demo_increase

theorem demo_formula : type_of% @FiniteAuthority.demo_formula :=
  @FiniteAuthority.demo_formula

-- OWE-4594
theorem two_point_lggr : type_of% @FiniteAuthority.two_point_lggr :=
  @FiniteAuthority.two_point_lggr

theorem two_point_has_split : type_of% @FiniteAuthority.two_point_has_split :=
  @FiniteAuthority.two_point_has_split

theorem three_point_not_lggr : type_of% @FiniteAuthority.three_point_not_lggr :=
  @FiniteAuthority.three_point_not_lggr

-- OWE-4633
theorem c1_local_green_not_gamma2_global : type_of% @PaperFOC006.c1_local_green_not_gamma2_global :=
  @PaperFOC006.c1_local_green_not_gamma2_global

-- OWE-4634
theorem contextual_local_green_not_global_gate : type_of% @PaperFOC006.contextual_local_green_not_global_gate :=
  @PaperFOC006.contextual_local_green_not_global_gate

-- OWE-4635
theorem degreeDsl_local_green_not_global_gate : type_of% @PaperFOC006.degreeDsl_local_green_not_global_gate :=
  @PaperFOC006.degreeDsl_local_green_not_global_gate

-- OWE-4636
theorem diagnostic_local_green_not_acceptance_authority : type_of% @PaperFOC006.diagnostic_local_green_not_acceptance_authority :=
  @PaperFOC006.diagnostic_local_green_not_acceptance_authority

-- OWE-4637
theorem localGreenGlobalRed_context_obstruction_of_witness : type_of% @PaperFOC006.PrimitiveDifference.localGreenGlobalRed_context_obstruction_of_witness :=
  @PaperFOC006.PrimitiveDifference.localGreenGlobalRed_context_obstruction_of_witness

-- OWE-4638
theorem no_eval_no_acceptance : type_of% @PaperFOC006.no_eval_no_acceptance :=
  @PaperFOC006.no_eval_no_acceptance

-- OWE-4666
theorem bridge_mutual_exclusion : type_of% @OmegaCore.ResidualClosureLayer.bridge_mutual_exclusion :=
  @OmegaCore.ResidualClosureLayer.bridge_mutual_exclusion

-- OWE-4667
theorem cochain_bridge_obstruction_not_auth_s : type_of% @OmegaCore.ResidualClosureLayer.cochain_bridge_obstruction_not_auth_s :=
  @OmegaCore.ResidualClosureLayer.cochain_bridge_obstruction_not_auth_s

-- OWE-4668
theorem diagnostic_not_auth_s : type_of% @OmegaCore.ResidualClosureLayer.diagnostic_not_auth_s :=
  @OmegaCore.ResidualClosureLayer.diagnostic_not_auth_s

-- OWE-4669
theorem is_auth_s_factors_through_is_auth : type_of% @OmegaCore.ResidualClosureLayer.is_auth_s_factors_through_is_auth :=
  @OmegaCore.ResidualClosureLayer.is_auth_s_factors_through_is_auth

-- OWE-4670
theorem nat_residual_auth_empty : type_of% @OmegaCore.ResidualClosureLayer.nat_residual_auth_empty :=
  @OmegaCore.ResidualClosureLayer.nat_residual_auth_empty

-- OWE-4671
theorem residual_not_auth : type_of% @OmegaCore.ResidualClosureLayer.residual_not_auth :=
  @OmegaCore.ResidualClosureLayer.residual_not_auth

end Reasoning.FiniteAuthorityObligations
