import Reasoning.AgentFour.Legacy.BoundarySeed.Challenge3
import Reasoning.AgentFour.Legacy.ConventionPrice.Promotion
import Reasoning.AgentFour.Legacy.Cycle
import Reasoning.AgentFour.Legacy.Depth
import Reasoning.AgentFour.Legacy.DualCertificate
import Reasoning.AgentFour.Legacy.ExchangeCoefficients
import Reasoning.AgentFour.Legacy.FreshCharacters.Characters
import Reasoning.AgentFour.Legacy.Obstruction
import Reasoning.AgentFour.Legacy.ReachMeasure.Blindness
import Reasoning.AgentFour.Legacy.Reachable
import Reasoning.AgentFour.Legacy.Record
import Reasoning.AgentFour.Legacy.ResearchConservationLadder.Reachable
import Reasoning.AgentFour.Legacy.ResearchQmBridge.Instance
import Reasoning.AgentFour.Legacy.StandingCommitment.Commitment

namespace Reasoning.AgentFour.UpstreamProofs

-- OWE-6164
theorem up_reflect_not_undone_by_renaming : type_of% @BoundarySeed.reflect_not_undone_by_renaming := @BoundarySeed.reflect_not_undone_by_renaming

-- OWE-6170
theorem up_lost_fuel : type_of% @Observe.lost_fuel := @Observe.lost_fuel
theorem up_next_active_det : type_of% @Observe.next_active_det := @Observe.next_active_det

-- OWE-6172
theorem up_passage_charge_genesis : type_of% @ResearchConservationLadder.passage_charge_genesis := @ResearchConservationLadder.passage_charge_genesis
theorem up_passage_charge_const : type_of% @ResearchConservationLadder.passage_charge_const := @ResearchConservationLadder.passage_charge_const
theorem up_occDistinct_step : type_of% @ResearchConservationLadder.occDistinct_step := @ResearchConservationLadder.occDistinct_step
theorem up_dupState_unreachable : type_of% @ResearchConservationLadder.dupState_unreachable := @ResearchConservationLadder.dupState_unreachable

-- OWE-6174
theorem up_cure_kills : type_of% @ConventionPrice.cure_kills := @ConventionPrice.cure_kills
theorem up_slot_group_sections : type_of% @ConventionPrice.slot_group_sections := @ConventionPrice.slot_group_sections

-- OWE-6180
theorem up_dual_path_bound : type_of% @DualCertificate.dual_path_bound := @DualCertificate.dual_path_bound
theorem up_dual_refusal_soundness : type_of% @DualCertificate.dual_refusal_soundness := @DualCertificate.dual_refusal_soundness
theorem up_optimal_path_zero_gap : type_of% @DualCertificate.optimal_path_zero_gap := @DualCertificate.optimal_path_zero_gap

-- OWE-6190
theorem up_three_fixtures : type_of% @ExchangeCoefficients.three_fixtures := @ExchangeCoefficients.three_fixtures

-- OWE-6201
theorem up_additive_step_zero_total : type_of% @FreshCharacters.Char.additive_step_zero_total := @FreshCharacters.Char.additive_step_zero_total
theorem up_additive_trivial_total_ne_freshCount : type_of% @FreshCharacters.Char.additive_trivial_total_ne_freshCount := @FreshCharacters.Char.additive_trivial_total_ne_freshCount

-- OWE-6206
theorem up_adapter_cannot_bypass_branching : type_of% @G010.adapter_cannot_bypass_branching := @G010.adapter_cannot_bypass_branching

-- OWE-6252
theorem up_instance_information : type_of% @ResearchQmBridge.Instance.instance_information := @ResearchQmBridge.Instance.instance_information
theorem up_instance_not_knows : type_of% @ResearchQmBridge.Instance.instance_not_knows := @ResearchQmBridge.Instance.instance_not_knows

-- OWE-6257
theorem up_mu1_agree : type_of% @ReachMeasure.mu1_agree := @ReachMeasure.mu1_agree
theorem up_mu2_agree : type_of% @ReachMeasure.mu2_agree := @ReachMeasure.mu2_agree
theorem up_responses_differ : type_of% @ReachMeasure.responses_differ := @ReachMeasure.responses_differ
theorem up_of_mu2_is_blind : type_of% @ReachMeasure.of_mu2_is_blind := @ReachMeasure.of_mu2_is_blind
theorem up_separating_is_not_base_free : type_of% @ReachMeasure.separating_is_not_base_free := @ReachMeasure.separating_is_not_base_free

-- OWE-6266
theorem up_ruledMark_wf : type_of% @Reachable.ruledMark_wf := @Reachable.ruledMark_wf
theorem up_ruledMark_rules_ne : type_of% @Reachable.ruledMark_rules_ne := @Reachable.ruledMark_rules_ne
theorem up_ruledMark_unreachable : type_of% @Reachable.ruledMark_unreachable := @Reachable.ruledMark_unreachable

-- OWE-6268
theorem up_three_readers_one_runner : type_of% @Depth.three_readers_one_runner := @Depth.three_readers_one_runner

-- OWE-6269
theorem up_forget_twist : type_of% @Record.forget_twist := @Record.forget_twist

-- OWE-6272
theorem up_twist_tape : type_of% @Record.twist_tape := @Record.twist_tape
theorem up_record_is_read : type_of% @Record.record_is_read := @Record.record_is_read

-- OWE-6306
theorem up_fixpoint_reopens : type_of% @StandingCommitment.Standing.fixpoint_reopens := @StandingCommitment.Standing.fixpoint_reopens

end Reasoning.AgentFour.UpstreamProofs
