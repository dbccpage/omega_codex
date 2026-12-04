import FiniteAuthority
import DegreeSeparation
import Proposal
import ResidualNonCreation

namespace Reasoning.FiniteReadoutLaws

-- OWE-3416

theorem lggr_has_global_split : type_of% @FiniteAuthority.lggr_has_global_split :=
  @FiniteAuthority.lggr_has_global_split

-- OWE-3445

theorem c3_degree_separation_instance : type_of% @PaperFOC006.c3_degree_separation_instance :=
  @PaperFOC006.c3_degree_separation_instance

-- OWE-3446

theorem squaredAggregate_sign_collision : type_of% @PaperFOC006.squaredAggregate_sign_collision :=
  @PaperFOC006.squaredAggregate_sign_collision

-- OWE-3447

theorem pathOk_erase : type_of% @OperatorProposal.pathOk_erase :=
  @OperatorProposal.pathOk_erase

-- OWE-3448

theorem same_phi_split_by_translation : type_of% @OperatorProposal.same_phi_split_by_translation :=
  @OperatorProposal.same_phi_split_by_translation

-- OWE-3449

theorem translation_splits_kernel : type_of% @OperatorProposal.translation_splits_kernel :=
  @OperatorProposal.translation_splits_kernel

-- OWE-3450

theorem obstruction_cannot_pass_truthful_guards : type_of% @OmegaCore.ResidualClosureLayer.obstruction_cannot_pass_truthful_guards :=
  @OmegaCore.ResidualClosureLayer.obstruction_cannot_pass_truthful_guards

end Reasoning.FiniteReadoutLaws
