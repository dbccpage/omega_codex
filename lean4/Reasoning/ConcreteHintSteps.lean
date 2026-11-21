import ConcreteHintDPO
import ConcretePromptRewrite

namespace Reasoning.ConcreteHintSteps

-- OWE-3390

theorem identity_complement_pushout : type_of% @Woland.ConcreteHintDPO.identity_complement_pushout :=
  @Woland.ConcreteHintDPO.identity_complement_pushout

-- OWE-3391

theorem hint_rank_decreases : type_of% @Woland.ConcretePromptRewrite.hint_rank_decreases :=
  @Woland.ConcretePromptRewrite.hint_rank_decreases

theorem hint_deterministic : type_of% @Woland.ConcretePromptRewrite.hint_deterministic :=
  @Woland.ConcretePromptRewrite.hint_deterministic

theorem hint_locally_confluent : type_of% @Woland.ConcretePromptRewrite.hint_locally_confluent :=
  @Woland.ConcretePromptRewrite.hint_locally_confluent

theorem hint_confluent : type_of% @Woland.ConcretePromptRewrite.hint_confluent :=
  @Woland.ConcretePromptRewrite.hint_confluent

end Reasoning.ConcreteHintSteps
