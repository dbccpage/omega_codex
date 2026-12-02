import optimization.linear_programming.price_game.ControlCampaignInit
import optimization.linear_programming.price_game.ControlWireCombined

/-! First-order entry into the complete public campaign. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Control
namespace Native

open ExactQuantumFactoring.BitStackProgram Procedure

noncomputable def initialPCP : Procedure eiPad Wire.combinedCode (fun i => Driver.PC.campaign
    (startCampaign i.goods i.range i.anchor.val (Campaign.rounds i.goods i.range))) :=
  ((prepend Wire.campaignCursorCode [false]).comp startFromPublicP).result (by intro _; rfl)

end Native
end Control
end PriceGame
end LinearProgramming
end Optimization
end OAI
