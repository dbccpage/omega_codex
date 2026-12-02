import optimization.linear_programming.normal_subspace.Main
import optimization.linear_programming.price_game.ExtremalSign
import optimization.linear_programming.compression.ServiceTheorem

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace NormalSubspace

theorem normal_decision : Nonempty Spec :=
  normal_decision_of_primitives PriceGame.extremalSignRecovery Compression.onlineMinorCompression

end NormalSubspace
end LinearProgramming
end Optimization
end OAI
