/-! Export-IR v2 fixture (ALEPHIR_REFACTOR_002): axiom-census negative controls.
    Deliberately contains a custom axiom and namespace-shadowed axiom names.
    Test input only; compiled into a temporary directory by the tests. -/
namespace ExpV2Base
axiom customAx : ∀ n : Nat, n = n + 0
theorem hidden1 (n : Nat) : n = n + 0 := customAx n
end ExpV2Base

namespace Fake
axiom propext : True
axiom Classical.choice : True
end Fake
