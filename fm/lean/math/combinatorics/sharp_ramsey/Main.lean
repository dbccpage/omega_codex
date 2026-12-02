import Mathlib
import combinatorics.sharp_ramsey.construction.PrimeConstruction
import combinatorics.sharp_ramsey.bounds.FromConstruction

namespace OAI

/-! Sharp logarithmic exponents for fixed off-diagonal Ramsey numbers. -/

section
namespace SharpLogRamsey

theorem main (s : ℕ) (hs : 6 ≤ s) : MainBounds s ∧ MainLimit s :=
  main_of_primeConstruction s hs (LowerTransfer.prime_construction (s-1) (by omega))
end SharpLogRamsey

end

end OAI
