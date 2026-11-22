import AtpuC5Circuit

set_option maxRecDepth 20000

namespace Reasoning.OperationalCensus
open AtpuC5Circuit

def digitalRows := (List.range 32).flatMap fun h =>
  (List.range 16).map fun u => network (edgeWord h) (labelWord u)

/-- OWE-4242 and OWE-4245. Every word goes through the registered named-gate
network. Residuals agree with the independent endpoint specification. -/
theorem digital_acceptance :
    (∀ h u, (network h u).residual = residualSpec h u) ∧
    digitalRows.length = 512 ∧
    digitalRows.countP (fun o => o.residual == zero) = 16 ∧
    digitalRows.countP (fun o => !o.left && !o.right) = 128 := by
  refine ⟨residuals_eq, ?_⟩
  decide

end Reasoning.OperationalCensus
