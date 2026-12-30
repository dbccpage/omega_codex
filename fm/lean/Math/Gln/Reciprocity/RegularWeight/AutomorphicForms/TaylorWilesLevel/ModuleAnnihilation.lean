import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.LevelProjection
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
theorem mcK : WeightedShifting.HeckeOperatorCoefficientChange.McK := by
  intro L _ _ m l _ E J S E₀ q n Q Y hm fd hJ hF hTw S₂ d b j W h a I hS hcS hTW hsph hI
  exact KillingAtTaylorWilesLevel.kill_K1 partGL shP hTw.proj hJ hS hcS (fun i => (hTW.off i).1) hsph hI
end IntegralDuality
namespace WeightedShifting
theorem modcore_of (hB : CohomologyModelComparison) : ModCore := by
  intro L _ _ m l _ E J S E₀ q n Q Y hm fd hJ hF hTw S₂ d b j W h a I hS hcS hTW hsp hsph hI
  obtain ⟨a', ha', hk⟩ := IntegralDuality.KillingAtTaylorWilesLevel.kill_K1 IntegralDuality.partGL IntegralDuality.shP hTw.proj hJ hS hcS (fun i => (hTW.off i).1) hsph hI
  exact hB L m l E J S E₀ q n Q Y hm fd hJ hF hTw S₂ d b j W a' I hS hcS hTW hsp (fun i => (ha' i).trans rfl) hk
end WeightedShifting
