import Mathlib
import analysis.brown_measure.Determinant
import analysis.brown_measure.Dirac
import analysis.brown_measure.Orbit
import analysis.brown_measure.Resolvent
import analysis.finite_factor.Main

namespace OAI

noncomputable section
open MeasureTheory
namespace FiniteFactor

theorem productBrown : ProductBrownClaim := by
  intro θ hθ
  refine ⟨inferInstance, dirac_zero_support_compact, ?_⟩
  intro z
  rw [expLogPotential_dirac_zero]
  by_cases hz : z = 0
  · subst z
    simp only [map_zero, sub_zero, norm_zero, ENNReal.ofReal_zero]
    exact sourceOperator_determinant_zero θ hθ
  · exact sourceResolvent_determinant θ hθ hz
end FiniteFactor

end

end OAI
