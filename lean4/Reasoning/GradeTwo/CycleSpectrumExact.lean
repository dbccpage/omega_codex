import Reasoning.GradeTwo.CycleSpectrum
import WitnessedDifference.DiscreteSchrodingerRefinement

namespace Reasoning.GradeTwo.CycleSpectrumExact

open CycleSpectrum WitnessedDifference.DiscreteSchrodingerRefinement

def rootFive : F_sqrt5 := ⟨0, 1⟩

theorem root_five_square : rootFive ^ 2 = 5 := by
  apply quadExt_ext <;> decide

theorem root_five_positive : 0 < rootFive := by
  change (0 : F_sqrt5) ≤ rootFive ∧ ¬ rootFive ≤ 0
  constructor <;> decide

theorem concentrated_ground_exact :
    (∀ a b c d : F_sqrt5, (3 - rootFive) * normSq a b c d ≤ concentratedEnergy a b c d) ∧
    concentratedEnergy 1 1 (2 + rootFive) (2 + rootFive) =
      (3 - rootFive) * normSq 1 1 (2 + rootFive) (2 + rootFive) ∧
    0 < normSq 1 1 (2 + rootFive) (2 + rootFive) :=
  concentrated_load_ground_value rootFive root_five_square root_five_positive

end Reasoning.GradeTwo.CycleSpectrumExact
