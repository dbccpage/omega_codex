import Mathlib
import probability.binary_sweep.Model
import probability.binary_sweep.conditional.ConditionalSign
import probability.binary_sweep.mixing.BinaryMixingBounds

namespace OAI

open scoped BigOperators

theorem binary_sweep_contraction_and_mixing :
    BinaryCoordinateSweeps.BinaryContractionTarget ∧
    (∀ d : ℕ, 0 < d → ∑ g : Equiv.Perm (BinaryCoordinateSweeps.Slot d),
      BinaryCoordinateSweeps.binaryLaw d g * BinaryCoordinateSweeps.realSign g = 0) ∧
    BinaryCoordinateSweeps.UniformSweepMixingTarget :=
  BinaryCoordinateSweeps.binary_main

end OAI
