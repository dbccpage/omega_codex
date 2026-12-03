import Mathlib
import Probability.SKValue.Gaussian.IntegralPositiveMulGaussian
import Probability.SKValue.Processes.TestExpectation
import Probability.SKValue.Processes.ForcedExpectation
import Probability.SKValue.Processes.ForcedDiffusion
import Probability.SKValue.Equations.PolynomialForced
import Probability.SKValue.Evolution.HeatConvexity
import Probability.SKValue.Evolution.TerminalAlgebra
import Probability.SKValue.Evolution.TestStrip
import Probability.SKValue.GroundState.MainConclusions

namespace OAI

namespace SKValue

theorem value_consequences :
    (∀ (W : BrownianSpace) (γ : OrderParameter) (X : ℝ → W.Ω → ℝ),
      IsMinimizer W γ → IsDiffusion W γ X → ScalarValueConclusion W γ X) ∧
    (∀ (W : BrownianSpace) (γ : OrderParameter) (X : ℝ → W.Ω → ℝ) (T : ℝ),
      0 < T → T < 1 → IsMinimizer W γ → IsDiffusion W γ X →
      FiniteGaussianConclusion W γ X T) ∧
    (∀ (W : BrownianSpace) (γ : OrderParameter),
      IsMinimizer W γ → groundStateValue = parisi W γ) := by
  exact ⟨scalar_value_target, finite_gaussian_target, ground_state_parisi_target⟩

end SKValue

end OAI
