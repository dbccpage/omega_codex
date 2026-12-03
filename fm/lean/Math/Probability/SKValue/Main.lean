import Mathlib
import probability.sk_value.gaussian.IntegralPositiveMulGaussian
import probability.sk_value.processes.TestExpectation
import probability.sk_value.processes.ForcedExpectation
import probability.sk_value.processes.ForcedDiffusion
import probability.sk_value.equations.PolynomialForced
import probability.sk_value.evolution.HeatConvexity
import probability.sk_value.evolution.TerminalAlgebra
import probability.sk_value.evolution.TestStrip
import probability.sk_value.ground_state.MainConclusions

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
