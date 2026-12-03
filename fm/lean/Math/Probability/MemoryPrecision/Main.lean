import Probability.MemoryPrecision.KernelModel
import Probability.MemoryPrecision.AmbientGram
import Probability.MemoryPrecision.SharpGaussian
import Probability.MemoryPrecision.DensityPassage
import Probability.MemoryPrecision.FiniteDensity
import Probability.MemoryPrecision.MeasurableTests
import Probability.MemoryPrecision.WeightedSelection
import Probability.MemoryPrecision.WeightedImage
import Probability.MemoryPrecision.CoefficientStep
import Probability.MemoryPrecision.RealContinuation
import Probability.MemoryPrecision.StochasticContinuation
import Probability.MemoryPrecision.KernelEvaluation
import Probability.MemoryPrecision.KernelIntegral
import Probability.MemoryPrecision.SphereCaps
import Probability.MemoryPrecision.CubeGeometry
import Probability.MemoryPrecision.CubeBlock
import Probability.MemoryPrecision.CubeCaps
import Probability.MemoryPrecision.CubeContinuation
import Probability.MemoryPrecision.StochasticMass
import Probability.MemoryPrecision.PriorMeasurability
import Probability.MemoryPrecision.CubeExperiment
import Probability.MemoryPrecision.KernelCaps
import Probability.MemoryPrecision.KernelVersion
import Probability.MemoryPrecision.SeedAverage
import Probability.MemoryPrecision.KernelSphere
import Probability.MemoryPrecision.KernelAdmissibility
import Probability.MemoryPrecision.CubeArithmetic
import Probability.MemoryPrecision.KernelCube
import Probability.MemoryPrecision.RealStream
import Probability.MemoryPrecision.ZeroHorizon
import Probability.MemoryPrecision.SuccessArithmetic
import Probability.MemoryPrecision.EllipsoidSuccess
import Probability.MemoryPrecision.StreamArithmetic
import Probability.MemoryPrecision.KernelEllipsoid
import Probability.MemoryPrecision.StreamZero
import Probability.MemoryPrecision.KernelStream
import Probability.MemoryPrecision.Reflection
import Probability.MemoryPrecision.Precision
import Probability.MemoryPrecision.CubeSuccess
import Probability.MemoryPrecision.LabelTranslations
import Probability.MemoryPrecision.JointL1
import Probability.MemoryPrecision.SphericalProjection
import Probability.MemoryPrecision.PointwiseDensity
import Probability.MemoryPrecision.RadialMixture
import Probability.MemoryPrecision.BallAverages
import Probability.MemoryPrecision.GaussianConvolution
import Probability.MemoryPrecision.FiberDensity
import Probability.MemoryPrecision.DensityUniqueness
import Probability.MemoryPrecision.PointwiseMain

namespace OAI

universe u
namespace MemoryPrecision

open MeasureTheory
open scoped ENNReal

theorem main :
  AmbientGramStatement ∧
  FiniteDensityStatement ∧
  MeasurableTestStatement ∧
  JointL1Statement ∧
  PointwiseDensityStatement ∧
  CoefficientStepStatement ∧
  Kernel.SourceEllipsoidStatement.{u} ∧
  CubeBlockStatement ∧
  (∃ D : ℝ, Real.exp 1 ≤ D ∧ ∃ d₀ : ℕ, ∃ hd₀ : 16 ≤ d₀, ∃ c : ℝ, 0 < c ∧
    ∀ d M T : ℕ, ∀ hd : d₀ ≤ d, M ≤ d^2 → ∀ ε : ℝ, 0 < ε → ε ≤ 1/10 →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (ρ : Measure Ω), IsProbabilityMeasure ρ →
    ∀ K : Ω → MemoryPrecision.Kernel.Policy d M T,
      MemoryPrecision.Kernel.Policy.ModelAdmissible.{u} K ρ →
      MemoryPrecision.Kernel.Policy.Success K ρ
        (MemoryPrecision.Kernel.CubePrior (MemoryPrecision.Kernel.cubePrior_dimension hd₀ hd)) ε ≤
          min 1 (ENNReal.ofReal
            (D^((d/2)*(MemoryPrecision.Kernel.BlockCount T ((d/2)/4)+1)) * ε^((d/2:ℕ)/4:ℝ))) ∧
      ((∀ signal : MemoryPrecision.Kernel.Sphere d,
        (@OfNat.ofNat ℝ≥0∞ 2
          (@instOfNatAtLeastTwo ℝ≥0∞ 2 ENNReal.instAddCommMonoidWithOne.toNatCast inferInstance)) /
        (@OfNat.ofNat ℝ≥0∞ 3
          (@instOfNatAtLeastTwo ℝ≥0∞ 3 ENNReal.instAddCommMonoidWithOne.toNatCast inferInstance)) ≤
          (∫⁻ observation,
            MemoryPrecision.Kernel.Policy.experiment K
              (MemoryPrecision.Kernel.Policy.angleTest ε) (signal, observation)
            ∂ρ.prod (MemoryPrecision.Kernel.RowLaw d T))) →
        c*(d:ℝ)*Real.log (1/ε) ≤ (T:ℝ))) ∧
  (∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 0 < d₀ ∧
    ∀ d M T : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1/10 →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (ρ : Measure Ω), IsProbabilityMeasure ρ →
    ∀ L : Ω → MemoryPrecision.Kernel.Policy d M T,
      MemoryPrecision.Kernel.Policy.Admissible L ρ (MemoryPrecision.Kernel.UniformSphere d) →
      MemoryPrecision.Kernel.Policy.Success L ρ (MemoryPrecision.Kernel.UniformSphere d) ε ≤ min 1 (ENNReal.ofReal
        ((2*ε*Real.exp (C*(1+(M:ℝ)/(d:ℝ)^2)*(MemoryPrecision.Kernel.BlockCount T ((d-1)/8):ℝ)))^(((d:ℝ)-1)/2)))) :=
  ⟨ambient_gram, finite_density, measurable_test, joint_l1, pointwise_density, coefficient_step, Kernel.source_ellipsoid_success, cube_block, Kernel.source_cube_success, Kernel.source_stream_success⟩

end MemoryPrecision

end OAI
