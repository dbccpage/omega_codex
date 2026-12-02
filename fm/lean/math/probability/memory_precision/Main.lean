import probability.memory_precision.KernelModel
import probability.memory_precision.AmbientGram
import probability.memory_precision.SharpGaussian
import probability.memory_precision.DensityPassage
import probability.memory_precision.FiniteDensity
import probability.memory_precision.MeasurableTests
import probability.memory_precision.WeightedSelection
import probability.memory_precision.WeightedImage
import probability.memory_precision.CoefficientStep
import probability.memory_precision.RealContinuation
import probability.memory_precision.StochasticContinuation
import probability.memory_precision.KernelEvaluation
import probability.memory_precision.KernelIntegral
import probability.memory_precision.SphereCaps
import probability.memory_precision.CubeGeometry
import probability.memory_precision.CubeBlock
import probability.memory_precision.CubeCaps
import probability.memory_precision.CubeContinuation
import probability.memory_precision.StochasticMass
import probability.memory_precision.PriorMeasurability
import probability.memory_precision.CubeExperiment
import probability.memory_precision.KernelCaps
import probability.memory_precision.KernelVersion
import probability.memory_precision.SeedAverage
import probability.memory_precision.KernelSphere
import probability.memory_precision.KernelAdmissibility
import probability.memory_precision.CubeArithmetic
import probability.memory_precision.KernelCube
import probability.memory_precision.RealStream
import probability.memory_precision.ZeroHorizon
import probability.memory_precision.SuccessArithmetic
import probability.memory_precision.EllipsoidSuccess
import probability.memory_precision.StreamArithmetic
import probability.memory_precision.KernelEllipsoid
import probability.memory_precision.StreamZero
import probability.memory_precision.KernelStream
import probability.memory_precision.Reflection
import probability.memory_precision.Precision
import probability.memory_precision.CubeSuccess
import probability.memory_precision.LabelTranslations
import probability.memory_precision.JointL1
import probability.memory_precision.SphericalProjection
import probability.memory_precision.PointwiseDensity
import probability.memory_precision.RadialMixture
import probability.memory_precision.BallAverages
import probability.memory_precision.GaussianConvolution
import probability.memory_precision.FiberDensity
import probability.memory_precision.DensityUniqueness
import probability.memory_precision.PointwiseMain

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
