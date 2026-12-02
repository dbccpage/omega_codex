import Mathlib
import analysis.vlasov_maxwell.local_pde.GeometryCutoffDeficitLogSum
import analysis.vlasov_maxwell.local_pde.SmoothLocalExistence
import analysis.vlasov_maxwell.continuation.PrefixUniqueness
import analysis.vlasov_maxwell.continuation.GlobalContinuation
import analysis.vlasov_maxwell.population.MagneticEstimates
import analysis.vlasov_maxwell.population.BulkSpatialUniform
import analysis.vlasov_maxwell.population.BulkReceiverScalar
import analysis.vlasov_maxwell.population.SelectedRemainder
import analysis.vlasov_maxwell.population.BulkWeightCost
import analysis.vlasov_maxwell.population.DirectExpandedLargeAngular
import analysis.vlasov_maxwell.population.DirectExpandedDeficitUniform
import analysis.vlasov_maxwell.population.DirectExpandedAssemble
import analysis.vlasov_maxwell.population.DirectExpandedTransportNear
import analysis.vlasov_maxwell.population.BulkReceiverResidual
import analysis.vlasov_maxwell.retarded.DirectMixedCover
import analysis.vlasov_maxwell.population.GoodSharedEstimates
import analysis.vlasov_maxwell.retarded.DirectSmallAbsolute
import analysis.vlasov_maxwell.retarded.DirectLorentzUniform

namespace OAI

/-! Global classical solvability and uniqueness for smooth admissible data. -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

lemma Admissible.uniform_physical_population_increment {d : Datum} (hd : Admissible d)
    (H : ℝ) :
    ∃ M A P₀ : ℝ, 0 < M ∧ 0 < A ∧
      ∀ U : ℝ, 0 < U → U ≤ H → ∀ s : Solution,
      BoundedClassicalPrefix d s U → ∀ F : PhaseFlowOn s.E s.B U,
        PopulationIncrement (fun z t => (F.flow z t).2) (tsupport d.f₀) U M A P₀ := by
  obtain ⟨M, A, P₀, hM, hA, hP₀, hinc⟩ := hd.population_increment H
  refine ⟨M, A, P₀, hM, hA, ?_⟩
  intro U hU hUH s hs F
  apply hinc s U F.flow hUH
  intro τ hτ
  exact ⟨hs.classical.restrict hτ.2.le, F.restrict hτ.2.le, rfl⟩

theorem global_classical_solution (d : Datum) (hd : Admissible d) :
    ∃ s : Solution, Classical d s ∧ SmoothOnFiniteHorizons s ∧
      ∀ s' : Solution, Classical d s' → SameNonnegativeTime s s' := by
  exact global_classical_of_uniform_physical_increment hd
    (fun H _ => hd.uniform_physical_population_increment H)

end RVM

end

end OAI
