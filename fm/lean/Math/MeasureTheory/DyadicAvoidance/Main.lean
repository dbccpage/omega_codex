import measure_theory.dyadic_avoidance.PeriodicBasic
import measure_theory.dyadic_avoidance.AdaptiveLabels
import measure_theory.dyadic_avoidance.AddressInjectivity
import measure_theory.dyadic_avoidance.CenterExposure
import measure_theory.dyadic_avoidance.CenterFailureBound
import measure_theory.dyadic_avoidance.CenterFirstDefault
import measure_theory.dyadic_avoidance.CenterNoDefaultMass
import measure_theory.dyadic_avoidance.CenterRouteExposure
import measure_theory.dyadic_avoidance.ChildDistribution
import measure_theory.dyadic_avoidance.ConcreteLabelMeasures
import measure_theory.dyadic_avoidance.ConcreteWindowAtom
import measure_theory.dyadic_avoidance.Construction
import measure_theory.dyadic_avoidance.DyadicRoutedAddresses
import measure_theory.dyadic_avoidance.ExceptionalCenters
import measure_theory.dyadic_avoidance.ExceptionalExpectation
import measure_theory.dyadic_avoidance.ExpectedRepair
import measure_theory.dyadic_avoidance.ExposureMoments
import measure_theory.dyadic_avoidance.ExposureUnionBound
import measure_theory.dyadic_avoidance.FiniteLocalHit
import measure_theory.dyadic_avoidance.FiniteLocalPredicate
import measure_theory.dyadic_avoidance.FiniteTableFirstDefault
import measure_theory.dyadic_avoidance.FiniteTableModel
import measure_theory.dyadic_avoidance.FirstDefault
import measure_theory.dyadic_avoidance.FirstDefaultSelection
import measure_theory.dyadic_avoidance.FixedScaleProbability
import measure_theory.dyadic_avoidance.GlobalFromPeriodic
import measure_theory.dyadic_avoidance.GridGeometry
import measure_theory.dyadic_avoidance.GridMeasure
import measure_theory.dyadic_avoidance.GridModelStability
import measure_theory.dyadic_avoidance.GridSeparation
import measure_theory.dyadic_avoidance.GridStability
import measure_theory.dyadic_avoidance.GridStabilityFin
import measure_theory.dyadic_avoidance.GridWindowStability
import measure_theory.dyadic_avoidance.LocalPredicateFactor
import measure_theory.dyadic_avoidance.MonotoneRepresentatives
import measure_theory.dyadic_avoidance.OrderedRoutePreservation
import measure_theory.dyadic_avoidance.OrderedRouting
import measure_theory.dyadic_avoidance.PackedWindowSpan
import measure_theory.dyadic_avoidance.PeriodicEnlargement
import measure_theory.dyadic_avoidance.PeriodicEnvelope
import measure_theory.dyadic_avoidance.PeriodicMeasure
import measure_theory.dyadic_avoidance.PreorderIndex
import measure_theory.dyadic_avoidance.RandomSetDensity
import measure_theory.dyadic_avoidance.RawRepair
import measure_theory.dyadic_avoidance.RepresentativeFailure
import measure_theory.dyadic_avoidance.RoutedAddressInjectivity
import measure_theory.dyadic_avoidance.RoutedExposure
import measure_theory.dyadic_avoidance.RoutedFirstDefault
import measure_theory.dyadic_avoidance.RoutedSetDensity
import measure_theory.dyadic_avoidance.RoutingBudget
import measure_theory.dyadic_avoidance.RoutingPath
import measure_theory.dyadic_avoidance.SelectedCoordinateLaw
import measure_theory.dyadic_avoidance.SelectorMoment
import measure_theory.dyadic_avoidance.StableKeyRouting
import measure_theory.dyadic_avoidance.StableRoutingBridge
import measure_theory.dyadic_avoidance.TreePreorder
import measure_theory.dyadic_avoidance.TreePreorderRank
import measure_theory.dyadic_avoidance.TreeSpanBridge
import measure_theory.dyadic_avoidance.TrialAddresses
import measure_theory.dyadic_avoidance.WindowBudgets
import measure_theory.dyadic_avoidance.WindowData
import measure_theory.dyadic_avoidance.WindowDataExistence
import measure_theory.dyadic_avoidance.WindowDataStability
import measure_theory.dyadic_avoidance.WindowExceptionalTransfer
import measure_theory.dyadic_avoidance.WindowFixedScale
import measure_theory.dyadic_avoidance.WindowLocalFactor
import measure_theory.dyadic_avoidance.WindowLocalHit
import measure_theory.dyadic_avoidance.WindowMetadata
import measure_theory.dyadic_avoidance.WindowPlacement
import measure_theory.dyadic_avoidance.WindowRecursion
import measure_theory.dyadic_avoidance.WindowSpanSum
import measure_theory.dyadic_avoidance.WindowTableModel
import measure_theory.dyadic_avoidance.WindowTrialAddresses

namespace OAI

noncomputable section

namespace Problem310

theorem periodic_hitting_set :
    ∀ p : ℝ, 0 < p → p < 1 → ∃ H : Set ℝ, IsOpen H ∧ OnePeriodic H ∧ periodDensity H ≤ ENNReal.ofReal (6 * p) ∧ ∀ x t : ℝ, t ∈ Set.Icc (1 : ℝ) 2 → ∃ n : ℕ, 1 ≤ n ∧ x + t * dyadicPoint n ∈ H := by
  intro p hp hp1
  obtain ⟨M, d, R, hM, hd, hR, _, hsurvival, hbudget⟩ :=
    RoutingBudget.exists_nondefault_parameters p hp hp1
  obtain ⟨g, hg, hgeo⟩ := exists_windowData_selector_stability M d p hp
  let W := WindowConstruction.windowData (M + 1) d g R (by omega) hR
  obtain ⟨G, hG, hGp, hbad, hstable⟩ := hgeo R W
  apply Construction.periodic_hitting_of_window_failure W p hp hp1 G hG hbad
  intro x hx
  apply CenterFailureBound.raw_failure_le_of_outcome_center_atoms
    (FiniteTableModel.selectorEndpoints W) (FiniteTableModel.terminalEndpoints W)
    p hp.le hp1.le
    (RoutedSetDensity.routedSet (FiniteTableModel.selectorEndpoints W)
      (FiniteTableModel.terminalEndpoints W)) (Set.Ici 1) x
    (RoutingBudget.ennreal_survival_lt hp M d hsurvival).le
  intro ξ hξ
  apply ConcreteWindowAtom.raw_failure_on_good_atom W hM p hp.le hp1.le
    (fun r hr N hN => (hbudget r hr N hN).le) x ?_ ξ hξ
  intro P i n hn t ht ω
  exact (hstable x hx P i n hn t ht ω).symm

theorem dyadic_affine_avoidance :
    ∀ η : ℝ, 0 < η → η < 1 → ∃ E : Set ℝ, E ⊆ Set.Icc (0 : ℝ) 1 ∧ IsCompact E ∧ MeasureTheory.volume E > ENNReal.ofReal (1 - η) ∧ ∀ x s : ℝ, s ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ x + s * dyadicPoint n ∉ E := by
  exact Problem310Support.avoidance_of_periodic_hitting periodic_hitting_set

end Problem310

end

end OAI
