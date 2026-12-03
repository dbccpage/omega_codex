import MeasureTheory.DyadicAvoidance.PeriodicBasic
import MeasureTheory.DyadicAvoidance.AdaptiveLabels
import MeasureTheory.DyadicAvoidance.AddressInjectivity
import MeasureTheory.DyadicAvoidance.CenterExposure
import MeasureTheory.DyadicAvoidance.CenterFailureBound
import MeasureTheory.DyadicAvoidance.CenterFirstDefault
import MeasureTheory.DyadicAvoidance.CenterNoDefaultMass
import MeasureTheory.DyadicAvoidance.CenterRouteExposure
import MeasureTheory.DyadicAvoidance.ChildDistribution
import MeasureTheory.DyadicAvoidance.ConcreteLabelMeasures
import MeasureTheory.DyadicAvoidance.ConcreteWindowAtom
import MeasureTheory.DyadicAvoidance.Construction
import MeasureTheory.DyadicAvoidance.DyadicRoutedAddresses
import MeasureTheory.DyadicAvoidance.ExceptionalCenters
import MeasureTheory.DyadicAvoidance.ExceptionalExpectation
import MeasureTheory.DyadicAvoidance.ExpectedRepair
import MeasureTheory.DyadicAvoidance.ExposureMoments
import MeasureTheory.DyadicAvoidance.ExposureUnionBound
import MeasureTheory.DyadicAvoidance.FiniteLocalHit
import MeasureTheory.DyadicAvoidance.FiniteLocalPredicate
import MeasureTheory.DyadicAvoidance.FiniteTableFirstDefault
import MeasureTheory.DyadicAvoidance.FiniteTableModel
import MeasureTheory.DyadicAvoidance.FirstDefault
import MeasureTheory.DyadicAvoidance.FirstDefaultSelection
import MeasureTheory.DyadicAvoidance.FixedScaleProbability
import MeasureTheory.DyadicAvoidance.GlobalFromPeriodic
import MeasureTheory.DyadicAvoidance.GridGeometry
import MeasureTheory.DyadicAvoidance.GridMeasure
import MeasureTheory.DyadicAvoidance.GridModelStability
import MeasureTheory.DyadicAvoidance.GridSeparation
import MeasureTheory.DyadicAvoidance.GridStability
import MeasureTheory.DyadicAvoidance.GridStabilityFin
import MeasureTheory.DyadicAvoidance.GridWindowStability
import MeasureTheory.DyadicAvoidance.LocalPredicateFactor
import MeasureTheory.DyadicAvoidance.MonotoneRepresentatives
import MeasureTheory.DyadicAvoidance.OrderedRoutePreservation
import MeasureTheory.DyadicAvoidance.OrderedRouting
import MeasureTheory.DyadicAvoidance.PackedWindowSpan
import MeasureTheory.DyadicAvoidance.PeriodicEnlargement
import MeasureTheory.DyadicAvoidance.PeriodicEnvelope
import MeasureTheory.DyadicAvoidance.PeriodicMeasure
import MeasureTheory.DyadicAvoidance.PreorderIndex
import MeasureTheory.DyadicAvoidance.RandomSetDensity
import MeasureTheory.DyadicAvoidance.RawRepair
import MeasureTheory.DyadicAvoidance.RepresentativeFailure
import MeasureTheory.DyadicAvoidance.RoutedAddressInjectivity
import MeasureTheory.DyadicAvoidance.RoutedExposure
import MeasureTheory.DyadicAvoidance.RoutedFirstDefault
import MeasureTheory.DyadicAvoidance.RoutedSetDensity
import MeasureTheory.DyadicAvoidance.RoutingBudget
import MeasureTheory.DyadicAvoidance.RoutingPath
import MeasureTheory.DyadicAvoidance.SelectedCoordinateLaw
import MeasureTheory.DyadicAvoidance.SelectorMoment
import MeasureTheory.DyadicAvoidance.StableKeyRouting
import MeasureTheory.DyadicAvoidance.StableRoutingBridge
import MeasureTheory.DyadicAvoidance.TreePreorder
import MeasureTheory.DyadicAvoidance.TreePreorderRank
import MeasureTheory.DyadicAvoidance.TreeSpanBridge
import MeasureTheory.DyadicAvoidance.TrialAddresses
import MeasureTheory.DyadicAvoidance.WindowBudgets
import MeasureTheory.DyadicAvoidance.WindowData
import MeasureTheory.DyadicAvoidance.WindowDataExistence
import MeasureTheory.DyadicAvoidance.WindowDataStability
import MeasureTheory.DyadicAvoidance.WindowExceptionalTransfer
import MeasureTheory.DyadicAvoidance.WindowFixedScale
import MeasureTheory.DyadicAvoidance.WindowLocalFactor
import MeasureTheory.DyadicAvoidance.WindowLocalHit
import MeasureTheory.DyadicAvoidance.WindowMetadata
import MeasureTheory.DyadicAvoidance.WindowPlacement
import MeasureTheory.DyadicAvoidance.WindowRecursion
import MeasureTheory.DyadicAvoidance.WindowSpanSum
import MeasureTheory.DyadicAvoidance.WindowTableModel
import MeasureTheory.DyadicAvoidance.WindowTrialAddresses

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
