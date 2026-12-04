import L1U1SelectorOtherSegment
import MinimaxRecovery
import Handoffs.LggrForest.ForestAcyclicity

/-! Replay the exact finite rotation, midpoint, and forest declarations. -/
namespace Reasoning.ArchivedGradeOne

open L1U1SelectorOtherSegment

theorem circle_generator :
    (∀ x y : Fin 7, ((x.val*x.val + y.val*y.val) % 7 == 1) = isPower x.val y.val) ∧
    [((1,0):Nat × Nat),(2,2),(0,1),(5,2),(6,0),(5,5),(0,6),(2,5)].map (fun a => mul a g) =
       [(2,2),(0,1),(5,2),(6,0),(5,5),(0,6),(2,5),(1,0)] ∧
    allDistinct [(1,0),(2,2),(0,1),(5,2),(6,0),(5,5),(0,6),(2,5)] = true ∧
    (8 = 7+1 ∧ 8 ≠ 4) :=
  ⟨solutions_iff,by decide,eight_distinct,eight⟩

open WitnessedDifference WitnessedDifference.LocalCalculus FiniteHermitianization
theorem midpoint (a b t : Q) (lower : a ≤ t) (upper : t ≤ b) :
    mag (t-half (a+b)) ≤ half (b-a) := LggrMinimaxRecovery.interval_midpoint_bound a b t lower upper

theorem pair_bound (a b c e : Q) (left : mag (a-c) ≤ e) (right : mag (b-c) ≤ e) :
    mag (b-a) ≤ e+e := LggrMinimaxRecovery.rational_pair_bound a b c e left right

open LggrForestAcyclicity

theorem audited_acyclic_integer_exact (es : List DetectorCarrierCollapse.WEdge)
    (h : Acyclic (DetectorCarrierCollapse.shape es)) : DetectorCarrierCollapse.Exact es :=
  LggrForestAcyclicity.acyclic_integer_exact es h

theorem audited_acyclic_rational_exact (es : List LggrRationalForest.Edge)
    (h : Acyclic (LggrRationalForest.shape es)) :
    ∃ p : Nat → FiniteHermitianization.Q, ∀ e∈es, e.value=p e.tgt-p e.src :=
  LggrForestAcyclicity.acyclic_rational_exact es h

theorem audited_parallel_edges_rejected : acyclicB [(0,1),(1,0)]=false :=
  LggrForestAcyclicity.parallel_edges_rejected

theorem audited_triangle_rejected : acyclicB [(0,1),(1,2),(2,0)]=false :=
  LggrForestAcyclicity.triangle_rejected

end Reasoning.ArchivedGradeOne
