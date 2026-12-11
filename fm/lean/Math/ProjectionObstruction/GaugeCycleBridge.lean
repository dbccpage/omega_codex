import Aleph.«0.4.1.12.2.CycleQuotient»
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import ProjectionObstruction.GaugeClassificationMathlib

/-!
# Cycle quotient bridge

Casting the integer circulation and costs into the reals preserves their
values. The integer single-edge minimizers attain the greatest lower bounds
of the corresponding real cost sets.

AuthorityEffect: None.
-/

namespace ProjectionObstruction.GaugeCycleBridge

open scoped BigOperators

theorem cast_natAbs (z : Int) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem hahn_banach_supplies_the_norming_functional
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : V) (hu : ‖u‖ = 1) :
    ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ f u = 1 :=
  GaugeClassificationMathlib.norming_functional_from_hahn_banach u hu

theorem finSum_cast {n : Nat} (η : Fin n → Int) :
    (Aleph.CycleQuotient.finSum η : ℝ) = ∑ i : Fin n, (η i : ℝ) := by
  induction n with
  | zero => simp [Aleph.CycleQuotient.finSum]
  | succ n ih =>
    rw [Aleph.CycleQuotient.finSum, Int.cast_add, ih, Fin.sum_univ_succ]

theorem finSumNat_cast {n : Nat} (f : Fin n → Nat) :
    (Aleph.CycleQuotient.finSumNat f : ℝ) = ∑ i : Fin n, (f i : ℝ) := by
  induction n with
  | zero => simp [Aleph.CycleQuotient.finSumNat]
  | succ n ih =>
    rw [Aleph.CycleQuotient.finSumNat, Nat.cast_add, ih, Fin.sum_univ_succ]

theorem circulation_of_integer_cochain {n : Nat} (η : Fin n → Int) :
    GaugeClassificationMathlib.cycleCirculation (fun e : Fin n => (η e : ℝ)) =
      (Aleph.CycleQuotient.finSum η : ℝ) := by
  unfold GaugeClassificationMathlib.cycleCirculation
  exact (finSum_cast η).symm

theorem singleEdge_cast {n : Nat} (e0 : Fin n) (S : Int) :
    (fun e : Fin n => (Aleph.CycleQuotient.singleEdge e0 S e : ℝ)) =
      GaugeClassificationMathlib.singleEdgeCochain e0 (S : ℝ) := by
  funext e
  by_cases he : e = e0 <;>
    simp [Aleph.CycleQuotient.singleEdge, GaugeClassificationMathlib.singleEdgeCochain, he]

theorem l1Cost_eq_normalizedCycleCost {n : Nat} (η : Fin n → Int) :
    (Aleph.CycleQuotient.l1Cost η : ℝ) =
      GaugeClassificationMathlib.normalizedCycleCost (fun e : Fin n => (η e : ℝ)) := by
  rw [Aleph.CycleQuotient.l1Cost, finSumNat_cast]
  unfold GaugeClassificationMathlib.normalizedCycleCost
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [cast_natAbs, Real.norm_eq_abs]

theorem integer_attainment_matches_real_glb {n : Nat} (e0 : Fin n) (S : Int) :
    IsGLB
        (GaugeClassificationMathlib.normalizedCycleCostSet (E := Fin n) (S : ℝ))
        ‖(S : ℝ)‖ ∧
      (∀ η : Fin n → Int, Aleph.CycleQuotient.finSum η = S →
        ‖(S : ℝ)‖ ≤ (Aleph.CycleQuotient.l1Cost η : ℝ)) ∧
      (Aleph.CycleQuotient.l1Cost (Aleph.CycleQuotient.singleEdge e0 S) : ℝ) =
        ‖(S : ℝ)‖ := by
  refine ⟨GaugeClassificationMathlib.normalized_cycle_quotient e0 (S : ℝ), ?_, ?_⟩
  · intro η hη
    have hnat := (Aleph.CycleQuotient.normalized_cycle_quotient e0 S).1 η hη
    have hcast : (S.natAbs : ℝ) ≤ (Aleph.CycleQuotient.l1Cost η : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [cast_natAbs, Real.norm_eq_abs] using hcast
  · rw [l1Cost_eq_normalizedCycleCost, singleEdge_cast,
      GaugeClassificationMathlib.cost_singleEdgeCochain_normalized]

theorem weightedCost_eq_real {n : Nat} (w : Fin n → Nat) (η : Fin n → Int) :
    (Aleph.CycleQuotient.weightedCost w η : ℝ) =
      GaugeClassificationMathlib.weightedCycleCost (fun e => (w e : ℝ))
        (fun e => (η e : ℝ)) := by
  rw [Aleph.CycleQuotient.weightedCost, finSumNat_cast]
  unfold GaugeClassificationMathlib.weightedCycleCost
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [Nat.cast_mul, cast_natAbs, Real.norm_eq_abs]

theorem integer_weighted_attainment_matches_real_glb
    {n : Nat} (w : Fin n → Nat) (eMin : Fin n) (S : Int)
    (hmin : ∀ e, w eMin ≤ w e) :
    IsGLB
        (GaugeClassificationMathlib.cycleCostSet (fun e => (w e : ℝ)) (S : ℝ))
        ((w eMin : ℝ) * ‖(S : ℝ)‖) ∧
      (∀ η : Fin n → Int, Aleph.CycleQuotient.finSum η = S →
        (w eMin : ℝ) * ‖(S : ℝ)‖ ≤ (Aleph.CycleQuotient.weightedCost w η : ℝ)) ∧
      (Aleph.CycleQuotient.weightedCost w (Aleph.CycleQuotient.singleEdge eMin S) : ℝ) =
        (w eMin : ℝ) * ‖(S : ℝ)‖ := by
  have hnonneg : 0 ≤ (w eMin : ℝ) := Nat.cast_nonneg _
  have hminR : ∀ e, (w eMin : ℝ) ≤ (w e : ℝ) := fun e => Nat.cast_le.mpr (hmin e)
  refine ⟨GaugeClassificationMathlib.weighted_cycle_quotient _ eMin (S : ℝ) hnonneg hminR, ?_, ?_⟩
  · intro η hη
    have hnat := (Aleph.CycleQuotient.weighted_cycle_quotient w eMin S hmin).1 η hη
    have hcast :
        ((w eMin * S.natAbs : Nat) : ℝ) ≤
          (Aleph.CycleQuotient.weightedCost w η : ℝ) :=
      Nat.cast_le.mpr hnat
    rw [Nat.cast_mul, cast_natAbs] at hcast
    rw [Real.norm_eq_abs]
    exact hcast
  · rw [weightedCost_eq_real, singleEdge_cast, GaugeClassificationMathlib.cost_singleEdgeCochain]

#print axioms hahn_banach_supplies_the_norming_functional
#print axioms circulation_of_integer_cochain
#print axioms singleEdge_cast
#print axioms l1Cost_eq_normalizedCycleCost
#print axioms weightedCost_eq_real
#print axioms integer_attainment_matches_real_glb
#print axioms integer_weighted_attainment_matches_real_glb

end ProjectionObstruction.GaugeCycleBridge
