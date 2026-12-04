import Tfqm.Imported.OperatorLifts.Lifts
import Regulate

namespace Reasoning.FiniteGateObligations

-- OWE-4639
theorem feasible_dominates : type_of% @_root_.feasible_dominates :=
  @_root_.feasible_dominates

-- OWE-4641
theorem lower_phi_preferred : type_of% @_root_.lower_phi_preferred :=
  @_root_.lower_phi_preferred

-- OWE-4642
theorem mass_eq_nsum : type_of% @_root_.mass_eq_nsum :=
  @_root_.mass_eq_nsum

-- OWE-4646
theorem classify_all_descent : type_of% @_root_.classify_all_descent :=
  @_root_.classify_all_descent

-- OWE-4647
theorem classify_all_invalid : type_of% @_root_.classify_all_invalid :=
  @_root_.classify_all_invalid

-- OWE-4648
theorem classify_all_tearing : type_of% @_root_.classify_all_tearing :=
  @_root_.classify_all_tearing

-- OWE-4651
theorem descent_rejects (current candidate : Rat) (h : current < candidate) :
    descentOk current candidate = false :=
  decide_eq_false (Rat.not_le.mpr h)

-- OWE-4652
theorem empty_is_stalled : classify [] = "RefusedStalled" := rfl

-- OWE-4656
theorem mixed_stalls : type_of% @_root_.mixed_stalls :=
  @_root_.mixed_stalls

theorem invalid_and_tearing : classify ["RefusedInvalidInput", "RefusedTearing"] = "RefusedTearing" := by
  decide

-- OWE-4663
theorem zero_geom_rejects_curvature : type_of% @_root_.zero_geom_rejects_curvature :=
  @_root_.zero_geom_rejects_curvature

theorem zero_geom_rejects_nonzero_curv (c : Chan) (hg : c.geom = 0) (hn : 0 < c.curv ∨ c.curv < 0) :
    signatureOk c = false := by
  rcases hn with hp | hl
  · exact _root_.zero_geom_rejects_curvature c hg hp
  · unfold signatureOk
    split
    · rfl
    · simp only [decide_eq_true hl, Bool.or_true, Bool.true_or, if_true]

-- OWE-4664
theorem zero_geom_rejects_xi : type_of% @_root_.zero_geom_rejects_xi :=
  @_root_.zero_geom_rejects_xi

theorem zero_geom_rejects_nonzero_xi (c : Chan) (hg : c.geom = 0) (hn : 0 < c.xi ∨ c.xi < 0) :
    signatureOk c = false := by
  rcases hn with hp | hl
  · exact _root_.zero_geom_rejects_xi c hg hp
  · unfold signatureOk
    split
    · rfl
    · simp only [decide_eq_true hl, Bool.or_true, Bool.true_or, if_true]

end Reasoning.FiniteGateObligations
