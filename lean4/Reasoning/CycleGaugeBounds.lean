import l1c_lp_strict_uniqueness
import l1c_t02_quotient_norm

namespace Reasoning.CycleGaugeBounds

-- OWE-3417

theorem gauge_fixed_l2_zero_difference : type_of% @_root_.gauge_fixed_l2_zero_difference :=
  @_root_.gauge_fixed_l2_zero_difference

-- OWE-3418

theorem gauge_fixed_lp_zero_difference : type_of% @_root_.gauge_fixed_lp_zero_difference :=
  @_root_.gauge_fixed_lp_zero_difference

-- OWE-3419

theorem gauge_fixed_kernel_trivial : type_of% @_root_.gauge_fixed_kernel_trivial :=
  @_root_.gauge_fixed_kernel_trivial

-- OWE-3420

theorem l1c_t01_coercivity_bound : type_of% @_root_.l1c_t01_coercivity_bound :=
  @_root_.l1c_t01_coercivity_bound

-- OWE-3421

theorem l1_quotient_subadditive : type_of% @_root_.l1_quotient_subadditive :=
  @_root_.l1_quotient_subadditive

/-- Coboundaries telescope around the oriented cycle. -/
def circulation (c : Cochain3) : Int := c.e0 + c.e1 + c.e2

def leastWeight (w : Weights3) : Nat := min w.w0 (min w.w1 w.w2)

def quotientCost (w : Weights3) (c : Cochain3) : Nat := leastWeight w * (circulation c).natAbs

theorem circulation_residual (c : Cochain3) (p : Potential3) :
    circulation (residual3 c p) = circulation c := by
  simp only [circulation, residual3]
  omega

theorem quotientCost_invariant (w : Weights3) (c : Cochain3) (p : Potential3) :
    quotientCost w (residual3 c p) = quotientCost w c := by simp [quotientCost, circulation_residual]

theorem quotientCost_lower_bound (w : Weights3) (c : Cochain3) :
    (quotientCost w c : Int) ≤ l1_norm3 w c := by
  have tri : (circulation c).natAbs ≤ c.e0.natAbs + c.e1.natAbs + c.e2.natAbs :=
    Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
  have h := Nat.mul_le_mul_left (leastWeight w) tri
  have w0 : leastWeight w ≤ w.w0 := Nat.min_le_left _ _
  have w1 : leastWeight w ≤ w.w1 := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have w2 : leastWeight w ≤ w.w2 := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  have hb := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right c.e0.natAbs w0)
    (Nat.mul_le_mul_right c.e1.natAbs w1)) (Nat.mul_le_mul_right c.e2.natAbs w2)
  rw [Nat.mul_add, Nat.mul_add] at h
  have total := Int.ofNat_le.mpr (Nat.le_trans h hb)
  simpa [quotientCost, l1_norm3, Int.natCast_add, Int.natCast_mul] using total

/-- Concentrate all circulation on a least-weight edge using a gauge-fixed potential. -/
theorem quotientCost_is_minimum (w : Weights3) (c : Cochain3) :
    (∀ p, (quotientCost w c : Int) ≤ l1_norm3 w (residual3 c p)) ∧
    ∃ p : Potential3, p.v0 = 0 ∧ l1_norm3 w (residual3 c p) = (quotientCost w c : Int) := by
  constructor
  · intro p
    rw [← quotientCost_invariant w c p]
    exact quotientCost_lower_bound w _
  · by_cases h0 : w.w0 ≤ min w.w1 w.w2
    · refine ⟨⟨0, c.e1 + c.e2, c.e2⟩, rfl, ?_⟩
      have e : c.e0 + (c.e1 + c.e2 - 0) = circulation c := by unfold circulation; omega
      have a : c.e1 + (c.e2 - (c.e1 + c.e2)) = 0 := by omega
      have b : c.e2 + (0 - c.e2) = 0 := by omega
      simp only [l1_norm3, residual3, e, a, b, quotientCost, leastWeight, Nat.min_eq_left h0]
      simp
    · have hw : min w.w0 (min w.w1 w.w2) = min w.w1 w.w2 := Nat.min_eq_right (by omega)
      by_cases h1 : w.w1 ≤ w.w2
      · refine ⟨⟨0, -c.e0, c.e2⟩, rfl, ?_⟩
        have e : c.e1 + (c.e2 - -c.e0) = circulation c := by unfold circulation; omega
        have a : c.e0 + (-c.e0 - 0) = 0 := by omega
        have b : c.e2 + (0 - c.e2) = 0 := by omega
        have hm : leastWeight w = w.w1 := hw.trans (Nat.min_eq_left h1)
        simp only [l1_norm3, residual3, e, a, b, quotientCost, hm]
        simp
      · refine ⟨⟨0, -c.e0, -c.e0 - c.e1⟩, rfl, ?_⟩
        have e : c.e2 + (0 - (-c.e0 - c.e1)) = circulation c := by unfold circulation; omega
        have a : c.e0 + (-c.e0 - 0) = 0 := by omega
        have b : c.e1 + ((-c.e0 - c.e1) - -c.e0) = 0 := by omega
        have hm : leastWeight w = w.w2 := hw.trans (Nat.min_eq_right (by omega))
        simp only [l1_norm3, residual3, e, a, b, quotientCost, hm]
        simp

theorem quotientCost_subadditive (w : Weights3) (c d : Cochain3) :
    quotientCost w (add_cochain3 c d) ≤ quotientCost w c + quotientCost w d := by
  have h : circulation (add_cochain3 c d) = circulation c + circulation d := by
    simp only [circulation, add_cochain3]
    omega
  simp only [quotientCost, h, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)

end Reasoning.CycleGaugeBounds
