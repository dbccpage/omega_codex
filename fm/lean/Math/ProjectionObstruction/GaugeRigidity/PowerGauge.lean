import Imported.CoordinateWiseAdditivity.Gs003CoordinateL1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Subadditive coordinate power gauges

The witnesses use the paper's weakened gauge terms with a real exponent
strictly between zero and one. The unit basis scaled by two witnesses the
failure of absolute homogeneity.

AuthorityEffect: None.
-/

noncomputable section

namespace ProjectionObstruction.PowerGauge

open PaperGS003

def powerGauge {k : ℕ} (p : ℝ) (x : Fin k → ℝ) : ℝ :=
  ∑ i, |x i| ^ p

theorem nonneg {k : ℕ} (p : ℝ) (x : Fin k → ℝ) :
    0 ≤ powerGauge p x :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

theorem map_zero {k : ℕ} {p : ℝ} (hp : 0 < p) :
    powerGauge p (0 : Fin k → ℝ) = 0 := by
  simp [powerGauge, Real.zero_rpow hp.ne']

theorem permutation_invariant {k : ℕ} (p : ℝ) (x : Fin k → ℝ)
    (perm : Equiv.Perm (Fin k)) : powerGauge p (x ∘ perm) = powerGauge p x :=
  Equiv.sum_comp perm (fun i => |x i| ^ p)

theorem disjoint_add {k : ℕ} {p : ℝ} (hp : 0 < p) (x y : Fin k → ℝ)
    (h : ∀ i, x i = 0 ∨ y i = 0) :
    powerGauge p (x + y) = powerGauge p x + powerGauge p y := by
  unfold powerGauge
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases h i with hi | hi <;> simp [hi, Real.zero_rpow hp.ne']

private theorem rpow_add_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  by_cases hz : a + b = 0
  · have ha0 : a = 0 := by
      apply le_antisymm _ ha
      simpa only [hz] using (le_add_of_nonneg_right (a := a) hb)
    have hb0 : b = 0 := by
      apply le_antisymm _ hb
      simpa only [hz] using (le_add_of_nonneg_left (a := b) ha)
    simp only [ha0, hb0, add_zero]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (le_refl 0) _)
  have ht : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hz)
  have hdiv (v : ℝ) (hv : 0 ≤ v) (htop : v ≤ a + b) :
      v / (a + b) * (a + b) ^ p ≤ v ^ p := by
    have hnonneg := div_nonneg hv ht.le
    have hunit := (div_le_one ht).2 htop
    calc
      _ ≤ (v / (a + b)) ^ p * (a + b) ^ p :=
        mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_le_one hnonneg hunit hp)
          (Real.rpow_nonneg ht.le _)
      _ = v ^ p := by rw [← Real.mul_rpow hnonneg ht.le, div_mul_cancel₀ v hz]
  calc
    (a + b) ^ p = (a / (a + b) + b / (a + b)) * (a + b) ^ p := by
      rw [← add_div, div_self hz, one_mul]
    _ ≤ a ^ p + b ^ p := by
      rw [add_mul]
      exact add_le_add (hdiv a ha (le_add_of_nonneg_right hb))
        (hdiv b hb (le_add_of_nonneg_left ha))

theorem subadditive {k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Fin k → ℝ) : powerGauge p (x + y) ≤ powerGauge p x + powerGauge p y := by
  unfold powerGauge
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (x i) (y i)) hp).trans
    (rpow_add_le (abs_nonneg _) (abs_nonneg _) hp1)

theorem not_abs_homogeneous {k : ℕ} (i : Fin k) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    powerGauge p (fun j => (2 : ℝ) * realBasis i j) ≠
      2 * powerGauge p (realBasis i) := by
  have hsum (c : ℝ) : powerGauge p (fun j => c * realBasis i j) = |c| ^ p := by
    unfold powerGauge
    rw [Finset.sum_eq_single i]
    · simp [realBasis]
    · intro j _ hj
      simp [realBasis, hj, Real.zero_rpow hp.ne']
    · simp
  rw [hsum 2, show powerGauge p (realBasis i) = 1 by simpa using hsum 1]
  simp only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_one]
  exact (Real.rpow_lt_self_of_one_lt (by norm_num : (1 : ℝ) < 2) hp1).ne

end ProjectionObstruction.PowerGauge
