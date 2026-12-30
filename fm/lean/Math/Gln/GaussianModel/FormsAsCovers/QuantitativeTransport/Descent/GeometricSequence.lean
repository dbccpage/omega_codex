import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals

namespace FormsAsCovers.Rate.Fast
open Finset

variable {I φ : ℕ → ℝ} {K p J n : ℕ} {e κ : ℝ}

theorem exists_typical (I : ℕ → ℝ) (u : ℕ) {d : ℕ} (p : 0 < d) : ∃ y, u ≤ y ∧ y < u + d ∧ d * (I (y + 1) - I y) ≤ I (u + d) - I u := by
  obtain ⟨i, m, h⟩ := exists_le_of_sum_le (s := range d) (f := fun i => d * (I (u + (i + 1)) - I (u + i))) (g := fun _ => I (u + d) - I u)
    (by simpa using p.ne') (by rw [← mul_sum, sum_range_sub fun i => I (u + i)]; simp [mul_sub])
  exact ⟨u + i, by simp, by simpa using m, h⟩

theorem ladder (mono : Monotone I) (κ0 : 0 ≤ κ) (K2 : 2 ≤ K) (p0 : 0 < p) (hn : n = K * (2 ^ (J + 1) * p))
    (step : ∀ y z, p ≤ y → y ≤ z → z ≤ n → K * (z - y) ≤ 4 * y → p * (I (y + 1) - I y) ≤ I n - I 0 → p * (I (z + 1) - I z) ≤ I n - I 0 →
      (z - y) * (I (z + 1) - I z) ≤ 2 * (I n - I 0) → φ z ≤ φ y + κ * ((z - y) * (I (z + 1) - I z)) + e) :
    ∃ y z, p ≤ y ∧ y ≤ (K + 1) * p ∧ n ≤ 2 * z ∧ z ≤ n ∧ p * (I (y + 1) - I y) ≤ I n - I 0 ∧ p * (I (z + 1) - I z) ≤ I n - I 0 ∧
      φ z ≤ φ y + κ * (2 * (I n - I 0)) + ((J + 1) * K - 1) * e := by
  have pick {u d} (l : p ≤ d) (top : u + d ≤ n) :
      ∃ y, u ≤ y ∧ y < u + d ∧ d * (I (y + 1) - I y) ≤ I (u + d) - I u ∧ p * (I (y + 1) - I y) ≤ I n - I 0 := by
    obtain ⟨y, a, b, h⟩ := exists_typical I u (p0.trans_le l)
    have := sub_nonneg.2 (mono y.le_succ)
    exact ⟨y, a, b, h, by grw [l, h, mono top, mono u.zero_le]⟩
  have top {j} (l : j ≤ J) : 2 * K * (2 ^ j * p) ≤ n := by grw [hn, l]; exact le_of_eq (by ring)
  obtain ⟨y, y0, y1, -, ty⟩ := pick (u := K * p) le_rfl (by have := top J.zero_le; nlinarith)
  let R (u d : ℕ) (N : ℝ) := ∃ z, z ≤ u ∧ u ≤ z + d ∧ p * (I (z + 1) - I z) ≤ I n - I 0 ∧ φ z ≤ φ y + κ * (2 * (I u - I 0)) + N * e
  have next {u d N} (l : p ≤ d) (big : K * d ≤ u) (top : u + d ≤ n) : R u d N → R (u + d) d (N + 1) := by
    rintro ⟨z, a, b, tz, h⟩
    obtain ⟨w, c, c', k, tw⟩ := pick l top
    have gap : w - z ≤ 2 * d := by omega
    have : (w - z) * (I (w + 1) - I w) ≤ 2 * d * (I (w + 1) - I w) :=
      mul_le_mul_of_nonneg_right (by rw [sub_le_iff_le_add]; norm_cast; omega) (sub_nonneg.2 (mono w.le_succ))
    replace : (w - z) * (I (w + 1) - I w) ≤ 2 * (I (u + d) - I u) := by linarith
    have s := step z w (by nlinarith) (by omega) (by omega) (by grw [gap]; nlinarith) tz tw (by linarith [mono top, mono u.zero_le])
    exact ⟨w, by omega, by omega, tw, by linarith [mul_le_mul_of_nonneg_left this κ0]⟩
  have run {j i} (l : j ≤ J) (le : i ≤ K) (h : R ((K + i) * (2 ^ j * p)) (2 ^ j * p) (j * K + i - 1)) :
      R (K * (2 ^ (j + 1) * p)) (2 ^ (j + 1) * p) ((j + 1) * K - 1) := by
    have : ∀ k ≥ i, k ≤ K → R ((K + k) * (2 ^ j * p)) (2 ^ j * p) (j * K + k - 1) := fun k m => by
      induction k, m using Nat.le_induction with
      | base => exact fun _ => h
      | succ k _ ih =>
        intro b
        convert next (Nat.le_mul_of_pos_left _ (by positivity)) (by gcongr; simp) (le_trans (by rw [← add_one_mul]; gcongr; omega) (top l))
          (ih (by omega)) using 1 <;> push_cast <;> ring
    obtain ⟨z, a, b, c, d⟩ := this K le le_rfl
    rw [show (K + K) * (2 ^ j * p) = K * (2 ^ (j + 1) * p) by ring] at a b d
    exact ⟨z, a, b.trans (by gcongr <;> simp), c, by linarith⟩
  have all (j) (l : j ≤ J) : R (K * (2 ^ (j + 1) * p)) (2 ^ (j + 1) * p) ((j + 1) * K - 1) := by
    induction j with
    | zero => exact run (i := 1) l (by omega) ⟨y, by simp [add_mul]; omega, by simp [add_mul]; omega, ty, 
        by simpa using mul_nonneg κ0 (mul_nonneg zero_le_two (sub_nonneg.2 (mono (Nat.zero_le _))))⟩
    | succ j ih => exact run (i := 0) l (by simp) (by simpa using ih (by omega))
  obtain ⟨z, a, b, c, d⟩ := all J le_rfl
  rw [← hn] at a b d
  exact ⟨y, z, by nlinarith, by linarith, by nlinarith, a, ty, c, d⟩

end FormsAsCovers.Rate.Fast
