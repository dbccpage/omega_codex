import Gln.Reciprocity.FontaineMazur.Heights.FourPoints.MinkowskiSecond

open Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Heights

open Real

variable {K : ℕ}

theorem logb_succ_le_sqrt (K : ℕ) : logb 2 (K + 1) ≤ 3 * √K := by
  have root := sqrt_nonneg K
  have h : (K + 1 : ℝ) ≤ (1 + √K) ^ 2 := by nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) K)]
  have h₁ := log_le_log (by positivity) h
  have h₂ := log_le_sub_one_of_pos (show 0 < 1 + √K by positivity)
  rw [log_pow] at h₁
  rw [logb, div_le_iff₀ (by positivity)]
  push_cast at h₁
  nlinarith [log_two_gt_d9]

theorem exists_short (hK : 0 < K) {Z : Matrix (Fin (K + 1)) (Fin (K + 1)) ℤ} {w : Fin (K + 1) → ℝ}
    {R : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ} {s : Finset (Fin (K + 1))} {g : ℝ}
    (hZ : ∀ i k, |Z i k| ≤ 2 ^ K) (hw : ∀ k, (2 ^ K)⁻¹ ≤ w k ∧ w k ≤ 2 ^ K)
    (gram : Z.map (Int.cast : ℤ → ℝ) * diagonal w * (Z.map (Int.cast : ℤ → ℝ) * diagonal w)ᵀ = R * Rᵀ)
    (block : ∀ i ∈ s, ∀ k ∉ s, R i k = 0)
    (hdet : (R.submatrix Subtype.val Subtype.val : Matrix s s ℝ).det = 2 ^ g) :
    ∃ (B : Matrix s s ℤ) (e : s → ℤ), B.det ≠ 0 ∧
      (∀ i k, 2 * (K + 1) * (|((∑ j, B i j * Z j k : ℤ) : ℝ)| * w k) ≤ 2 ^ e i) ∧
      (∀ i, |e i| ≤ 7 * K) ∧ |∑ i, (e i : ℝ) - g| ≤ 20 * (K * √K) := by
  set A : Matrix s s ℝ := R.submatrix Subtype.val Subtype.val
  let G : Matrix s (Fin (K + 1)) ℝ := (Z.map (Int.cast : ℤ → ℝ) * diagonal w).submatrix Subtype.val id
  have wpos (k) : 0 < w k := lt_of_lt_of_le (by positivity) (hw k).1
  have one : (1 : ℝ) ≤ K := mod_cast hK
  have same (x) : ‖rowLattice A x‖ = ‖rowLattice G x‖ := by
    suffices G * Gᵀ = A * Aᵀ by rw [norm_rowLattice, norm_rowLattice, this]
    ext i j
    refine (congrFun (congrFun gram i) j).trans (Eq.trans ?_ (sum_coe_sort s fun k => R i k * R j k).symm)
    exact (sum_subset (subset_univ s) fun k _ hk => by simp [block i i.2 k hk]).symm
  have entry (x k) : |rowLattice G x k| = |((∑ j, x j * Z j k : ℤ) : ℝ)| * w k := by
    rw [← abs_of_pos (wpos k), ← abs_mul, rowLattice_apply, Int.cast_sum, sum_mul]
    simp [G, mul_assoc]
  have hA : A.det ≠ 0 := by rw [hdet]; positivity
  have card : (Fintype.card s : ℝ) ≤ K + 1 := mod_cast by simpa using card_le_univ s
  obtain ⟨B, hB, upper, each⟩ := exists_minima hA (by positivity) card
  have lower := abs_det_le_prod_rowLattice (A := A) card hB
  obtain ⟨t, ht⟩ : ∃ t : s → ℝ, ∀ i, ‖rowLattice A (B i)‖ = 2 ^ t i :=
    ⟨fun i => logb 2 ‖rowLattice A (B i)‖, fun i => (rpow_logb two_pos (by norm_num)
      (norm_rowLattice_pos hA fun h => hB (det_eq_zero_of_row_eq_zero i (congrFun h)))).symm⟩
  have small := logb_succ_le_sqrt K
  set l := logb 2 (K + 1)
  have hl : (K + 1 : ℝ) = 2 ^ l := (rpow_logb two_pos (by norm_num) (by positivity)).symm
  have cancel {a b : ℝ} : (2 : ℝ) ^ a ≤ 2 ^ b → a ≤ b := (rpow_le_rpow_left_iff one_lt_two).1
  have l₀ : 0 ≤ l := logb_nonneg one_lt_two (by linarith)
  have l₁ : l ≤ K := cancel (by rw [← hl]; exact_mod_cast Nat.lt_two_pow_self)
  have coord (i k) : |((∑ j, B i j * Z j k : ℤ) : ℝ)| * w k ≤ 2 ^ t i := by
    rw [← entry, ← ht, same]; exact PiLp.norm_apply_le (rowLattice G (B i)) k
  have t₀ (i) : -K ≤ t i := cancel <| by
    have ne : rowLattice G (B i) ≠ 0 := norm_pos_iff.1 (by rw [← same, ht]; positivity)
    obtain ⟨k, hk⟩ : ∃ k, rowLattice G (B i) k ≠ 0 := not_forall.1 fun h => ne (PiLp.ext h)
    rw [← abs_ne_zero, entry] at hk
    rw [rpow_neg zero_le_two, rpow_natCast]
    refine (hw k).1.trans (le_trans (le_mul_of_one_le_left (wpos k).le ?_) (coord i k))
    exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 (abs_ne_zero.1 (left_ne_zero_of_mul hk)))
  have t₁ (i) : t i ≤ 1 + (l + (K + K)) := cancel <| by
    obtain ⟨j, hj⟩ := each i
    simp only [rpow_add two_pos, ← hl, ← ht, rpow_natCast, rpow_one]
    refine hj.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [same]
    refine (norm_le_card_mul_of_inner (u := EuclideanSpace.basisFun _ ℝ) (c := 2 ^ K * 2 ^ K)
      fun k => ?_).trans (by simp)
    rw [EuclideanSpace.basisFun_inner, entry]
    refine mul_le_mul ?_ (hw k).2 (wpos k).le (by positivity)
    norm_cast
    simpa [Pi.single_apply] using hZ j k
  rw [hdet, abs_of_pos (by positivity)] at upper lower
  simp only [ht, ← rpow_sum_of_pos two_pos] at upper lower
  rw [hl, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_add two_pos] at upper
  rw [hl] at lower
  rw [← rpow_mul_natCast zero_le_two, ← rpow_add two_pos] at upper lower
  have c₀ (i) := Int.le_ceil (1 + l + t i)
  have c₁ (i) := (Int.ceil_lt_add_one (1 + l + t i)).le
  refine ⟨B, fun i => ⌈1 + l + t i⌉, hB, fun i k => ?_, fun i => ?_, ?_⟩
  · rw [← rpow_intCast]
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le one_le_two (c₀ i))
    simp only [rpow_add two_pos, ← hl, rpow_one]
    exact mul_le_mul_of_nonneg_left (coord i k) (by positivity)
  · have : |(⌈1 + l + t i⌉ : ℝ)| ≤ 7 * K := abs_le.2 ⟨by linarith [c₀ i, t₀ i], by linarith [c₁ i, t₁ i]⟩
    exact_mod_cast this
  · have s₀ := sum_le_sum (s := univ) fun i _ => c₀ i
    have s₁ := sum_le_sum (s := univ) fun i _ => c₁ i
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at s₀ s₁
    have root : 1 ≤ √K := one_le_sqrt.2 one
    have : Fintype.card s * (4 + 2 * l) ≤ 2 * K * (10 * √K) := by gcongr <;> linarith
    rw [abs_of_nonneg (by linarith [cancel lower, Nat.cast_nonneg (α := ℝ) (Fintype.card s)])]
    linarith [cancel upper]

end FontaineMazurTheory.Heights
