import Gln.Reciprocity.FontaineMazur.Heights.Basic
import Gln.Reciprocity.FontaineMazur.Heights.FourPoints.ShortVectors
import Gln.Reciprocity.FontaineMazur.Heights.FourPoints.BombieriNormRotation

open Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Heights

open ParabolicBundle

variable {K m : ℕ}

def jetSize (m K : ℕ) (v : Fin 4) (k : Fin (K + 1)) : ℝ :=
  sides m K k + ![0, 1 / 2, 1 / 2, 0] v * (K - 2 * k.1)

theorem exists_jets_mul_jets (K : ℕ) (v : Fin 4) : ∃ v', jets K v * jets K v' = 1 := by
  refine ⟨![0, 2, 1, 3] v, ?_⟩
  simp only [jets, jetMatrix, substMatrix_mul_substMatrix]
  rw [← substMatrix_one (e := K + 1)]
  congr 1
  fin_cases v <;> simp [coe_fourMarkedPoints, val_frame, one_fin_two]

theorem abs_jets_le (v : Fin 4) (j i : Fin (K + 1)) : |jets K v j i| ≤ 2 ^ K := by
  have h (c : ℤ) (hc : |c| ≤ 1) : |jetMatrix (c : OnePoint ℤ) (K + 1) (K + 1) j i| ≤ 2 ^ K := by
    rw [jetMatrix_coe_apply, abs_mul, abs_pow]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hc)).trans ?_
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.is_le)
  fin_cases v
  · exact h 0 (by simp)
  · exact h 1 (by simp)
  · exact h (-1) (by simp)
  · show |jetMatrix (OnePoint.infty : OnePoint ℤ) (K + 1) (K + 1) j i| ≤ _
    rw [jetMatrix_infty_apply]
    split_ifs <;> simp [one_le_pow₀]

theorem sqrt_choose_mem (k : Fin (K + 1)) : 2 ^ side K k ≤ √(K.choose k) ∧ √(K.choose k) ≤ 2 ^ (side K k + 1) ∧
    1 ≤ √(K.choose k) ∧ √(K.choose k) ≤ 2 ^ K := by
  have pos := Nat.choose_pos k.is_le
  refine ⟨Real.le_sqrt_of_sq_le ?_, (Real.sqrt_le_left (by positivity)).2 ?_, Real.one_le_sqrt.2 (mod_cast pos),
    (Real.sqrt_le_left (by positivity)).2 ?_⟩ <;> rw [pow_right_comm] <;> norm_cast
  · exact Nat.pow_log_le_self 4 pos.ne'
  · exact (Nat.lt_pow_succ_log_self (b := 4) (by norm_num) _).le
  · exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_left (by norm_num) _)

theorem exists_triangular_jets (hK : 0 < K) (m : ℕ) (v : Fin 4) :
    ∃ (R : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) (g : Fin (K + 1) → ℝ),
      (jets K v).map (Int.cast : ℤ → ℝ) * diagonal (fun k : Fin (K + 1) => √(K.choose k)) *
        ((jets K v).map (Int.cast : ℤ → ℝ) * diagonal fun k : Fin (K + 1) => √(K.choose k))ᵀ = R * Rᵀ ∧
      (∀ j k, j < k → R j k = 0) ∧ (∀ k, R k k = 2 ^ g k) ∧
      ∀ s : Finset (Fin (K + 1)), |∑ k : s, (m + g k) - ∑ k ∈ s, jetSize m K v k| ≤ 2 * (K * √K) := by
  obtain ⟨R, gram, lower, diag⟩ := exists_triangular_rootedSubst K (t := ![0, 1, -1, 0] v)
    (h := ![0, 1 / 2, 1 / 2, 0] v) (γ := (frame (fourMarkedPoints ℤ v)).1.map (Int.castRingHom ℝ))
    (by
      ext i j
      fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [coe_fourMarkedPoints, val_frame, Matrix.mul_apply])
    (by fin_cases v <;> norm_num)
  have pos (k : Fin (K + 1)) : 0 < √(K.choose k) := one_pos.trans_le (sqrt_choose_mem k).2.2.1
  rw [rootedSubst, ← substMatrix_map] at gram
  refine ⟨R, fun k => ![0, 1 / 2, 1 / 2, 0] v * (K - 2 * k.1) + Real.logb 2 √(K.choose k), gram, lower,
    fun k => by rw [diag, Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (pos k)], fun s => ?_⟩
  rw [← sum_coe_sort s, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 1) fun k _ => ?_).trans ?_)
  · obtain ⟨h₁, h₂, -⟩ := sqrt_choose_mem k.1
    rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le one_lt_two (pos k)] at h₁
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (pos k)] at h₂
    simp only [jetSize, sides]
    push_cast at h₂ ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have card : (Fintype.card s : ℝ) ≤ K + 1 := mod_cast by simpa using card_le_univ s
    have one : (1 : ℝ) ≤ K := mod_cast hK
    rw [sum_const, card_univ, nsmul_one]
    nlinarith [Real.one_le_sqrt.2 one]

theorem exists_sizes_eq {ι : Type} {e : ι → ℤ} (h : ∀ i, |e i| ≤ 7 * K) (hm : 7 * K ≤ m) :
    ∃ n : ι → ℕ, (∀ i, m ≤ n i + 7 * K ∧ n i ≤ m + 7 * K) ∧ (∀ i, (n i : ℝ) = m + e i) ∧
      ∀ i, (2 : ℝ) ^ n i = 2 ^ m * 2 ^ e i := by
  have eq (i) : ((m + e i).toNat : ℤ) = m + e i := by have := abs_le.1 (h i); omega
  refine ⟨fun i => (m + e i).toNat, fun i => by have := abs_le.1 (h i); beta_reduce; omega,
    fun i => mod_cast eq i, fun i => ?_⟩
  rw [← zpow_natCast, eq, zpow_add₀ two_ne_zero, zpow_natCast]

theorem sum_le_of_succ_mul_le {ι : Type} [Fintype ι] (card : Fintype.card ι ≤ K + 1) {f : ι → ℤ} {n : ℕ}
    (h : ∀ i, (K + 1) * (f i : ℝ) ≤ 2 ^ n) : ∑ i, f i ≤ 2 ^ n := by
  refine le_of_mul_le_mul_left ?_ (show (0 : ℤ) < K + 1 by positivity)
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ => (2 : ℤ) ^ n) fun i _ => mod_cast h i).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  gcongr
  exact_mod_cast card

theorem exists_short_forms (hK : 0 < K) (hm : 7 * K ≤ m) (v : Fin 4) {s : Finset (Fin (K + 1))}
    (hs : ∀ i ∈ s, ∀ k ∉ s, i < k) : ∃ (B : Matrix s s ℤ) (n : s → ℕ), B.det ≠ 0 ∧
      (∀ i, ∑ k, |∑ j, B i j * jets K v j k| * 2 ^ sides m K k ≤ 2 ^ n i) ∧
      (∀ i, m ≤ n i + 7 * K ∧ n i ≤ m + 7 * K) ∧
      |∑ i, (n i : ℝ) - ∑ k ∈ s, jetSize m K v k| ≤ 22 * (K * √K) := by
  obtain ⟨R, g, gram, lower, diag, near⟩ := exists_triangular_jets hK m v
  obtain ⟨B, e, hB, short, each, total⟩ := exists_short hK (g := ∑ k : s, g k) (abs_jets_le v)
    (fun k => ⟨(inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)).trans (sqrt_choose_mem k).2.2.1,
      (sqrt_choose_mem k).2.2.2⟩) gram (fun i hi k hk => lower _ _ (hs i hi k hk)) (by
      rw [det_of_lowerTriangular (R.submatrix Subtype.val Subtype.val : Matrix s s ℝ) fun i j lt => lower i j lt,
        Real.rpow_sum_of_pos two_pos]
      exact prod_congr rfl fun k _ => diag k)
  obtain ⟨n, range, eq, pow⟩ := exists_sizes_eq each hm
  refine ⟨B, n, hB, fun i => sum_le_of_succ_mul_le (K := K) (by simp) fun k => ?_, range, ?_⟩
  · rw [pow, Int.cast_mul, Int.cast_abs]
    grw [← short i k, ← (sqrt_choose_mem k).1]
    generalize ((∑ j, B i j * jets K v j k : ℤ) : ℝ) = y
    have : 0 ≤ (K + 1) * |y| * 2 ^ m * 2 ^ side K k := by positivity
    push_cast [sides, pow_add]
    linarith
  · have h := near s
    simp only [eq, sum_add_distrib, abs_le] at h total ⊢
    constructor <;> linarith [h.1, h.2, total.1, total.2]

theorem exists_short_vectors (hK : 0 < K) (hm : 7 * K ≤ m) (v : Fin 4) {s : Finset (Fin (K + 1))}
    (hs : ∀ i ∈ s, ∀ k ∉ s, k < i) : ∃ (b : Matrix (Fin (K + 1)) s ℤ) (n : s → ℕ),
      Function.Injective b.mulVec ∧ (∀ k ∉ s, ∀ i, (jets K v * b) k i = 0) ∧
      (∀ k, ∑ i, |b k i| * 2 ^ n i ≤ 2 ^ sides m K k) ∧ (∀ i, m ≤ n i + 7 * K ∧ n i ≤ m + 7 * K) ∧
      |∑ i, (n i : ℝ) - ∑ k ∈ s, jetSize m K v k| ≤ 22 * (K * √K) := by
  obtain ⟨R, g, gram, lower, diag, near⟩ := exists_triangular_jets hK m v
  obtain ⟨v', inv⟩ := exists_jets_mul_jets K v
  have pos (k : Fin (K + 1)) : 0 < √(K.choose k) := one_pos.trans_le (sqrt_choose_mem k).2.2.1
  have tri : R.BlockTriangular OrderDual.toDual := fun i j lt => lower _ _ lt
  have unit : IsUnit R.det := by
    rw [det_of_lowerTriangular _ tri]
    exact (prod_pos fun k _ => by rw [diag]; positivity).ne'.isUnit
  have := invertibleOfIsUnitDet R unit
  have lower' (j k) (lt : j < k) : R⁻¹ j k = 0 := blockTriangular_inv_of_blockTriangular tri lt
  have diag' (k) : R⁻¹ k k = 2 ^ (-g k) := by
    have h := congrFun (congrFun (mul_nonsing_inv R unit) k) k
    rw [Matrix.mul_apply, Fintype.sum_eq_single k fun j ne => by
      rcases ne.lt_or_gt with lt | lt <;> simp [lower _ _ lt, lower' _ _ lt], one_apply_eq, diag] at h
    rw [Real.rpow_neg zero_le_two]
    exact eq_inv_of_mul_eq_one_right h
  have inverse : ((jets K v).map (Int.cast : ℤ → ℝ) * diagonal fun k : Fin (K + 1) => √(K.choose k))⁻¹ =
      ((jets K v')ᵀ.map (Int.cast : ℤ → ℝ) * diagonal fun k : Fin (K + 1) => (√(K.choose k))⁻¹)ᵀ := by
    refine inv_eq_right_inv ?_
    rw [transpose_mul, diagonal_transpose, mul_assoc, ← mul_assoc (diagonal _), diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (pos _).ne', diagonal_one, one_mul, transpose_map, transpose_transpose]
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by simp [inv])
  have gram' := congrArg Inv.inv gram
  rw [Matrix.mul_inv_rev, ← transpose_nonsing_inv, inverse, transpose_transpose, Matrix.mul_inv_rev,
    ← transpose_nonsing_inv] at gram'
  obtain ⟨B, e, hB, short, each, total⟩ := exists_short hK (g := ∑ k : s, -g k) (R := R⁻¹ᵀ)
    (Z := (jets K v')ᵀ) (s := s) (w := fun k => (√(K.choose k))⁻¹) (fun i k => abs_jets_le v' k i)
    (fun k => ⟨inv_anti₀ (pos k) (sqrt_choose_mem k).2.2.2,
      (inv_le_one_of_one_le₀ (sqrt_choose_mem k).2.2.1).trans (one_le_pow₀ one_le_two)⟩)
    (by rw [gram', transpose_transpose]) (fun i hi k hk => lower' k i (hs i hi k hk)) (by
      rw [det_of_upperTriangular (M := (R⁻¹ᵀ.submatrix Subtype.val Subtype.val : Matrix s s ℝ))
        fun i j lt => lower' j i lt, Real.rpow_sum_of_pos two_pos]
      exact prod_congr rfl fun k _ => diag' k)
  obtain ⟨n, range, eq, pow⟩ := exists_sizes_eq (e := fun i => -e i) (by simpa using each) hm
  let b : Matrix (Fin (K + 1)) s ℤ := .of fun k i => ∑ j, B i j * (jets K v')ᵀ j k
  have prod (k i) : (jets K v * b) k i = ∑ j : s, B i j * (1 : Matrix _ _ ℤ) k j.1 := by
    simp only [← inv, Matrix.mul_apply, b, of_apply, mul_sum, transpose_apply]
    rw [sum_comm]
    simp only [mul_left_comm]
  refine ⟨b, n, fun x y h => ?_, fun k hk i => ?_, fun k => sum_le_of_succ_mul_le (K := K)
    (by simpa using card_le_univ s) fun i => ?_, range, ?_⟩
  · refine sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero hB (funext fun j => ?_))
    have : (jets K v * b) *ᵥ (x - y) = 0 := by rw [← mulVec_mulVec, mulVec_sub, h, sub_self, mulVec_zero]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (congrFun this j)
    simp [prod, one_apply, mul_comm]
  · rw [prod]
    exact sum_eq_zero fun j _ => by rw [one_apply_ne (ne_of_mem_of_not_mem j.2 hk).symm, mul_zero]
  · have h : 2 * (K + 1) * (|(b k i : ℝ)| * (√(K.choose k))⁻¹) ≤ 2 ^ e i := short i k
    rw [← mul_assoc, mul_inv_le_iff₀ (pos k)] at h
    grw [(sqrt_choose_mem k).2.1] at h
    push_cast [pow, sides, _root_.zpow_neg, pow_add] at h ⊢
    field_simp
    linarith
  · have h := near s
    simp only [eq, sum_add_distrib, abs_le, Int.cast_neg, sum_neg_distrib] at h total ⊢
    constructor <;> linarith [h.1, h.2, total.1, total.2]

end FontaineMazurTheory.Heights
