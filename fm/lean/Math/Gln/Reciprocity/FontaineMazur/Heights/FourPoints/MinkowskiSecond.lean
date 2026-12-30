import Gln.ForMathlib.GeometryOfNumbers.Minkowski
import Gln.ForMathlib.Compatibility.ShortNames

open Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Heights

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def rowLattice (A : Matrix ι κ ℝ) : (ι → ℤ) →+ EuclideanSpace ℝ κ :=
  .mk' (fun x => WithLp.toLp 2 ((fun i => (x i : ℝ)) ᵥ* A)) fun x y => by
    ext k; simp [vecMul, dotProduct, add_mul, sum_add_distrib]

omit [Fintype κ] in
theorem rowLattice_apply (A : Matrix ι κ ℝ) (x : ι → ℤ) (k : κ) :
    rowLattice A x k = ∑ i, x i * A i k := rfl

theorem norm_rowLattice (A : Matrix ι κ ℝ) (x : ι → ℤ) :
    ‖rowLattice A x‖ = √((fun i => (x i : ℝ)) ᵥ* (A * Aᵀ) ⬝ᵥ fun i => (x i : ℝ)) := by
  rw [EuclideanSpace.norm_eq, ← vecMul_vecMul, ← dotProduct_mulVec, mulVec_transpose]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [sq]
  rfl

theorem norm_le_card_mul_of_inner {u : OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ)} {y : EuclideanSpace ℝ κ}
    {c : ℝ} (h : ∀ k, |⟪u k, y⟫| ≤ c) : ‖y‖ ≤ Fintype.card κ * c := by
  rw [← u.sum_repr' y]
  refine (norm_sum_le_of_le _ (n := fun _ => c) fun k _ => ?_).trans (by simp)
  simpa [norm_smul] using h k

theorem exists_orthonormalBasis_sorted (f : ι → EuclideanSpace ℝ ι) (t : ι → ℝ) :
    ∃ u : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι), ∀ i j, t j < t i → ⟪u i, f j⟫ = 0 := by
  let e₀ := (Fintype.equivFin ι).symm
  let e := (Tuple.sort (t ∘ e₀)).trans e₀
  have mono : Monotone (t ∘ e) := Tuple.monotone_sort (t ∘ e₀)
  have h : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card (Fin (Fintype.card ι)) := by simp
  refine ⟨(InnerProductSpace.gramSchmidtOrthonormalBasis h (f ∘ e)).reindex e, fun i j lt => ?_⟩
  have := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular h (f ∘ e)
    (i := e.symm j) (j := e.symm i) (mono.reflect_lt (by simpa using lt))
  simpa using this

variable [DecidableEq ι] {A : Matrix ι ι ℝ} {N : ℝ}

theorem norm_rowLattice_pos (hA : A.det ≠ 0) {x : ι → ℤ} (ne : x ≠ 0) : 0 < ‖rowLattice A x‖ := by
  refine norm_pos_iff.2 fun h => ne ?_
  have := eq_zero_of_vecMul_eq_zero hA (congrArg WithLp.ofLp h)
  exact funext fun i => by simpa using congrFun this i

theorem abs_det_le_prod_rowLattice (hN : Fintype.card ι ≤ N) {B : Matrix ι ι ℤ} (hB : B.det ≠ 0) :
    |A.det| ≤ N ^ Fintype.card ι * ∏ i, ‖rowLattice A (B i)‖ := by
  have one : (1 : ℝ) ≤ |(B.det : ℝ)| := mod_cast Int.one_le_abs hB
  calc |A.det| ≤ |(B.map (Int.cast : ℤ → ℝ) * A)ᵀ.det| := by
        rw [det_transpose, det_mul, abs_mul, ← Int.cast_det]
        exact le_mul_of_one_le_left (abs_nonneg _) one
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i, ‖rowLattice A (B i)‖ := by
        rw [det_apply']
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
        rw [abs_mul, abs_unit_intCast, one_mul, abs_prod]
        exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => PiLp.norm_apply_le (rowLattice A (B i)) (σ i)
    _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
        gcongr
        exact le_trans (mod_cast Nat.factorial_le_pow _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hN _)

theorem exists_rows_exchange (hA : A.det ≠ 0) : ∃ B : Matrix ι ι ℤ, B.det ≠ 0 ∧
    ∀ i x, (B.updateRow i x).det ≠ 0 → ‖rowLattice A (B i)‖ ≤ 2 * ‖rowLattice A x‖ := by
  let P (B : {B : Matrix ι ι ℤ // B.det ≠ 0}) := ∏ i, ‖rowLattice A (B.1 i)‖
  have : Nonempty {B : Matrix ι ι ℤ // B.det ≠ 0} := ⟨⟨1, by simp⟩⟩
  have low (B) : |A.det| / (Fintype.card ι + 1) ^ Fintype.card ι ≤ P B :=
    (div_le_iff₀' (by positivity)).2 (abs_det_le_prod_rowLattice (by linarith) B.2)
  have pos : 0 < ⨅ B, P B := lt_of_lt_of_le (by positivity) (le_ciInf low)
  obtain ⟨B, lt⟩ := exists_lt_of_ciInf_lt (f := P) (lt_two_mul_self pos)
  refine ⟨B, B.2, fun i x ne => ?_⟩
  have le : ⨅ B, P B ≤ P ⟨_, ne⟩ := ciInf_le ⟨_, Set.forall_mem_range.2 low⟩ _
  have h : P B < 2 * P ⟨_, ne⟩ := by linarith
  simp only [P] at h
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), updateRow_self, ← mul_assoc,
    prod_congr rfl fun j hj => congrArg (‖rowLattice A ·‖) (updateRow_ne (b := x) (M := B.1) (ne_of_mem_erase hj))] at h
  exact (lt_of_mul_lt_mul_right h (by positivity)).le

theorem exists_minima (hA : A.det ≠ 0) (pos : 0 < N) (hN : Fintype.card ι ≤ N) :
    ∃ B : Matrix ι ι ℤ, B.det ≠ 0 ∧ ∏ i, ‖rowLattice A (B i)‖ ≤ (4 * N) ^ Fintype.card ι * |A.det| ∧
      ∀ i, ∃ j, ‖rowLattice A (B i)‖ ≤ 2 * ‖rowLattice A (Pi.single j 1)‖ := by
  obtain ⟨B, hB, ex⟩ := exists_rows_exchange hA
  refine ⟨B, hB, ?_, fun i => ?_⟩
  swap
  · rw [det_eq_sum_mul_adjugate_row B i] at hB
    obtain ⟨j, -, ne⟩ := exists_ne_zero_of_sum_ne_zero hB
    exact ⟨j, ex i _ (adjugate_apply B j i ▸ right_ne_zero_of_mul ne)⟩
  let t i := ‖rowLattice A (B i)‖
  have tpos (i) : 0 < t i := norm_rowLattice_pos hA fun h => hB (det_eq_zero_of_row_eq_zero i (congrFun h))
  have ppos : 0 < ∏ i, t i := prod_pos fun i _ => tpos i
  obtain ⟨u, hu⟩ := exists_orthonormalBasis_sorted (fun i => rowLattice A (B i)) t
  let U : Matrix ι ι ℝ := .of fun i k => u i k
  have hU : |U.det| = 1 := by
    have h : U * Uᵀ = 1 := by
      ext i j
      rw [one_apply, ← orthonormal_iff_ite.1 u.orthonormal i j]
      simp [U, mul_apply, PiLp.inner_apply, mul_comm]
    have := congrArg det h
    rw [det_mul, det_transpose, det_one] at this
    rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]
  let M := diagonal (fun i => 4 * N / t i) * (U * Aᵀ)
  have hM : |M.det| = (4 * N) ^ Fintype.card ι * |A.det| / ∏ i, t i := by
    rw [det_mul, det_mul, det_transpose, det_diagonal, abs_mul, abs_mul, hU, prod_div_distrib, prod_const,
      card_univ, abs_of_pos (by positivity)]
    ring
  by_contra! lt
  obtain ⟨x, ne, small⟩ := exists_ne_zero_norm_mulVec_lt (A := M)
    (abs_pos.1 (by rw [hM]; positivity)) one_pos (by rwa [hM, one_pow, div_lt_one ppos])
  have xpos := norm_rowLattice_pos hA ne
  have key (i) : |⟪u i, rowLattice A x⟫| ≤ ‖rowLattice A x‖ / (2 * N) := by
    by_cases zero : ⟪u i, rowLattice A x⟫ = 0
    · rw [zero, abs_zero]; positivity
    have cr : B.det • x = ∑ j, (B.updateRow j x).det • B j := by
      rw [← det_transpose, ← mulVec_cramer, mulVec_transpose, vecMul_eq_sum]
      simp only [cramer_transpose_apply]
    have e := congrArg (fun y => ⟪u i, rowLattice A y⟫) cr
    simp only [map_sum, map_zsmul, inner_sum, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right] at e
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (e ▸ mul_ne_zero (Int.cast_ne_zero.2 hB) zero)
    have le : t i ≤ 2 * ‖rowLattice A x‖ := (not_lt.1 (mt (hu i j) (right_ne_zero_of_mul hj))).trans
      (ex j x (Int.cast_ne_zero.1 (left_ne_zero_of_mul hj)))
    have h := (norm_le_pi_norm _ i).trans small.le
    have val : (M *ᵥ Int.cast ∘ x) i = 4 * N / t i * ⟪u i, rowLattice A x⟫ := by
      rw [← mulVec_mulVec, mulVec_diagonal, ← mulVec_mulVec, mulVec_transpose, PiLp.inner_apply]
      exact congrArg _ (sum_congr rfl fun k _ => mul_comm _ _)
    have ti := tpos i
    rw [val, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_one ti] at h
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h := (norm_le_card_mul_of_inner key).trans (mul_le_mul_of_nonneg_right hN (by positivity))
  rw [show N * (‖rowLattice A x‖ / (2 * N)) = ‖rowLattice A x‖ / 2 by field_simp] at h
  linarith

end FontaineMazurTheory.Heights
