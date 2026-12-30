import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Ring.GeomSum
section

open scoped Matrix

namespace SemistableCompatibility
namespace NilpotentStrictTriangular
variable {F : Type} [Field F]

def ext1 {k : ℕ} (A : Matrix (Fin k) (Fin k) F) : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (A i))

theorem ext1_mul {k : ℕ} (A B : Matrix (Fin k) (Fin k) F) : ext1 A * ext1 B = ext1 (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [ext1, Matrix.mul_apply, Fin.sum_univ_succ]

theorem ext1_one {k : ℕ} : ext1 (1 : Matrix (Fin k) (Fin k) F) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [ext1, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem ext1_mul_l {k : ℕ} (A : Matrix (Fin k) (Fin k) F) (X : Matrix (Fin (k + 1)) (Fin (k + 1)) F)
    (i : Fin k) (c : Fin (k + 1)) : (ext1 A * X) i.succ c = ∑ l, A i l * X l.succ c := by
  simp [ext1, Matrix.mul_apply, Fin.sum_univ_succ]

theorem ext1_mul_r {k : ℕ} (B : Matrix (Fin k) (Fin k) F) (Z : Matrix (Fin (k + 1)) (Fin (k + 1)) F)
    (r : Fin (k + 1)) (j : Fin k) : (Z * ext1 B) r j.succ = ∑ l, Z r l.succ * B l j := by
  simp [ext1, Matrix.mul_apply, Fin.sum_univ_succ]

theorem ext1_mul_r0 {k : ℕ} (B : Matrix (Fin k) (Fin k) F) (Z : Matrix (Fin (k + 1)) (Fin (k + 1)) F)
    (r : Fin (k + 1)) : (Z * ext1 B) r 0 = Z r 0 := by
  simp [ext1, Matrix.mul_apply, Fin.sum_univ_succ]

theorem ext1_conj {k : ℕ} (A B : Matrix (Fin k) (Fin k) F) (X : Matrix (Fin (k + 1)) (Fin (k + 1)) F)
    (i j : Fin k) : (ext1 A * X * ext1 B) i.succ j.succ = (A * X.submatrix Fin.succ Fin.succ * B) i j := by
  rw [ext1_mul_r]
  simp_rw [ext1_mul_l]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_mul]

theorem sub_pow {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (h0 : ∀ i, M i 0 = 0) (t : ℕ) :
    (M ^ t).submatrix Fin.succ Fin.succ = (M.submatrix Fin.succ Fin.succ) ^ t := by
  induction t with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ', pow_succ', ← ih]
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_succ, h0]

theorem exists_col {k : ℕ} (v : Fin (k + 1) → F) (hv : v ≠ 0) :
    ∃ P : GL (Fin (k + 1)) F, ∀ i, P.val i 0 = v i := by
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact hv (funext h)
  let σ := Equiv.swap (0 : Fin (k + 1)) i0
  let P1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
    Matrix.of fun i j => if j = 0 then v (σ i) else if i = j then 1 else 0
  have hlow : P1.IsLowerTriangular := by
    intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    have hj : j ≠ 0 := fun h => by subst h; exact absurd hij (Fin.not_lt_zero _)
    simp [P1, hj, hij.ne]
  have hdet : P1.det = v i0 := by
    rw [Matrix.det_of_isLowerTriangular P1 hlow, Fin.prod_univ_succ]
    simp [P1, σ, Fin.succ_ne_zero]
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (P1.submatrix σ id) ?_, fun i => ?_⟩
  · rw [Matrix.det_permute, hdet]
    refine mul_ne_zero ?_ hi0
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · simp [P1, σ]

theorem conj_pow' {n : ℕ} (P : GL (Fin n) F) (N : Matrix (Fin n) (Fin n) F) (t : ℕ) :
    (P⁻¹.val * N * P.val) ^ t = P⁻¹.val * N ^ t * P.val := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [Units.mul_inv_cancel_left]

theorem nil_tri : ∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) F), IsNilpotent N →
    ∃ Y : GL (Fin n) F, (Y⁻¹.val * N * Y.val).BlockTriangular id ∧ ∀ j, (Y⁻¹.val * N * Y.val) j j = 0 := by
  intro n
  induction n with
  | zero => intro N _; exact ⟨1, fun i => i.elim0, fun j => j.elim0⟩
  | succ k ih =>
    intro N hN
    have hdet : N.det = 0 := by
      obtain ⟨e, he⟩ := hN
      have : N.det ^ e = 0 := by rw [← Matrix.det_pow, he, Matrix.det_zero]
      by_contra hne
      exact pow_ne_zero e hne this
    obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨P, hP⟩ := exists_col v hv
    have h0 : ∀ i, (P⁻¹.val * N * P.val) i 0 = 0 := by
      intro i
      have e1 : (fun l => P.val l 0) = v := funext hP
      have e2 : (P⁻¹.val * N * P.val) i 0 = ((P⁻¹.val * N) *ᵥ (fun l => P.val l 0)) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [e2, e1, ← Matrix.mulVec_mulVec, hNv, Matrix.mulVec_zero]
      rfl
    have hM' : IsNilpotent ((P⁻¹.val * N * P.val).submatrix Fin.succ Fin.succ) := by
      obtain ⟨e, he⟩ := hN
      refine ⟨e, ?_⟩
      rw [← sub_pow _ h0, conj_pow', he]
      simp
    obtain ⟨Q', hQ1, hQ2⟩ := ih _ hM'
    let Q : GL (Fin (k + 1)) F := ⟨ext1 Q'.val, ext1 Q'⁻¹.val,
      by rw [ext1_mul, Units.mul_inv, ext1_one], by rw [ext1_mul, Units.inv_mul, ext1_one]⟩
    refine ⟨P * Q, ?_⟩
    have hS : (P * Q)⁻¹.val * N * (P * Q).val = ext1 Q'⁻¹.val * (P⁻¹.val * N * P.val) * ext1 Q'.val := by
      simp only [mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
      rfl
    have hS0 : ∀ i, (ext1 Q'⁻¹.val * (P⁻¹.val * N * P.val) * ext1 Q'.val) i 0 = 0 := by
      intro i
      rw [ext1_mul_r0, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun l _ => by rw [h0 l, mul_zero]
    rw [hS]
    constructor
    · intro i j hij
      induction j using Fin.cases with
      | zero => exact hS0 i
      | succ j' =>
        induction i using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ i' =>
          rw [ext1_conj]
          exact hQ1 (Fin.succ_lt_succ_iff.mp hij)
    · intro j
      induction j using Fin.cases with
      | zero => exact hS0 0
      | succ j' => rw [ext1_conj]; exact hQ2 j'
end NilpotentStrictTriangular
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace TriangularDiagonalPowers
open Matrix
variable {F : Type} [Field F] [CharZero F]

theorem diag_mul {m : ℕ} {A C : Matrix (Fin m) (Fin m) F} (hA : A.BlockTriangular id)
    (hC : C.BlockTriangular id) (i : Fin m) : (A * C) i i = A i i * C i i := by
  rw [mul_apply, Finset.sum_eq_single i]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hA (show id l < id i from h), zero_mul]
    · rw [hC (show id i < id l from h), mul_zero]
  · simp

theorem diag_pow {m : ℕ} {B : Matrix (Fin m) (Fin m) F} (hB : B.BlockTriangular id) (hd : ∀ i, B i i = 1)
    (k : ℕ) (i : Fin m) : (B ^ k) i i = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, diag_mul (hB.pow k) hB, ih, hd, one_mul]

theorem uni_one {m : ℕ} {B : Matrix (Fin m) (Fin m) F} (hB : B.BlockTriangular id) (hd : ∀ i, B i i = 1)
    {k : ℕ} (hk : 0 < k) (hp : B ^ k = 1) : B = 1 := by
  set S := ∑ j ∈ Finset.range k, B ^ j with hS
  have e : S * (B - 1) = 0 := by rw [hS, geom_sum_mul, hp, sub_self]
  have hSt : S.BlockTriangular id := by
    have : S ∈ blockTriangularSubsemiring F (id : Fin m → Fin m) :=
      Subsemiring.sum_mem _ fun j _ => Subsemiring.pow_mem _ hB j
    exact this
  have hSd : ∀ i, S i i = k := fun i => by
    rw [hS, Matrix.sum_apply]
    simp [diag_pow hB hd]
  have hdet : S.det ≠ 0 := by
    rw [det_of_isUpperTriangular hSt]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [hSd]; exact_mod_cast hk.ne'
  have hu : IsUnit S := (isUnit_iff_isUnit_det S).2 (isUnit_iff_ne_zero.2 hdet)
  have := hu.mul_right_eq_zero.1 e
  exact sub_eq_zero.1 this

theorem cols_one {n m : ℕ} (hmn : m ≤ n) (T : Matrix (Fin n) (Fin n) F)
    (hT : ∀ i j : Fin n, (j : ℕ) < m → (j < i → T i j = 0) ∧ T j j = 1) {k : ℕ} (hk : 0 < k) (hp : T ^ k = 1)
    (i j : Fin n) (hj : (j : ℕ) < m) : T i j = if i = j then 1 else 0 := by
  let B : Matrix (Fin m) (Fin m) F := fun a b => T (Fin.castLE hmn a) (Fin.castLE hmn b)
  have hsum : ∀ (A : Matrix (Fin n) (Fin n) F) (a : Fin n) (b : Fin m),
      (A * T) a (Fin.castLE hmn b) = ∑ c : Fin m, A a (Fin.castLE hmn c) * T (Fin.castLE hmn c) (Fin.castLE hmn b) := by
    intro A a b
    rw [mul_apply]
    calc ∑ c : Fin n, A a c * T c (Fin.castLE hmn b)
        = ∑ c ∈ Finset.univ.map (Fin.castLEEmb hmn), A a c * T c (Fin.castLE hmn b) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_).symm
          have hcm : ¬ (c : ℕ) < m := fun h => hc (Finset.mem_map.2 ⟨⟨c, h⟩, Finset.mem_univ _, rfl⟩)
          rw [(hT c (Fin.castLE hmn b) b.isLt).1 (Fin.lt_def.2 (by simp; omega)), mul_zero]
      _ = _ := Finset.sum_map _ _ _
  have hpow : ∀ l, ∀ a b : Fin m, (B ^ l) a b = (T ^ l) (Fin.castLE hmn a) (Fin.castLE hmn b) := by
    intro l
    induction l with
    | zero =>
      intro a b
      simp only [pow_zero, one_apply, Fin.castLE_inj]
    | succ l ih =>
      intro a b
      rw [pow_succ, pow_succ, hsum, mul_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [ih]
  have hBt : B.BlockTriangular id := fun a b hab => (hT _ _ b.isLt).1 (Fin.lt_def.2 (by simpa using hab))
  have hB1 : B = 1 := uni_one hBt (fun a => (hT (Fin.castLE hmn a) (Fin.castLE hmn a) a.isLt).2) hk (by
    ext a b
    rw [hpow, hp]
    simp only [one_apply, Fin.castLE_inj])
  by_cases hi : (i : ℕ) < m
  · by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      exact (hT i i hj).2
    · rw [if_neg hij]
      have := congrFun (congrFun hB1 ⟨i, hi⟩) ⟨j, hj⟩
      simp only [B, one_apply] at this
      rw [if_neg (show ¬ ((⟨i, hi⟩ : Fin m) = ⟨j, hj⟩) from fun h => hij (Fin.ext (Fin.mk.inj_iff.1 h)))] at this
      exact this
  · rw [if_neg (fun h => hi (by rw [h]; exact hj)), (hT i j hj).1 (Fin.lt_def.2 (by omega))]

end TriangularDiagonalPowers
end SemistableCompatibility
end
