import Mathlib
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.NilpotentConjugacy
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.AdjointCubicRelation
section

open Matrix

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.BlockKroneckerRank

variable {F : Type} [Field F]

theorem bd_mulVec {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} (A : I → Matrix (Fin d) (Fin d) F)
    (v : Fin d × I → F) (i : Fin d) (k : I) :
    (blockDiagonal A *ᵥ v) (i, k) = (A k *ᵥ fun j => v (j, k)) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

theorem rank_bd {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} (A : I → Matrix (Fin d) (Fin d) F) :
    (blockDiagonal A).rank = ∑ i, (A i).rank := by
  classical
  let kz := fun k : I => LinearMap.ker (Matrix.toLin' (A k))
  let kk := LinearMap.ker (Matrix.toLin' (blockDiagonal A))
  let e : (∀ k, kz k) ≃ₗ[F] kk :=
    { toFun := fun v => ⟨fun p => (v p.2 : Fin d → F) p.1, by
        simp only [kk, LinearMap.mem_ker, Matrix.toLin'_apply]
        ext ⟨i, k⟩
        rw [bd_mulVec]
        have := (v k).2
        simp only [kz, LinearMap.mem_ker, Matrix.toLin'_apply] at this
        exact congrFun this i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w k => ⟨fun i => (w : Fin d × I → F) (i, k), by
        have := w.2
        simp only [kk, LinearMap.mem_ker, Matrix.toLin'_apply] at this
        simp only [kz, LinearMap.mem_ker, Matrix.toLin'_apply]
        ext i
        rw [← bd_mulVec]
        exact congrFun this (i, k)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := e.finrank_eq
  rw [Module.finrank_pi_fintype] at h1
  have h2 := fun k => LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (A k))
  have h3 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (blockDiagonal A))
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h2 h3
  have h6 : ∑ k, ((A k).rank + Module.finrank F (kz k)) = ∑ _k : I, d :=
    Finset.sum_congr rfl fun k _ => h2 k
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h6
  have h5 : (blockDiagonal A).rank =
      Module.finrank F (LinearMap.range (Matrix.toLin' (blockDiagonal A))) := rfl
  have h7 : Fintype.card I * d = d * Fintype.card I := mul_comm _ _
  rw [h5]
  simp only [kk] at h1
  omega

theorem rk_blk (I : Type) [Fintype I] [DecidableEq I] (N d : ℕ) (e : Fin N ≃ I × Fin d)
    (A : I → Matrix (Fin d) (Fin d) F) :
    (Matrix.reindex (e.trans (Equiv.prodComm _ _)).symm (e.trans (Equiv.prodComm _ _)).symm
      (Matrix.blockDiagonal A)).rank = ∑ i, (A i).rank := by
  rw [rank_reindex, rank_bd]

theorem kronecker_one_eq_blockDiagonal (m m' : ℕ) (A : Matrix (Fin m) (Fin m) F) :
    Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin m') (Fin m') F) = blockDiagonal fun _ : Fin m' => A := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [kroneckerMap_apply, blockDiagonal_apply, one_apply]

theorem one_kronecker_eq_blockDiagonal_submatrix (m m' : ℕ) (A : Matrix (Fin m) (Fin m) F) :
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m') (Fin m') F) A =
      (blockDiagonal fun _ : Fin m' => A).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp [kroneckerMap_apply, blockDiagonal_apply, one_apply]

theorem rank_kronecker_one₂ (m m' : ℕ) (A : Matrix (Fin m) (Fin m) F) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin m') (Fin m') F))).rank = m' * A.rank ∧
    (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m') (Fin m') F) A)).rank = m' * A.rank := by
  refine ⟨?_, ?_⟩
  · rw [rank_reindex, kronecker_one_eq_blockDiagonal, rank_bd]; simp
  · rw [rank_reindex, one_kronecker_eq_blockDiagonal_submatrix, rank_submatrix, rank_bd]; simp

end DeRhamReciprocity.F.JordanTypeRanks.BlockKroneckerRank
end
end
section

open Matrix Polynomial

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.SymPowerMatrixHom

section symk
variable {A : Type} [CommRing A]

def sm (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin (k + 1)) (Fin (k + 1)) A :=
  fun i j => ((C (x 0 0) + C (x 1 0) * X) ^ (k - j.val) * (C (x 0 1) + C (x 1 1) * X) ^ j.val).coeff i.val

def hm (u v : A[X]) (n : ℕ) (p : A[X]) : A[X] := MvPolynomial.aeval ![v, u] (p.homogenize n)

theorem hm_eq (u v : A[X]) (n : ℕ) (p : A[X]) :
    hm u v n p = ∑ l : Fin (n + 1), C (p.coeff l) * (u ^ (n - l.val) * v ^ l.val) := by
  rw [hm, homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_two, mul_comm]

theorem lin_deg (a b : A) : (C a + C b * X).natDegree ≤ 1 := by compute_degree

theorem homogeneousEval_mul (u v : A[X]) {p q : A[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    hm u v (m + n) (p * q) = hm u v m p * hm u v n q := by
  rw [hm, homogenize_mul _ _ hp hq, map_mul]; rfl

theorem pow_deg (a b : A) (n : ℕ) : ((C a + C b * X) ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by have := lin_deg a b; nlinarith)

theorem hm_linear_pow (u v : A[X]) (a b : A) (n : ℕ) :
    hm u v n ((C a + C b * X) ^ n) = (C a * u + C b * v) ^ n := by
  induction n with
  | zero => simp [hm]
  | succ n ih =>
    rw [pow_succ, homogeneousEval_mul u v (pow_deg a b n) (lin_deg a b), ih, pow_succ]
    congr 1
    rw [hm_eq]; simp [Fin.sum_univ_two, coeff_X]

theorem symPowerMatrix_mul₃ (k : ℕ) (g h : Matrix (Fin 2) (Fin 2) A) : sm k (g * h) = sm k g * sm k h := by
  ext i j
  have e := homogeneousEval_mul (C (g 0 0) + C (g 1 0) * X) (C (g 0 1) + C (g 1 1) * X)
    (pow_deg (h 0 0) (h 1 0) (k - j.val)) (pow_deg (h 0 1) (h 1 1) j.val)
  rw [hm_linear_pow, hm_linear_pow, Nat.sub_add_cancel (by omega), hm_eq] at e
  have e2 := congrArg (coeff · i) e
  simp only [finsetSum_coeff, coeff_C_mul] at e2
  simp only [sm, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Finset.sum_congr rfl fun l _ => mul_comm _ _, e2]
  congr 2 <;> congr 1 <;> simp only [map_add, map_mul] <;> ring

theorem symPowerMatrix_one₂ (k : ℕ) : sm k (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  ext i j
  simp [sm, Matrix.one_apply, coeff_X_pow, Fin.ext_iff]

end symk
end DeRhamReciprocity.F.JordanTypeRanks.SymPowerMatrixHom
end
end
section

open Matrix Polynomial

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.EchelonPowerRank
open DeRhamReciprocity.F.JordanTypeRanks.SymPowerMatrixHom

variable {F : Type} [Field F]

def Ech (n m : ℕ) (M : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i j : Fin n, j.val < i.val + m → M i j = 0) ∧ ∀ i j : Fin n, j.val = i.val + m → M i j ≠ 0

theorem echelon_pow {n : ℕ} (T : Matrix (Fin n) (Fin n) F) (hT : Ech n 1 T) (m : ℕ) : Ech n m (T ^ m) := by
  induction m with
  | zero =>
    refine ⟨fun i j h => ?_, fun i j h => ?_⟩
    · rw [pow_zero, one_apply_ne]; intro e; subst e; omega
    · rw [pow_zero, show i = j from Fin.ext (by omega), one_apply_eq]; exact one_ne_zero
  | succ m ih =>
    refine ⟨fun i j h => ?_, fun i j h => ?_⟩
    · rw [pow_succ, mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l.val < i.val + m
      · rw [ih.1 i l hl, zero_mul]
      · rw [hT.1 l j (by omega), mul_zero]
    · rw [pow_succ, mul_apply, Finset.sum_eq_single ⟨i.val + m, by omega⟩]
      · exact mul_ne_zero (ih.2 _ _ rfl) (hT.2 _ _ (by simp only; omega))
      · intro l _ hl
        by_cases h2 : l.val < i.val + m
        · rw [ih.1 i l h2, zero_mul]
        · have h3 : l.val ≠ i.val + m := fun e => hl (Fin.ext e)
          rw [hT.1 l j (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h

theorem rank_of_ech {n m : ℕ} (hmn : m ≤ n) (M : Matrix (Fin n) (Fin n) F) (h : Ech n m M) :
    M.rank = n - m := by
  classical
  let f : Fin (n - m) → Fin n := fun a => ⟨a.val, by omega⟩
  let g : Fin (n - m) → Fin n := fun b => ⟨b.val + m, by omega⟩
  have hQ : (M.submatrix f g).rank = n - m := by
    have hdet : (M.submatrix f g).det ≠ 0 := by
      rw [det_of_isUpperTriangular]
      · exact Finset.prod_ne_zero_iff.2 fun a _ => h.2 _ _ (by simp [f, g])
      · intro a b hab
        have : b.val < a.val := hab
        exact h.1 _ _ (by simp only [f, g]; omega)
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)), Fintype.card_fin]
  have hle : (M.submatrix f g).rank ≤ M.rank := by
    have e : M.submatrix f g = (1 : Matrix (Fin n) (Fin n) F).submatrix f (Equiv.refl _) * M *
        (1 : Matrix (Fin n) (Fin n) F).submatrix (Equiv.refl _) g := by
      rw [one_submatrix_mul, mul_submatrix_one]; rfl
    rw [e]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  let w : Fin n → F := fun i => if i.val < n - m then 1 else 0
  have hM : M = diagonal w * M := by
    ext i j
    rw [diagonal_mul]
    by_cases hi : i.val < n - m
    · simp [w, hi]
    · simp only [w, hi, if_false, zero_mul]
      exact h.1 i j (by omega)
  have hw : Fintype.card {i : Fin n // w i ≠ 0} = n - m := by
    let e : {i : Fin n // w i ≠ 0} ≃ Fin (n - m) :=
      { toFun := fun i => ⟨i.1.val, by
          have := i.2
          simp only [w] at this
          by_contra hc
          exact this (if_neg hc)⟩
        invFun := fun a => ⟨f a, by simp [w, f, a.2]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hup : M.rank ≤ n - m := by
    rw [hM]
    exact (rank_mul_le_left _ _).trans (by rw [rank_diagonal, hw])
  omega

end DeRhamReciprocity.F.JordanTypeRanks.EchelonPowerRank
end
end
section

open Matrix Polynomial

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.SymPowerJordanEchelon
open DeRhamReciprocity.F.JordanTypeRanks.SymPowerMatrixHom DeRhamReciprocity.F.JordanTypeRanks.EchelonPowerRank

variable {F : Type} [Field F]

def jJ : Matrix (Fin 2) (Fin 2) F := !![1, 1; 0, 1]

theorem sm_jordanBlock_apply_eq_choose (k : ℕ) (i j : Fin (k + 1)) : sm k (jJ : Matrix (Fin 2) (Fin 2) F) i j = (j.val.choose i.val : F) := by
  simp [sm, jJ, coeff_one_add_X_pow]

theorem ech_sm_jordanBlock_sub_one [CharZero F] (k : ℕ) : Ech (k + 1) 1 (sm k (jJ : Matrix (Fin 2) (Fin 2) F) - 1) := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · rw [Matrix.sub_apply, sm_jordanBlock_apply_eq_choose]
    rcases Nat.lt_or_ge j.val i.val with h' | h'
    · rw [Nat.choose_eq_zero_of_lt h', one_apply_ne (fun e => by subst e; omega)]; simp
    · have : i = j := Fin.ext (by omega)
      subst this; simp
  · rw [Matrix.sub_apply, sm_jordanBlock_apply_eq_choose, one_apply_ne (fun e => by subst e; omega), h, Nat.choose_succ_self_right, sub_zero]
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)

theorem mul_self_eq_zero_of_isNilpotent_fin_two (N : Matrix (Fin 2) (Fin 2) F) (hn : IsNilpotent N) : N * N = 0 := by
  have ch : N * N = N.trace • N - N.det • (1 : Matrix (Fin 2) (Fin 2) F) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring
  obtain ⟨k, hk⟩ := hn
  have hd : N.det = 0 := by
    have : N.det ^ k = 0 := by rw [← det_pow, hk, det_zero]
    exact eq_zero_of_pow_eq_zero this
  rw [hd, zero_smul, sub_zero] at ch
  have hp : ∀ m : ℕ, N ^ (m + 1) = N.trace ^ m • N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, smul_mul_assoc, ch, smul_smul, pow_succ]
  by_cases h0 : N = 0
  · rw [h0, mul_zero]
  have : N.trace ^ k • N = 0 := by rw [← hp, pow_succ, hk, zero_mul]
  have ht : N.trace = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.1 this).resolve_right h0)
  rw [ch, ht, zero_smul]

end DeRhamReciprocity.F.JordanTypeRanks.SymPowerJordanEchelon
end
end
section

open Matrix

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.SymPowerUnipotentRank
open DeRhamReciprocity.F.JordanTypeRanks.SymPowerMatrixHom DeRhamReciprocity.F.JordanTypeRanks.EchelonPowerRank DeRhamReciprocity.F.JordanTypeRanks.SymPowerJordanEchelon

variable {F : Type} [Field F]

theorem conj_e (N : Matrix (Fin 2) (Fin 2) F) (hNN : N * N = 0) (hN0 : N ≠ 0) :
    ∃ g : Matrix (Fin 2) (Fin 2) F, g.det ≠ 0 ∧ N * g = g * !![0, 1; 0, 0] := by
  have e : ∀ i j, N i 0 * N 0 j + N i 1 * N 1 j = 0 := fun i j => by
    have := congrFun (congrFun hNN i) j
    simpa [mul_apply, Fin.sum_univ_two] using this
  obtain ⟨a, b, hab⟩ : ∃ a b, N a b ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hN0 (Matrix.ext hc)
  refine ⟨of fun i c => if c = 0 then N i b else (if i = b then 1 else 0), ?_, ?_⟩
  · rw [det_fin_two]
    have e00 := e 0 0
    have e11 := e 1 1
    fin_cases b
    · simp
      intro hc
      rw [hc, mul_zero, add_zero, mul_self_eq_zero] at e00
      fin_cases a <;> simp_all
    · simp
      intro hc
      rw [hc, mul_zero, zero_add, mul_self_eq_zero] at e11
      fin_cases a <;> simp_all
  · ext i c
    fin_cases b <;> fin_cases i <;> fin_cases c <;> simp [mul_apply, Fin.sum_univ_two, e]

theorem jordanBlock_eq_nilpotent_add_one : (jJ : Matrix (Fin 2) (Fin 2) F) = !![0, 1; 0, 0] + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jJ]

theorem conj_pow {k : ℕ} (S T S' : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (h2 : S' * S = 1) (h1 : S * S' = 1) :
    ∀ m : ℕ, (S * T * S') ^ m = S * T ^ m * S' := by
  intro m
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one, h1]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc S' S (T * S'), h2, one_mul]

theorem rk_sym [CharZero F] (k : ℕ) (u : Matrix (Fin 2) (Fin 2) F) (hn : IsNilpotent (u - 1)) (hu : u ≠ 1)
    (i : ℕ) : ((sm k u - 1) ^ i).rank = k + 1 - i := by
  obtain ⟨g, hg, hE⟩ := conj_e (u - 1) (mul_self_eq_zero_of_isNilpotent_fin_two _ hn) (sub_ne_zero.2 hu)
  have hug : u * g = g * jJ := by
    rw [jordanBlock_eq_nilpotent_add_one, mul_add, mul_one, ← hE, sub_mul, one_mul, sub_add_cancel]
  have hgi : g * g⁻¹ = 1 := mul_nonsing_inv g (isUnit_iff_ne_zero.2 hg)
  have hig : g⁻¹ * g = 1 := nonsing_inv_mul g (isUnit_iff_ne_zero.2 hg)
  have h1 : sm k g * sm k g⁻¹ = 1 := by rw [← symPowerMatrix_mul₃, hgi, symPowerMatrix_one₂]
  have h2 : sm k g⁻¹ * sm k g = 1 := by rw [← symPowerMatrix_mul₃, hig, symPowerMatrix_one₂]
  have h3 : sm k u - 1 = sm k g * (sm k jJ - 1) * sm k g⁻¹ := by
    have : sm k u = sm k g * sm k jJ * sm k g⁻¹ := by
      rw [← symPowerMatrix_mul₃, ← symPowerMatrix_mul₃, ← hug, mul_assoc, hgi, mul_one]
    rw [this, mul_sub, sub_mul, mul_one, h1]
  rw [h3, conj_pow _ _ _ h2 h1, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_right_inverse h2),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse h1)]
  have he := echelon_pow _ (ech_sm_jordanBlock_sub_one (F := F) k) i
  by_cases hi : i ≤ k + 1
  · exact rank_of_ech hi _ he
  · have hz : (sm k (jJ : Matrix (Fin 2) (Fin 2) F) - 1) ^ i = 0 := by
      ext a c
      exact he.1 a c (by omega)
    rw [hz, rank_zero]
    omega

end DeRhamReciprocity.F.JordanTypeRanks.SymPowerUnipotentRank
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks

theorem rankKroneckerOne_holds : RankKroneckerOne := fun _ _ m m' A => BlockKroneckerRank.rank_kronecker_one₂ m m' A

theorem rkSym_holds : RkSym := fun _ _ k u hn hu i => SymPowerUnipotentRank.rk_sym k u hn hu i

theorem rkBlk_holds : RkBlk := fun _ _ I _ _ N d e A => BlockKroneckerRank.rk_blk I N d e A

end DeRhamReciprocity.F.JordanTypeRanks

end
end
section

namespace DeRhamReciprocity.F.JordanTypeRanks

theorem jordanTypeClauses_of_rank_lemmas (hT : NilpotentHasJordanType) (hE : ExpRk) (hC : NilpotentConjOfRanks) (hY : JordanTypeUnique) (hK : RankKroneckerOne) (hS : RkSym) (hI : JordanTypeInduction₂) :
    DeRhamReciprocity.F.JTa :=
  jTa_of (jEx_of grothendieckUnipotentInertia_holds hT hE) (jUn_of grothendieckUnipotentInertia_holds hE hC hY) jUp_holds jCj_holds (jSym_of grothendieckUnipotentInertia_holds hS)
    (jTn_of hK) hI

end DeRhamReciprocity.F.JordanTypeRanks

namespace DeRhamReciprocity.F

theorem jTa_holds : JTa :=
  DeRhamReciprocity.F.JordanTypeRanks.jordanTypeClauses_of_rank_lemmas DeRhamReciprocity.F.JordanTypeRanks.nilpotentHasJordanType_holds DeRhamReciprocity.F.JordanTypeRanks.expRk_holds DeRhamReciprocity.F.JordanTypeRanks.nilpotentConjOfRanks_holds
    DeRhamReciprocity.F.JordanTypeRanks.jordanTypeUnique_holds DeRhamReciprocity.F.JordanTypeRanks.rankKroneckerOne_holds DeRhamReciprocity.F.JordanTypeRanks.rkSym_holds
    (DeRhamReciprocity.F.JordanTypeRanks.jInd_of DeRhamReciprocity.F.JordanTypeRanks.grothendieckUnipotentInertia_holds DeRhamReciprocity.F.JordanTypeRanks.expRk_holds DeRhamReciprocity.F.JordanTypeRanks.rkBlk_holds)

end DeRhamReciprocity.F

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.ScalarBlockRepresentations
variable {p : ℕ} [Fact p.Prime]

def scRep (χ : G → (Ol p)ˣ) : Rep 2 (Ol p) := fun g =>
  ⟨(χ g : Ol p) • (1 : Matrix (Fin 2) (Fin 2) (Ol p)), (((χ g)⁻¹ : (Ol p)ˣ) : Ol p) • (1 : Matrix (Fin 2) (Fin 2) (Ol p)),
    by simp [smul_smul], by simp [smul_smul]⟩

def bdRep {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Rep 2 (Ol p)) : Rep (Fintype.card (Fin 2 × ι)) (Ol p) :=
  fun g => ⟨Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _) (Matrix.blockDiagonal fun i => (B i g).val),
    Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _) (Matrix.blockDiagonal fun i => (B i g)⁻¹.val),
    by simp [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul, ← Pi.one_def, Matrix.blockDiagonal_one],
    by simp [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul, ← Pi.one_def, Matrix.blockDiagonal_one]⟩

theorem gen_bdRep_apply {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Rep 2 (Ol p)) (g : G) (a b : Fin 2 × ι) :
    (gen (bdRep B) g).val (Fintype.equivFin _ a) (Fintype.equivFin _ b) =
      if a.2 = b.2 then (gen (B a.2) g).val a.1 b.1 else 0 := by
  obtain ⟨i, k⟩ := a
  obtain ⟨j, l⟩ := b
  simp only [gen, bdRep, Matrix.GeneralLinearGroup.map]
  simp [Matrix.blockDiagonal_apply]
  split_ifs <;> simp_all

end DeRhamReciprocity.F.ScalarBlockRepresentations
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.JointZariskiDensity
open DeRhamReciprocity.F.ScalarBlockRepresentations
variable {p : ℕ} [Fact p.Prime]

def complementBlockSumRep {T C : Type} [Fintype T] [Fintype C] [DecidableEq T] (A : T → Rep 2 (Ol p)) (χ : C → G → (Ol p)ˣ) (t : T) :
    Rep (Fintype.card (Fin 2 × ({t' // t' ≠ t} ⊕ C))) (Ol p) :=
  bdRep (Sum.elim (fun t' : {t' // t' ≠ t} => A t'.1) fun c => scRep (χ c))

def DenseInBlock {T C : Type} [DecidableEq T] (K : Fld) (A : T → Rep 2 (Ol p)) (χ : C → G → (Ol p)ˣ) (t : T) : Prop :=
  ∀ N : Fld, FiniteDimensional ℚ N → ∀ f : MvPolynomial ((T × Fin 2 × Fin 2) ⊕ C) (Ql p),
    (∀ g ∈ CyclotomicTowerGalois p (K ⊔ N), MvPolynomial.eval (cz A χ g 1) f = 0) →
    ∀ g ∈ CyclotomicTowerGalois p (K ⊔ N), ∀ s : Matrix (Fin 2) (Fin 2) (Ql p), s.det = 1 →
      MvPolynomial.eval (cz A χ g (Function.update 1 t s)) f = 0

def AdjointNotSubquotient : Prop := ∀ (p : ℕ) [Fact p.Prime] (K N : Fld) (ι : Type) [Fintype ι] [DecidableEq ι] (A : Rep 2 (Ol p))
  (B : ι → Rep 2 (Ol p)), K ≤ N → IsRep (Gal K) A → (∀ i, IsRep (Gal K) (B i)) → AdIrr (Gal N) (gen A) →
  (∀ i, (∃ h ∈ Gal N, tau A h ≠ 4 ∧ tau A h ≠ tau (B i) h) ∨ ∃ θ : G → (Ol p)ˣ, B i = scRep θ) →
  ¬ AdQuo K (Gal N) A (bdRep B)

def BlockSumScalarIsRep : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld), (∀ θ : G → (Ol p)ˣ, IsRep (Gal K) (PolarisedDeformation.c1 θ) → IsRep (Gal K) (scRep θ)) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B : ι → Rep 2 (Ol p)), (∀ i, IsRep (Gal K) (B i)) → IsRep (Gal K) (bdRep B)

def DenseInBlockOfBlockSum : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (T C : Type) [Fintype T] [Fintype C] [DecidableEq T]
  (A : T → Rep 2 (Ol p)) (χ : C → G → (Ol p)ˣ) (t : T), Dens K (A t) (complementBlockSumRep A χ t) → DenseInBlock K A χ t

def CompP : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (T C : Type) [Fintype T] [Fintype C] [DecidableEq T]
  (A : T → Rep 2 (Ol p)) (χ : C → G → (Ol p)ˣ), (∀ t, DenseInBlock K A χ t) → IsJointlyZariskiDense K A χ

end DeRhamReciprocity.F.JointZariskiDensity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.JointDensityAssembly
open DeRhamReciprocity.F.ScalarBlockRepresentations DeRhamReciprocity.F.JointZariskiDensity

theorem gal_sup_le (K N : Fld) : Gal (K ⊔ N) ≤ Gal N :=
  IntermediateField.fixingSubgroup_antitone le_sup_right

theorem pointPartAtL_of (hE : AdjointNotSubquotient) (hR : BlockSumScalarIsRep) (hO : DenseInBlockOfBlockSum) (hC : CompP) : JointDensityConjugation := by
  intro hJ0 _ p _ K T C _ _ _ A χ hK hA hχ hS
  apply hC
  intro t
  apply hO
  obtain ⟨_, N₀, hKN, hN, hAd, hSc⟩ := (hA t).2
  have hρ : IsRep (Gal K) (complementBlockSumRep A χ t) := by
    refine (hR p K).2 _ _ ?_
    rintro (⟨t', _⟩ | c)
    · exact (hA t').1
    · exact (hR p K).1 _ (hχ c)
  rcases hJ0 p 2 _ K N₀ (A t) (complementBlockSumRep A χ t) le_rfl hKN hN (hA t).1 hρ hAd hSc with h | h
  · exact h
  · exfalso
    refine hE p K N₀ _ (A t) _ hKN (hA t).1 ?_ hAd ?_ h
    · rintro (⟨t', _⟩ | c)
      · exact (hA t').1
      · exact (hR p K).1 _ (hχ c)
    · rintro (⟨t', ht'⟩ | c)
      · left
        obtain ⟨h, hh, h1, h2⟩ := hS t t' (Ne.symm ht') N₀ hN
        exact ⟨h, gal_sup_le K N₀ hh, h1, h2⟩
      · right
        exact ⟨χ c, rfl⟩

end DeRhamReciprocity.F.JointDensityAssembly
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.DiagonalBlockProjection
open DeRhamReciprocity.F.ScalarBlockRepresentations
variable {p : ℕ} [Fact p.Prime]

def diagonalBlock {R ι : Type} [Fintype ι] (i : ι) (X : Matrix (Fin (Fintype.card (Fin 2 × ι))) (Fin (Fintype.card (Fin 2 × ι))) R) :
    Matrix (Fin 2) (Fin 2) R := fun a b => X (Fintype.equivFin _ (a, i)) (Fintype.equivFin _ (b, i))

theorem prj_conj {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (P Q X : Matrix (Fin (Fintype.card (Fin 2 × ι))) (Fin (Fintype.card (Fin 2 × ι))) R)
    (D D' : ι → Matrix (Fin 2) (Fin 2) R)
    (hP : ∀ x y, P (Fintype.equivFin _ x) (Fintype.equivFin _ y) = if x.2 = y.2 then D x.2 x.1 y.1 else 0)
    (hQ : ∀ x y, Q (Fintype.equivFin _ x) (Fintype.equivFin _ y) = if x.2 = y.2 then D' x.2 x.1 y.1 else 0) (i : ι) :
    diagonalBlock i (P * X * Q) = D i * diagonalBlock i X * D' i := by
  set e := Fintype.equivFin (Fin 2 × ι)
  have hP' : P.submatrix e e = Matrix.blockDiagonal D := by
    ext x y; simp only [Matrix.submatrix_apply, hP, Matrix.blockDiagonal_apply]
  have hQ' : Q.submatrix e e = Matrix.blockDiagonal D' := by
    ext x y; simp only [Matrix.submatrix_apply, hQ, Matrix.blockDiagonal_apply]
  have hm : (P * X * Q).submatrix e e = Matrix.blockDiagonal D * X.submatrix e e * Matrix.blockDiagonal D' := by
    rw [← hP', ← hQ', Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  ext a b
  have := congrFun (congrFun hm (a, i)) (b, i)
  simp only [Matrix.submatrix_apply] at this
  show (P * X * Q) (e (a, i)) (e (b, i)) = _
  rw [this]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, diagonalBlock, e]

theorem gen_inv_val {m : ℕ} (r : Rep m (Ol p)) (g : G) :
    (gen r g)⁻¹.val = ((r g)⁻¹.val).map (algebraMap (Ol p) (Ql p)) := by
  simp only [gen, ← map_inv]
  rfl

theorem gen_bdRep_inv_apply {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Rep 2 (Ol p)) (g : G) (a b : Fin 2 × ι) :
    (gen (bdRep B) g)⁻¹.val (Fintype.equivFin _ a) (Fintype.equivFin _ b) =
      if a.2 = b.2 then (gen (B a.2) g)⁻¹.val a.1 b.1 else 0 := by
  obtain ⟨i, k⟩ := a
  obtain ⟨j, l⟩ := b
  rw [gen_inv_val, gen_inv_val]
  simp only [bdRep]
  simp [Matrix.blockDiagonal_apply]
  split_ifs <;> simp_all

theorem diagonalBlock_conj_bdRep {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Rep 2 (Ol p)) (g : G) (i : ι)
    (X : Matrix (Fin (Fintype.card (Fin 2 × ι))) (Fin (Fintype.card (Fin 2 × ι))) (Ql p)) :
    diagonalBlock i ((gen (bdRep B) g).val * X * (gen (bdRep B) g)⁻¹.val) = (gen (B i) g).val * diagonalBlock i X * (gen (B i) g)⁻¹.val :=
  prj_conj _ _ X (fun j => (gen (B j) g).val) (fun j => (gen (B j) g)⁻¹.val) (gen_bdRep_apply B g) (gen_bdRep_inv_apply B g) i

theorem scRep_conj (θ : G → (Ol p)ˣ) (g : G) (Y : Matrix (Fin 2) (Fin 2) (Ql p)) :
    (gen (scRep θ) g).val * Y * (gen (scRep θ) g)⁻¹.val = Y := by
  have h1 : (gen (scRep θ) g).val * (gen (scRep θ) g)⁻¹.val = 1 := by simp
  have hs : ∃ a : Ql p, (gen (scRep θ) g).val = a • 1 := ⟨((θ g : Ol p) : Ql p), by
    ext i j; simp [gen, scRep, Matrix.one_apply]; split_ifs <;> simp⟩
  obtain ⟨a, ha⟩ := hs
  rw [ha] at h1 ⊢
  calc _ = Y * (a • 1 * (gen (scRep θ) g)⁻¹.val) := by simp only [smul_mul_assoc, one_mul, mul_smul_comm]
    _ = Y := by rw [h1, mul_one]

def bdS (R ι : Type) [CommRing R] [Fintype ι] :
    Submodule R (Matrix (Fin (Fintype.card (Fin 2 × ι))) (Fin (Fintype.card (Fin 2 × ι))) R) where
  carrier := {X | ∀ x y, x.2 ≠ y.2 → X (Fintype.equivFin _ x) (Fintype.equivFin _ y) = 0}
  add_mem' := by intro X Y hX hY x y h; simp [hX x y h, hY x y h]
  zero_mem' := by intro x y _; rfl
  smul_mem' := by intro c X hX x y h; simp [hX x y h]

theorem span_bdRep_le_bdS {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Rep 2 (Ol p)) (S : Set G) :
    Submodule.span (Ql p) ((fun g => (gen (bdRep B) g).val) '' S) ≤ bdS (Ql p) ι := by
  rw [Submodule.span_le]
  rintro _ ⟨g, _, rfl⟩ x y h
  dsimp only
  rw [gen_bdRep_apply]
  simp [h]

theorem eq_zero_of_prj {R ι : Type} [CommRing R] [Fintype ι] {X : Matrix (Fin (Fintype.card (Fin 2 × ι)))
    (Fin (Fintype.card (Fin 2 × ι))) R} (hX : X ∈ bdS R ι) (h : ∀ i, diagonalBlock i X = 0) : X = 0 := by
  ext u v
  obtain ⟨x, rfl⟩ := (Fintype.equivFin (Fin 2 × ι)).surjective u
  obtain ⟨y, rfl⟩ := (Fintype.equivFin (Fin 2 × ι)).surjective v
  by_cases hxy : x.2 = y.2
  · obtain ⟨a, i⟩ := x
    obtain ⟨b, j⟩ := y
    simp only at hxy
    subst hxy
    exact congrFun (congrFun (h i) a) b
  · exact hX x y hxy

end DeRhamReciprocity.F.DiagonalBlockProjection
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.EquivariantSubquotient
open DeRhamReciprocity.F.ScalarBlockRepresentations DeRhamReciprocity.F.DiagonalBlockProjection
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def diagonalBlockLinear (i : ι) : Matrix (Fin (Fintype.card (Fin 2 × ι))) (Fin (Fintype.card (Fin 2 × ι))) (Ql p) →ₗ[Ql p]
    Matrix (Fin 2) (Fin 2) (Ql p) where
  toFun := diagonalBlock i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section
variable (S : Subgroup G) (A : Rep 2 (Ol p)) (B : ι → Rep 2 (Ol p))
  (W : Submodule (Ql p) (Matrix (Fin (Fintype.card (Fin 2 × ι))) (Fin (Fintype.card (Fin 2 × ι))) (Ql p)))
  (f : W →ₗ[Ql p] Matrix (Fin 2) (Fin 2) (Ql p))

def IsConjEquivariant : Prop := ∀ g ∈ S, ∀ X : W, ∃ h : (gen (bdRep B) g).val * X.1 * (gen (bdRep B) g)⁻¹.val ∈ W,
  f ⟨_, h⟩ = (gen A g).val * f X * (gen A g)⁻¹.val

variable {S A B W f}

def conjOnSubmodule (he : IsConjEquivariant S A B W f) (g : G) (hg : g ∈ S) (X : W) : W := ⟨_, (he g hg X).fst⟩

theorem map_conjOnSubmodule (he : IsConjEquivariant S A B W f) (g : G) (hg : g ∈ S) (X : W) :
    f (conjOnSubmodule he g hg X) = (gen A g).val * f X * (gen A g)⁻¹.val := (he g hg X).snd

theorem diagonalBlock_conjOnSubmodule (he : IsConjEquivariant S A B W f) (g : G) (hg : g ∈ S) (X : W) (i : ι) :
    diagonalBlock i (conjOnSubmodule he g hg X).1 = (gen (B i) g).val * diagonalBlock i X.1 * (gen (B i) g)⁻¹.val := diagonalBlock_conj_bdRep B g i X.1

def Stab (he : IsConjEquivariant S A B W f) (W' : Submodule (Ql p) W) : Prop := ∀ g (hg : g ∈ S), ∀ X ∈ W', conjOnSubmodule he g hg X ∈ W'

def Surj (W' : Submodule (Ql p) W) : Prop := ∀ Y : Matrix (Fin 2) (Fin 2) (Ql p), Y.trace = 0 → ∃ X ∈ W', f X = Y

theorem reduce (he : IsConjEquivariant S A B W f) (hirr : AdIrr S (gen A)) (hr : ∀ X, X ∈ LinearMap.range f → X.trace = 0)
    (s : Finset ι) : ∀ W' : Submodule (Ql p) W, Stab he W' → Surj (f := f) W' →
      (∀ X ∈ W', (∀ i ∈ s, diagonalBlock i X.1 = 0) → X = 0) →
      ∃ i, ∃ W'' : Submodule (Ql p) W, Stab he W'' ∧ Surj (f := f) W'' ∧ ∀ X ∈ W'', diagonalBlock i X.1 = 0 → f X = 0 := by
  refine Finset.induction_on s ?_ ?_
  · intro W' _ hsu hinj
    obtain ⟨X, hX, hfX⟩ := hsu !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
    have h0 := hinj X hX (by simp)
    rw [h0, map_zero] at hfX
    have := congrFun (congrFun hfX 0) 1
    simp at this
  · intro j s _ ih W' hst hsu hinj
    let W'' := W' ⊓ LinearMap.ker ((diagonalBlockLinear j).comp W.subtype)
    have memW : ∀ X, X ∈ W'' ↔ X ∈ W' ∧ diagonalBlock j X.1 = 0 := by
      intro X
      simp [W'', diagonalBlockLinear]
      exact fun _ => Iff.rfl
    have hst'' : Stab he W'' := by
      intro g hg X hX
      rw [memW] at hX ⊢
      refine ⟨hst g hg X hX.1, ?_⟩
      rw [diagonalBlock_conjOnSubmodule, hX.2]
      simp
    have htr : ∀ X ∈ Submodule.map f W'', X.trace = 0 := by
      rintro _ ⟨Y, _, rfl⟩
      exact hr _ ⟨Y, rfl⟩
    have hstab : ∀ g ∈ S, ∀ X ∈ Submodule.map f W'', (gen A g).val * X * (gen A g)⁻¹.val ∈ Submodule.map f W'' := by
      rintro g hg _ ⟨Y, hY, rfl⟩
      rw [← map_conjOnSubmodule he g hg Y]
      exact Submodule.mem_map_of_mem (hst'' g hg Y hY)
    rcases hirr (Submodule.map f W'') htr hstab with h0 | hall
    · refine ⟨j, W', hst, hsu, fun X hX hXj => ?_⟩
      have : f X ∈ Submodule.map f W'' := Submodule.mem_map_of_mem ((memW X).2 ⟨hX, hXj⟩)
      rw [h0] at this
      exact (Submodule.mem_bot _).1 this
    · refine ih W'' hst'' ?_ ?_
      · intro Y hY
        obtain ⟨X, hX, hfX⟩ := hall Y hY
        exact ⟨X, hX, hfX⟩
      · intro X hX hs
        rw [memW] at hX
        refine hinj X hX.1 fun i hi => ?_
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hX.2
        · exact hs i hi

end

end DeRhamReciprocity.F.EquivariantSubquotient
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.AdjointSubquotientExclusion
open DeRhamReciprocity.F.ScalarBlockRepresentations DeRhamReciprocity.F.AdjointCubicRelation DeRhamReciprocity.F.DiagonalBlockProjection DeRhamReciprocity.F.EquivariantSubquotient DeRhamReciprocity.F.JointZariskiDensity
variable {p : ℕ} [Fact p.Prime]

theorem gen_inv_of_rep {m : ℕ} {K : Fld} {r : Rep m (Ol p)} (hr : IsRep (Gal K) r) {h : G} (hh : h ∈ Gal K) :
    gen r h⁻¹ = (gen r h)⁻¹ := by
  have h1 : r 1 = 1 := by
    have := hr.1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [one_mul] at this
    exact left_eq_mul.mp this |>.symm ▸ rfl
  have h2 : r h⁻¹ = (r h)⁻¹ := by
    have := hr.1 h hh h⁻¹ (Subgroup.inv_mem _ hh)
    rw [mul_inv_cancel, h1] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  simp only [gen, h2, map_inv]

theorem tau_eq {K : Fld} {r : Rep 2 (Ol p)} (hr : IsRep (Gal K) r) {h : G} (hh : h ∈ Gal K) :
    tau r h = (gen r h).val.trace * (gen r h)⁻¹.val.trace := by
  rw [tau, gen_inv_of_rep hr hh]

theorem prj_sub' {ι : Type} [Fintype ι] (i : ι) (X Y : Matrix (Fin (Fintype.card (Fin 2 × ι)))
    (Fin (Fintype.card (Fin 2 × ι))) (Ql p)) : diagonalBlock i (X - Y) = diagonalBlock i X - diagonalBlock i Y := rfl
theorem prj_add' {ι : Type} [Fintype ι] (i : ι) (X Y : Matrix (Fin (Fintype.card (Fin 2 × ι)))
    (Fin (Fintype.card (Fin 2 × ι))) (Ql p)) : diagonalBlock i (X + Y) = diagonalBlock i X + diagonalBlock i Y := rfl
theorem prj_smul' {ι : Type} [Fintype ι] (i : ι) (c : Ql p) (X : Matrix (Fin (Fintype.card (Fin 2 × ι)))
    (Fin (Fintype.card (Fin 2 × ι))) (Ql p)) : diagonalBlock i (c • X) = c • diagonalBlock i X := rfl

theorem adjointNotSubquotient_holds : AdjointNotSubquotient := by
  intro p _ K N ι _ _ A B hKN hA hB hirr hsep hq
  obtain ⟨W, f, hWs, hran, heqv⟩ := hq
  have he : IsConjEquivariant (Gal N) A B W f := heqv
  have hr : ∀ X, X ∈ LinearMap.range f → X.trace = 0 := fun X hX => (hran X).2 hX
  have hGN : Gal N ≤ Gal K := IntermediateField.fixingSubgroup_antitone hKN
  obtain ⟨i, W'', hst, hsu, hker⟩ := reduce he hirr hr Finset.univ ⊤ (fun _ _ _ _ => Submodule.mem_top)
    (fun Y hY => by obtain ⟨X, hX⟩ := (hran Y).1 hY; exact ⟨X, Submodule.mem_top, hX⟩)
    (fun X _ h0 => Subtype.ext (eq_zero_of_prj (span_bdRep_le_bdS B _ (hWs X.2)) fun i => h0 i (Finset.mem_univ i)))
  let E : Matrix (Fin 2) (Fin 2) (Ql p) := !![0, 1; 0, 0]
  rcases hsep i with ⟨h, hh, h4, hne⟩ | ⟨θ, hθ⟩
  ·
    set M := (gen A h).val
    set Mi := (gen A h)⁻¹.val
    set c := (gen (B i) h).val.trace * (gen (B i) h)⁻¹.val.trace
    have hcub : ∀ Y : Matrix (Fin 2) (Fin 2) (Ql p), Y.trace = 0 → adjointCubic M Mi c Y = 0 := by
      intro Y hY
      obtain ⟨X, hX, rfl⟩ := hsu Y hY
      let cj := conjOnSubmodule he h hh
      have hcj : ∀ Z ∈ W'', cj Z ∈ W'' := fun Z hZ => hst h hh Z hZ
      let Z := cj (cj (cj X)) - (c - 1) • cj (cj X) + (c - 1) • cj X - X
      have hZ : Z ∈ W'' := sub_mem (add_mem (sub_mem (hcj _ (hcj _ (hcj _ hX)))
        (Submodule.smul_mem _ _ (hcj _ (hcj _ hX)))) (Submodule.smul_mem _ _ (hcj _ hX))) hX
      have hpZ : diagonalBlock i Z.1 = 0 := by
        have := adjointCubic_trace_mul_trace_eq_zero (M := (gen (B i) h).val) (Mi := (gen (B i) h)⁻¹.val) (by simp) (diagonalBlock i X.1)
        rw [← this]
        simp only [Z, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, prj_sub', prj_add', prj_smul', cj,
          diagonalBlock_conjOnSubmodule]
        rfl
      have hfZ := hker Z hZ hpZ
      rw [← hfZ]
      simp only [Z, map_sub, map_add, map_smul, cj, map_conjOnSubmodule]
      rfl
    refine not_forall_adjointCubic_eq_zero (M := M) (Mi := Mi) (c := c) (by simp [M, Mi]) (by simp [M, Mi]) ?_ ?_ hcub
    · rw [show c = tau (B i) h from (tau_eq (hB i) (hGN hh)).symm,
        show M.trace * Mi.trace = tau A h from (tau_eq hA (hGN hh)).symm]
      exact fun e => hne e.symm
    · rw [show M.trace * Mi.trace = tau A h from (tau_eq hA (hGN hh)).symm]
      exact h4
  ·
    have hfix : ∀ g ∈ Gal N, ∀ Y : Matrix (Fin 2) (Fin 2) (Ql p), Y.trace = 0 →
        (gen A g).val * Y * (gen A g)⁻¹.val = Y := by
      intro g hg Y hY
      obtain ⟨X, hX, rfl⟩ := hsu Y hY
      have hd : conjOnSubmodule he g hg X - X ∈ W'' := sub_mem (hst g hg X hX) hX
      have hp : diagonalBlock i (conjOnSubmodule he g hg X - X).1 = 0 := by
        rw [Submodule.coe_sub, prj_sub', diagonalBlock_conjOnSubmodule, hθ, scRep_conj, sub_self]
      have := hker _ hd hp
      rw [map_sub, map_conjOnSubmodule, sub_eq_zero] at this
      exact this
    have hspan : ∀ X ∈ Submodule.span (Ql p) {E}, X.trace = 0 := by
      intro X hX
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hX
      simp [E, Matrix.trace_fin_two]
    rcases hirr (Submodule.span (Ql p) {E}) hspan (fun g hg X hX => by rw [hfix g hg X (hspan X hX)]; exact hX)
      with h0 | hall
    · have : E ∈ Submodule.span (Ql p) {E} := Submodule.mem_span_singleton_self E
      rw [h0, Submodule.mem_bot] at this
      have := congrFun (congrFun this 0) 1
      simp [E] at this
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hall !![0, 0; 1, 0] (by simp [Matrix.trace_fin_two]))
      have := congrFun (congrFun ha 1) 0
      simp [E] at this

end DeRhamReciprocity.F.AdjointSubquotientExclusion
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.JointDensityComposition
open DeRhamReciprocity.F.JointZariskiDensity
variable {p : ℕ} [Fact p.Prime]

theorem eval_bind {σ τ' R : Type} [CommRing R] (x : τ' → R) (h : σ → MvPolynomial τ' R) (φ : MvPolynomial σ R) :
    MvPolynomial.eval x (MvPolynomial.bind₁ h φ) = MvPolynomial.eval (fun i => MvPolynomial.eval x (h i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id _) x h φ

def mulBlock {T C : Type} [DecidableEq T] (t : T) (M : Matrix (Fin 2) (Fin 2) (Ql p)) :
    ((T × Fin 2 × Fin 2) ⊕ C) → MvPolynomial ((T × Fin 2 × Fin 2) ⊕ C) (Ql p) :=
  Sum.elim (fun q => if q.1 = t then ∑ k, MvPolynomial.X (Sum.inl (t, q.2.1, k)) * MvPolynomial.C (M k q.2.2)
    else MvPolynomial.X (Sum.inl q)) fun c => MvPolynomial.X (Sum.inr c)

theorem eval_mulBlock {T C : Type} [DecidableEq T] (A : T → Rep 2 (Ol p)) (χ : C → G → (Ol p)ˣ) (g : G)
    (s : T → Matrix (Fin 2) (Fin 2) (Ql p)) (t : T) (M : Matrix (Fin 2) (Fin 2) (Ql p))
    (f : MvPolynomial ((T × Fin 2 × Fin 2) ⊕ C) (Ql p)) :
    MvPolynomial.eval (cz A χ g s) (MvPolynomial.bind₁ (mulBlock t M) f) =
      MvPolynomial.eval (cz A χ g (Function.update s t (s t * M))) f := by
  rw [eval_bind]
  have e : (fun i => MvPolynomial.eval (cz A χ g s) (mulBlock t M i)) = cz A χ g (Function.update s t (s t * M)) := by
    funext q
    rcases q with ⟨t', i, j⟩ | c
    · by_cases ht : t' = t
      · subst ht
        simp [mulBlock, cz, Matrix.mul_apply, mul_assoc, Fin.sum_univ_two]
        ring
      · simp [mulBlock, cz, ht, Function.update_of_ne ht]
    · simp [mulBlock, cz]
  rw [e]

theorem compP_holds : CompP := by
  intro p _ K T C _ _ _ A χ hone N hN f hf g hg s hs
  have key : ∀ S : Finset T, ∀ f : MvPolynomial ((T × Fin 2 × Fin 2) ⊕ C) (Ql p),
      (∀ g ∈ CyclotomicTowerGalois p (K ⊔ N), MvPolynomial.eval (cz A χ g 1) f = 0) →
      ∀ g ∈ CyclotomicTowerGalois p (K ⊔ N), MvPolynomial.eval (cz A χ g fun t => if t ∈ S then s t else 1) f = 0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro f hf g hg
      have e : (fun t => if t ∈ (∅ : Finset T) then s t else 1) = 1 := by
        funext t
        simp
      rw [e]
      exact hf g hg
    · intro t S ht ih f hf g hg
      have hF : ∀ g ∈ CyclotomicTowerGalois p (K ⊔ N), MvPolynomial.eval (cz A χ g 1) (MvPolynomial.bind₁ (mulBlock t (s t)) f) = 0 := by
        intro g hg
        rw [eval_mulBlock]
        simpa using hone t N hN f hf g hg (s t) (hs t)
      have := ih _ hF g hg
      rw [eval_mulBlock] at this
      have e : Function.update (fun t' => if t' ∈ S then s t' else 1) t ((if t ∈ S then s t else 1) * s t) =
          fun t' => if t' ∈ insert t S then s t' else 1 := by
        funext t'
        by_cases h : t' = t
        · subst h
          simp [ht]
        · simp [Function.update_of_ne h, h]
      rw [e] at this
      exact this
  have e : (fun t => if t ∈ (Finset.univ : Finset T) then s t else 1) = s := by
    funext t
    simp
  have := key Finset.univ f hf g hg
  rw [e] at this
  exact this

end DeRhamReciprocity.F.JointDensityComposition
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.JointDensityOneBlock
open DeRhamReciprocity.F.ScalarBlockRepresentations DeRhamReciprocity.F.DiagonalBlockProjection DeRhamReciprocity.F.JointZariskiDensity DeRhamReciprocity.F.JointDensityComposition
variable {p : ℕ} [Fact p.Prime]

theorem gen_scRep_apply (θ : G → (Ol p)ˣ) (g : G) (i j : Fin 2) :
    (gen (scRep θ) g).val i j = if i = j then ((θ g : Ol p) : Ql p) else 0 := by
  simp [gen, scRep, Matrix.one_apply]
  split_ifs <;> simp

def blockSumCoordinates {T C : Type} [Fintype T] [Fintype C] [DecidableEq T] (t : T) :
    ((T × Fin 2 × Fin 2) ⊕ C) → MvPolynomial ((Fin 2 × Fin 2) ⊕
      (Fin (Fintype.card (Fin 2 × ({t' // t' ≠ t} ⊕ C))) × Fin (Fintype.card (Fin 2 × ({t' // t' ≠ t} ⊕ C))))) (Ql p) :=
  Sum.elim (fun q => if h : q.1 = t then MvPolynomial.X (Sum.inl (q.2.1, q.2.2)) else
    MvPolynomial.X (Sum.inr (Fintype.equivFin _ (q.2.1, Sum.inl ⟨q.1, h⟩), Fintype.equivFin _ (q.2.2, Sum.inl ⟨q.1, h⟩))))
    fun c => MvPolynomial.X (Sum.inr (Fintype.equivFin _ (0, Sum.inr c), Fintype.equivFin _ (0, Sum.inr c)))

theorem eval_blockSumCoordinates {T C : Type} [Fintype T] [Fintype C] [DecidableEq T] (A : T → Rep 2 (Ol p))
    (χ : C → G → (Ol p)ˣ) (t : T) (g : G) (s : Matrix (Fin 2) (Fin 2) (Ql p)) :
    (fun q => MvPolynomial.eval (co2 ((gen (A t) g).val * s) (gen (complementBlockSumRep A χ t) g).val) (blockSumCoordinates (p := p) t q)) =
      cz A χ g (Function.update 1 t s) := by
  funext q
  rcases q with ⟨t', i, j⟩ | c
  · by_cases h : t' = t
    · subst h
      simp [blockSumCoordinates, cz, co2]
    · simp only [blockSumCoordinates, cz, co2, Sum.elim_inl, Sum.elim_inr, h, dite_false, MvPolynomial.eval_X, complementBlockSumRep]
      rw [gen_bdRep_apply]
      simp [Function.update_of_ne h]
  · simp only [blockSumCoordinates, cz, co2, Sum.elim_inr, MvPolynomial.eval_X, complementBlockSumRep]
    rw [gen_bdRep_apply]
    simp [gen_scRep_apply]

theorem denseInBlockOfBlockSum_holds : DenseInBlockOfBlockSum := by
  intro p _ K T C _ _ _ A χ t hD N hN f hf g hg s hs
  have key := hD N hN 1 (Subgroup.one_mem _) (MvPolynomial.bind₁ (blockSumCoordinates t) f) ?_ g hg s hs
  · rw [eval_bind] at key
    simp only [one_mul] at key
    rw [eval_blockSumCoordinates] at key
    exact key
  · intro g hg
    rw [eval_bind]
    simp only [one_mul]
    have e := eval_blockSumCoordinates A χ t g 1
    have e1 : Function.update (1 : T → Matrix (Fin 2) (Fin 2) (Ql p)) t 1 = 1 := by
      funext t'
      by_cases h : t' = t
      · subst h
        simp
      · simp [Function.update_of_ne h]
    rw [mul_one, e1] at e
    rw [e]
    exact hf g hg

end DeRhamReciprocity.F.JointDensityOneBlock
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.BlockSumRepresentation
open DeRhamReciprocity.F.ScalarBlockRepresentations DeRhamReciprocity.F.DiagonalBlockProjection DeRhamReciprocity.F.JointZariskiDensity DeRhamReciprocity.F.JointDensityOneBlock
variable {p : ℕ} [Fact p.Prime]

theorem entry_cont {m : ℕ} {H : Subgroup G} {r : Rep m (Ol p)}
    (hc : ContinuousOn (fun g => ((gen r g).val : Matrix (Fin m) (Fin m) (Ql p))) H) (i j : Fin m) :
    ContinuousOn (fun g => (gen r g).val i j) H :=
  (continuous_apply_apply i j).comp_continuousOn hc

theorem isRep_scRep {K : Fld} (θ : G → (Ol p)ˣ) (h : IsRep (Gal K) (PolarisedDeformation.c1 θ)) : IsRep (Gal K) (scRep θ) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · have e := congrArg (fun u : GL (Fin 1) (Ol p) => u.val 0 0) (h.1 a ha b hb)
    simp [PolarisedDeformation.c1, TensorProductLifting.dg, Matrix.mul_apply] at e
    ext i j
    simp [scRep, e, Matrix.one_apply, Matrix.mul_apply]
  · have hc := entry_cont h.2 0 0
    have e : ∀ g, (gen (scRep θ) g).val = (gen (PolarisedDeformation.c1 θ) g).val 0 0 • (1 : Matrix (Fin 2) (Fin 2) (Ql p)) := by
      intro g
      ext i j
      rw [gen_scRep_apply]
      simp [gen, PolarisedDeformation.c1, TensorProductLifting.dg, Matrix.one_apply]
    simp only [e]
    exact hc.smul continuousOn_const

theorem isRep_bdRep {K : Fld} {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Rep 2 (Ol p))
    (h : ∀ i, IsRep (Gal K) (B i)) : IsRep (Gal K) (bdRep B) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · ext u v
    have e : ∀ i, (B i (a * b)).val = (B i a).val * (B i b).val := fun i => by rw [(h i).1 a ha b hb]; rfl
    simp only [bdRep, Units.val_mul, Units.val_mk]
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      ← Matrix.blockDiagonal_mul]
    simp only [e]
  · refine continuousOn_pi.2 fun u => continuousOn_pi.2 fun v => ?_
    obtain ⟨x, rfl⟩ := (Fintype.equivFin (Fin 2 × ι)).surjective u
    obtain ⟨y, rfl⟩ := (Fintype.equivFin (Fin 2 × ι)).surjective v
    simp only [gen_bdRep_apply]
    split_ifs
    · exact entry_cont (h x.2).2 x.1 y.1
    · exact continuousOn_const

theorem blockSumScalarIsRep_holds : BlockSumScalarIsRep := fun _ _ _ => ⟨fun θ h => isRep_scRep θ h, fun _ _ _ B h => isRep_bdRep B h⟩

end DeRhamReciprocity.F.BlockSumRepresentation
end
end
section

namespace DeRhamReciprocity.F

theorem jointDensityConjugation_holds : JointDensityConjugation :=
  JointDensityAssembly.pointPartAtL_of AdjointSubquotientExclusion.adjointNotSubquotient_holds BlockSumRepresentation.blockSumScalarIsRep_holds JointDensityOneBlock.denseInBlockOfBlockSum_holds JointDensityComposition.compP_holds

end DeRhamReciprocity.F

end
