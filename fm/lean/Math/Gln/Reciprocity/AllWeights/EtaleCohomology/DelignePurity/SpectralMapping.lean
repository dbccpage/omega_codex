import Mathlib

noncomputable section

open Polynomial Matrix
open scoped Kronecker

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.ComplexEigenvalues

variable {n : Type} [Fintype n] [DecidableEq n]

theorem card_roots (A : Matrix n n ℂ) : A.charpoly.roots.card = Fintype.card n := by
  rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]

theorem det_scalar_sub (A : Matrix n n ℂ) (z : ℂ) :
    (Matrix.scalar n z - A).det = (A.charpoly.roots.map (z - ·)).prod := by
  rw [← Matrix.eval_charpoly,
    (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic A.charpoly_monic]

theorem roots_eq_of_det (A : Matrix n n ℂ) (s : Multiset ℂ)
    (h : ∀ z, (Matrix.scalar n z - A).det = (s.map (z - ·)).prod) : A.charpoly.roots = s := by
  have e : A.charpoly = (s.map fun a => X - C a).prod := by
    apply Polynomial.funext
    intro z
    rw [Matrix.eval_charpoly, h z]
    simp [eval_multiset_prod]
  rw [e, roots_multiset_prod_X_sub_C]

theorem det_aeval_C (A : Matrix n n ℂ) (a : ℂ) :
    (aeval A (C a : ℂ[X])).det = (A.charpoly.roots.map fun x => (C a : ℂ[X]).eval x).prod := by
  rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one, mul_one]
  simp [card_roots]

theorem det_aeval_mul (A : Matrix n n ℂ) {p q : ℂ[X]}
    (hp : (aeval A p).det = (A.charpoly.roots.map fun x => p.eval x).prod)
    (hq : (aeval A q).det = (A.charpoly.roots.map fun x => q.eval x).prod) :
    (aeval A (p * q)).det = (A.charpoly.roots.map fun x => (p * q).eval x).prod := by
  rw [map_mul, Matrix.det_mul, hp, hq, ← Multiset.prod_map_mul]
  simp only [eval_mul]

theorem aeval_C_eq (A : Matrix n n ℂ) (a : ℂ) : aeval A (C a : ℂ[X]) = Matrix.scalar n a := by
  rw [aeval_C]; rfl

theorem det_aeval (A : Matrix n n ℂ) (p : ℂ[X]) :
    (aeval A p).det = (A.charpoly.roots.map fun x => p.eval x).prod := by
  have hp : p ∈ Submonoid.closure ({C a | a : ℂ} ∪ {X + C a | a : ℂ}) := IsAlgClosed.splits p
  induction hp using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact det_aeval_C A a
    · have e : (X + C a : ℂ[X]) = C (-1) * (C (-a) - X) := by
        simp only [map_neg, map_one]; ring
      rw [e]
      refine det_aeval_mul A (det_aeval_C A _) ?_
      rw [map_sub, aeval_C_eq, aeval_X, det_scalar_sub]
      simp only [eval_sub, eval_C, eval_X]
  | one => simp
  | mul x y _ _ hx hy => exact det_aeval_mul A hx hy

theorem roots_pow (A : Matrix n n ℂ) (k : ℕ) :
    (A ^ k).charpoly.roots = A.charpoly.roots.map (· ^ k) := by
  apply roots_eq_of_det
  intro z
  have h := det_aeval A (C z - X ^ k)
  rw [map_sub, aeval_C_eq, map_pow, aeval_X] at h
  rw [h, Multiset.map_map]
  simp only [eval_sub, eval_C, eval_pow, eval_X, Function.comp_def]

theorem roots_dual (U B W : Matrix n n ℂ) {c : ℂ} (hc : c ≠ 0) (hB : B.det ≠ 0)
    (h : U * B * W = c • B) : W.charpoly.roots = U.charpoly.roots.map (c / ·) := by
  have hU : U.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, h0, zero_mul, zero_mul, Matrix.det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ hc) hB this.symm
  have h0 : ∀ x ∈ U.charpoly.roots, x ≠ 0 := by
    intro x hx e
    apply hU
    rw [Matrix.det_eq_prod_roots_charpoly]
    exact Multiset.prod_eq_zero (e ▸ hx)
  apply roots_eq_of_det
  intro z
  have h1 := det_aeval U (C z * X - C c)
  have h2 : U * B * (Matrix.scalar n z - W) = aeval U (C z * X - C c) * B := by
    rw [← aeval_C_eq U z, map_sub, map_mul, aeval_X, aeval_C, aeval_C, Matrix.mul_sub, h, Matrix.sub_mul]
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, h1, mul_right_comm] at h3
  have h4 := mul_right_cancel₀ hB h3
  apply mul_left_cancel₀ hU
  rw [h4, Matrix.det_eq_prod_roots_charpoly, Multiset.map_map]
  have h5 : U.charpoly.roots.prod = (U.charpoly.roots.map fun x => x).prod := by simp
  rw [h5, ← Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  have := h0 x hx
  simp only [eval_sub, eval_mul, eval_C, eval_X, Function.comp_def]
  field_simp

theorem mem_roots_iff (A : Matrix n n ℂ) (a : ℂ) :
    a ∈ A.charpoly.roots ↔ ∃ v ≠ 0, A *ᵥ v = a • v := by
  rw [mem_roots A.charpoly_monic.ne_zero, IsRoot, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  have e : ∀ v : n → ℂ, (Matrix.scalar n a - A) *ᵥ v = 0 ↔ A *ᵥ v = a • v := by
    intro v
    rw [← aeval_C_eq A a, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  simp only [e]

theorem sq_mem_roots (A : Matrix n n ℂ) {a : ℂ} (h : a ∈ A.charpoly.roots) :
    a ^ 2 ∈ (A ⊗ₖ A).charpoly.roots := by
  rw [mem_roots_iff] at h ⊢
  obtain ⟨v, hv, e⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  refine ⟨fun p => v p.1 * v p.2, fun h0 => mul_ne_zero hi hi (congrFun h0 (i, i)), ?_⟩
  funext p
  have e1 : ∑ j, A p.1 j * v j = a * v p.1 := congrFun e p.1
  have e2 : ∑ j, A p.2 j * v j = a * v p.2 := congrFun e p.2
  have e3 : (∑ j, A p.1 j * v j) * (∑ j, A p.2 j * v j) = a ^ 2 * (v p.1 * v p.2) := by
    rw [e1, e2]; ring
  show ∑ q : n × n, (A p.1 q.1 * A p.2 q.2) * (v q.1 * v q.2) = a ^ 2 * (v p.1 * v p.2)
  rw [← e3, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.ComplexEigenvalues
