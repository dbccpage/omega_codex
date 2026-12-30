import Mathlib

open Polynomial

namespace FontaineMazurTheory.Traces.Eigenvalues

variable {n K A B : Type*} [Fintype n] [DecidableEq n] [Field K] [IsAlgClosed K] [CommRing A]
  [CommRing B]

theorem exists_charpoly_eq_prod (M : Matrix n n K) :
    ∃ α : n → K, M.charpoly = ∏ i, (X - C (α i)) := by
  classical
  have splits := IsAlgClosed.splits M.charpoly
  have e : n ≃ M.charpoly.roots := Fintype.equivOfCardEq (by
    rw [Multiset.card_coe, ← splits.natDegree_eq_card_roots, M.charpoly_natDegree_eq_dim])
  refine ⟨fun i => e i, ?_⟩
  rw [e.prod_comp fun a => X - C (a : K), Finset.prod_eq_multiset_prod,
    Multiset.map_univ M.charpoly.roots fun a => X - C a]
  exact splits.eq_prod_roots_of_monic M.charpoly_monic

section

variable {M : Matrix n n K} {α : n → K} (h : M.charpoly = ∏ i, (X - C (α i)))
include h

theorem det_aeval (g : K[X]) : (aeval M g).det = ∏ i, g.eval (α i) := by
  induction IsAlgClosed.splits g using Submonoid.closure_induction with
  | one => simp
  | mul f g _ _ hf hg => simp [hf, hg, Finset.prod_mul_distrib]
  | mem f hf =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hf
    · simp [Algebra.algebraMap_eq_smul_one]
    · have : aeval M (X + C a) = -(Matrix.scalar n (-a) - M) := by
        rw [map_add, aeval_X, aeval_C, map_neg, neg_sub, sub_neg_eq_add]; rfl
      rw [this, Matrix.det_neg, ← Matrix.eval_charpoly, h, eval_prod, ← Finset.card_univ,
        ← Finset.prod_neg]
      simp

theorem det_eq : M.det = ∏ i, α i := by simpa using det_aeval h X

theorem charpoly_pow (j : ℕ) : (M ^ j).charpoly = ∏ i, (X - C (α i ^ j)) := by
  refine Polynomial.funext fun t => ?_
  have : Matrix.scalar n t - M ^ j = aeval M (C t - X ^ j) := by
    rw [map_sub, map_pow, aeval_X, aeval_C]; rfl
  rw [Matrix.eval_charpoly, this, det_aeval h, eval_prod]
  simp

theorem trace_pow (j : ℕ) : (M ^ j).trace = ∑ i, α i ^ j := by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, charpoly_pow h, prod_X_sub_C_nextCoeff, neg_neg]

end

theorem charpoly_pow_congr [IsDomain A] {M N : Matrix n n A} (h : M.charpoly = N.charpoly) (j : ℕ) :
    (M ^ j).charpoly = (N ^ j).charpoly := by
  let f := algebraMap A (AlgebraicClosure (FractionRing A))
  have injective : Function.Injective f :=
    (algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).injective.comp
      (IsFractionRing.injective A _)
  obtain ⟨α, hM⟩ := exists_charpoly_eq_prod (M.map f)
  have hN : (N.map f).charpoly = ∏ i, (X - C (α i)) := by
    rw [← hM, Matrix.charpoly_map, Matrix.charpoly_map, h]
  apply map_injective f injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, Matrix.map_pow, Matrix.map_pow, charpoly_pow hM,
    charpoly_pow hN]

theorem exists_charpoly_eq [Nontrivial A] {P : A[X]} (monic : P.Monic)
    (degree : P.natDegree = Fintype.card n) : ∃ M : Matrix n n A, M.charpoly = P := by
  let b := (AdjoinRoot.powerBasis' monic).basis.reindex (Fintype.equivFinOfCardEq degree.symm).symm
  refine ⟨Algebra.leftMulMatrix b (AdjoinRoot.root P),
    eq_of_monic_of_dvd_of_natDegree_le monic (Matrix.charpoly_monic _) ?_ (by simp [degree])⟩
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
  apply Algebra.leftMulMatrix_injective b
  rw [← aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]

theorem exists_companion [IsDomain B] {f : A →+* B} (injective : Function.Injective f) {P : A[X]}
    {N : Matrix n n B} (h : P.map f = N.charpoly) :
    ∃ M : Matrix n n A, M.charpoly = P ∧ f M.det = N.det ∧
      ∀ j, (M ^ j).charpoly.map f = (N ^ j).charpoly ∧ f (M ^ j).trace = (N ^ j).trace := by
  have := f.domain_nontrivial
  obtain ⟨M, rfl⟩ := exists_charpoly_eq (n := n) (P := P)
    (monic_of_injective injective (h ▸ N.charpoly_monic))
    (by rw [← natDegree_map_eq_of_injective injective, h, N.charpoly_natDegree_eq_dim])
  refine ⟨M, rfl, by simp [Matrix.det_eq_sign_charpoly_coeff, ← h], fun j => ?_⟩
  have same := charpoly_pow_congr ((M.charpoly_map f).trans h) j
  rw [← Matrix.map_pow, Matrix.charpoly_map] at same
  refine ⟨same, ?_⟩
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff, ← same,
    nextCoeff_map injective, map_neg]

theorem injective_of_charZero {E : Type*} [Field E] [NumberField E] [CharZero B]
    (f : NumberField.RingOfIntegers E →+* B) : Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply Ideal.eq_bot_of_comap_eq_bot (R := ℤ)
  ext x
  simp

end FontaineMazurTheory.Traces.Eigenvalues
