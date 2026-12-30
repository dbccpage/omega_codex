import Mathlib

set_option autoImplicit false

open Polynomial Finset

namespace MainClauses.ArithmeticGeometry.Projector.Image

variable {K : Type} [Field K]

theorem newton (Z : Multiset K) (k : ℕ) : k * Z.esymm k =
    (-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * Z.esymm a.1 * (Z.map (· ^ a.2)).sum := by
  classical
  obtain ⟨σ, _, x, rfl⟩ : ∃ (σ : Type) (_ : Fintype σ) (x : σ → K), univ.val.map x = Z := ⟨Z.ToType, inferInstance, _, Z.map_univ_coe⟩
  have h := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum σ K k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum,
    MvPolynomial.aeval_X] at h
  simp only [Multiset.map_map]
  exact h

theorem exists_esymm {E : Type} [Field E] [CharZero E] (t : ℕ → E) (k : ℕ) : ∃ e : E, ∀ (K : Type) [Field K] (j : E →+* K) (Z : Multiset K),
    (∀ s, (Z.map (· ^ s)).sum = j (t s)) → Z.esymm k = j e := by
  induction k using Nat.strong_induction_on with | _ k ih =>
  choose! e he using ih
  obtain rfl | ne := eq_or_ne k 0
  · exact ⟨1, fun K _ j Z _ => by simp [Multiset.esymm]⟩
  refine ⟨(k : E)⁻¹ * ((-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * e a.1 * t a.2), fun K _ j Z h => ?_⟩
  rw [map_mul, map_inv₀, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero j).2 (Nat.cast_ne_zero.2 ne)), map_natCast, newton]
  simp only [map_mul, map_pow, map_neg, map_one, map_sum]
  refine congrArg _ (sum_congr rfl fun a ha => ?_)
  rw [he a.1 (mem_filter.1 ha).2 K j Z h, h]

variable [IsAlgClosed K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)

theorem card_roots : A.charpoly.roots.card = n := by
  rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem det_aeval (p : K[X]) : (aeval A p).det = (A.charpoly.roots.map fun x => p.eval x).prod := by
  have const (a : K) : (aeval A (C a : K[X])).det = (A.charpoly.roots.map fun x => (C a : K[X]).eval x).prod := by
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one, mul_one]
    simp [card_roots]
  have mul {p q : K[X]} (hp : (aeval A p).det = (A.charpoly.roots.map fun x => p.eval x).prod)
      (hq : (aeval A q).det = (A.charpoly.roots.map fun x => q.eval x).prod) :
      (aeval A (p * q)).det = (A.charpoly.roots.map fun x => (p * q).eval x).prod := by
    rw [map_mul, Matrix.det_mul, hp, hq, ← Multiset.prod_map_mul]
    simp only [eval_mul]
  have hp : p ∈ Submonoid.closure ({C a | a : K} ∪ {X + C a | a : K}) := IsAlgClosed.splits p
  induction hp using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact const a
    · have e : (X + C a : K[X]) = C (-1) * (C (-a) - X) := by
        simp only [map_neg, map_one]
        ring
      rw [e]
      refine mul (const _) ?_
      rw [map_sub, aeval_C, aeval_X]
      refine (Matrix.eval_charpoly A _).symm.trans ?_
      rw [(IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic A.charpoly_monic]
      simp only [eval_sub, eval_C, eval_X]
  | one => simp
  | mul x y _ _ hx hy => exact mul hx hy

theorem roots_pow (s : ℕ) : (A ^ s).charpoly.roots = A.charpoly.roots.map (· ^ s) := by
  have e : (A ^ s).charpoly = ((A.charpoly.roots.map (· ^ s)).map fun a => X - C a).prod := Polynomial.funext fun z => by
    have h := det_aeval A (C z - X ^ s)
    rw [map_sub, aeval_C, map_pow, aeval_X] at h
    refine (Matrix.eval_charpoly _ _).trans (h.trans ?_)
    simp [eval_multiset_prod]
  rw [e, roots_multiset_prod_X_sub_C]

theorem exists_charpoly (E : Type) [Field E] [CharZero E] (t : ℕ → E) : ∃ Q : E[X], ∀ (K : Type) [Field K] [IsAlgClosed K] (j : E →+* K) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) K), (∀ s, (M ^ s).trace = j (t s)) → M.charpoly = Q.map j := by
  have rank {K : Type} [Field K] {j : E →+* K} {n : ℕ} {M : Matrix (Fin n) (Fin n) K} (h : ∀ s, (M ^ s).trace = j (t s)) : t 0 = n :=
    j.injective (by rw [← h, map_natCast, pow_zero, Matrix.trace_one, Fintype.card_fin])
  by_cases ex : ∃ m : ℕ, t 0 = m
  · obtain ⟨m, hm⟩ := ex
    choose e he using exists_esymm t
    refine ⟨∑ i ∈ range (m + 1), (-1) ^ i * (C (e i) * X ^ (m - i)), fun K _ _ j n M h => ?_⟩
    obtain rfl : n = m := Nat.cast_injective ((rank h).symm.trans hm)
    have sums (s : ℕ) : (M.charpoly.roots.map (· ^ s)).sum = j (t s) := by rw [← h, Matrix.trace_eq_sum_roots_charpoly, roots_pow]
    refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic M.charpoly_monic).trans ?_
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, card_roots, Polynomial.map_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [he i K j _ sums]
  · exact ⟨0, fun K _ _ j n M h => absurd ⟨n, rank h⟩ ex⟩

end MainClauses.ArithmeticGeometry.Projector.Image
