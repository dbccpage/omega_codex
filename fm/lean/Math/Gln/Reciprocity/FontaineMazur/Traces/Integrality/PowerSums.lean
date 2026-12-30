import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

open Finset Polynomial NumberField
open scoped IntermediateField Nat

namespace FontaineMazurTheory.Traces.Integers

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

theorem eq_zero_of_sums {α : ι → K} {f : K → K}
    (h : ∀ k ≤ Fintype.card ι, ∑ i, α i ^ k * f (α i) = 0) (i₀ : ι) : f (α i₀) = 0 := by
  classical
  set Q : K[X] := ∏ i with α i ≠ α i₀, (X - C (α i))
  have deg : Q.natDegree < Fintype.card ι + 1 := by
    rw [natDegree_finset_prod_X_sub_C_eq_card]; exact Nat.lt_succ_of_le (card_le_univ _)
  have zero : ∑ i, Q.eval (α i) * f (α i) = 0 := by
    simp only [eval_eq_sum_range' deg, sum_mul, mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun k hk => by rw [← mul_sum, h k (mem_range_succ_iff.1 hk), mul_zero]
  have each (i) : Q.eval (α i) * f (α i) = if α i = α i₀ then Q.eval (α i₀) * f (α i₀) else 0 := by
    split_ifs with e
    · rw [e]
    · rw [eval_prod, prod_eq_zero (i := i) (by simpa) (by simp), zero_mul]
  rw [sum_congr rfl fun i _ => each i, ← sum_filter, sum_const, nsmul_eq_mul] at zero
  refine (mul_eq_zero.1 ((mul_eq_zero.1 zero).resolve_left ?_)).resolve_left ?_
  · exact Nat.cast_ne_zero.2 (card_ne_zero_of_mem (a := i₀) (by simp))
  · rw [eval_prod]
    exact prod_ne_zero_iff.2 fun i hi => by simpa [sub_eq_zero] using (mem_filter.1 hi).2.symm

variable (ι) in
theorem exists_natDegree_le {A : Submodule ℤ K} (fg : A.FG) : ∃ d : ℕ, ∀ α : ι → K,
    (∀ j ≤ Fintype.card ι + d, ∑ i, α i ^ j ∈ A) →
      ∀ i, IsIntegral ℚ (α i) ∧ (minpoly ℚ (α i)).natDegree ≤ d := by
  classical
  have := Module.Finite.of_fg fg
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℤ (Fin (Fintype.card ι + 1) → A) = d := ⟨_, rfl⟩
  refine ⟨d, fun α mem i₀ => ?_⟩
  let v (j : Fin (d + 1)) (k : Fin (Fintype.card ι + 1)) : A := ⟨_, mem (k + j) (by omega)⟩
  obtain ⟨c, zero, j₀, ne⟩ := (Fintype.not_linearIndependent_iff (R := ℤ) (v := v)).1 fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  set P : ℚ[X] := ofFn (d + 1) fun j => (c j : ℚ)
  have hP : P ≠ 0 := fun e => ne (by simpa [P, j₀.2] using congrArg (coeff · j₀) e)
  have root : aeval (α i₀) P = 0 := eq_zero_of_sums (f := (aeval · P)) (fun k hk => by
    have := congrArg Subtype.val (congrFun zero ⟨k, by omega⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul, v,
      smul_sum] at this
    rw [sum_comm] at this
    refine Eq.trans (sum_congr rfl fun i _ => ?_) this
    simp [P, ofFn_eq_sum_monomial, mul_sum, pow_add, mul_left_comm]) i₀
  exact ⟨IsAlgebraic.isIntegral ⟨P, hP, root⟩, (natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero ℚ _ hP root)).trans (Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _))⟩

theorem exists_denominator {A : Submodule ℤ K} (fg : A.FG) :
    ∃ D : ℕ, 0 < D ∧ ∀ a ∈ A, IsIntegral ℚ a → IsIntegral ℤ (D * a) := by
  obtain ⟨t, ht⟩ := fg.of_le (inf_le_left (b := (Subalgebra.algebraicClosure ℤ K).toSubmodule))
  have each (a) (ha : a ∈ t) : ∃ D : ℤ, D ≠ 0 ∧ IsIntegral ℤ (D • a) :=
    IsAlgebraic.exists_integral_multiple (ht.le (Submodule.subset_span ha)).2
  choose! D ne integral using each
  refine ⟨(∏ a ∈ t, D a).natAbs, Int.natAbs_pos.2 (prod_ne_zero_iff.2 ne), fun a ha alg => ?_⟩
  have mem := ht.ge ⟨ha, (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 alg.isAlgebraic⟩
  clear ha alg
  induction mem using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨c, e⟩ := Int.dvd_natAbs.2 (dvd_prod_of_mem D ha)
    rw [← nsmul_eq_mul, ← natCast_zsmul, e, mul_comm, mul_smul]
    exact (integral a ha).zsmul c
  | zero => simpa using isIntegral_zero
  | add a b _ _ ha hb => simpa only [mul_add] using ha.add hb
  | smul c a _ ha => simpa only [mul_smul_comm] using ha.zsmul c

theorem isIntegral_of_sums {α : ι → K}
    (h : ∀ k < Fintype.card ι, IsIntegral ℤ ((∑ i, α i ^ (k + 1)) / (Fintype.card ι)!)) (i₀ : ι) :
    IsIntegral ℤ (α i₀) := by
  classical
  have sign (k : ℕ) : IsIntegral ℤ ((-1 : K) ^ k) := isIntegral_one.neg.pow k
  have esymm (k) (le : k ≤ Fintype.card ι) : IsIntegral ℤ ((univ.val.map α).esymm k) := by
    induction k using Nat.strong_induction_on with | _ k ih
    rcases k.eq_zero_or_pos with rfl | pos
    · simpa [Multiset.esymm] using isIntegral_one
    obtain ⟨c, hc⟩ := Nat.dvd_factorial pos le
    have ne : (c : K) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hc ▸ Nat.factorial_ne_zero _))
    have ne' : (k : K) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
    have newton := congrArg (MvPolynomial.aeval α) (MvPolynomial.mul_esymm_eq_sum ι ℤ k)
    simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one, MvPolynomial.psum,
      MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_X] at newton
    rw [← mul_div_cancel_left₀ (Multiset.esymm _ k) ne', newton, mul_div_assoc, sum_div]
    refine (sign _).mul (.sum _ fun ⟨a, b⟩ mem => ?_)
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at mem
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [mul_div_assoc]
    refine ((sign _).mul (ih a mem.2 (by omega))).mul ?_
    refine (congrArg (IsIntegral ℤ (A := K)) ?_).mpr ((h b (by omega)).nsmul c)
    rw [hc, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  have : Nonempty ι := ⟨i₀⟩
  have card : (univ.val.map α).card = Fintype.card ι := by simp
  have deg := (natDegree_multiset_prod_X_sub_C_eq_card (univ.val.map α)).trans card
  refine .of_aeval_monic_of_isIntegral_coeff (monic_multisetProd_X_sub_C (univ.val.map α))
    (deg ▸ Fintype.card_ne_zero) ?_ fun k => ?_
  · rw [eval_multiset_prod, Multiset.prod_eq_zero (by simpa using ⟨i₀, sub_self _⟩)]
    exact isIntegral_zero
  rcases le_or_gt k (Fintype.card ι) with le | gt
  · rw [Multiset.prod_X_sub_C_coeff _ (card ▸ le)]
    exact (sign _).mul (esymm _ (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (deg ▸ gt)]
    exact isIntegral_zero

theorem isIntegral_of_pows_of_numberField {E : Type*} [Field E] [NumberField E] {x : E} {D : ℕ}
    (pos : 0 < D) (h : ∀ j ≤ D ^ Module.finrank ℚ E, IsIntegral ℤ (D * x ^ j)) : IsIntegral ℤ x := by
  set I : Ideal (𝓞 E) := .span {algebraMap ℤ (𝓞 E) D}
  have card : Nat.card (𝓞 E ⧸ I) = D ^ Module.finrank ℚ E := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton,
      Algebra.norm_algebraMap, RingOfIntegers.rank]
    simp
  have : Finite (𝓞 E ⧸ I) := Nat.finite_of_card_ne_zero (by rw [card]; positivity)
  let y (j : Fin (D ^ Module.finrank ℚ E + 1)) : 𝓞 E := ⟨_, h j (by omega)⟩
  obtain ⟨i, j, lt, e⟩ : ∃ i j, i < j ∧ Ideal.Quotient.mk I (y i) = Ideal.Quotient.mk I (y j) := by
    by_contra! none
    simpa [card] using Nat.card_le_card_of_injective _ (Function.Injective.of_lt_imp_ne none)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e.symm)
  have e : x ^ j.1 - x ^ i.1 = c := mul_left_cancel₀ (Nat.cast_ne_zero.2 pos.ne') <| by
    have coe (j) : algebraMap (𝓞 E) E (y j) = D * x ^ j.1 := rfl
    simpa [coe, mul_sub] using congrArg (algebraMap (𝓞 E) E) hc
  refine .of_aeval_monic (p := X ^ j.1 - X ^ i.1) (monic_X_pow_sub (by simpa)) ?_ ?_
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa), natDegree_X_pow]
    omega
  · simpa [e] using c.isIntegral_coe

theorem isIntegral_of_pows {x : K} {D d : ℕ} (pos : 0 < D) (alg : IsIntegral ℚ x)
    (deg : (minpoly ℚ x).natDegree ≤ d) (h : ∀ j ≤ D ^ d, IsIntegral ℤ (D * x ^ j)) :
    IsIntegral ℤ x := by
  have : NumberField ℚ⟮x⟯ := { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional alg }
  have iff (y : ℚ⟮x⟯) := CompatibilityTheory.isIntegral_algebraMap_iff (R := ℤ) (x := y) (algebraMap ℚ⟮x⟯ K).injective
  refine (iff (IntermediateField.AdjoinSimple.gen ℚ x)).2
    (isIntegral_of_pows_of_numberField pos fun j le => (iff _).1 ?_)
  simpa using h j (le.trans (Nat.pow_le_pow_right pos ((IntermediateField.adjoin.finrank alg).trans_le deg)))

variable (ι) in
theorem exists_forall_isIntegral {A : Submodule ℤ K} (fg : A.FG) :
    ∃ J : ℕ, ∀ α : ι → K, (∀ j ≤ J, ∑ i, α i ^ j ∈ A) → ∀ i, IsIntegral ℤ (α i) := by
  obtain ⟨d, alg⟩ := exists_natDegree_le ι fg
  obtain ⟨D, pos, integral⟩ := exists_denominator fg
  refine ⟨Fintype.card ι + d + ((Fintype.card ι)! * D) ^ d * Fintype.card ι, fun α mem i₀ => ?_⟩
  replace alg := alg α fun j le => mem j (by omega)
  refine isIntegral_of_pows (D := (Fintype.card ι)! * D) (by positivity) (alg i₀).1 (alg i₀).2
    fun j le => isIntegral_of_sums (α := fun i => ((Fintype.card ι)! * D : ℕ) * α i ^ j) (fun k lt => ?_) i₀
  convert (integral _ (mem (j * (k + 1)) (le_add_left (Nat.mul_le_mul le lt)))
    (.sum _ fun i _ => (alg i).1.pow _)).nsmul (((Fintype.card ι)! * D) ^ k) using 1
  rw [div_eq_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), nsmul_eq_mul]
  simp only [mul_pow, ← mul_sum, pow_mul]
  push_cast
  ring

end FontaineMazurTheory.Traces.Integers
