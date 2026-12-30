import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Defs

noncomputable section
namespace SteinbergForms.Abelian
open Module
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois

variable {ι K R : Type} [Fintype ι] [Field K] [CommRing R] [Algebra K R]

theorem exists_simple [CharZero K] (S : ℕ → Submodule K R) (fin : ∀ k, FiniteDimensional K (S k)) {c : ℝ} (dim : ∀ k, finrank K (S k) ≤ (k + 1) ^ Fintype.card ι * c)
    (one : 1 ∈ S 0) (mono : Monotone S) {x : ι → R} (ind : AlgebraicIndependent K x) {y : R} (mul : ∀ k (i : Option ι), ∀ u ∈ S k, u * i.elim y x ∈ S (k + 1)) :
    ∃ p : Polynomial (MvPolynomial ι K), p.eval₂ (MvPolynomial.aeval x).toRingHom y = 0 ∧
      p.derivative.eval₂ (MvPolynomial.aeval x).toRingHom y ≠ 0 ∧ ∃ k, p.derivative.eval₂ (MvPolynomial.aeval x).toRingHom y ∈ S k := by
  classical
  have pow (i : Option ι) {k u} (m : u ∈ S k) (j) : u * i.elim y x ^ j ∈ S (k + j) := by
    induction j with
    | zero => simpa using m
    | succ j h => rw [pow_succ, ← mul_assoc]; exact mul _ _ _ h
  have mem (d : Option ι → ℕ) (s : Finset _) : ∏ i ∈ s, i.elim y x ^ d i ∈ S (∑ i ∈ s, d i) := by
    induction s using Finset.induction with
    | empty => exact one
    | insert i s n h => rw [Finset.prod_insert n, Finset.sum_insert n, mul_comm, add_comm]; exact pow i h _
  have ev (q) : (MvPolynomial.optionEquivLeft K ι q).eval₂ (MvPolynomial.aeval x).toRingHom y = MvPolynomial.aeval (Option.elim · y x) q := by
    induction q using MvPolynomial.induction_on with
    | C => simp
    | add _ _ u v => rw [map_add, map_add, Polynomial.eval₂_add, u, v]
    | mul_X _ i u => rw [map_mul, map_mul, Polynomial.eval₂_mul, u]; cases i <;> simp
  obtain ⟨p, n, e⟩ : ∃ p : Polynomial (MvPolynomial ι K), p ≠ 0 ∧ p.eval₂ (MvPolynomial.aeval x).toRingHom y = 0 := by
    by_contra! h
    have i : Function.Injective (MvPolynomial.aeval (R := K) (Option.elim · y x)) :=
      (injective_iff_map_eq_zero _).2 fun q e => by_contra fun n => h _ (by simpa using n) ((ev q).trans e)
    obtain ⟨k, l⟩ := exists_nat_gt ((Fintype.card ι + 1) ^ Fintype.card ι * c)
    have u := ((MvPolynomial.basisMonomials _ K).linearIndependent.map_injOn (MvPolynomial.aeval (Option.elim · y x)).toLinearMap i.injOn).comp
      (fun d : Option ι → Fin (k + 1) => Finsupp.equivFunOnFinite.symm (Fin.val ∘ d)) ((Equiv.injective _).comp Fin.val_injective.comp_left)
    have v := (finrank_span_eq_card u).symm.trans_le <| Submodule.finrank_mono (t := S ((Fintype.card ι + 1) * k)) <| Submodule.span_le.2 <|
      Set.range_subset_iff.2 fun d => mono (a := ∑ i, (d i).1) (by simpa [-Fintype.sum_option] using Finset.sum_le_card_nsmul .univ _ k fun i _ => (d i).is_le)
        (by simpa [MvPolynomial.aeval_monomial] using mem (d ·) .univ)
    have w := (Nat.cast_le.2 v).trans (dim _)
    have z : 0 ≤ c := (Nat.cast_nonneg _).trans (by simpa using dim 0)
    grw [show ((((Fintype.card ι + 1) * k : ℕ) : ℝ) + 1) ≤ (k + 1) * (Fintype.card ι + 1) by norm_cast; nlinarith] at w
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, pow_succ, mul_pow, mul_assoc] at w; push_cast at w
    linarith [le_of_mul_le_mul_left w (by positivity)]
  induction p using Polynomial.degree_lt_wf.induction with | _ p ih
  by_cases z : p.derivative.eval₂ (MvPolynomial.aeval x).toRingHom y = 0
  · refine ih _ (Polynomial.degree_derivative_lt n) (fun d => ?_) z
    rw [Polynomial.eq_C_of_derivative_eq_zero d] at n e
    exact n (by rw [ind.eq_zero_of_aeval_eq_zero (p.coeff 0) (by simpa using e), map_zero])
  refine ⟨p, e, z, (Submodule.mem_iSup_of_directed _ mono.directed_le).1 ?_⟩
  obtain ⟨q, e⟩ := (MvPolynomial.optionEquivLeft K ι).surjective p.derivative
  rw [← e, ev, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  exact sum_mem fun d _ => by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (mem d _))

end Galois
end SteinbergForms.Abelian
