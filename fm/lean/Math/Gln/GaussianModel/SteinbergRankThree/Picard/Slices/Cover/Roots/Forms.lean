import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.GradedPolynomialRing
import Mathlib.RingTheory.MvPolynomial.Basic

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Roots
open Finset MvPolynomial Submodule

variable {ι : Type} (k l : ι → ℕ)

def forms : Submodule ℤ (MvPolynomial (ι × Fin 2) ℤ) := restrictSupport ℤ {μ | pencilDegree μ = k}

variable {k} in
theorem mem_forms {f} : f ∈ forms k ↔ IsForm k f := .rfl

theorem forms_eq_span : forms k = span ℤ ((monomial · 1) '' {μ | pencilDegree μ = k}) := restrictSupport_eq_span ..

variable {k} in
theorem monomial_mem {μ} (h : pencilDegree μ = k) : monomial μ 1 ∈ forms k := (forms_eq_span k).ge (subset_span ⟨μ, h, rfl⟩)

theorem forms_mul_le : forms k * forms l ≤ forms (k + l) := by
  rw [forms_eq_span k, forms_eq_span l, span_mul_span, span_le]
  rintro _ ⟨_, ⟨μ, rfl, rfl⟩, _, ⟨ν, rfl, rfl⟩, rfl⟩
  simpa using monomial_mem (pencilDegree_add μ ν)

instance : SetLike.GradedMonoid (forms (ι := ι)) where
  one_mem := monomial_mem pencilDegree_zero
  mul_mem k l _ _ a b := forms_mul_le k l (mul_mem_mul a b)

variable [Fintype ι]

theorem forms_eq_prod : forms k = ∏ i, span ℤ {X (i, 0), X (i, 1)} ^ k i := by
  classical
  apply le_antisymm
  · rw [forms_eq_span, span_le]
    rintro _ ⟨μ, rfl, rfl⟩
    simp only [monomial_eq, C_1, one_mul, Finsupp.prod_pow, Fintype.prod_prod_type, Fin.prod_univ_two, pencilDegree, _root_.pow_add]
    refine prod_hom_rel (r := fun a (M : Submodule ℤ _) => a ∈ M) (one_le.1 le_rfl) fun i _ _ => mul_mem_mul ?_
    apply Submodule.mul_mem_mul <;> exact pow_mem_pow _ (subset_span (by simp)) _
  · conv_rhs => rw [← univ_sum_single k]
    have o : 1 ≤ forms (ι := ι) 0 := one_le.2 SetLike.GradedOne.one_mem
    induction (univ : Finset ι) using Finset.cons_induction with
    | empty => exact o
    | cons i s _ h =>
      rw [prod_cons, sum_cons]
      refine (mul_le_mul' ?_ h).trans (forms_mul_le ..)
      induction k i with
      | zero => rwa [_root_.pow_zero, Pi.single_zero]
      | succ n h =>
        rw [_root_.pow_succ, Pi.single_add]
        refine (mul_le_mul' h (span_le.2 ?_)).trans (forms_mul_le ..)
        rintro _ (rfl | rfl) <;> exact monomial_mem (pencilDegree_single ..)

theorem forms_add : forms (k + l) = forms k * forms l := by simp only [forms_eq_prod, Pi.add_apply, _root_.pow_add, prod_mul_distrib]

def exponents : {μ // pencilDegree μ = k} ≃ ∀ i, Fin (k i + 1) where
  toFun μ i := ⟨μ.1 (i, 0), by have : _ + _ = _ := congrFun μ.2 i; omega⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm fun v => ![(a v.1).1, k v.1 - a v.1] v.2, funext fun i => Nat.add_sub_cancel' (a i).is_le⟩
  left_inv := by rintro ⟨μ, rfl⟩; ext ⟨i, c⟩; fin_cases c; exacts [rfl, Nat.add_sub_cancel_left ..]

instance : Finite {μ // pencilDegree μ = k} := .of_equiv _ (exponents k).symm

theorem card_exponents : Nat.card {μ // pencilDegree μ = k} = ∏ i, (k i + 1) := by simp [Nat.card_congr (exponents k), Nat.card_pi]

theorem finrank_forms : Module.finrank ℤ (forms k) = ∏ i, (k i + 1) :=
  (Module.finrank_eq_nat_card_basis (basisRestrictSupport ℤ _)).trans (card_exponents k)

end SteinbergRankThree.Picard.Slices.Roots
