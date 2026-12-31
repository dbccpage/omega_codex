import Mathlib

noncomputable section

open Polynomial Finset Filter Topology

namespace FontaineMazurTheory.Fine

variable {R : Type*} [NormedCommRing R] {p : ℝ}

def coeffSum (p : ℝ) (B : R[X]) : ℝ := ∑ j ∈ B.support, ‖B.coeff j‖ ^ p

theorem coeffSum_nonneg (p : ℝ) (B : R[X]) : 0 ≤ coeffSum p B := by unfold coeffSum; positivity

@[simp] theorem coeffSum_zero : coeffSum p (0 : R[X]) = 0 := by simp [coeffSum]

@[simp] theorem coeffSum_neg (B : R[X]) : coeffSum p (-B) = coeffSum p B := by simp [coeffSum]

variable (pos : 0 < p)
include pos

theorem coeffSum_eq_sum {B : R[X]} {s : Finset ℕ} (h : ∀ j ∉ s, B.coeff j = 0) :
    coeffSum p B = ∑ j ∈ s, ‖B.coeff j‖ ^ p :=
  sum_subset (fun j hj => by_contra fun n => mem_support_iff.1 hj (h j n)) fun j _ hj => by
    simp [notMem_support_iff.1 hj, pos.ne']

theorem sum_le_coeffSum (B : R[X]) (s : Finset ℕ) : ∑ j ∈ s, ‖B.coeff j‖ ^ p ≤ coeffSum p B := by
  rw [coeffSum_eq_sum pos (s := s ∪ B.support) (by simp)]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => by positivity

theorem coeff_le_coeffSum (B : R[X]) (j : ℕ) : ‖B.coeff j‖ ^ p ≤ coeffSum p B := by
  simpa using sum_le_coeffSum pos B {j}

theorem coeffSum_mono {R' : Type*} [NormedCommRing R'] {A : R[X]} {B : R'[X]}
    (h : ∀ j, ‖A.coeff j‖ ≤ ‖B.coeff j‖) : coeffSum p A ≤ coeffSum p B :=
  le_trans (sum_le_sum fun j _ => by gcongr; exact h j) (sum_le_coeffSum pos B A.support)

theorem coeffSum_le_mul {B : R[X]} {D : ℕ} {c : ℝ} (deg : B.natDegree ≤ D) (h : ∀ j ≤ D, ‖B.coeff j‖ ≤ c) :
    coeffSum p B ≤ (D + 1) * c ^ p := by
  rw [coeffSum_eq_sum pos (s := range (D + 1)) fun j hj =>
    coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at hj; omega)]
  refine (sum_le_card_nsmul _ _ (c ^ p) fun j hj => ?_).trans (by simp)
  gcongr
  exact h j (mem_range_succ_iff.1 hj)

theorem coeffSum_monomial (j : ℕ) (a : R) : coeffSum p (monomial j a) = ‖a‖ ^ p := by
  rw [coeffSum_eq_sum pos (s := {j}) fun i hi => by simp [coeff_monomial, Ne.symm (by simpa using hi : i ≠ j)]]
  simp

theorem coeffSum_C (a : R) : coeffSum p (C a) = ‖a‖ ^ p := coeffSum_monomial pos 0 a

theorem coeffSum_one [NormOneClass R] : coeffSum p (1 : R[X]) = 1 := by simpa using coeffSum_C pos (1 : R)

theorem coeffSum_X_pow [NormOneClass R] (j : ℕ) : coeffSum p (X ^ j : R[X]) = 1 := by
  simp [X_pow_eq_monomial, coeffSum_monomial pos]

variable (le : p ≤ 1)
include le

theorem norm_add_rpow_le (a b : R) : ‖a + b‖ ^ p ≤ ‖a‖ ^ p + ‖b‖ ^ p :=
  le_trans (by gcongr; exact norm_add_le a b) (Real.rpow_add_le_add_rpow (norm_nonneg a) (norm_nonneg b) pos.le le)

theorem coeffSum_add_le (A B : R[X]) : coeffSum p (A + B) ≤ coeffSum p A + coeffSum p B := by
  refine le_trans ?_ (add_le_add (sum_le_coeffSum pos A (A + B).support) (sum_le_coeffSum pos B (A + B).support))
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by simpa using norm_add_rpow_le pos le _ _

theorem coeffSum_sub_le (A B : R[X]) : coeffSum p (A - B) ≤ coeffSum p A + coeffSum p B := by
  simpa [sub_eq_add_neg] using coeffSum_add_le pos le A (-B)

theorem coeffSum_sum_le {ι : Type*} (s : Finset ι) (B : ι → R[X]) :
    coeffSum p (∑ i ∈ s, B i) ≤ ∑ i ∈ s, coeffSum p (B i) :=
  le_sum_of_subadditive _ (by simp) (coeffSum_add_le pos le) s B

theorem coeffSum_mul_le (A B : R[X]) : coeffSum p (A * B) ≤ coeffSum p A * coeffSum p B := by
  conv_rhs => rw [coeffSum, coeffSum, sum_mul_sum]
  rw [mul_eq_sum_sum]
  refine (coeffSum_sum_le pos le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (coeffSum_sum_le pos le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [coeffSum_monomial pos, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  gcongr
  exact norm_mul_le _ _

theorem coeffSum_mul_le_of_le {A B : R[X]} {a b : ℝ} (hA : coeffSum p A ≤ a) (hB : coeffSum p B ≤ b) :
    coeffSum p (A * B) ≤ a * b :=
  (coeffSum_mul_le pos le A B).trans (mul_le_mul hA hB (coeffSum_nonneg ..) ((coeffSum_nonneg ..).trans hA))

theorem coeffSum_expand_le (H : ℕ) (B : R[X]) : coeffSum p (expand R H B) ≤ coeffSum p B := by
  conv_lhs => rw [B.as_sum_support, map_sum]
  exact (coeffSum_sum_le pos le _ _).trans (sum_le_sum fun j _ => by rw [expand_monomial, coeffSum_monomial pos])

variable [NormOneClass R]

theorem coeffSum_X_sub_C_le {α : R} (h : ‖α‖ ≤ 1) : coeffSum p (X - C α) ≤ 2 := by
  have := coeffSum_sub_le pos le (X ^ 1) (C α)
  rw [coeffSum_X_pow pos, coeffSum_C pos, pow_one] at this
  linarith [Real.rpow_le_one (norm_nonneg α) h pos.le]

theorem coeffSum_prod_le {Z : Multiset R} (h : ∀ α ∈ Z, ‖α‖ ≤ 1) :
    coeffSum p (Z.map fun α => X - C α).prod ≤ 2 ^ Z.card := by
  induction Z using Multiset.induction with
  | empty => simp [coeffSum_one pos]
  | cons α Z ih =>
    simpa [pow_succ'] using coeffSum_mul_le_of_le pos le (coeffSum_X_sub_C_le pos le (h α (by simp)))
      (ih fun β hβ => h β (by simp [hβ]))

theorem coeffSum_prod_sub_le {Z : Multiset R} {η : ℝ} (hη : 0 ≤ η) (h : ∀ α ∈ Z, ‖α‖ ≤ 1)
    (near : ∀ α ∈ Z, ‖1 - α‖ ^ p ≤ η) :
    coeffSum p ((Z.map fun α => X - C α).prod - (X - 1) ^ Z.card) ≤ 3 ^ Z.card * η := by
  induction Z using Multiset.induction with
  | empty => simpa
  | cons α Z ih =>
    have h' : ∀ β ∈ Z, ‖β‖ ≤ 1 := fun β hβ => h β (by simp [hβ])
    have a := coeffSum_mul_le_of_le pos le (coeffSum_X_sub_C_le pos le (α := (1 : R)) (by simp))
      (ih h' fun β hβ => near β (by simp [hβ]))
    have b := coeffSum_mul_le_of_le pos le ((coeffSum_C pos _).trans_le (near α (by simp)))
      ((coeffSum_prod_le pos le h').trans (pow_le_pow_left₀ (b := 3) zero_le_two (by norm_num) _))
    have := (coeffSum_add_le pos le _ _).trans (add_le_add a b)
    refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans_eq ?_)
    · simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, map_sub, map_one]; ring
    · rw [Multiset.card_cons]; ring

variable (R) [NormedAlgebra ℝ R]

theorem exists_coeffSum_sub_sq_le {ε : ℝ} (hε : 0 < ε) : ∃ Q : R[X], coeffSum p (X - 1 - (X - 1) ^ 2 * Q) ≤ ε := by
  have lim : Tendsto (fun m : ℕ => ((m : ℝ)⁻¹) ^ p * 2) atTop (𝓝 0) := by
    simpa [pos.ne'] using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const (.inr pos.le)).mul_const 2
  obtain ⟨m, small, hm⟩ := ((lim.eventually_le_const hε).and (eventually_gt_atTop 0)).exists
  obtain ⟨Q, hQ⟩ := sq_dvd_add_pow_sub_sub (X - 1 : R[X]) 1 m
  simp only [add_sub_cancel, one_pow, one_mul] at hQ
  set c : R := algebraMap ℝ R (m : ℝ)⁻¹
  have inv : C c * (m : R[X]) = 1 := by
    rw [← map_natCast C, ← map_mul, ← map_natCast (algebraMap ℝ R), ← map_mul, inv_mul_cancel₀ (by positivity)]
    simp
  refine ⟨-C c * Q, le_trans ?_ small⟩
  rw [show X - 1 - (X - 1) ^ 2 * (-C c * Q) = C c * (X ^ m - 1) by linear_combination (-C c) * hQ - (X - 1) * inv]
  refine coeffSum_mul_le_of_le pos le (by simp [coeffSum_C pos, c]) ((coeffSum_sub_le pos le _ _).trans ?_)
  norm_num [coeffSum_X_pow pos, coeffSum_one pos]

theorem exists_coeffSum_sub_pow_le (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : R[X], coeffSum p (X - 1 - (X - 1) ^ r * Q) ≤ ε := by
  suffices ∃ Q : R[X], coeffSum p (X - 1 - (X - 1) ^ (r + 1) * Q) ≤ ε by
    obtain ⟨Q, h⟩ := this
    exact ⟨(X - 1) * Q, by rwa [← mul_assoc, ← pow_succ]⟩
  induction r generalizing ε with
  | zero => exact ⟨1, by simpa using hε.le⟩
  | succ r ih =>
    obtain ⟨Q, h⟩ := ih (half_pos hε)
    obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (half_pos hε) (coeffSum p ((X - 1) ^ r * Q))
    obtain ⟨Q', h'⟩ := exists_coeffSum_sub_sq_le R pos le hη
    have := (coeffSum_add_le pos le _ _).trans
      (add_le_add h ((coeffSum_mul_le_of_le pos le le_rfl h').trans small.le))
    exact ⟨Q * Q', le_trans (le_of_eq (congrArg _ (by ring))) (this.trans_eq (add_halves ε))⟩

end FontaineMazurTheory.Fine
