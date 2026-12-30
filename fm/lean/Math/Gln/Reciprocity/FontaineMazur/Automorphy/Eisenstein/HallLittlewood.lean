import Gln.ForMathlib.NumberTheory.SphericalFunctions.Theorems

noncomputable section

open Polynomial Finset
open Science.SphericalFunctions (hallLittlewood hallLittlewood_spec hallLittlewoodNumerator stabilizerFactor qFactorial)

namespace FontaineMazurTheory.Automorphy.Eisenstein

variable {A : Type} [CommRing A] {n : ℕ} (k : ℕ)

def scaled (x : Fin n → A) (i : Fin n) : A[X] := C (x i) * X ^ (if i.val < k then 0 else 1)

def cross (t : A) (x : Fin n → A) : A[X] :=
  ∏ i, ∏ j, if i.val < k ∧ ¬j.val < k then C (x i) - C t * C (x j) * X else 1

def rectangle [Algebra ℂ A] (N : ℕ) (t : ℂ) (x : Fin n → A) : A[X] :=
  MvPolynomial.aeval (scaled k x) (hallLittlewood t fun i : Fin n => if i.val < k then N else 0)

private def order (n : ℕ) : ℕ := ∑ i : Fin n, ∑ _j ∈ Ioi i, if i.val < k then 0 else 1

private def within (t : A) (x : Fin n → A) : A := ∏ i, ∏ j ∈ Ioi i, if i.val < k ∧ ¬j.val < k then 1 else x i - t * x j

private theorem kernel_eq (t : A) (x : Fin n → A) :
    ∏ i, ∏ j ∈ Ioi i, (scaled k x i - C t * scaled k x j) = X ^ order k n * C (within k t x) * cross k t x := by
  have : cross k t x = ∏ i, ∏ j ∈ Ioi i, if i.val < k ∧ ¬j.val < k then C (x i) - C t * C (x j) * X else 1 :=
    prod_congr rfl fun i _ => (prod_subset (subset_univ _) fun j _ h => if_neg (by rw [mem_Ioi] at h; omega)).symm
  simp only [this, order, within, ← prod_pow_eq_pow_sum, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j h => ?_
  rw [mem_Ioi] at h
  by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> first | omega | (simp [scaled, hi, hj]; try ring)

theorem eval_zero_cross (t : A) (x : Fin n → A) :
    (cross k t x).eval 0 = ∏ i, ∏ j : Fin n, if i.val < k ∧ ¬j.val < k then x i else 1 := by
  simp [cross, eval_prod, apply_ite (eval (0 : A))]

theorem eval_zero_cross_ne [IsDomain A] (t : A) {x : Fin n → A} (hx : ∀ i, x i ≠ 0) : (cross k t x).eval 0 ≠ 0 := by
  rw [eval_zero_cross]
  exact prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => by split_ifs <;> simp [hx]

private theorem term_eq (t : A) (x : Fin n → A) (N : ℕ) (w : Equiv.Perm (Fin n)) : ∃ d, X ^ N ∣
    (∏ i, scaled k x (w i) ^ (if i.val < k then N else 0)) *
      (∏ i, ∏ j ∈ Ioi i, (scaled k x (w i) - C t * scaled k x (w j))) - X ^ order k n * C d * cross k t x := by
  by_cases! h : ∀ i : Fin n, i.val < k → (w i).val < k
  · have iff (i) : (w i).val < k ↔ i.val < k := ⟨fun hi => by
      simpa using Equiv.Perm.perm_symm_on_of_perm_on_finite (p := fun i : Fin n => i.val < k) h hi, h i⟩
    have h1 (i) : scaled k x (w i) = scaled k (x ∘ w) i := by simp [scaled, iff]
    have h2 : cross k t (x ∘ w) = cross k t x :=
      Fintype.prod_equiv w _ _ fun i => Fintype.prod_equiv w _ _ fun j => by simp only [iff, Function.comp_apply]
    have h3 (i) : scaled k (x ∘ w) i ^ (if i.val < k then N else 0) = C (x (w i) ^ (if i.val < k then N else 0)) := by
      split_ifs with hi <;> simp [scaled, hi]
    refine ⟨(∏ i, x (w i) ^ (if i.val < k then N else 0)) * within k t (x ∘ w), 0, ?_⟩
    simp only [h1, kernel_eq, h2, h3, map_mul, map_prod]
    ring
  · obtain ⟨i, hi, hw⟩ := h
    refine ⟨0, ?_⟩
    simp only [map_zero, mul_zero, zero_mul, sub_zero]
    exact (Dvd.dvd.trans (by rw [scaled, if_pos hi, if_neg hw.not_gt, pow_one, mul_pow]; exact dvd_mul_left ..)
      (dvd_prod_of_mem _ (mem_univ i))).mul_right _

private theorem generic [IsDomain A] [Algebra ℂ A] {x : Fin n → A} (inj : x.Injective) (hx : ∀ i, x i ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) {E N : ℕ} (hN : order k n + (E + 1) ≤ N) : X ^ (E + 1) ∣
      cross k 1 x * rectangle k N t x - C ((rectangle k N t x).eval 0) * cross k (algebraMap ℂ A t) x := by
  have spec := congrArg (MvPolynomial.aeval (scaled k x)) (hallLittlewood_spec (t : ℂ)
    (l := fun i : Fin n => if i.val < k then N else 0) fun i j h => by dsimp only; split_ifs <;> omega)
  have vdm := kernel_eq k 1 x
  simp only [map_one, one_mul] at vdm
  simp only [hallLittlewoodNumerator, map_mul, map_prod, map_sub, map_sum, map_pow, Units.smul_def, zsmul_eq_mul,
    map_intCast, MvPolynomial.rename_X, MvPolynomial.rename_C, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Polynomial.algebraMap_apply, vdm] at spec
  choose d hd using term_eq k (algebraMap ℂ A t) x N
  obtain ⟨D, D', ne, dvd⟩ : ∃ D D' : A, D ≠ 0 ∧ X ^ (E + 1) ∣
      C D * (cross k 1 x * rectangle k N t x) - C D' * cross k (algebraMap ℂ A t) x := by
    refine ⟨algebraMap ℂ A (stabilizerFactor (t : ℂ) fun i : Fin n => if i.val < k then N else 0) * within k 1 x,
      ∑ w, (Equiv.Perm.sign w : ℤ) * d w, mul_ne_zero ((_root_.map_ne_zero _).2 ?_) ?_, ?_⟩
    · exact prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun i _ =>
        mod_cast (geom_sum_pos ht i.succ_ne_zero).ne'
    · refine prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j h => ?_
      split_ifs <;> simp [sub_eq_zero, inj.ne (mem_Ioi.1 h).ne]
    rw [← mul_dvd_mul_iff_left (pow_ne_zero (order k n) (X_ne_zero (R := A))), ← pow_add]
    refine (pow_dvd_pow X hN).trans ((dvd_sum (s := univ) fun w _ =>
      (hd w).mul_left ((Equiv.Perm.sign w : ℤ) : A[X])).trans (dvd_of_eq ?_))
    simp only [mul_sub, sum_sub_distrib, ← spec, map_sum, map_mul, map_intCast, sum_mul, mul_sum, rectangle]
    exact congrArg₂ _ (by ring) (sum_congr rfl fun _ _ => by ring)
  obtain rfl : D' = D * (rectangle k N t x).eval 0 := by
    have h := X_pow_dvd_iff.1 dvd 0 E.succ_pos
    refine mul_right_cancel₀ (eval_zero_cross_ne k 1 hx) ?_
    simp only [coeff_zero_eq_eval_zero, eval_sub, eval_mul, eval_C, eval_zero_cross] at h ⊢
    linear_combination -h
  rw [map_mul, mul_assoc, ← mul_sub] at dvd
  simpa only [X_pow_dvd_iff, coeff_C_mul, mul_eq_zero, ne, false_or] using dvd

theorem eventually_dvd_rectangle (x : Fin n → ℂ) {t : ℝ} (ht : 0 ≤ t) (E : ℕ) : ∀ᶠ N in Filter.atTop, X ^ (E + 1) ∣
    cross k 1 x * rectangle k N t x - C ((rectangle k N t x).eval 0) * cross k (t : ℂ) x := by
  filter_upwards [Filter.eventually_ge_atTop (order k n + (E + 1))] with N hN
  have h := Polynomial.map_dvd (MvPolynomial.eval x)
    (generic k (A := MvPolynomial (Fin n) ℂ) MvPolynomial.X_injective MvPolynomial.X_ne_zero ht hN)
  have h1 (s) : (cross k s MvPolynomial.X).map (MvPolynomial.eval x) = cross k (MvPolynomial.eval x s) x := by
    simp [cross, Polynomial.map_prod, apply_ite (Polynomial.map _)]
  have h2 : (rectangle k N t MvPolynomial.X).map (MvPolynomial.eval x) = rectangle k N t x := by
    refine (MvPolynomial.comp_aeval_apply _ (mapAlgHom (MvPolynomial.aeval (R := ℂ) x)) _).trans ?_
    unfold rectangle
    congr 2; ext1 i
    simp [scaled, -pow_ite]
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, ← eval_zero_map (MvPolynomial.eval x), h1, h2,
    map_one, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C] using h

end FontaineMazurTheory.Automorphy.Eisenstein
