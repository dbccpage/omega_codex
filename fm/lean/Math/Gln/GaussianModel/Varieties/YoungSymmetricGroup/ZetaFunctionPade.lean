import Mathlib

noncomputable section

namespace GaussianVarieties.Young
open Finset PowerSeries

variable {ι R S : Type*} [CommRing R] [CommRing S] {H H' : R⟦X⟧} {p p' : ℕ → R}

structure IsZeta (H : R⟦X⟧) (p : ℕ → R) : Prop where
  const : H.constantCoeff = 1
  deriv : derivative H = mk p * H

theorem IsZeta.mul (h : IsZeta H p) (h' : IsZeta H' p') : IsZeta (H * H') (p + p') :=
  ⟨by simp [h.1, h'.1], by rw [show PowerSeries.mk (p + p') = .mk p + .mk p' by ext; simp]; simp [h.2, h'.2]; ring⟩

theorem IsZeta.map (h : IsZeta H p) (φ : R →+* S) : IsZeta (H.map φ) (φ ∘ p) :=
  ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map]; simp [h.1], ext fun n => by simpa [coeff_derivative, coeff_mul] using congr(φ (coeff n $(h.2)))⟩

def factors (s : Finset ι) (x : ι → R) : R⟦X⟧ := ∏ i ∈ s, (1 - C (x i) * X)

theorem isZeta_factors (s : Finset ι) (x : ι → R) : IsZeta (factors s x) (∑ i ∈ s, fun n => -x i ^ (n + 1)) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp [factors], by ext; simp [factors]⟩
  | cons i s _ h =>
    rw [factors, prod_cons, sum_cons]
    exact .mul ⟨by simp, by ext (_ | n) <;> simp [mul_sub, ← mul_assoc, pow_succ]⟩ h

theorem IsZeta.unique [IsDomain R] [CharZero R] (h : IsZeta H p) (h' : IsZeta H' p) : H = H' := ext fun n => by
  induction n using Nat.case_strong_induction_on with
  | hz => simp [h.1, h'.1]
  | hi n ih =>
    refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) ?_
    rw [← coeff_derivative, ← coeff_derivative, h.2, h'.2, coeff_mul, coeff_mul]
    exact sum_congr rfl fun k m => by rw [ih _ (by simp at m; omega)]

theorem IsZeta.eq_of_dvd (h : IsZeta H p) (h' : IsZeta H' p') {n k : ℕ} (d : X ^ (n + 1) ∣ H - H') (l : k < n) : p k = p' k := by
  have : X ^ n ∣ derivative (H - H') := X_pow_dvd_iff.2 fun m l => by rw [coeff_derivative, X_pow_dvd_iff.1 d _ (by omega), zero_mul]
  replace this : X ^ n ∣ (.mk p - .mk p') * H := by
    convert this.sub (((pow_dvd_pow X n.le_succ).trans d).mul_left (.mk p')) using 1
    rw [map_sub, h.2, h'.2]; ring
  simpa [sub_eq_zero] using X_pow_dvd_iff.1 ((isUnit_iff_constantCoeff.2 (h.1 ▸ isUnit_one)).dvd_mul_right.1 this) k l

def newton [Algebra ℝ R] (p : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => (n + 1 : ℝ)⁻¹ • ∑ i : Fin (n + 1), newton p i * p (n - i)

theorem isZeta_newton [Algebra ℝ R] (p : ℕ → R) : IsZeta (mk (newton p)) p := ⟨by simp [newton], ext fun n => by
  rw [coeff_derivative, mul_comm (mk p), coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range, mul_comm,
    show (n + 1 : R) = algebraMap ℝ R (n + 1) by simp, ← Algebra.smul_def, coeff_mk, newton, smul_inv_smul₀ (by positivity)]
  simp⟩

theorem resultant_mul_mem (φ : R →+* S) {P Q : Polynomial S} (P0 : P.coeff 0 = 1) (e : H.map φ * P = Q) (k : ℕ) :
    P.resultant Q * P.coeff k ∈ φ.range := by
  let F : Fin (P.natDegree + Q.natDegree) → R⟦X⟧ := Fin.addCases (H * X ^ ·.1) (X ^ ·.1)
  let M : Matrix (Fin (P.natDegree + Q.natDegree)) _ R := .of fun i j => (F j).coeff i
  have d : P.resultant Q = φ M.det := by
    rw [Polynomial.resultant, show P.sylvester Q _ _ = .of (fun i j => coeff i.1 ((P : S⟦X⟧) * X ^ j.1)) * φ.mapMatrix M from ?_,
      Matrix.det_mul, Matrix.det_of_isLowerTriangular _ fun i j (l : i < j) => by simp [coeff_mul_X_pow', l.not_ge], φ.map_det]
    · simp [coeff_mul_X_pow', P0]
    ext i j
    calc _ = coeff i.1 ((F j).map φ * (P : S⟦X⟧)) := ?_
      _ = _ := ?_
    · induction j using Fin.addCases <;> simp [F, Polynomial.sylvester, mul_right_comm (H.map φ), e, coeff_mul_X_pow', coeff_X_pow_mul', ite_and] <;>
        exact ite_congr rfl (fun _ => ite_eq_left_iff.2 fun _ => (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm) fun _ => rfl
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, show range i.1.succ = {k ∈ range (P.natDegree + Q.natDegree) | k ≤ i.1} by ext; simp; omega, sum_filter, sum_range]
    simp only [Matrix.mul_apply, coeff_mul_X_pow']
    simp [M, mul_comm]
  let v : Fin (P.natDegree + Q.natDegree) → S := Fin.addCases (fun j => P.coeff (j + 1)) fun j => -Q.coeff (j + 1)
  have split (P : Polynomial S) : (P : S⟦X⟧) = C (P.coeff 0) + (∑ j : Fin P.natDegree, X ^ j.1 * C (P.coeff (j + 1))) * X := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, sum_range, Fin.sum_univ_succ]
    simp [sum_mul]; congr! 1; ring
  have s : (∑ j, (F j).map φ * C (v j)) * X = C (Q.coeff 0) - H.map φ := by
    rw [split P, split Q, P0, map_one] at e
    simp [Fin.sum_univ_add, F, v, mul_assoc, ← mul_sum]; linear_combination e
  have m : (φ.mapMatrix M).mulVec v = fun i => φ (-H.coeff (i.1 + 1)) := funext fun i => by
    simpa [Matrix.mulVec, dotProduct, M] using congr(coeff (i.1 + 1) $s)
  obtain _ | k := k
  · simp [d, P0]
  obtain l | l := le_or_gt P.natDegree k
  · exact ⟨0, by simp [P.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le l)]⟩
  have := congr((φ.mapMatrix M).adjugate.mulVec $m (.castAdd _ ⟨k, l⟩))
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, ← φ.map_det, ← φ.map_adjugate, ← d] at this
  simp only [Pi.smul_apply, v, Fin.addCases_left] at this
  exact ⟨_, (φ.map_mulVec _ (fun i => -H.coeff (Fin.val i + 1)) _).trans this.symm⟩

theorem exists_denominator [IsDomain S] (φ : R →+* S) {s t : Finset ι} {x : ι → S} (x0 : ∀ i, x i ≠ 0) (e : H.map φ * factors s x = factors t x) :
    ∃ F : R⟦X⟧, F.map φ = C (∏ i ∈ s, ∏ j ∈ t, (x j - x i)) * factors s x := by
  let L (i) : Polynomial S := .C (-x i) * .X + .C 1
  have c (s) : (∏ i ∈ s, L i : Polynomial S) = factors s x := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]; simp [L, factors, neg_add_eq_sub]
  have d (i) : (L i).natDegree = 1 := Polynomial.natDegree_linear (neg_ne_zero.2 (x0 i))
  have l (s) : ∏ i ∈ s, (L i).leadingCoeff ≠ 0 := prod_ne_zero_iff.2 fun i _ h => by simpa [Polynomial.leadingCoeff_eq_zero.1 h] using d i
  choose F h using resultant_mul_mem φ (P := ∏ i ∈ s, L i) (Q := ∏ i ∈ t, L i) (by simp [L, Polynomial.coeff_zero_prod]) (by rwa [c, c])
  refine ⟨mk F, ext fun k => ?_⟩
  rw [coeff_map, coeff_mk, h, coeff_C_mul, ← c, Polynomial.coeff_coe, Polynomial.resultant_prod_left _ _ _ _ (l s) le_rfl]
  congr! 2 with i
  rw [Polynomial.resultant_prod_right _ _ _ _ le_rfl (l t)]
  congr! 1 with j
  rw [d, d]
  refine (Matrix.det_fin_two _).trans ?_
  simp [Polynomial.sylvester, Fin.addCases, L, Polynomial.coeff_one]; ring

end GaussianVarieties.Young
