import Gln.Reciprocity.LocalLanglands.Compatibility.GroupPropositions
import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems

open Polynomial Finset
open scoped Classical Matrix ComplexConjugate
noncomputable section
namespace LocalLanglandsTheory.CircleWeights₂
open TotallyRealAndCMFunctoriality (symPowerMatrix)

def hm (u v : ℂ[X]) (n : ℕ) (p : ℂ[X]) : ℂ[X] := MvPolynomial.aeval ![v, u] (p.homogenize n)
theorem hm_eq (u v : ℂ[X]) (n : ℕ) (p : ℂ[X]) :
    hm u v n p = ∑ l : Fin (n + 1), C (p.coeff l) * (u ^ (n - l.val) * v ^ l.val) := by
  rw [hm, homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun l _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_two, mul_comm]
theorem lin_deg (a b : ℂ) : (C a + C b * X).natDegree ≤ 1 := by compute_degree
theorem homogenisation_mul (u v : ℂ[X]) {p q : ℂ[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    hm u v (m + n) (p * q) = hm u v m p * hm u v n q := by
  rw [hm, homogenize_mul _ _ hp hq, map_mul]; rfl
theorem pow_deg (a b : ℂ) (n : ℕ) : ((C a + C b * X) ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by have := lin_deg a b; nlinarith)
theorem homogenisation_linear_pow (u v : ℂ[X]) (a b : ℂ) (n : ℕ) :
    hm u v n ((C a + C b * X) ^ n) = (C a * u + C b * v) ^ n := by
  induction n with
  | zero => simp [hm]
  | succ n ih =>
    rw [pow_succ, homogenisation_mul u v (pow_deg a b n) (lin_deg a b), ih, pow_succ]
    congr 1
    rw [hm_eq]; simp [Fin.sum_univ_two, coeff_one, coeff_X]
theorem symPowerMatrix_mul₂ (k : ℕ) (g h : Mat 2) : symPowerMatrix k (g * h) = symPowerMatrix k g * symPowerMatrix k h := by
  ext i j
  have e := homogenisation_mul (C (g 0 0) + C (g 1 0) * X) (C (g 0 1) + C (g 1 1) * X)
    (pow_deg (h 0 0) (h 1 0) (k - j.val)) (pow_deg (h 0 1) (h 1 1) j.val)
  rw [homogenisation_linear_pow, homogenisation_linear_pow, Nat.sub_add_cancel (by omega), hm_eq] at e
  have e2 := congrArg (coeff · i) e
  simp only [finsetSum_coeff, coeff_C_mul] at e2
  simp only [symPowerMatrix, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [sum_congr rfl fun l _ => mul_comm _ _, e2]
  congr 2 <;> congr 1 <;> simp only [map_add, map_mul] <;> ring
theorem coeff_top (b d : ℂ) (j : ℕ) : ((C b + C d * X) ^ j).coeff j = d ^ j := by
  have := coeff_pow_of_natDegree_le (m := j) (lin_deg b d)
  simpa [coeff_C] using this
theorem tr_tri (k : ℕ) (g : Mat 2) (h : g 1 0 = 0) :
    (symPowerMatrix k g).trace = ∑ j ∈ range (k + 1), g 0 0 ^ (k - j) * g 1 1 ^ j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => g 0 0 ^ (k - j) * g 1 1 ^ j)]
  refine sum_congr rfl fun j _ => ?_
  simp only [symPowerMatrix, Matrix.diag_apply, Matrix.of_apply, h, map_zero, zero_mul, add_zero, ← C_pow, coeff_C_mul,
    coeff_top]

theorem tr_conj (k : ℕ) (b d : SU2) : (symPowerMatrix k (b * d * b⁻¹).val).trace = (symPowerMatrix k d.val).trace := by
  have e : ∀ u v : SU2, (symPowerMatrix k (u * v).val).trace = (symPowerMatrix k (v * u).val).trace := fun u v => by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, symPowerMatrix_mul₂, symPowerMatrix_mul₂, Matrix.trace_mul_comm]
  rw [e, ← mul_assoc, inv_mul_cancel, one_mul]
theorem tr_diag (k : ℕ) (c : SU2) (t : ℂ) (h : Diag c t) (ht : ‖t‖ = 1) :
    (symPowerMatrix k c.val).trace = ∑ i ∈ range (k + 1), t ^ ((k : ℤ) - 2 * i) := by
  have h0 : t ≠ 0 := fun e => by simp [e] at ht
  have h' : c.val = !![t, 0; 0, conj t] := h
  rw [h', tr_tri _ _ rfl]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  show t ^ (k - i) * conj t ^ i = _
  rw [← Complex.inv_eq_conj ht, show (k : ℤ) - 2 * i = ((k - i : ℕ) : ℤ) + -(i : ℤ) by omega, zpow_add₀ h0, zpow_natCast, zpow_neg, zpow_natCast, inv_pow]

end LocalLanglandsTheory.CircleWeights₂
