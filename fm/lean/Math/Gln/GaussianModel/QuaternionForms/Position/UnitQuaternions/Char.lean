import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Haar

noncomputable section
namespace QuaternionForms
open MeasureTheory Quaternion Set Filter Topology Function Spin Polynomial.Chebyshev
open GaussianFoundations.Lie.S3 (sum_sq inv_eq)
variable {q : S3} {r : ℝ}

@[simp] theorem spinChar_zero (q : S3) : spinChar 0 q = 1 := by simp [spinChar]
@[simp] theorem spinChar_one (q : S3) : spinChar 1 q = 2 * q.1.re := by simp [spinChar]
theorem spinChar_add_two (n : ℕ) (q : S3) : spinChar (n + 2) q = 2 * q.1.re * spinChar (n + 1) q - spinChar n q := by simp [spinChar]

theorem Spin.re_pow (n : ℕ) (q : S3) : (q ^ (n + 2)).1.re = 2 * q.1.re * (q ^ (n + 1)).1.re - (q ^ n).1.re := by
  simp only [pow_succ]; generalize q ^ n = p; simp; linear_combination -p.1.re * sum_sq q

theorem spinChar_add_two' (n : ℕ) (q : S3) : spinChar (n + 2) q = spinChar n q + 2 * (q ^ (n + 2)).1.re := by
  induction n using Nat.twoStepInduction with
  | zero => rw [re_pow, spinChar_add_two]; simp; ring
  | one => rw [re_pow, re_pow, spinChar_add_two, spinChar_add_two]; simp; ring
  | more n a b => linear_combination spinChar_add_two (n + 2) q + 2 * q.1.re * b - a - spinChar_add_two n q - 2 * re_pow (n + 2) q

@[simp] theorem spinChar_at_one (n : ℕ) : spinChar n 1 = n + 1 := by simp [spinChar]
@[simp] theorem spinChar_inv (n : ℕ) (q : S3) : spinChar n q⁻¹ = spinChar n q := by simp [spinChar, inv_eq]
theorem spinChar_neg (n : ℕ) (q : S3) : spinChar n (-q) = (-1) ^ n * spinChar n q := by simp [spinChar]
theorem spinChar_mul_comm (n : ℕ) (p q : S3) : spinChar n (p * q) = spinChar n (q * p) := by unfold spinChar; congr 1; simp; ring

theorem spinChar_ofCircle (n : ℕ) (z : Circle) : (spinChar n (ofCircle z) : ℂ) = ∑ k ∈ .range (n + 1), (z : ℂ) ^ (n - 2 * k : ℤ) := by
  have k (n : ℕ) : (2 * (ofCircle z ^ n).1.re : ℂ) = (z : ℂ) ^ (n : ℤ) + (z : ℂ) ^ (-n : ℤ) := by
    rw [← map_pow, coe_ofCircle, re_coeComplex, Complex.re_eq_add_conj, ← Circle.coe_inv_eq_conj]; simp; ring
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [Finset.sum_range_succ] using k 1
  | more n a _ =>
    rw [spinChar_add_two', Complex.ofReal_add, a, Complex.ofReal_mul, Complex.ofReal_ofNat, k, Finset.sum_range_succ _ (n + 2),
      Finset.sum_range_succ' _ (n + 1), add_assoc]
    congr! 3 <;> omega

theorem spinChar_of_re_eq_zero (z : q.1.re = 0) (n : ℕ) : spinChar n q = if 2 ∣ n then (-1) ^ (n / 2) else 0 := by
  induction n using Nat.twoStepInduction with
  | more n a _ => by_cases h : 2 ∣ n <;> simp [spinChar_add_two, z, a, h, pow_succ]
  | _ => simp [z]

theorem abs_spinChar_le (n : ℕ) (q : S3) : |spinChar n q| ≤ n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; linarith [abs_re_le q]
  | more n a _ => grw [spinChar_add_two', abs_add_le, a, abs_mul, abs_re_le]; simp; linarith

@[fun_prop] theorem continuous_spinChar (n : ℕ) : Continuous (spinChar n) := by unfold spinChar; fun_prop

theorem Spin.hasSum_bound (z : 0 ≤ r) (l : r < 1) : HasSum (fun n : ℕ => r ^ n * (n + 1)) ((1 - r) ^ 2)⁻¹ := by
  simpa [mul_comm] using hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_of_nonneg z])

theorem hasSum_spinChar (l : |r| < 1) (q : S3) : HasSum (fun n => r ^ n * spinChar n q) (‖1 - r • q.1‖ ^ 2)⁻¹ := by
  obtain ⟨S, h⟩ : Summable fun n => r ^ n * spinChar n q :=
    (hasSum_bound (abs_nonneg r) l).summable.of_norm_bounded fun n => by grw [Real.norm_eq_abs, abs_mul, abs_pow, abs_spinChar_le]
  have := ((hasSum_nat_add_iff' 2).2 h).unique (((((hasSum_nat_add_iff' 1).2 h).mul_left (2 * r * q.1.re)).sub (h.mul_left (r ^ 2))).congr_fun
    fun n => by rw [spinChar_add_two]; ring)
  simp [Finset.sum_range_succ] at this
  rwa [norm_one_sub_sq, inv_eq_of_mul_eq_one_right (b := S) (by linarith)]

theorem Spin.hasSum_integral {H : Subgroup S3} [IsClosed (H : Set S3)] {f : S3 → ℝ} (c : Continuous f) (l : |r| < 1) (p : S3) :
    HasSum (fun n => r ^ n * ∫ q, spinChar n (p * q) * f q ∂haarOn H) (∫ q, (‖1 - r • (p * q).1‖ ^ 2)⁻¹ * f q ∂haarOn H) := by
  simp only [← integral_const_mul, ← mul_assoc]
  refine hasSum_integral_of_dominated_convergence (fun n q => |r| ^ n * (n + 1) * |f q|) (fun n => by fun_prop)
    (fun n => ae_of_all _ fun q => ?_) (ae_of_all _ fun q => (hasSum_bound (abs_nonneg r) l).summable.mul_right _) ?_
    (ae_of_all _ fun q => (hasSum_spinChar l _).mul_right _)
  · grw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_spinChar_le]
  · simp only [tsum_mul_right]; exact integrable_haarOn

end QuaternionForms
