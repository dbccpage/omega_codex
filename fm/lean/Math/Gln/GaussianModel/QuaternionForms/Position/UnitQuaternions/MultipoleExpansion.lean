import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.NewtonPotential
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Casimir

noncomputable section
namespace QuaternionForms
open MeasureTheory Quaternion Set Filter Topology Function Spin
open GaussianFoundations.Lie.S3 (I J)
open scoped ENNReal
variable {H : Subgroup S3} [cH : IsClosed (H : Set S3)] {g h p q : S3} {r : ℝ}

variable (H) in
def spinCoeff (n : ℕ) (q : S3) : ℝ := ∫ h, spinChar n (q * h) ∂haarOn H

theorem Spin.integral_re_eq_zero {f : S3 → S3} (c : Continuous f) (m : h ∈ H) (ne : g ≠ 1) (e : ∀ k ∈ H, f (k * h) = f k * g) :
    ∫ k, (f k).1.re ∂haarOn H = 0 := by
  let r : ℍ →L[ℝ] ℝ := ⟨⟨⟨(·.re), fun _ _ => rfl⟩, fun _ _ => rfl⟩, continuous_re⟩
  have i := integrable_haarOn (H := H) c.subtype_val
  have := integral_haarOn_mul_right m fun k => (f k).1
  rw [integral_congr_ae (g := fun k => (f k).1 * g.1) ((ae_haarOn H).mono fun k m => congrArg Subtype.val (e k m)), integral_mul_const_of_integrable i] at this
  exact (r.integral_comp_comm i).trans (congrArg r (eq_zero_of_mul_eq_self_right (fun e => ne (Subtype.ext e)) this))

@[simp] theorem spinCoeff_zero (q : S3) : spinCoeff H 0 q = 1 := by simp [spinCoeff]

theorem spinCoeff_one (ne : H ≠ ⊥) (q : S3) : spinCoeff H 1 q = 0 := by
  obtain ⟨h, m, n⟩ := H.bot_or_exists_ne_one.resolve_left ne
  simp only [spinCoeff, spinChar_one, integral_const_mul, integral_re_eq_zero (continuous_const_mul q) m n fun _ _ => (mul_assoc ..).symm, mul_zero]

@[simp] theorem spinCoeff_bot (n : ℕ) (q : S3) : spinCoeff ⊥ n q = spinChar n q := by simp [spinCoeff]
theorem spinCoeff_top (n : ℕ) (q : S3) : spinCoeff ⊤ n q = if n = 0 then 1 else 0 := (integral_mul_left_eq_self _ q).trans (integral_spinChar n)

theorem spinCoeff_center (n : ℕ) (q : S3) : spinCoeff (.center S3) n q = if 2 ∣ n then spinChar n q else 0 := by
  rw [spinCoeff, haarOn_center, integral_smul_measure, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [spinChar_neg, neg_one_pow_eq_ite, even_iff_two_dvd]; split_ifs <;> ring

theorem spinCoeff_circle (n : ℕ) : spinCoeff circle n 1 = if 2 ∣ n then 1 else 0 := by
  have z (n : ℕ) : ∫ h, (h ^ (n + 1)).1.re ∂haarOn circle = 0 := by
    refine integral_re_eq_zero (g := ofCircle (.exp Real.pi)) (continuous_pow _) ⟨.exp (Real.pi / (n + 1)), rfl⟩
      ((map_ne_one_iff _ ofCircle_injective).2 Circle.exp_pi_ne_one) ?_
    rintro _ ⟨z, rfl⟩
    simp only [← map_mul, ← map_pow, mul_pow, ← Circle.exp_natCast_mul]; congr 3; push_cast; field_simp
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [spinCoeff, integral_const_mul] using z 0
  | more n a _ =>
    simp only [spinCoeff, one_mul, spinChar_add_two'] at a ⊢
    rw [integral_add integrable_haarOn ((integrable_haarOn (GaussianFoundations.Lie.S3.re_cont (continuous_pow _))).const_mul _), integral_const_mul, z, a]; simp

theorem spinCoeff_pin (n : ℕ) : spinCoeff pin n 1 = if 4 ∣ n then 1 else 0 := by
  have := spinCoeff_circle n
  simp only [spinCoeff, one_mul] at this ⊢
  rw [integral_haarOn_pin (continuous_spinChar n), this,
    integral_congr_ae ((ae_haarOn circle).mono fun q m => spinChar_of_re_eq_zero (q := J * q) (by simp [mem_circle.1 m]) n)]
  simp [neg_one_pow_eq_ite]; grind

theorem spinCoeff_mul_mem (m : h ∈ H) (n : ℕ) (q : S3) : spinCoeff H n (q * h) = spinCoeff H n q := by
  simpa only [spinCoeff, mul_assoc] using integral_haarOn_mul_left m fun h => spinChar n (q * h)

@[simp] theorem spinCoeff_inv (n : ℕ) (q : S3) : spinCoeff H n q⁻¹ = spinCoeff H n q := by
  rw [spinCoeff, ← integral_inv_eq_self]; simp only [← mul_inv_rev, spinChar_inv, spinChar_mul_comm n _ q, spinCoeff]

theorem spinCoeff_conjBy (g : S3) (n : ℕ) (q : S3) : spinCoeff (conjBy g H) n q = spinCoeff H n (g⁻¹ * q * g) := by
  simp only [spinCoeff, integral_haarOn_conjBy, mul_assoc, spinChar_mul_comm n g⁻¹]

theorem abs_spinCoeff_le (n : ℕ) (q : S3) : |spinCoeff H n q| ≤ n + 1 :=
  (norm_integral_le_of_norm_le_const (μ := haarOn H) (f := fun h => spinChar n (q * h)) (ae_of_all _ fun _ => abs_spinChar_le ..)).trans (by simp)

@[fun_prop] theorem continuous_spinCoeff (n : ℕ) : Continuous (spinCoeff H n) :=
  continuous_of_dominated (by fun_prop) (fun q => ae_of_all _ fun h => abs_spinChar_le n (q * h)) integrable_haarOn (ae_of_all _ (by fun_prop))

variable (H) in
theorem hasSum_newton (l : |r| < 1) (q : S3) : HasSum (fun n => r ^ n * spinCoeff H n q) (newton H 1 (r • q.1)).toReal := by
  simpa [toReal_newton (newton_one_ne_top l q), spinCoeff] using hasSum_integral (H := H) continuous_one l q

theorem Spin.newton_of_hasSum (l : |r| < 1) {S} (h : HasSum (fun n => r ^ n * spinCoeff H n q) S) : newton H 1 (r • q.1) = .ofReal S := by
  rw [h.unique (hasSum_newton H l q), ENNReal.ofReal_toReal (newton_one_ne_top l q)]

theorem Spin.newton_of_dvd (l : |r| < 1) {d : ℕ} (ne : d ≠ 0) (h : ∀ n, spinCoeff H n 1 = if d ∣ n then 1 else 0) :
    newton H 1 (r • 1) = .ofReal (1 - r ^ d)⁻¹ := by
  refine newton_of_hasSum (q := 1) l (((mul_right_injective₀ ne).hasSum_iff fun n k => ?_).1 ?_)
  · rw [h, ite_eq_right fun ⟨m, e⟩ => k ⟨m, e.symm⟩, mul_zero]
  · simpa [comp_def, h, pow_mul] using hasSum_geometric_of_abs_lt_one (r := r ^ d) (by simpa using pow_lt_one₀ (abs_nonneg r) l ne)

theorem newton_circle_one (l : |r| < 1) : newton circle 1 (r • 1) = .ofReal (1 - r ^ 2)⁻¹ := newton_of_dvd l (by simp) spinCoeff_circle

theorem newton_pin_one (l : |r| < 1) : newton pin 1 (r • 1) = .ofReal (1 - r ^ 4)⁻¹ := newton_of_dvd l (by simp) spinCoeff_pin

theorem Spin.remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℕ → E} {S : E} {C : ℝ} (z : 0 ≤ r) (l : r < 1)
    (b : ∀ n, ‖a n‖ ≤ C * (n + 1)) (h : HasSum (fun n => r ^ n • a n) S) (N : ℕ) :
    ‖S - ∑ n ∈ .range N, r ^ n • a n‖ ≤ C * (N + 1) * r ^ N / (1 - r) ^ 2 := by
  refine ((hasSum_nat_add_iff' N).2 h).norm_le_of_bounded ((hasSum_bound z l).mul_left _) fun n => ?_
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (b 0)
  grw [norm_smul, b, norm_pow, Real.norm_of_nonneg z, pow_add, Nat.cast_add]
  linarith [show 0 ≤ C * r ^ n * r ^ N * n * N by positivity]

variable (H) in
theorem newton_remainder (z : 0 ≤ r) (l : r < 1) (q : S3) (N : ℕ) :
    |(newton H 1 (r • q.1)).toReal - ∑ n ∈ .range N, r ^ n * spinCoeff H n q| ≤ (N + 1) * r ^ N / (1 - r) ^ 2 := by
  simpa using remainder (a := (spinCoeff H · q)) (C := 1) z l (by simp [abs_spinCoeff_le]) (hasSum_newton H (by rwa [abs_of_nonneg z]) q) N

theorem newton_sub_one_le (ne : H ≠ ⊥) (z : 0 ≤ r) (l : r < 1) (q : S3) : |(newton H 1 (r • q.1)).toReal - 1| ≤ 3 * r ^ 2 / (1 - r) ^ 2 := by
  simpa [Finset.sum_range_succ, spinCoeff_one ne, two_add_one_eq_three] using newton_remainder H z l q 2

theorem Spin.integral_swap {f : S3 → S3 → ℝ} (c : Continuous ↿f) : ∫ q, ∫ h, f q h ∂haarOn H ∂haarOn ⊤ = ∫ h, ∫ q, f q h ∂haarOn ⊤ ∂haarOn H :=
  integral_integral_swap_of_hasCompactSupport c (.of_compactSpace _)

theorem Spin.integral_mean {f : S3 → ℝ} {n : ℕ} {t : ℝ} (c : Continuous f) (e : ∀ p, ∫ q, spinChar n (p * q) * f q ∂haarOn ⊤ = t * spinChar n p) (p : S3) :
    ∫ q, spinChar n (p * q) * ∫ h, f (q * h) ∂haarOn H ∂haarOn ⊤ = t * spinCoeff H n p := by
  simp only [spinCoeff, ← integral_const_mul]
  rw [integral_swap ((((continuous_spinChar n).comp (continuous_const_mul p)).comp continuous_fst).mul (c.comp continuous_mul)), ← integral_inv_eq_self]
  congr 1; ext h
  rw [← integral_mul_right_eq_self _ h, spinChar_mul_comm, ← e]
  simp only [← mul_assoc, mul_inv_cancel_right, spinChar_mul_comm n _ h]

theorem spinCoeff_nonneg (n : ℕ) : 0 ≤ spinCoeff H n 1 := by
  have e := integral_mean (H := H) (n := n) (t := (n + 1)⁻¹) (continuous_spinChar n) (by simp [integral_spinChar_conv, div_eq_inv_mul])
  have : 0 ≤ ∫ q, ∫ h, spinChar n (q * h) * spinCoeff H n q ∂haarOn H ∂haarOn ⊤ :=
    integral_nonneg fun q => (mul_self_nonneg (spinCoeff H n q)).trans (integral_mul_const ..).ge
  rw [integral_swap (((continuous_spinChar n).comp continuous_mul).mul ((continuous_spinCoeff n).comp continuous_fst)),
    integral_congr_ae (g := fun _ => (n + 1 : ℝ)⁻¹ * spinCoeff H n 1) ((ae_haarOn H).mono fun h m => ?_)] at this
  · simpa [Nat.cast_add_one_pos] using this
  · simp only [spinChar_mul_comm n _ h]; rw [← spinCoeff_mul_mem m n 1, one_mul]; exact e h

end QuaternionForms
