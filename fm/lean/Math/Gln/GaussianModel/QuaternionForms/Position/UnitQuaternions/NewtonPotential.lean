import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Haar

noncomputable section
namespace QuaternionForms
open MeasureTheory Quaternion Set Filter Topology Function Spin
open Subgroup (normalizer)
open scoped ENNReal
variable {H K : Subgroup S3} [cH : IsClosed (H : Set S3)] [IsClosed (K : Set S3)] {g h p q : S3} {a b : ℍ} {r s t : ℝ}

theorem Spin.enorm_sq (a : ℍ) : ‖a‖ₑ ^ 2 = .ofReal (‖a‖ ^ 2) := by simp
theorem Spin.inv_enorm_sq (ne : a ≠ 0) : (‖a‖ₑ ^ 2)⁻¹ = .ofReal (‖a‖ ^ 2)⁻¹ := by rw [enorm_sq, ENNReal.ofReal_inv_of_pos (by positivity)]
theorem Spin.enorm_coe (q : S3) : ‖q.1‖ₑ = 1 := by simp [← ofReal_norm]

section
variable (H a b)

theorem newton_comm : newton H a b = newton H b a := by
  rw [newton, ← lintegral_inv_eq_self]
  refine lintegral_congr fun h => ?_
  rw [enorm_sub_rev, ← mul_one ‖_‖ₑ, ← enorm_coe h, ← enorm_mul]; simp [sub_mul, ne_zero_of_mem_unit_sphere h, -enorm_mul]

omit cH in
theorem newton_mul_left (c : ℍ) (ne : c ≠ 0) : newton H (c * a) (c * b) = (‖c‖ₑ ^ 2)⁻¹ * newton H a b := by
  rw [newton, newton, ← lintegral_const_mul' _ _ (by simpa)]
  exact lintegral_congr fun h => by rw [mul_assoc, ← mul_sub, enorm_mul, mul_pow, ENNReal.mul_inv (by simp) (by simp)]

omit cH in
theorem newton_smul (ne : r ≠ 0) : newton H (r • a) (r • b) = .ofReal (r ^ 2)⁻¹ * newton H a b := by
  have := newton_mul_left H a b (r • 1) (by simpa)
  rw [inv_enorm_sq (by simpa)] at this; simpa [norm_smul] using this

omit cH in
@[simp] theorem newton_rotate (g : S3) : newton H (g.1 * a) (g.1 * b) = newton H a b := by
  simp [newton_mul_left, ne_zero_of_mem_unit_sphere g, enorm_coe]

theorem newton_conjBy (g : S3) : newton (conjBy g H) a b = newton H (a * g.1) (b * g.1) := by
  rw [newton, lintegral_haarOn_conjBy]
  refine lintegral_congr fun h => ?_
  rw [← mul_one ‖_‖ₑ, ← enorm_coe g, ← enorm_mul]; simp [sub_mul, mul_assoc, ne_zero_of_mem_unit_sphere g, -enorm_mul]

@[simp] theorem newton_zero_right : newton H a 0 = (‖a‖ₑ ^ 2)⁻¹ := by simp [newton]
@[simp] theorem newton_zero_left : newton H 0 b = (‖b‖ₑ ^ 2)⁻¹ := by rw [newton_comm, newton_zero_right]

theorem le_newton : .ofReal ((‖a‖ + ‖b‖) ^ 2)⁻¹ ≤ newton H a b := by
  refine (lintegral_const_on (K := H) fun _ _ => rfl).ge.trans (lintegral_mono fun h => ENNReal.ofReal_inv_le.trans ?_)
  rw [enorm_sq]; gcongr; simpa using norm_sub_le a (b * h.1)

theorem newton_pos : 0 < newton H a b := by
  obtain rfl | n := eq_or_ne b 0; · simp
  exact (ENNReal.ofReal_pos.2 (by positivity)).trans_le (le_newton H a b)

end

theorem newton_le (ne : ‖a‖ ≠ ‖b‖) : newton H a b ≤ .ofReal ((‖a‖ - ‖b‖) ^ 2)⁻¹ := by
  refine (lintegral_mono fun h => ?_).trans (lintegral_const_on (K := H) fun _ _ => rfl).le
  rw [enorm_sq, ENNReal.ofReal_inv_of_pos (sq_pos_iff.2 (sub_ne_zero.2 ne)), ENNReal.inv_le_inv]
  exact ENNReal.ofReal_le_ofReal (sq_le_sq.2 (by simpa using abs_norm_sub_norm_le a (b * h.1)))

theorem newton_mul_mem_right (m : h ∈ H) (a b : ℍ) : newton H a (b * h.1) = newton H a b := by
  simpa [newton, mul_assoc] using lintegral_haarOn_mul_left m fun h => (‖a - b * h.1‖ₑ ^ 2)⁻¹

theorem newton_mul_mem_left (m : h ∈ H) (a b : ℍ) : newton H (a * h.1) b = newton H a b := by rw [newton_comm, newton_mul_mem_right m, newton_comm]

theorem newton_mul_normalizer (m : g ∈ normalizer H) (a b : ℍ) : newton H (a * g.1) (b * g.1) = newton H a b := by
  rw [← newton_conjBy, conjBy_eq_self.2 m]

theorem newton_mul_inv (m : g ∈ normalizer H) (a b : ℍ) : newton H a (b * g.1⁻¹) = newton H (a * g.1) b := by
  rw [← newton_mul_normalizer m, inv_mul_cancel_right₀ (ne_zero_of_mem_unit_sphere g)]

theorem newton_lt_top (ne : ∀ h ∈ H, a ≠ b * h.1) : newton H a b < ⊤ := by
  obtain ⟨h, m, l⟩ := cH.isCompact.exists_isMaxOn ⟨1, H.one_mem⟩ (f := fun h : S3 => (‖a - b * h.1‖ₑ ^ 2)⁻¹) (Continuous.continuousOn (by fun_prop))
  exact (lintegral_mono_ae ((ae_haarOn H).mono l)).trans_lt (by simpa [pos_iff_ne_zero, sub_eq_zero] using ne h m)

theorem newton_ne_top (ne : ‖a‖ ≠ ‖b‖) : newton H a b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (newton_le ne)

omit cH in
theorem toReal_newton (ne : newton H a b ≠ ⊤) : (newton H a b).toReal = ∫ h, (‖a - b * h.1‖ ^ 2)⁻¹ ∂haarOn H := by
  rw [newton, ← integral_toReal (by fun_prop) (ae_lt_top (by fun_prop) ne)]; simp

omit cH in
theorem newton_smul_smul_le (e : ‖a‖ = ‖b‖) (s t : ℝ) : .ofReal (s * t) * newton H (s • a) (t • b) ≤ newton H a b := by
  refine (lintegral_const_mul_le _ _).trans (lintegral_mono fun h => ?_)
  rw [ENNReal.le_inv_iff_mul_le, mul_right_comm]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul, enorm_sq, enorm_sq, ← ENNReal.ofReal_mul' (sq_nonneg _), smul_mul_assoc, norm_sub_sq_real, norm_sub_sq_real]
  refine ENNReal.ofReal_le_ofReal ?_
  simp [norm_smul, mul_pow, real_inner_smul_left, real_inner_smul_right, e]; linarith [sq_nonneg ((s - t) * ‖b‖)]

@[fun_prop] theorem measurable_newton {X : Type*} [MeasurableSpace X] {a b : X → ℍ} (ma : Measurable a) (mb : Measurable b) :
    Measurable fun x => newton H (a x) (b x) :=
  Measurable.lintegral_prod_right' (f := fun x : X × S3 => (‖a x.1 - b x.1 * x.2.1‖ₑ ^ 2)⁻¹) (by fun_prop)

theorem lintegral_newton (l : H ≤ K) (a b : ℍ) : ∫⁻ k, newton H a (b * k.1) ∂haarOn K = newton K a b := by
  simpa [newton, mul_assoc] using lintegral_haarOn_of_le l (f := fun h => (‖a - b * h.1‖ₑ ^ 2)⁻¹) (by fun_prop)

omit cH in
theorem Spin.newton_polar (s t : ℝ) (p q : S3) :
    newton H (s • p.1) (t • q.1) = ∫⁻ h, (.ofReal (s ^ 2 - 2 * s * t * (p⁻¹ * q * h).1.re + t ^ 2))⁻¹ ∂haarOn H :=
  lintegral_congr fun h => by rw [enorm_sq, mul_assoc p⁻¹, ← Spin.norm_sub_sq, smul_mul_assoc]; rfl

omit cH in
theorem Spin.newton_swap (s t : ℝ) (p q : S3) : newton H (s • p.1) (t • q.1) = newton H (t • 1) (s • (p⁻¹ * q).1) := by
  refine (newton_polar s t p q).trans (.trans ?_ (newton_polar t s 1 _).symm)
  rw [inv_one, one_mul]; congr! 4; ring

omit cH in
theorem Spin.newton_one_kelvin (ne : r ≠ 0) (q : S3) : newton H 1 (r • q.1) = .ofReal (r ^ 2)⁻¹ * newton H 1 (r⁻¹ • q.1) := by
  rw [← newton_smul _ _ _ ne]; simpa [ne] using newton_swap (H := H) 1 r 1 q

theorem newton_one_inv (r : ℝ) (q : S3) : newton H 1 (r • q.1⁻¹) = newton H 1 (r • q.1) := by
  rw [newton_comm H 1 (r • q.1)]; simpa using (newton_swap (H := H) r 1 q 1).symm

theorem newton_one_ne_top (l : |r| < 1) (q : S3) : newton H 1 (r • q.1) ≠ ⊤ := newton_ne_top (by simpa [norm_smul] using l.ne')

theorem lintegral_newton_sphere (a b : ℍ) : ∫⁻ g, newton H (g.1 * a) b ∂haarOn ⊤ = newton ⊤ a b := by
  obtain ⟨r, p, rfl, -⟩ := GaussianFoundations.Lie.S3.polar a
  rw [newton_comm, ← lintegral_newton (H := H) le_top]
  simpa [newton_comm H b] using (lintegral_mul_right_eq_self (μ := haarOn ⊤) (fun g => newton H (r • g.1) b) p).trans (lintegral_mul_left_eq_self _ p).symm

theorem Spin.tendsto_newton_one (q : S3) : Tendsto (fun r : ℝ => newton H 1 (r • q.1)) (𝓝[<] 1) (𝓝 (newton H 1 q.1)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_of_le_liminf_of_limsup_le ?_ ?_)
  · exact (lintegral_congr fun h => (Continuous.tendsto' (by fun_prop) _ _ (by simp)).liminf_eq).ge.trans (lintegral_liminf_le (by fun_prop))
  · refine (limsup_le_limsup ?_).trans (ENNReal.Tendsto.const_div (a := newton H 1 q.1) (ENNReal.continuous_ofReal.tendsto 1) (by simp)).limsup_eq.le
      |>.trans (by simp)
    filter_upwards [lt_mem_nhds one_pos] with r z
    rw [ENNReal.le_div_iff_mul_le (by simp [z]) (by simp), mul_comm]; simpa using newton_smul_smul_le (H := H) (a := 1) (b := q.1) (by simp) 1 r

theorem Spin.newton_one_eq {F : ℝ → ℝ≥0∞} (c : Continuous F) (e : ∀ r, |r| < 1 → newton H 1 (r • q.1) = F r) (z : 0 ≤ r) (l : r ≤ 1) :
    newton H 1 (r • q.1) = F r := by
  obtain l | rfl := l.lt_or_eq; · exact e r (by rwa [abs_of_nonneg z])
  rw [one_smul]
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_newton_one q) c.continuousWithinAt
    (mem_of_superset (Ioo_mem_nhdsLT (neg_lt_self one_pos)) fun r m => e r (abs_lt.2 m))

end QuaternionForms
