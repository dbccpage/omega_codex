import Gln.Reciprocity.FontaineMazur.Fibres.Curve.Divisors

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Local.Core

open Weil FontaineMazurTheory.Fibres

theorem exists_wide_bounded : ∃ B : ℝ, ∃ c > (0 : ℝ), ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ N, NearlyNull θ (θ ^ 30) N ∧
    (∀ u, N u ≠ 0 → θ ^ 20 ≤ exp (u - 1)) ∧ (∀ u, |u| ≤ 1 → c ≤ N u) ∧ (∀ u, |N u| ≤ B) ∧
    ∫ u, |deriv N u| ≤ B := by
  have null := isNullDivisor_bell
  obtain ⟨A, posA, hA⟩ := null.isNull.exists_abs_zeroTerm_cutoff_le null.smooth
  obtain ⟨B, posB, hB⟩ := null.isNull.exists_Q_cutoff_le null.smooth
  obtain ⟨M, posM, hM⟩ := null.smooth.exists_abs_le_envelope
  obtain ⟨C, posC, hC⟩ := exists_one_le_bell 1
  have sup (u) : bell u ≤ M := (le_abs_self _).trans ((hM u).trans
    (mul_le_of_le_one_right posM.le (exp_le_one_iff.2 (by linarith [neg_abs_le u, abs_nonneg u]))))
  have lim : Tendsto (fun θ : ℝ => -17 * log θ) (𝓝[>] 0) atTop :=
    tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (by norm_num)
  have inv := null.regular.converges_cutoff.tendsto_deg.inv₀ (by simp)
  rw [deg_bell, inv_one] at inv
  obtain ⟨D, posD, hD⟩ := null.smooth.exists_cutoff_le_bell 1
  refine ⟨2 * M + 2 * D, 1 / 2 * (1 / C), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, lim.eventually_ge_atTop 17,
    (tendsto_nat_ceil_atTop.comp lim).eventually (inv.eventually (Icc_mem_nhds one_half_lt_one one_lt_two)),
    eventually_mul_pow_le_one (2 * M) 1, eventually_mul_pow_le_one (4 * A ^ 2) 3, eventually_mul_pow_le_one (4 * B) 4]
    with θ (pos : 0 < θ) large ha h₁ h₂ h₃
  have le := Nat.le_ceil (-17 * log θ)
  have lt := Nat.ceil_lt_add_one (a := -17 * log θ) (by linarith)
  rw [Function.comp_apply] at ha
  generalize ⌈-17 * log θ⌉₊ = n at *
  have power (k : ℕ) : θ ^ k = exp (k * log θ) := by rw [exp_nat_mul, exp_log pos]
  have small : exp (-n) ≤ θ ^ 17 := by rw [power]; gcongr; push_cast; linarith
  have small' : exp (-2 * n) ≤ θ ^ 34 := by rw [power, exp_le_exp]; push_cast; linarith
  set a := (deg (cutoff n bell))⁻¹
  obtain ⟨half, two⟩ := ha
  have a0 : 0 < a := by linarith
  refine ⟨a • cutoff n bell, ⟨pos, (null.smooth.isTest_cutoff n).smul a, smul_nonneg a0.le (cutoff_nonneg null.nonneg n),
    ?_, fun u => ?_, fun u => ?_, ?_⟩, fun u ne => ?_, fun u hu => ?_, fun u => ?_, ?_⟩
  · rw [deg_smul]; exact inv_mul_cancel₀ (inv_pos.1 a0).ne'
  · grw [Pi.smul_apply, smul_eq_mul, (cutoff_le null.nonneg n u).trans (sup u), two]; linarith
  · calc _ ≤ 2 * A * θ ^ 17 * exp (u / 2) := by
          grw [zeroTerm_smul, (le_abs_self _).trans (hA n u), two, sub_eq_add_neg, exp_add, small]
          exact le_of_eq (by ring)
      _ ≤ θ * exp u + 4 * A ^ 2 * θ ^ 3 * θ ^ 30 := (mul_exp_half_le pos _ u).trans_eq (by field_simp; ring)
      _ ≤ _ := by grw [h₂, one_mul]
  · calc _ ≤ 4 * B * θ ^ 4 * θ ^ 30 := by grw [Q_smul, hB, small', two]; exact le_of_eq (by ring)
      _ ≤ _ := by grw [h₃, one_mul]
  · have := lt_of_not_ge (mt cutoff_of_le_abs (right_ne_zero_of_mul ne))
    rw [power, exp_le_exp]; push_cast; linarith [neg_abs_le u]
  · rw [Pi.smul_apply, smul_eq_mul, cutoff_of_abs_le (by linarith)]
    gcongr
    exact (div_le_iff₀' posC).2 (hC u hu)
  · grw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos a0, abs_cutoff_le, abs_of_pos (bell_pos u), sup, two]; linarith
  · refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (null.regular.integrable.const_mul (2 * D))
      (.of_forall fun u => ?_)).trans ?_
    · have := hD n 1 le_rfl u
      rw [iteratedDeriv_one] at this
      change |deriv (fun u => a * cutoff n bell u) u| ≤ 2 * D * bell u
      grw [deriv_const_mul_field, abs_mul, abs_of_pos a0, two, this, mul_assoc]
    · rw [integral_const_mul, ← deg, deg_bell]; linarith

theorem exists_zeroTerm_plateau_le : ∃ A > 0, ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ u,
    zeroTerm (plateau θ (-θ) b) u ≤ A / θ ^ 2 * exp (u / 2) := by
  obtain ⟨A, posA, hA⟩ := exists_abs_zeroTerm_le
  obtain ⟨B, posB, hB⟩ := exists_abs_iteratedDeriv_plateau_le 2
  refine ⟨12 * exp 1 * A * B, by positivity, fun θ ⟨pos, le⟩ b ⟨b0, b1⟩ u => ?_⟩
  have bound (k) (hk : k ≤ 2) (v) : |iteratedDeriv k (plateau θ (-θ) b) v| ≤ B / θ ^ 2 :=
    (hB k hk θ pos _ _ v).trans (div_le_div_of_nonneg_left posB.le (by positivity) (pow_le_pow_of_le_one pos.le le hk))
  have zero (v : ℝ) (hv : 2 < |v|) : plateau θ (-θ) b =ᶠ[𝓝 v] 0 :=
    ((continuous_abs.tendsto v).eventually_const_le hv).mono fun w hw => (le_abs.1 hw).elim
      (fun _ => plateau_of_ge pos (by linarith) (by linarith)) fun _ => plateau_of_le pos (by linarith) (by linarith)
  have test := isTest_plateau pos (-θ) b
  generalize plateau θ (-θ) b = D at *
  have : ∫ v, exp (v / 2) * (|D v| + |deriv D v| + |deriv (deriv D) v|) ≤
      ∫ v, (Icc (-2 : ℝ) 2).indicator (fun _ => exp 1 * (B / θ ^ 2 + B / θ ^ 2 + B / θ ^ 2)) v := by
    refine integral_mono test.isSmooth.integrable_derivs ((integrable_indicator_iff measurableSet_Icc).2
      continuous_const.integrableOn_Icc) fun v => ?_
    by_cases hv : v ∈ Icc (-2 : ℝ) 2
    · rw [indicator_of_mem hv]
      dsimp only
      gcongr
      · linarith [hv.2]
      · simpa using bound 0 (by simp) v
      · simpa using bound 1 (by simp) v
      · simpa [iteratedDeriv_succ] using bound 2 le_rfl v
    · have e := zero v (lt_of_not_ge fun h => hv (abs_le.1 h))
      simp [indicator_of_notMem hv, e.eq_of_nhds, e.deriv_eq, e.deriv.deriv_eq]
  refine (le_abs_self _).trans ((hA D test.isSmooth u).trans ?_)
  grw [this, integral_indicator_const _ measurableSet_Icc]
  exact le_of_eq (by norm_num; ring)

theorem eventually_exists_plateau : ∀ᶠ W : ℝ in atTop, ∀ b ∈ Icc (0 : ℝ) 1, ∃ N, NearlyNull (W ^ 20)⁻¹ (W ^ 28) N ∧
    (∀ u, N u ≠ 0 → u ∈ Icc (-W⁻¹) (b + W⁻¹)) ∧ ∀ u ∈ Icc 0 b, 2⁻¹ ≤ N u := by
  obtain ⟨A, posA, hA⟩ := exists_zeroTerm_plateau_le
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop A] with W three large b ⟨b0, b1⟩
  have W1 : 1 ≤ W := by linarith
  have pos : 0 < W⁻¹ := by positivity
  have le1 := inv_le_one_of_one_le₀ W1
  have ab : -W⁻¹ ≤ b := by linarith
  have inv : (b + W⁻¹)⁻¹ ≤ W := inv_le_of_inv_le₀ (by positivity) (by linarith)
  set N := (b + W⁻¹)⁻¹ • plateau W⁻¹ (-W⁻¹) b with hN
  have test : IsTest N := (isTest_plateau pos _ _).smul _
  have nonneg : 0 ≤ N := smul_nonneg (by positivity) (plateau_nonneg pos ab)
  have one : deg N = 1 := by rw [deg_smul, deg_plateau pos ab, sub_neg_eq_add, inv_mul_cancel₀ (by positivity)]
  have supp (u) (h : N u ≠ 0) : u ∈ Icc (-W⁻¹) (b + W⁻¹) :=
    ⟨le_of_not_ge (mt (plateau_of_le pos ab) (right_ne_zero_of_mul h)),
      le_of_not_ge (mt (plateau_of_ge pos ab) (right_ne_zero_of_mul h))⟩
  have le (u) : zeroTerm N u ≤ W ^ 4 * exp (u / 2) := by
    grw [zeroTerm_smul, hA _ ⟨pos, le1⟩ b ⟨b0, b1⟩, inv, large]; exact le_of_eq (by field_simp)
  refine ⟨N, ⟨by positivity, test, nonneg, one, fun u => ?_, fun u => ?_, ?_⟩, supp, fun u hu => ?_⟩
  · grw [inv_mul_le_one₀ (by positivity), hN, Pi.smul_apply, smul_eq_mul, plateau_le_one, inv, mul_one]
    exact le_self_pow₀ W1 (by simp)
  · grw [le, mul_exp_half_le (θ := (W ^ 20)⁻¹) (by positivity)]; exact le_of_eq (by field_simp)
  · have : 2 * Q N ≤ W ^ 4 * exp 1 * deg N := by
      rw [← polar_self, ← integral_zeroTerm_mul test.isSmooth test.regular, deg, ← integral_const_mul]
      refine integral_mono (integrable_zeroTerm_mul test.isSmooth test.regular) (test.integrable.const_mul _) fun u => ?_
      by_cases e : N u = 0
      · simp [e]
      · exact mul_le_mul_of_nonneg_right ((le u).trans (by gcongr; linarith [(supp u e).2])) (nonneg u)
    grw [one, exp_one_lt_three.le.trans three] at this
    linarith [Q_nonneg N, pow_le_pow_right₀ W1 (show 5 ≤ 28 by simp)]
  · rw [hN, Pi.smul_apply, plateau_eq_one pos (by simpa using hu.1) hu.2, smul_eq_mul, mul_one]
    gcongr; linarith

theorem eventually_nearlyNull {N : ℝ → ℝ} (test : IsTest N) (nonneg : 0 ≤ N) (one : deg N = 1) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ e, NearlyNull θ e N := by
  obtain ⟨B, hB⟩ := test.contDiff.continuous.bounded_above_of_compact_support test.hasCompactSupport
  filter_upwards [self_mem_nhdsWithin, eventually_mul_pow_le_one B 1] with θ (pos : 0 < θ) small
  refine ⟨max ((∫ t, ‖hat N t‖ ∂zeros) ^ 2 / θ) (Q N), pos, test, nonneg, one, fun u => ?_, fun u => ?_, le_max_right ..⟩
  · grw [le_of_abs_le (hB u)]; linarith
  · grw [le_of_abs_le (test.isSmooth.abs_zeroTerm_le_integral u), mul_comm, mul_exp_half_le pos, ← le_max_left]

theorem tendsto_inv_pow : Tendsto (fun W : ℝ => (W ^ 20)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop (by simp))

end FontaineMazurTheory.Local.Core
