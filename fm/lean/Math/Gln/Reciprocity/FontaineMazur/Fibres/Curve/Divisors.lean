import Gln.Reciprocity.FontaineMazur.Fibres.Curve.BaseDivisorCells
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.PositiveNullDivisor
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Cutoff

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Fibres

open Weil

theorem mul_exp_half_le {θ : ℝ} (pos : 0 < θ) (A u : ℝ) : A * exp (u / 2) ≤ θ * exp u + A ^ 2 / θ := by
  have : exp u = exp (u / 2) * exp (u / 2) := by rw [← exp_add, add_halves]
  rw [this, ← sub_le_iff_le_add', le_div_iff₀ pos]
  nlinarith [sq_nonneg (θ * exp (u / 2) - A / 2), sq_nonneg A]

theorem eventually_mul_pow_le_one (A : ℝ) (k : ℕ) (ne : k ≠ 0 := by decide) : ∀ᶠ θ : ℝ in 𝓝[>] 0, A * θ ^ k ≤ 1 :=
  nhdsWithin_le_nhds (((by fun_prop : Continuous fun θ : ℝ => A * θ ^ k).tendsto 0).eventually_le_const (by simp [ne]))

theorem narrow_eq_zero {θ u : ℝ} (pos : 0 < θ) (h : θ ≤ |u|) : plateau θ (-θ) 0 u = 0 := by
  obtain h | h := le_abs'.1 h
  · exact plateau_of_le pos (by linarith) h
  · exact plateau_of_ge pos (by linarith) (by linarith)

theorem exists_zeroTerm_narrow_le :
    ∃ A > 0, ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ u, zeroTerm (plateau θ (-θ) 0) u ≤ A / θ ^ 2 * exp (u / 2) := by
  obtain ⟨A, posA, hA⟩ := exists_abs_zeroTerm_le
  obtain ⟨B, posB, hB⟩ := exists_abs_iteratedDeriv_plateau_le 2
  refine ⟨6 * exp 1 * A * B, by positivity, fun θ ⟨pos, le⟩ u => ?_⟩
  have bound (k) (hk : k ≤ 2) (v) : |iteratedDeriv k (plateau θ (-θ) 0) v| ≤ B / θ ^ 2 :=
    (hB k hk θ pos _ _ v).trans (div_le_div_of_nonneg_left posB.le (by positivity) (pow_le_pow_of_le_one pos.le le hk))
  have zero (v : ℝ) (hv : 1 < |v|) : plateau θ (-θ) 0 =ᶠ[𝓝 v] 0 :=
    ((continuous_abs.tendsto v).eventually_const_le hv).mono fun w hw => narrow_eq_zero pos (le.trans hw)
  have test := isTest_plateau pos (-θ) 0
  generalize plateau θ (-θ) 0 = D at *
  have : ∫ v, exp (v / 2) * (|D v| + |deriv D v| + |deriv (deriv D) v|) ≤
      ∫ v, (Icc (-1 : ℝ) 1).indicator (fun _ => exp 1 * (B / θ ^ 2 + B / θ ^ 2 + B / θ ^ 2)) v := by
    refine integral_mono test.isSmooth.integrable_derivs ((integrable_indicator_iff measurableSet_Icc).2
      continuous_const.integrableOn_Icc) fun v => ?_
    by_cases hv : v ∈ Icc (-1 : ℝ) 1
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

theorem eventually_exists_narrow :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ N, NearlyNull θ (1 / θ ^ 8) N ∧ ∀ u, N u ≠ 0 → |u| ≤ θ := by
  obtain ⟨A, posA, hA⟩ := exists_zeroTerm_narrow_le
  filter_upwards [Ioc_mem_nhdsGT one_pos, eventually_mul_pow_le_one (A ^ 2) 1, eventually_mul_pow_le_one (A * exp 1) 5]
    with θ hθ h₁ h₂
  have pos := hθ.1
  set N := θ⁻¹ • plateau θ (-θ) 0 with hN
  have test : IsTest N := (isTest_plateau pos _ _).smul _
  have nonneg : 0 ≤ N := smul_nonneg (by positivity) (plateau_nonneg pos (by linarith))
  have one : deg N = 1 := by rw [deg_smul, deg_plateau pos (by linarith)]; simp [pos.ne']
  have supp (u) (h : N u ≠ 0) : |u| ≤ θ := le_of_not_ge (mt (narrow_eq_zero pos) (right_ne_zero_of_mul h))
  have le (u) : zeroTerm N u ≤ A / θ ^ 3 * exp (u / 2) := by
    grw [zeroTerm_smul, hA θ hθ]; exact le_of_eq (by field_simp)
  refine ⟨N, ⟨pos, test, nonneg, one, fun u => by simpa [hN, pos.ne'] using plateau_le_one .., fun u => ?_, ?_⟩, supp⟩
  · grw [le, mul_exp_half_le pos, ← h₁]; exact le_of_eq (by field_simp)
  · have : 2 * Q N ≤ A / θ ^ 3 * exp 1 * deg N := by
      rw [← polar_self, ← integral_zeroTerm_mul test.isSmooth test.regular, deg, ← integral_const_mul]
      refine integral_mono (integrable_zeroTerm_mul test.isSmooth test.regular) (test.integrable.const_mul _) fun u => ?_
      by_cases e : N u = 0
      · simp [e]
      · exact mul_le_mul_of_nonneg_right ((le u).trans (by gcongr; linarith [(abs_le.1 (supp u e)).2, hθ.2])) (nonneg u)
    calc Q N ≤ A / θ ^ 3 * exp 1 := by rw [one] at this; linarith [Q_nonneg N]
      _ = A * exp 1 * θ ^ 5 / θ ^ 8 := by field_simp
      _ ≤ _ := by gcongr

theorem exists_wide : ∃ c > (0 : ℝ), ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ N, NearlyNull θ (θ ^ 30) N ∧
    (∀ u, N u ≠ 0 → θ ^ 20 ≤ exp (u - 1)) ∧ ∀ u, |u| ≤ 1 → c ≤ N u := by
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
  refine ⟨1 / 2 * (1 / C), by positivity, ?_⟩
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
    ?_, fun u => ?_, fun u => ?_, ?_⟩, fun u ne => ?_, fun u hu => ?_⟩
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

end FontaineMazurTheory.Fibres
