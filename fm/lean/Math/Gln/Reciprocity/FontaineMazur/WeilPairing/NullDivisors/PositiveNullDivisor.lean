import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.TentFunction

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Weil

variable {D : ℝ → ℝ}

private theorem exists_le_conv {k : ℝ → ℝ} {c : ℝ} (cont : Continuous k) (int : Integrable k)
    (h0 : 0 ≤ k) (ne : deg k ≠ 0) (hD : ∀ u, Integrable fun v => k v * D (u - v)) (pos : 0 < c)
    (ge : ∀ u, c * envelope u ≤ D u) : ∃ c > 0, ∀ u, c * envelope u ≤ conv k D u := by
  obtain ⟨a, ha⟩ := exists_ne_zero_of_integral_ne_zero ne
  have int' : Integrable fun v => k v * envelope (-v) := int.mul_bdd (c := 1) (by fun_prop)
    (.of_forall fun v => (abs_of_pos (envelope_pos _)).trans_le (envelope_le_one _))
  refine ⟨_, mul_pos (integral_pos_of_integrable_nonneg_nonzero (by fun_prop) int'
    (fun v => mul_nonneg (h0 v) (envelope_pos _).le) (mul_ne_zero ha (envelope_pos _).ne')) pos,
    fun u => ?_⟩
  rw [mul_assoc, ← integral_mul_const]
  refine integral_mono (int'.mul_const _) (hD u) fun v => ?_
  have : 0 ≤ k v := h0 v
  dsimp only
  grw [← ge, sub_eq_add_neg, ← envelope_mul_envelope_le]
  exact le_of_eq (by ring)

theorem exists_nullDivisor_ge_envelope :
    ∃ N, IsNullDivisor N ∧ ∃ c > 0, ∀ u, c * envelope u ≤ N u := by
  have env (u) : |envelope u| ≤ 1 * envelope u := by simp [abs_of_pos (envelope_pos u)]
  have ratio : Integrable fun v => |tent v| / envelope v := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Iic (log 2)) ?_
      fun v hv => by simp [tent_eq_zero (le_of_not_ge hv)]
    refine ((integrableOn_exp_mul_Iic one_half_pos _).mul_const (exp (2 * log 2))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Iic fun v hv => ?_)
    have := log_pos one_lt_two
    grw [envelope, norm_of_nonneg (by positivity), abs_tent, tent_le_exp, ← exp_sub, ← exp_add,
      exp_le_exp]
    grind
  have le := abs_conv_le_envelope ratio env
  have int : Integrable (conv tent envelope) :=
    regular_tent.integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) integrable_envelope
  have line {D : ℝ → ℝ} {C : ℝ} (hD : Integrable D) (le : ∀ u, |D u| ≤ C * envelope u) (t : ℝ) :
      Integrable fun u : ℝ => D u * Complex.exp ((1 / 2 + t * Complex.I) * u) := by
    refine ((integrable_exp_mul_envelope (σ := 2⁻¹) (by norm_num)).const_mul C).mono'
      (hD.ofReal.1.mul (by fun_prop)) (.of_forall fun u => ?_)
    simp [Complex.norm_exp]
    nlinarith [le u, exp_pos (2⁻¹ * u)]
  obtain ⟨k, hk, k0, one, -⟩ := exists_test_deg_eq_one (zero_lt_one' ℝ)
  have smooth := hk.isSmooth_conv_of_le int.locallyIntegrable le
  obtain ⟨c, pos, ge⟩ := exists_le_conv continuous_tent regular_tent.integrable tent_nonneg
    (by rw [deg_tent_eq_log_two]; positivity) (fun u => (integrable_envelope.comp_sub_left u).bdd_mul
      (by fun_prop) (.of_forall fun v => (abs_tent v).trans_le (tent_le_one v))) one_pos (by simp)
  refine ⟨_, ⟨smooth, isNull_iff.2 ⟨smooth.regular, ?_⟩,
    conv_nonneg k0 (conv_nonneg tent_nonneg fun u => (envelope_pos u).le)⟩, exists_le_conv
      hk.continuous hk.integrable k0 (by simp [one]) (hk.integrable_conv int.locallyIntegrable) pos ge⟩
  filter_upwards [(isNull_iff.1 isNull_tent).2] with t (ht : transform _ _ = 0)
  rw [hat, transform_conv (hk.regular.integrable_mul_cexp (by norm_num)) (line int le t),
    transform_conv (regular_tent.integrable_mul_cexp (by norm_num)) (line integrable_envelope env t),
    ht, zero_mul, mul_zero]

theorem exists_bell : ∃ N, IsNullDivisor N ∧ deg N = 1 ∧ reflect N = N ∧
    ∃ C > 0, ∀ u, envelope u ≤ C * N u := by
  obtain ⟨N, hN, c, pos, ge⟩ := exists_nullDivisor_ge_envelope
  have hM := hN.add hN.reflect
  have ge' (u) : c * envelope u ≤ (N + reflect N) u :=
    le_add_of_le_of_nonneg (ge u) (hN.reflect.nonneg u)
  have posd : 0 < deg (N + reflect N) := integral_pos_of_integrable_nonneg_nonzero hM.continuous
    hM.integrable hM.nonneg ((mul_pos pos (envelope_pos 0)).trans_le (ge' 0)).ne'
  refine ⟨_, hM.smul (inv_pos.2 posd).le, by rw [deg_smul, inv_mul_cancel₀ posd.ne'],
    by rw [reflect_smul, reflect_add, reflect_reflect, add_comm], _, div_pos posd pos, fun u => ?_⟩
  grw [Pi.smul_apply, smul_eq_mul, ← ge']
  exact le_of_eq (by field)

def bell : ℝ → ℝ := exists_bell.choose

theorem isNullDivisor_bell : IsNullDivisor bell := exists_bell.choose_spec.1

@[simp] theorem deg_bell : deg bell = 1 := exists_bell.choose_spec.2.1

@[simp] theorem reflect_bell : reflect bell = bell := exists_bell.choose_spec.2.2.1

theorem exists_envelope_le_bell : ∃ C > 0, ∀ u, envelope u ≤ C * bell u :=
  exists_bell.choose_spec.2.2.2

@[simp] theorem wt_bell : wt bell = 1 := by rw [← deg_reflect, reflect_bell, deg_bell]

@[fun_prop] theorem continuous_bell : Continuous bell := isNullDivisor_bell.continuous

theorem bell_pos (u : ℝ) : 0 < bell u :=
  have ⟨_, pos, h⟩ := exists_envelope_le_bell
  pos_of_mul_pos_right ((envelope_pos u).trans_le (h u)) pos.le

theorem Regular.exists_abs_le_bell (hD : Regular D) : ∃ C > 0, ∀ u, |D u| ≤ C * bell u := by
  obtain ⟨K, pos, hK⟩ := exists_envelope_le_bell
  obtain ⟨C, hC⟩ := hD
  have C0 := hC.nonneg
  refine ⟨(C + 1) * K, by positivity, fun u => ?_⟩
  grw [(hC.mono (lt_add_one C).le).abs_le, hK, mul_assoc]

theorem IsSmooth.exists_le_bell (hD : IsSmooth D) (n : ℕ) :
    ∃ C > 0, ∀ k ≤ n, ∀ u, |iteratedDeriv k D u| ≤ C * bell u :=
  exists_common_bound (fun u => (bell_pos u).le)
    (fun k => (hD.iteratedDeriv k).regular.exists_abs_le_bell.imp fun _ h => h.2) n

theorem IsSmooth.exists_cutoff_le_bell (hD : IsSmooth D) (m : ℕ) :
    ∃ C > 0, ∀ n, ∀ k ≤ m, ∀ u, |iteratedDeriv k (cutoff n D) u| ≤ C * bell u := by
  obtain ⟨K, pos, hK⟩ := exists_envelope_le_bell
  obtain ⟨C, pos', hC⟩ := hD.exists_cutoff_le_envelope m
  exact ⟨C * K, by positivity, fun n k hk u => by grw [hC n k hk, hK, mul_assoc]⟩

theorem exists_bell_le_bell (R : ℝ) : ∃ C > 0, ∀ u v, |v - u| ≤ R → bell v ≤ C * bell u := by
  obtain ⟨K, pos, hK⟩ := exists_envelope_le_bell
  obtain ⟨C, pos', hC⟩ := isNullDivisor_bell.smooth.exists_abs_le_envelope
  refine ⟨C * (exp (3 / 2 * R) * K), by positivity, fun u v h => (le_of_abs_le (hC v)).trans ?_⟩
  have := bell_pos u
  rw [← add_sub_cancel u v]
  grw [envelope_add_le, hK, h]
  exact le_of_eq (by ring)

theorem exists_one_le_bell (R : ℝ) : ∃ C > 0, ∀ u, |u| ≤ R → 1 ≤ C * bell u := by
  obtain ⟨C, pos, h⟩ := exists_bell_le_bell R
  refine ⟨C / bell 0, div_pos pos (bell_pos 0), fun u hu => ?_⟩
  rw [div_mul_eq_mul_div, one_le_div (bell_pos 0)]
  exact h u 0 (by simpa)

end FontaineMazurTheory.Weil
