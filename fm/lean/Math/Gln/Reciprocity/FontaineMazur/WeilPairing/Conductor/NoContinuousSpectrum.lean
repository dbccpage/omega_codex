import Gln.Reciprocity.FontaineMazur.WeilPairing.Conductor.ContinuousSpectrum

open MeasureTheory Real Set Filter Topology
open scoped BoundedContinuousFunction ComplexConjugate ContDiff

namespace FontaineMazurTheory.Weil.Conductor

variable {D : ℝ → ℝ} {a R : ℝ} {k : ℕ} {Z : Measure ℝ}

noncomputable def modulatedDilate (D : ℝ → ℝ) (a R v : ℝ) : ℝ := 2 / R * cos (a * v) * exp ((R⁻¹ * v - v) / 2) * D (R⁻¹ * v)

theorem isTest_modulatedDilate (hD : IsTest D) (a : ℝ) (hR : 0 < R) : IsTest (modulatedDilate D a R) :=
  (hD.comp_mul (inv_ne_zero hR.ne')).mul_left (g := fun v => 2 / R * cos (a * v) * exp ((R⁻¹ * v - v) / 2)) (by fun_prop)

theorem hat_modulatedDilate (hD : IsTest D) (a : ℝ) (hR : 0 < R) (t : ℝ) :
    hat (modulatedDilate D a R) t = hat D (R * (t + a)) + hat D (R * (t - a)) := by
  have scale (g : ℝ → ℂ) : ∫ v, g v = ∫ v, R * g (R * v) := by
    simp [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos hR, hR.ne']
  simp only [hat, transform]
  rw [scale, ← integral_add (hD.regular.integrable_mul_cexp (by norm_num)) (hD.regular.integrable_mul_cexp (by norm_num))]
  congr with v
  have ne : (R : ℂ) ≠ 0 := mod_cast hR.ne'
  rw [modulatedDilate, inv_mul_cancel_left₀ hR.ne']
  push_cast
  rw [show (1 / 2 + R * (t + a) * Complex.I) * v = a * (R * v) * Complex.I + (v - R * v) / 2 + (1 / 2 + t * Complex.I) * (R * v) by ring,
    show (1 / 2 + R * (t - a) * Complex.I) * v = -(a * (R * v)) * Complex.I + (v - R * v) / 2 + (1 / 2 + t * Complex.I) * (R * v) by ring]
  simp only [Complex.exp_add, Complex.cos]
  field

theorem norm_hat_abs (D : ℝ → ℝ) (t : ℝ) : ‖hat D |t|‖ = ‖hat D t‖ := by
  obtain h | h := abs_choice t <;> rw [h]
  rw [← Complex.norm_conj, hat, hat, ← transform_conj]
  simp [Complex.conj_ofNat]

theorem exists_norm_hat_le (hD : IsTest D) : ∃ C ≥ 0, ∀ t, ‖hat D t‖ ≤ C / (1 + |t|) ^ 2 :=
  ⟨_, by positivity, fun t => (le_div_iff₀' (by positivity)).2 (hD.isSmooth.norm_hat_le t)⟩

theorem pow_le_of_le_div {x C y : ℝ} (hk : k ≠ 0) (hx : 0 ≤ x) (hC : 0 ≤ C) (hy : 0 ≤ y) (h : x ≤ C / (1 + y) ^ 2) :
    x ^ k ≤ C ^ k / (1 + y) ^ 2 := by
  grw [h, div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_self_pow₀ (by nlinarith) hk)

theorem exists_norm_hat_wave_pow_le (hD : IsTest D) (ha : 0 < a) (hk : k ≠ 0) :
    ∃ C ≥ 0, ∀ R > 0, ∀ t, ‖hat (modulatedDilate D a R) t‖ ^ k ≤ C / (1 + |R * (|t| - a)|) ^ 2 := by
  obtain ⟨C, C0, hC⟩ := exists_norm_hat_le hD
  refine ⟨(C + C) ^ k, by positivity, fun R hR t => pow_le_of_le_div hk (norm_nonneg _) (by positivity) (abs_nonneg _) ?_⟩
  rw [← norm_hat_abs, hat_modulatedDilate hD a hR, add_div]
  refine norm_add_le_of_le ((hC _).trans ?_) (hC _)
  have : |R * (|t| - a)| ≤ |R * (|t| + a)| := abs_le_abs (by nlinarith) (by nlinarith [abs_nonneg t])
  gcongr _ / (1 + ?_) ^ 2

theorem integrable_inv_sq (hZ : Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) Z) (C : ℝ) :
    Integrable (fun t : ℝ => C / (1 + |t|) ^ 2) Z :=
  (hZ.const_mul C).congr (.of_forall fun t => by simp only; rw [rpow_neg (by positivity), rpow_two, div_eq_mul_inv])

theorem tendsto_integral_hat_wave_discrete (hD : IsTest D) (ha : 0 < a) (hk : k ≠ 0)
    (hZ : Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) Z) {δ : ℝ} (hδ : 0 < δ) (far : ∀ᵐ t ∂Z, δ ≤ |(|t| - a)|) :
    Tendsto (fun R => R * ∫ t, ‖hat (modulatedDilate D a R) t‖ ^ k ∂Z) atTop (𝓝 0) := by
  obtain ⟨C, C0, hC⟩ := exists_norm_hat_wave_pow_le hD ha hk
  refine squeeze_zero_norm' ?_ (tendsto_id.const_div_atTop (∫ t, C * ((1 + a + δ) / δ) ^ 2 / (1 + |t|) ^ 2 ∂Z))
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [← integral_const_mul, ← integral_div]
  refine norm_integral_le_of_norm_le ((integrable_inv_sq hZ _).div_const _) (far.mono fun t ht => ?_)
  have : δ * (1 + |t|) / (1 + a + δ) ≤ |(|t| - a)| := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self (|t| - a)]
  grw [norm_of_nonneg (by positivity), hC R hR, abs_mul, abs_of_pos hR, id]
  calc _ ≤ R * (C / (0 + R * (δ * (1 + |t|) / (1 + a + δ))) ^ 2) := by gcongr; exact zero_le_one
    _ = _ := by rw [zero_add]; field

theorem tendsto_integral_hat_wave_continuous (hD : IsTest D) (ha : 0 < a) (hk : k ≠ 0) (φ : ℝ →ᵇ ℝ) (even : ∀ t, φ |t| = φ t) :
    Tendsto (fun R => R * ∫ t, ‖hat (modulatedDilate D a R) t‖ ^ k * φ t) atTop (𝓝 (2 * ((∫ s, ‖hat D s‖ ^ k) * φ a))) := by
  obtain ⟨C, C0, hC⟩ := exists_norm_hat_wave_pow_le hD ha hk
  let g (R : ℝ) := (Ioi 0).indicator fun t => ‖hat (modulatedDilate D a R) t‖ ^ k * φ t
  suffices Tendsto (fun R => ∫ s, g R (a + s / R)) atTop (𝓝 (∫ s, ‖hat D s‖ ^ k * φ a)) by
    rw [← integral_mul_const]
    refine (this.const_mul 2).congr' ((eventually_gt_atTop 0).mono fun R hR => ?_)
    dsimp only
    rw [Measure.integral_comp_div (fun s => g R (a + s)), integral_add_left_eq_self, integral_indicator measurableSet_Ioi,
      abs_of_pos hR, smul_eq_mul, mul_left_comm, ← integral_comp_abs]
    simp only [norm_hat_abs, even]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((integrable_inv_sq integrable_one_add_abs_rpow_neg_two C).mul_const ‖φ‖) (.of_forall fun s => ?_)
  · filter_upwards [eventually_gt_atTop 0] with R hR
    have := (isTest_modulatedDilate hD a hR).regular.continuous_hat
    have : Measurable (g R) := (Continuous.measurable (by fun_prop)).indicator measurableSet_Ioi
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine (eventually_gt_atTop 0).mono fun R hR => .of_forall fun s => ?_
    simp only [g, indicator_apply]
    split_ifs with pos
    · refine norm_mul_le_of_le ?_ (φ.norm_coe_le_norm _)
      grw [norm_pow, norm_norm, hC R hR, abs_of_pos (mem_Ioi.1 pos), add_sub_cancel_left, mul_div_cancel₀ _ hR.ne']
    · rw [norm_zero]
      positivity
  have point : Tendsto (fun R => a + s / R) atTop (𝓝 a) := by simpa using (tendsto_id.const_div_atTop s).const_add a
  obtain ⟨K, -, hK⟩ := exists_norm_hat_le hD
  have other : Tendsto (fun R => hat D (s + R * (2 * a))) atTop (𝓝 0) :=
    (squeeze_zero_norm hK (((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop)).const_div_atTop K)).comp
      (tendsto_atTop_add_const_left _ s (tendsto_id.atTop_mul_const (by positivity)))
  have limit := ((other.add_const (hat D s)).norm.pow k).mul ((φ.continuous.tendsto a).comp point)
  rw [zero_add] at limit
  refine limit.congr' ?_
  filter_upwards [eventually_gt_atTop 0, point.eventually_mem (Ioi_mem_nhds ha)] with R hR pos
  simp only [g, indicator_of_mem pos, hat_modulatedDilate hD a hR, Function.comp]
  congr 5 <;> field

theorem exists_test_integral_pos : ∃ D, IsTest D ∧ ∀ k ≠ 0, 0 < ∫ s, ‖hat D s‖ ^ k := by
  have hD := isTest_plateau one_pos (-1) 0
  obtain ⟨t, ht⟩ : ∃ t, hat (plateau 1 (-1) 0) t ≠ 0 := by
    by_contra! zero
    simpa [zero, plateau_eq_one] using hD.isSmooth.integral_cexp_mul_hat 0
  obtain ⟨C, C0, hC⟩ := exists_norm_hat_le hD
  have continuous := hD.regular.continuous_hat
  refine ⟨_, hD, fun k hk => integral_pos_of_integrable_nonneg_nonzero (x := t) (by fun_prop) ?_ (fun s => by simp) (by simp [ht])⟩
  refine (integrable_inv_sq integrable_one_add_abs_rpow_neg_two (C ^ k)).mono' (by fun_prop) (.of_forall fun s => ?_)
  simpa using pow_le_of_le_div hk (norm_nonneg _) C0 (abs_nonneg _) (hC s)

theorem eq_zero_of_theta {T B : (ℝ → ℝ) → ℝ} (hB : IsTestLinear B) {K C : ℝ}
    (le : ∀ D, IsTest D → (∀ v, |D v| ≤ wide v) → B D ≤ K) (hZ : Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) Z)
    {S : Set ℝ} (closed : IsClosed S) (countable : S.Countable) (mem : ∀ᵐ t ∂Z, t ∈ S)
    (eq : ∀ D, IsTest D → T D = (∫ t, (hat D t).re ∂Z) + B D)
    (theta : ∀ E, IsTest E → ∀ q, q = conv E (reflect E) → 0 ≤ T q ∧ T (conv q q) ≤ C * T q ^ 2)
    (hD : IsTest D) (even : reflect D = D) : B D = 0 := by
  obtain ⟨φ, symmetric, density⟩ := exists_density hB le
  have abs_eq (t : ℝ) : φ |t| = φ t := by obtain h | h := abs_choice t <;> simp only [h, symmetric]
  let m (k : ℕ) (E : ℝ → ℝ) := (∫ t, ‖hat E t‖ ^ k ∂Z) + ∫ t, ‖hat E t‖ ^ k * φ t
  have moments {E} (hE : IsTest E) : 0 ≤ m 2 E ∧ m 4 E ≤ C * m 2 E ^ 2 := by
    obtain ⟨q, hq⟩ : ∃ q, q = conv E (reflect E) := ⟨_, rfl⟩
    have test : IsTest q := hq ▸ hE.isTest_conv hE.reflect.integrable.locallyIntegrable hE.reflect.hasCompactSupport
    have square := test.isTest_conv test.integrable.locallyIntegrable test.hasCompactSupport
    have even : reflect q = q := by rw [hq, reflect_conv, reflect_reflect, conv_comm]
    have value (t : ℝ) : hat q t = (‖hat E t‖ ^ 2 : ℝ) := by
      rw [hq, hat_conv hE.regular hE.reflect.regular, hat_reflect, Complex.mul_conj', Complex.ofReal_pow]
    simpa only [eq _ test, eq _ square, density _ test even, density _ square (by rw [reflect_conv, even]),
      hat_conv test.regular test.regular, value, ← Complex.ofReal_mul, Complex.ofReal_re, ← pow_add] using theta E hE q hq
  have zero {a : ℝ} (ha : 0 < a) (out : a ∉ S ∪ -S) : φ a = 0 := by
    obtain ⟨δ, hδ, far⟩ := Metric.isOpen_iff.1 (closed.union closed.neg).isOpen_compl a out
    obtain ⟨E, hE, pos⟩ := exists_test_integral_pos
    have limit (k : ℕ) (hk : k ≠ 0) :
        Tendsto (fun R => R * m k (modulatedDilate E a R)) atTop (𝓝 (2 * ((∫ s, ‖hat E s‖ ^ k) * φ a))) := by
      have away : ∀ᵐ t ∂Z, δ ≤ |(|t| - a)| := mem.mono fun t ht => not_lt.1 fun near =>
        far (a := |t|) near (by obtain h | h := abs_choice t <;> simp [h, ht])
      simpa only [zero_add, ← mul_add] using
        (tendsto_integral_hat_wave_discrete hE ha hk hZ hδ away).add (tendsto_integral_hat_wave_continuous hE ha hk φ abs_eq)
    have lower := ge_of_tendsto (limit 2 two_ne_zero)
      ((eventually_gt_atTop 0).mono fun R hR => mul_nonneg hR.le (moments (isTest_modulatedDilate hE a hR)).1)
    have upper := le_of_tendsto_of_tendsto (limit 4 four_ne_zero) ((((limit 2 two_ne_zero).pow 2).const_mul C).div_atTop tendsto_id)
      ((eventually_gt_atTop 0).mono fun R hR =>
        (mul_le_mul_of_nonneg_left (moments (isTest_modulatedDilate hE a hR)).2 hR.le).trans_eq (by simp only [id]; field))
    exact le_antisymm (by nlinarith [pos 4 four_ne_zero]) (by nlinarith [pos 2 two_ne_zero])
  rw [density D hD even]
  apply integral_eq_zero_of_ae
  filter_upwards [countable.ae_notMem volume, (countable.preimage neg_injective).ae_notMem volume, volume.ae_ne 0]
    with t h₁ (h₂ : -t ∉ S) ne
  rw [← abs_eq, zero (abs_pos.2 ne) (by obtain h | h := abs_choice t <;> simp [h, h₁, h₂]), mul_zero, Pi.zero_apply]

end FontaineMazurTheory.Weil.Conductor
