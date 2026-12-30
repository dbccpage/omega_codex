import Gln.GaussianModel.Foundations.Zeros.EulerProduct.Main

noncomputable section
namespace QuaternionForms.Weil.Numbers
open GaussianFoundations.Zeros Zeta Filter Topology Set MeasureTheory
open Complex (I)
open scoped ContDiff
variable {y a a' : ℝ} {L L' : (ℝ → ℝ) → ℝ}

def peak (y x : ℝ) : ℝ := Real.exp (-y * |x| - x / 2)

@[fun_prop] theorem continuous_peak : Continuous (peak y) := by unfold peak; fun_prop

theorem integral_exp_neg_abs_add_mul_I (pos : 0 < y) (t : ℝ) : (Integrable fun x : ℝ => Complex.exp (-y * |x| + t * I * x)) ∧
    ∫ x : ℝ, Complex.exp (-y * |x| + t * I * x) = (2 * (y / (y ^ 2 + t ^ 2)) : ℝ) := by
  have a : EqOn (fun x : ℝ => Complex.exp (-y * |x| + t * I * x)) (fun x => Complex.exp ((y + t * I) * x)) (Iic 0) :=
    fun x l => by simp [abs_of_nonpos l.out, add_mul]
  have b : EqOn (fun x : ℝ => Complex.exp (-y * |x| + t * I * x)) (fun x => Complex.exp ((-y + t * I) * x)) (Ioi 0) :=
    fun x l => by simp [abs_of_pos l.out, add_mul]
  have i := (integrableOn_exp_mul_complex_Iic (by simpa) 0).congr_fun a.symm measurableSet_Iic
  have j := (integrableOn_exp_mul_complex_Ioi (by simpa) 0).congr_fun b.symm measurableSet_Ioi
  refine ⟨by simpa using i.union j, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi i j, setIntegral_congr_fun measurableSet_Iic a, setIntegral_congr_fun measurableSet_Ioi b,
    integral_exp_mul_complex_Iic (by simpa), integral_exp_mul_complex_Ioi (by simpa), neg_div, ← div_neg,
    div_add_div _ _ (by simp [Complex.ext_iff, pos.ne']) (by simp [Complex.ext_iff, pos.ne']), ← mul_div_assoc]
  push_cast; congr 1 <;> simp [Complex.ext_iff, sq, mul_two, mul_comm]

def HasAtom (L : (ℝ → ℝ) → ℝ) (a : ℝ) : Prop := ∃ T : ℝ → ℝ, Tendsto T atTop (𝓝 a) ∧ ∀ y ≥ 4, ∀ b, Bumps b →
  (∀ k, Integrable fun x => peak y x * L fun ξ => b k (ξ - x)) ∧ Tendsto (fun k => ∫ x, peak y x * L fun ξ => b k (ξ - x)) atTop (𝓝 (T y))

theorem HasAtom.sub : HasAtom L a → HasAtom L' a' → HasAtom (fun φ => L φ - L' φ) (a - a') := fun ⟨_, s, h⟩ ⟨_, t, k⟩ => ⟨_, s.sub t, fun y l b B => by
  obtain ⟨i, s⟩ := h y l b B; obtain ⟨j, t⟩ := k y l b B
  simp only [mul_sub, integral_sub (i _) (j _)]; exact ⟨fun k => (i k).sub (j k), s.sub t⟩⟩

theorem hasAtom_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {π w : X → ℝ} (mπ : Measurable π) (mw : Measurable w)
    (int : Integrable (fun z => peak 4 (π z) * w z) μ) : HasAtom (fun φ => ∫ z, φ (π z) * w z ∂μ) (∫ z in π ⁻¹' {0}, w z ∂μ) := by
  have mono {y} (l : 4 ≤ y) z : ‖peak y (π z) * w z‖ ≤ ‖peak 4 (π z) * w z‖ := by simp only [norm_mul, peak, Real.norm_eq_abs, Real.abs_exp]; gcongr
  have meas y : AEStronglyMeasurable (fun z => peak y (π z) * w z) μ := Measurable.aestronglyMeasurable (by fun_prop)
  refine ⟨fun y => ∫ z, peak y (π z) * w z ∂μ, ?_, fun y l b h => ?_⟩
  · rw [← integral_indicator (mπ (.singleton 0))]
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall meas) ((eventually_ge_atTop 4).mono fun _ l => .of_forall (mono l)) int.norm (.of_forall fun z => ?_)
    by_cases e : π z = 0
    · simp [peak, e]
    simpa [peak, e, Real.exp_sub] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (abs_pos.2 e))).div_const (Real.exp (π z / 2))).mul_const (w z)
  have i := int.mono (meas y) (.of_forall (mono l))
  have le (k z x) : ‖peak y x * (b k (π z - x) * w z)‖ ≤ b k (π z - x) * (Real.exp (y + 1) * ‖peak y (π z) * w z‖) := by
    by_cases e : b k (π z - x) = 0
    · simp [e]
    obtain ⟨u, v⟩ := h.mem e
    have : ‖peak y x‖ ≤ ‖peak y (π z)‖ * Real.exp (y + 1) := by
      have := abs_sub_abs_le_abs_sub (π z) x
      rw [abs_of_pos u] at this
      simp only [peak, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add, Real.exp_le_exp]; nlinarith
    have q := h.nonneg k (π z - x)
    simp only [norm_mul, Real.norm_of_nonneg q]; grw [this]; exact le_of_eq (by ring)
  have dom (k z) := ((h.integrable k).comp_sub_left (π z)).mul_const (Real.exp (y + 1) * ‖peak y (π z) * w z‖)
  have total (k z) : ∫ x, ‖peak y x * (b k (π z - x) * w z)‖ ≤ Real.exp (y + 1) * ‖peak y (π z) * w z‖ :=
    (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (dom k z) (.of_forall (le k z))).trans_eq (by
      rw [integral_mul_const, integral_sub_left_eq_self, h.one, one_mul])
  have j (k) : Integrable (Function.uncurry fun x z => peak y x * (b k (π z - x) * w z)) (volume.prod μ) := by
    have := (h.smooth k).continuous
    have m : AEStronglyMeasurable (Function.uncurry fun x z => peak y x * (b k (π z - x) * w z)) (volume.prod μ) := Measurable.aestronglyMeasurable (by fun_prop)
    exact (integrable_prod_iff' m).2 ⟨.of_forall fun z => (dom k z).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall (le k z)),
      (i.norm.const_mul _).mono' m.norm.prod_swap.integral_prod_right' (.of_forall fun z =>
        (Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).trans_le (total k z))⟩
  simp only [← integral_const_mul, integral_integral_swap (j _)]
  refine ⟨fun k => (j k).integral_prod_left, tendsto_integral_of_dominated_convergence _ (fun k => (j k).integral_prod_right.1) (i.norm.const_mul _)
    (fun k => .of_forall fun z => (norm_integral_le_integral_norm _).trans (total k z)) (.of_forall fun z => tendsto_ofReal_iff.1 ?_)⟩
  convert h.tendsto (w := fun x => peak y (π z - x) * w z) (by fun_prop) using 2 with k
  · rw [← integral_sub_left_eq_self _ _ (π z)]; simp [mul_left_comm, ← integral_complex_ofReal]
  · simp

theorem summable_poisson {N : ℝ → ℝ} (s : Summable fun t => N t / (1 + t ^ 2)) (l : 1 ≤ y) : Summable fun t => N t * (y / (y ^ 2 + t ^ 2)) :=
  (s.norm.mul_right y).of_norm_bounded fun t => by
    rw [mul_div_left_comm, norm_mul, mul_comm, Real.norm_of_nonneg (zero_le_one.trans l), norm_div, norm_div,
      Real.norm_of_nonneg (r := _ + _) (by positivity), Real.norm_of_nonneg (r := _ + _) (by positivity)]
    gcongr; exact one_le_pow₀ l

theorem HasAtom.tendsto (h : HasAtom L a) {N : ℝ → ℝ} (s : Summable fun t => N t / (1 + t ^ 2))
    (e : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → HasSum (fun t => N t * (tilde φ t).re) (L φ)) :
    Tendsto (fun y => 2 * ∑' t, N t * (y / (y ^ 2 + t ^ 2))) atTop (𝓝 a) := by
  obtain ⟨T, lim, h⟩ := h
  obtain ⟨b, B⟩ := exists_bumps
  refine lim.congr' ((eventually_ge_atTop 4).mono fun y l => ?_)
  have wave := integral_exp_neg_abs_add_mul_I (y := y) (by linarith)
  have T := tendsto_tsum_of_dominated_convergence (((summable_poisson s (y := y) (by linarith)).mul_left 2).norm.mul_right (Real.exp 1))
    (fun t : ℝ => ((Complex.continuous_re.tendsto _).comp (B.tendsto (w := fun ξ => Complex.exp ((1 / 2 + t * I) * ξ)) (by fun_prop))).const_mul _)
    (.of_forall fun k t => norm_mul_le_of_le le_rfl ((Complex.abs_re_le_norm _).trans <|
      (norm_integral_le_of_norm_le ((B.integrable k).mul_const (Real.exp 1)) (.of_forall fun ξ => by
        by_cases z : b k ξ = 0
        · simp [z]
        · exact norm_mul_le_of_le (Complex.norm_of_nonneg (B.nonneg k ξ)).le (by simp [Complex.norm_exp]; linarith [(B.mem z).2]))).trans_eq (by
      rw [integral_mul_const, B.one, one_mul])))
  refine (tendsto_nhds_unique (h y l b B).2 (T.congr fun k => HasSum.tsum_eq (Complex.hasSum_ofReal.1 ?_))).trans (by simp [tsum_mul_left])
  obtain ⟨C, le⟩ := tilde_decay (B.smooth k) (B.compact k) 1
  rw [← integral_complex_ofReal]
  refine (hasSum_integral (F := fun t x => (N t * tilde (b k) t * Complex.exp (-y * |x| + t * I * x)).re) (s.norm.mul_right C) (wave 0).1.norm
    (fun t => by fun_prop) (fun t x => ?_) fun x => Complex.hasSum_ofReal.2 ?_).congr_fun fun t => (congrArg _ ?_).trans integral_complex_ofReal.symm
  · grw [Complex.norm_real, Real.norm_eq_abs, Complex.abs_re_le_norm, ← le t, norm_div, Real.norm_of_nonneg (r := _ + _) (by positivity)]
    exact le_of_eq (by simp [Complex.norm_exp]; field_simp)
  · refine ((e (fun ξ => b k (ξ - x)) ((B.smooth k).comp (by fun_prop)) ((B.compact k).comp_homeomorph (.subRight x))).mul_left _).congr_fun fun t => ?_
    rw [tilde_sub, ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, peak, Complex.ofReal_exp,
      show -y * |x| + t * I * x = (-y * |x| - x / 2 : ℝ) + (1 / 2 + t * I) * x by push_cast; ring, Complex.exp_add]; congr 1; ring
  · refine .trans ?_ (integral_re ((wave t).1.const_mul _)).symm
    rw [integral_const_mul, (wave t).2, RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.re_ofReal_mul, tilde, Function.comp]; ring

end QuaternionForms.Weil.Numbers
