import Gln.GaussianModel.Foundations.Zeros.Margin.Density
import Gln.GaussianModel.Foundations.Zeros.Margin.PositivePrincipalFunctions

noncomputable section
namespace GaussianFoundations.Zeros.Margins
open MeasureTheory Filter Topology Set
open Complex (I)
open scoped ContDiff Convolution

variable {Γ : Set ℝ} {φ a b : ℝ → ℝ} {δ : ℝ}

theorem Sparse.exists_one (hΓ : Sparse Γ) :
    ∃ C ≥ 0, ∃ K, Principal Γ K ∧ (∀ x, |K x| * Real.exp |x| ≤ C) ∧ ∀ x, |x| ≤ 1 → |K x - 1| ≤ |x| := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, C0, b, hb, hp⟩ := hΓ.dense φ.contDiff φ.hasCompactSupport one_half_pos
  obtain ⟨D, hD⟩ := (φ.continuous.abs.mul continuous_abs.rexp).bddAbove_range_of_hasCompactSupport
    φ.hasCompactSupport.abs.mul_right
  have hD (x : ℝ) : |φ x| * Real.exp |x| ≤ |D| := (hD (mem_range_self x)).trans (le_abs_self D)
  have w0 : wt (1 / 2) C 0 ≤ 1 / 2 := by simp [wt]
  have b0 : 1 / 2 ≤ 1 - b 0 := by linarith [(abs_le.1 (hb 0).1).2]
  have k : |(1 - b 0)⁻¹| ≤ 2 := by
    rw [abs_inv, abs_of_nonneg (by linarith)]; exact inv_le_of_inv_le₀ two_pos (by linarith)
  refine ⟨2 * (|D| + (1 / 2 + C)), by positivity, _, hp.const_mul (1 - b 0)⁻¹, fun x => ?_, fun x hx => ?_⟩
  · rw [abs_mul, mul_assoc]; gcongr
    have : Real.exp |x| * wt (1 / 2) C x ≤ 1 / 2 + C := by
      rcases le_total x 0 with h | h
      · rw [abs_of_nonpos h, ← neg_one_mul, exp_mul_wt]; exact min_le_of_left_le (min_le_of_left_le (by simpa))
      · rw [(abs_of_nonneg h).trans (one_mul x).symm, exp_mul_wt]; exact min_le_of_right_le (by simp)
    nlinarith [hD x, abs_sub (φ x) (b x), (hb x).1, Real.exp_pos |x|]
  · have e : (1 - b 0)⁻¹ * (φ x - b x) - 1 = (1 - b 0)⁻¹ * -(b (0 + x) - b 0) := by
      have : 1 - b 0 ≠ 0 := by linarith
      rw [φ.one_of_mem_closedBall (by simpa), zero_add]; field_simp; ring
    rw [e, abs_mul, abs_neg]
    nlinarith [mul_le_mul k ((hb 0).2 x hx) (abs_nonneg _) zero_le_two, abs_nonneg x]

theorem Sparse.complement (hΓ : Sparse Γ) (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ y, ∃ a b : ℝ → ℝ, Principal zetaZeros a ∧ (Principal Γ fun x => φ x + b x) ∧
      ∀ x, |b x| ≤ a x ∧ a x ≤ min 1 |x - y| * wt δ C x := by
  obtain ⟨A, A0, hA⟩ := exists_majorant
  obtain ⟨B, B0, K, hK, K1, K2⟩ := hΓ.exists_one
  obtain ⟨d, d0, rfl⟩ : ∃ d > 0, (B + 6) * A * d = δ := ⟨δ / ((B + 6) * A), by positivity, by field_simp⟩
  obtain ⟨C, C0, b, hb, hp⟩ := hΓ.dense h hs d0
  refine ⟨(B + 6) * A * C, by positivity, fun y => ?_⟩
  simp only [wt_mul (by positivity : 0 ≤ (B + 6) * A)]
  have hw := weight_wt d0.le C0
  generalize wt d C = w at *
  obtain ⟨a, ha, H⟩ := hA w hw y
  refine ⟨_, fun x => b y * K (x - y) - b x, ha.const_mul (B + 6), ?_, fun x => ⟨?_, by nlinarith [(H x).2]⟩⟩
  · convert hp.add ((hK.shift y).const_mul (b y)) using 2; ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H x).1 (by positivity))
  have wx := hw.nonneg x
  rcases le_total |x - y| 1 with h | h
  · have h1 := (hb y).2 _ h
    rw [add_sub_cancel] at h1
    have h2 := mul_le_mul (hb y).1 (K2 _ h) (abs_nonneg _) (hw.nonneg y)
    have h3 := mul_le_mul_of_nonneg_left (hw.near (abs_sub_comm x y ▸ h)) (abs_nonneg (x - y))
    have h4 := abs_sub (b y * (K (x - y) - 1)) (b x - b y)
    rw [abs_mul, mul_sub_one, sub_sub_sub_cancel_right] at h4
    rw [min_eq_right h]; linarith [mul_nonneg B0 (mul_nonneg (abs_nonneg (x - y)) wx)]
  · have h1 := mul_le_mul_of_nonneg_right ((hb y).1.trans (hw.le y x)) (abs_nonneg (K (x - y)))
    have h4 := abs_sub (b y * K (x - y)) (b x)
    rw [abs_mul] at h4; rw [abs_sub_comm y] at h1
    rw [min_eq_left h]; linarith [mul_le_mul_of_nonneg_right (K1 (x - y)) wx, (hb x).1]

def bump (n : ℕ) : ContDiffBump (0 : ℝ) := ⟨1 / (n + 1) / 2, 1 / (n + 1), by positivity, half_lt_self (by positivity)⟩

def smooth (n T : ℕ) (a : ℝ → ℝ) : ℝ → ℝ := (bump n).normed volume ⋆ (Icc (-T : ℝ) T).indicator a

variable (n T : ℕ)

theorem contDiff_smooth (h : Integrable a) : ContDiff ℝ ∞ (smooth n T a) :=
  (bump n).hasCompactSupport_normed.contDiff_convolution_left _ (bump n).contDiff_normed
    (h.indicator measurableSet_Icc).locallyIntegrable

theorem compact_smooth (a : ℝ → ℝ) : HasCompactSupport (smooth n T a) :=
  (bump n).hasCompactSupport_normed.convolution _ (.intro isCompact_Icc fun _ h => indicator_of_notMem h _)

theorem integrable_smooth (h : Integrable a) (x : ℝ) :
    Integrable fun t => (bump n).normed volume t * (Icc (-T : ℝ) T).indicator a (x - t) :=
  (bump n).hasCompactSupport_normed.convolutionExists_left (.lsmul ℝ ℝ) (bump n).continuous_normed
    (h.indicator measurableSet_Icc).locallyIntegrable x

theorem abs_smooth_le (ha : Integrable a) {k : ℝ} (h : ∀ x, |b x * k| ≤ a x) (x : ℝ) :
    |smooth n T b x * k| ≤ smooth n T a x := by
  rw [smooth, convolution_lsmul, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_smooth n T ha x) (.of_forall fun t => ?_)
  rw [smul_eq_mul, mul_assoc, norm_mul, Real.norm_of_nonneg ((bump n).nonneg_normed t)]
  refine mul_le_mul_of_nonneg_left ?_ ((bump n).nonneg_normed t)
  unfold indicator; split_ifs; exacts [h _, by simp]

theorem smooth_le (ha : Integrable a) {M x : ℝ} (hM : 0 ≤ M) (h : ∀ y, |y - x| ≤ 1 / (n + 1) → a y ≤ M) :
    smooth n T a x ≤ M := by
  refine (integral_mono (integrable_smooth n T ha x) ((bump n).integrable_normed.mul_const M) fun t => ?_).trans_eq
    (by rw [integral_mul_const, ContDiffBump.integral_normed, one_mul])
  by_cases h0 : (bump n).normed volume t = 0
  · simp [h0]
  have : |t| < 1 / (n + 1) := mem_ball_zero_iff.1 ((bump n).support_normed_eq.le h0)
  exact mul_le_mul_of_nonneg_left (indicator_apply_le' (fun _ => h _ (by simpa using this.le)) fun _ => hM)
    ((bump n).nonneg_normed t)

structure DependsContinuouslyOn (Γ : Set ℝ) (q : (ℝ → ℂ) → ℝ) : Prop where
  zero : q 0 = 0
  tendsto {h : ℕ → ℝ → ℂ} {g : ℝ → ℂ} (C : ℝ) : (∀ n t, (1 + t ^ 2) * ‖h n t‖ ≤ C) →
    (∀ t ∈ Γ, Tendsto (h · t) atTop (𝓝 (g t))) → Tendsto (fun n => q (h n)) atTop (𝓝 (q g))

theorem fourier_quadratic_decay_real (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ C > 0, ∀ t : ℝ, (1 + t ^ 2) * ‖ft φ t‖ ≤ C := by
  obtain ⟨C, C0, hC⟩ := fourier_rapid_decay_on_strip h hs 1
  exact ⟨C, C0, fun t => by simpa using hC t (by simp [strip])⟩

theorem DependsContinuouslyOn.smooth {q} (hq : DependsContinuouslyOn Γ q) (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hb : Integrable b)
    (hp : Principal Γ fun x => φ x + b x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ T in atTop, q (fun t => ft (fun x => φ x + smooth n T b x) t) < ε := by
  obtain ⟨C, -, hC⟩ := fourier_quadratic_decay_real h hs
  have iφ : Integrable φ := h.continuous.integrable_of_hasCompactSupport hs
  have one (n) (t : ℝ) : ‖ft ((bump n).normed volume) t‖ ≤ 1 := (norm_fourierTransform_le _ t).trans_eq <| by
    simp only [abs_of_nonneg ((bump n).nonneg_normed _), ContDiffBump.integral_normed]
  have lim := hq.tendsto (h := fun n t => ft φ t * (1 - ft ((bump n).normed volume) t)) (g := 0) (C * (1 + 1))
    (fun n t => by
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg (hC t) (norm_sub_le_of_le norm_one.le (one n t)) (by positivity) (by simp))
    fun t _ => by
      have := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) (φ := bump)
        (g := fun x : ℝ => Complex.exp (-(t * x * I))) tendsto_one_div_add_atTop_nhds_zero_nat (by fun_prop) 0
      simpa [convolution_def, ft] using (this.const_sub 1).const_mul (ft φ t)
  filter_upwards [lim.eventually_lt_const (hq.zero.trans_lt hε)] with n hn
  obtain ⟨D, D0, hD⟩ := fourier_quadratic_decay_real (bump n).contDiff_normed ((bump n).hasCompactSupport_normed (μ := volume))
  have e (T : ℕ) (t : ℝ) : ft (fun x => φ x + Margins.smooth n T b x) t =
      ft φ t + ft ((bump n).normed volume) t * ft ((Icc (-T : ℝ) T).indicator b) t := by
    rw [fourierTransform_add iφ ((contDiff_smooth n T hb).continuous.integrable_of_hasCompactSupport (compact_smooth ..)),
      Margins.smooth, fourier_convolution_eq_mul (bump n).integrable_normed (hb.indicator measurableSet_Icc)]
  refine (hq.tendsto (C + D * ∫ x, |b x|) (fun T t => ?_) fun t ht => ?_).eventually_lt_const hn
  · have : ‖ft ((Icc (-T : ℝ) T).indicator b) t‖ ≤ ∫ x, |b x| := (norm_fourierTransform_le _ t).trans
      (integral_mono (hb.indicator measurableSet_Icc).abs hb.abs (norm_indicator_le_norm_self b))
    rw [e]
    grw [norm_add_le, norm_mul, mul_add, ← mul_assoc, hC t, hD t, this]
  · have := (aecover_Icc (μ := volume) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop).integral_tendsto_of_countably_generated (integrable_term hb t)
    convert (this.const_mul (ft ((bump n).normed volume) t)).const_add (ft φ t) using 2 with T
    · rw [e, ← integral_indicator measurableSet_Icc]
      congr 2; unfold ft; congr 1; ext x
      simp only [indicator, Function.comp]; split_ifs <;> simp
    · have := (fourierTransform_add iφ hb t).symm.trans (hp.2 ht)
      change _ = _ + _ * ft b t
      linear_combination -ft ((bump n).normed volume) t * this

end GaussianFoundations.Zeros.Margins
