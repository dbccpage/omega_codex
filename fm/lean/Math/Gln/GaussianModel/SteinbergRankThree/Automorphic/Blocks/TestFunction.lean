import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open MeasureTheory Filter Topology Finset ComplexConjugate
open Complex (I)
open scoped FourierTransform SchwartzMap Real

def expMulI₂ (x : ℝ) : ℂ := Complex.exp (x * I)

@[simp] theorem norm_expMulI₂ (x) : ‖expMulI₂ x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
@[simp] theorem expMulI_zero₂ : expMulI₂ 0 = 1 := by simp [expMulI₂]
theorem expMulI_add₂ (x y) : expMulI₂ (x + y) = expMulI₂ x * expMulI₂ y := by simp [expMulI₂, add_mul, Complex.exp_add]
theorem conj_additiveCharacter (x) : conj (expMulI₂ x) = expMulI₂ (-x) := by simp [expMulI₂, ← Complex.exp_conj]
theorem additiveCharacter_pow₂ (x) (k : ℕ) : expMulI₂ x ^ k = expMulI₂ (k * x) := by simp [expMulI₂, ← Complex.exp_nat_mul, mul_assoc]
@[fun_prop] theorem continuous_expMulI₂ : Continuous expMulI₂ := by unfold expMulI₂; fun_prop

theorem norm_wave_sub_wave_le₂ (x y) : ‖expMulI₂ x - expMulI₂ y‖ ≤ |x - y| := by
  rw [show expMulI₂ x - expMulI₂ y = (expMulI₂ (x - y) - 1) * expMulI₂ y by simp [sub_mul, ← expMulI_add₂], norm_mul, norm_expMulI₂, mul_one, expMulI₂, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def hat (f : ℝ → ℝ) (x : ℝ) : ℂ := ∫ ξ, f ξ * expMulI₂ (ξ * x)

theorem integrable_mul_additiveCharacter {f : ℝ → ℂ} (h : Integrable f) (x : ℝ) : Integrable fun ξ => f ξ * expMulI₂ (ξ * x) :=
  h.mul_bdd (c := 1) (by fun_prop) (by simp)

structure HasPlateauTransform (r R : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  integrable : Integrable f
  one (x) : |x| ≤ r → hat f x = 1
  zero (x) : R ≤ |x| → hat f x = 0

variable {r R : ℝ} {f : ℝ → ℝ}

theorem exists_plateau (p : 0 < r) (l : r < R) : ∃ f, HasPlateauTransform r R f := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / (2 * π), R / (2 * π), by positivity, by gcongr⟩
  let s : 𝓢(ℝ, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have i := (𝓕 s).integrable (μ := volume)
  have e (x) : ∫ ξ, 𝓕 s ξ * expMulI₂ (ξ * x) = b (x / (2 * π)) := by
    refine .trans ?_ (congrFun (s.continuous.fourierInv_fourier_eq s.integrable i) (x / (2 * π)))
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext ξ; rw [smul_eq_mul, mul_comm, expMulI₂]; congr 4; field_simp
  have k (x) : hat (fun ξ => (𝓕 s ξ).re) x = b (x / (2 * π)) := by
    have c := congrArg conj (e (-x))
    rw [← integral_conj, neg_div, b.neg] at c
    simp only [map_mul, conj_additiveCharacter, mul_neg, neg_neg, Complex.conj_ofReal] at c
    simp only [hat, Complex.re_eq_add_conj, div_mul_eq_mul_div, add_mul]
    rw [integral_div, integral_add (integrable_mul_additiveCharacter i x) (integrable_mul_additiveCharacter (Complex.conjCLE.integrable_comp_iff.2 i) x :
      Integrable fun ξ => conj (𝓕 s ξ) * _), e, c]
    ring
  refine ⟨fun ξ => (𝓕 s ξ).re, Complex.continuous_re.comp (𝓕 s).continuous, i.re, fun x h => ?_, fun x h => ?_⟩
  · rw [k, b.one_of_mem_closedBall]; rfl
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos Real.two_pi_pos]; simp only [b]; gcongr
  · rw [k, b.zero_of_le_dist]; rfl
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos Real.two_pi_pos]; simp only [b]; gcongr

theorem HasPlateauTransform.cos (h : HasPlateauTransform r R f) {a : ℝ} (p : 0 ≤ a) : HasPlateauTransform (r - a) (R + a) fun ξ => f ξ * Real.cos (a * ξ) := by
  have e (x) : hat (fun ξ => f ξ * Real.cos (a * ξ)) x = (hat f (x + a) + hat f (x - a)) / 2 := by
    have i := integrable_mul_additiveCharacter (f := (f ·)) h.integrable.ofReal
    rw [hat, hat, hat, ← integral_add (i _) (i _), ← integral_div]
    congr 1; ext ξ; simp only [expMulI₂, mul_add, sub_eq_add_neg]; push_cast
    simp only [Complex.cos, add_mul, Complex.exp_add]; ring_nf
  refine ⟨h.continuous.mul (by fun_prop), h.integrable.mul_bdd (c := 1) (by fun_prop) (by simp [Real.abs_cos_le_one]), fun x l => ?_, fun x l => ?_⟩
  · rw [e, h.one, h.one] <;> grind
  · rw [e, h.zero, h.zero] <;> grind

theorem HasPlateauTransform.pow (h : HasPlateauTransform r R f) {a : ℝ} (p : 0 ≤ a) (n : ℕ) : HasPlateauTransform (r - n * a) (R + n * a) fun ξ => f ξ * Real.cos (a * ξ) ^ n := by
  induction n with
  | zero => simpa
  | succ n k => convert k.cos p using 1 <;> push_cast <;> ring_nf

theorem HasPlateauTransform.mono (h : HasPlateauTransform r R f) {r' R'} (a : r' ≤ r) (b : R ≤ R') : HasPlateauTransform r' R' f :=
  ⟨h.continuous, h.integrable, fun x l => h.one x (l.trans a), fun x l => h.zero x (b.trans l)⟩

theorem HasPlateauTransform.exists_hasPlateauTransform_cos_decay (h : HasPlateauTransform r R f) {a : ℝ} (p : 0 ≤ a) : ∃ g, HasPlateauTransform (r - 4 * a) (R + 4 * a) g ∧
    ∀ ξ, |g ξ| ≤ |f ξ| ∧ ∀ j : ℕ, |g ξ| ≤ |f ξ| * (Real.cos (a / 16 ^ j * ξ) ^ 2) ^ 8 ^ j := by
  let c (ξ : ℝ) (j : ℕ) := (Real.cos (a / 16 ^ j * ξ) ^ 2) ^ 8 ^ j
  let u (ξ n) := ∏ j ∈ range n, c ξ j
  have u0 (ξ n) : 0 ≤ u ξ n := by positivity
  have an (ξ) : Antitone (u ξ) := antitone_nat_of_succ_le fun n => (prod_range_succ ..).trans_le <|
    mul_le_of_le_one_right (u0 ..) (pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one _))
  have u1 (ξ n) : u ξ n ≤ 1 := an ξ n.zero_le
  have b (ξ) : BddBelow (Set.range (u ξ)) := ⟨0, Set.forall_mem_range.2 (u0 ξ)⟩
  have t (ξ) := (tendsto_atTop_ciInf (an ξ) (b ξ)).const_mul (f ξ)
  have k (n : ℕ) : HasPlateauTransform (r - 4 * a + 4 * a / 2 ^ n) (R + 4 * a - 4 * a / 2 ^ n) fun ξ => f ξ * u ξ n := by
    induction n with
    | zero => simpa [u]
    | succ n k =>
      have e : (16 : ℝ) ^ n = 2 ^ n * 8 ^ n := by rw [← mul_pow]; norm_num
      convert k.pow (a := a / 16 ^ n) (by positivity) (2 * 8 ^ n) using 1
      iterate 2 (rw [e]; push_cast; field_simp; ring)
      simp only [u, c, prod_range_succ, pow_mul, mul_assoc]
  have le (ξ n) : |f ξ * iInf (u ξ)| ≤ |f ξ| * u ξ n := by
    rw [abs_mul, abs_of_nonneg (le_ciInf (u0 ξ))]; gcongr; exact ciInf_le (b ξ) n
  have le0 (ξ) : |f ξ * iInf (u ξ)| ≤ |f ξ| := (le ξ 0).trans (by simp [u])
  have T (x) : Tendsto (fun n => hat (fun ξ => f ξ * u ξ n) x) atTop (𝓝 (hat (fun ξ => f ξ * iInf (u ξ)) x)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (integrable_mul_additiveCharacter (k n).integrable.ofReal x).1) h.integrable.abs
      (fun n => .of_forall fun ξ => by simpa [abs_of_nonneg (u0 ξ n)] using mul_le_of_le_one_right (abs_nonneg (f ξ)) (u1 ξ n))
      (.of_forall fun ξ => (t ξ).ofReal.mul_const _)
  have k' (n) := (k n).mono (le_add_of_nonneg_right (by positivity)) (sub_le_self _ (by positivity))
  have near (ξ) := dist_le_of_le_geometric_of_tendsto (8 / 16 ^ 2) ((a * ξ) ^ 2) (by norm_num) (f := u ξ) (fun n => by
    have s := Real.sin_sq_le_sq (x := a / 16 ^ n * ξ)
    have m : 1 - c ξ n ≤ 8 ^ n * (a / 16 ^ n * ξ) ^ 2 := by
      grw [← s, Real.sin_sq, ← show _ ≤ c ξ n from one_add_mul_sub_le_pow (neg_one_lt_zero.le.trans (sq_nonneg _)) _]; push_cast; linarith
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (an ξ n.le_succ)), show u ξ (n + 1) = u ξ n * c ξ n from prod_range_succ .., ← mul_one_sub]
    have := u0 ξ n
    grw [m, u1, div_pow 8, pow_right_comm 16]; exact le_of_eq (by ring)) (tendsto_atTop_ciInf (an ξ) (b ξ))
  have C : Continuous fun ξ => iInf (u ξ) := continuous_of_locally_uniform_approx_of_continuousAt fun ξ U m => by
    obtain ⟨ε, p, l⟩ := Metric.mem_uniformity_dist.1 m
    obtain ⟨n, s⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (8 / 16 ^ 2 : ℝ)) (by norm_num) (by norm_num)).const_mul ((a * ξ) ^ 2)).div_const
      (1 - 8 / 16 ^ 2)).eventually_lt_const (u := ε) (by simpa)).exists
    exact ⟨{ξ | (a * ξ) ^ 2 * (8 / 16 ^ 2) ^ n / (1 - 8 / 16 ^ 2) < ε}, (isOpen_lt (by fun_prop) continuous_const).mem_nhds s, (u · n),
      Continuous.continuousAt (by fun_prop), fun y k => l (Metric.mem_ball'.2 ((near y n).trans_lt k))⟩
  refine ⟨fun ξ => f ξ * iInf (u ξ), ⟨h.continuous.mul C, h.integrable.mono (aestronglyMeasurable_of_tendsto_ae _ (fun n => (k n).integrable.1) (.of_forall t))
    (.of_forall le0), fun x l => ?_, fun x l => ?_⟩, fun ξ => ⟨le0 ξ, fun j => (le ξ (j + 1)).trans ?_⟩⟩
  · exact tendsto_nhds_unique (T x) (by simp [(k' _).one x l])
  · exact tendsto_nhds_unique (T x) (by simp [(k' _).zero x l])
  · gcongr; exact (prod_range_succ ..).trans_le (mul_le_of_le_one_left (by positivity) (u1 ξ j))

def growth (ξ : ℝ) : ℝ := (1 + |ξ|) ^ (2 / 3 : ℝ)

theorem one_le_growth (ξ) : 1 ≤ growth ξ := Real.one_le_rpow (by simp) (by norm_num)
theorem growth_pos (ξ) : 0 < growth ξ := one_pos.trans_le (one_le_growth ξ)
@[fun_prop] theorem continuous_growth : Continuous growth := Continuous.rpow_const (by fun_prop) (by norm_num)

structure Window (w : ℝ) (f : ℝ → ℝ) : Prop extends HasPlateauTransform w (4 * w) f where
  decay (K : ℝ) : Integrable fun ξ => |f ξ| * Real.exp (K * growth ξ)

theorem cos_sq_le {x : ℝ} (l : 1 / 16 ≤ |x|) (u : |x| ≤ 1) : Real.cos x ^ 2 ≤ Real.exp (-(1 / 1024)) := by
  have h := Real.mul_abs_le_abs_sin (u.trans Real.one_le_pi_div_two)
  have : 1 / 2 ≤ 2 / π := by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
  have : 1 / 32 ≤ |Real.sin x| := by nlinarith
  nlinarith [Real.add_one_le_exp (-(1 / 1024)), Real.sin_sq_add_cos_sq x, sq_abs (Real.sin x)]

theorem exists_window {w : ℝ} (p : 0 < w) : ∃ f, Window w f := by
  obtain ⟨f, h⟩ := exists_plateau (r := 2 * w) (R := 3 * w) (by positivity) (by linarith)
  obtain ⟨g, k, le⟩ := h.exists_hasPlateauTransform_cos_decay (a := w / 4) (by positivity)
  refine ⟨g, k.mono (by linarith) (by linarith), fun K => ?_⟩
  have p : 0 < w / 4 := by positivity
  generalize w / 4 = a at p le
  have e : ∀ᶠ x : ℝ in atTop, |K| * (1 + x) ^ (2 / 3 : ℝ) ≤ (a * x) ^ (3 / 4 : ℝ) / 1024 := by
    filter_upwards [eventually_ge_atTop 1, ((tendsto_rpow_atTop (y := 1 / 12) (by norm_num)).const_mul_atTop
      (r := a ^ (3 / 4 : ℝ) / 1024) (by positivity)).eventually_ge_atTop (|K| * 2 ^ (2 / 3 : ℝ))] with x o l
    calc _ ≤ |K| * (2 * x) ^ (2 / 3 : ℝ) := by gcongr; linarith
      _ ≤ a ^ (3 / 4 : ℝ) / 1024 * x ^ (1 / 12 : ℝ) * x ^ (2 / 3 : ℝ) := by rw [Real.mul_rpow (by simp) (by positivity), ← mul_assoc]; gcongr ?_ * _
      _ = _ := by rw [mul_assoc, ← Real.rpow_add (by positivity), Real.mul_rpow p.le (by positivity)]; norm_num; ring
  obtain ⟨X, e⟩ := eventually_atTop.1 (e.and ((tendsto_id.const_mul_atTop p).eventually_ge_atTop 1))
  refine (h.integrable.abs.mul_const (Real.exp (|K| * growth X))).mono' (k.integrable.abs.1.mul (by fun_prop)) (.of_forall fun ξ => ?_)
  have := growth_pos ξ; have := growth_pos X
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_total |ξ| X with l | l
  · have := (le ξ).1; unfold growth; gcongr ?_ * Real.exp (?_ * (1 + ?_) ^ _) <;> grind
  obtain ⟨e, o⟩ := e _ l
  obtain ⟨j, s, t⟩ := exists_nat_pow_near (x := a * |ξ|) (y := 16) o (by norm_num)
  have q : |a / 16 ^ (j + 1) * ξ| = a * |ξ| / 16 ^ (j + 1) := by rw [abs_mul, abs_of_pos (by positivity)]; ring
  have c := cos_sq_le (x := a / 16 ^ (j + 1) * ξ) (by rw [q, le_div_iff₀ (by positivity), pow_succ]; linarith)
    (by rw [q, div_le_one (by positivity)]; exact t.le)
  have m : (a * |ξ|) ^ (3 / 4 : ℝ) ≤ 8 ^ (j + 1) := by
    grw [t]; rw [← Real.rpow_pow_comm (by norm_num)]; norm_num
  grw [(le ξ).2 (j + 1), c, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  gcongr _ * Real.exp ?_; push_cast
  change _ * growth ξ ≤ _ at e
  nlinarith [le_abs_self K, abs_nonneg K]

end SteinbergRankThree.Analysis.Blocks
