import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.PrimeCounting
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.ExplicitFormula

noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Complex Filter Topology Set MeasureTheory LFun
open scoped ContDiff Convolution
variable {b : ℕ → ℝ → ℝ} {a w : ℝ → ℂ} {d : ℝ} {r s : ℂ} {n : ℝ → ℕ}

structure Bumps (b : ℕ → ℝ → ℝ) : Prop where
  smooth (k) : ContDiff ℝ ∞ (b k)
  nonneg (k ξ) : 0 ≤ b k ξ
  one (k) : ∫ ξ, b k ξ = 1
  support (k) : tsupport (b k) ⊆ Ioc 0 (1 / (k + 1))

theorem exists_bumps : ∃ b, Bumps b := by
  let φ (k : ℕ) : ContDiffBump (1 / (k + 1) / 2 : ℝ) := ⟨1 / (k + 1) / 4, 1 / (k + 1) / 3, by positivity, by gcongr; norm_num⟩
  refine ⟨fun k => (φ k).normed volume, fun k => (φ k).contDiff_normed, fun k => (φ k).nonneg_normed, fun k => (φ k).integral_normed, fun k ξ m => ?_⟩
  rw [(φ k).tsupport_normed_eq, Real.closedBall_eq_Icc, mem_Icc] at m
  have := k.one_div_pos_of_nat (α := ℝ)
  dsimp only [φ] at m; constructor <;> linarith

namespace Bumps
variable (h : Bumps b)
include h

theorem compact (k) : HasCompactSupport (b k) := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ((h.support k).trans Ioc_subset_Icc_self)

theorem integrable (k) : Integrable (b k) := integrable_of_integral_eq_one (h.one k)

theorem mem {k ξ} (n : b k ξ ≠ 0) : ξ ∈ Ioc 0 1 :=
  (h.support k (subset_tsupport _ n)).imp_right (·.trans (div_le_one_of_le₀ (by simp) (by positivity)))

theorem tendsto (c : Continuous w) : Tendsto (fun k => ∫ ξ, b k ξ * w ξ) atTop (𝓝 (w 0)) := by
  simpa [convolution_lsmul] using convolution_tendsto_right (μ := volume) (φ := b) (l := atTop) (g := fun _ x => w (-x)) (x₀ := 0)
    (.of_forall h.nonneg) (.of_forall h.one) ((tendsto_const_nhds.Ioc tendsto_one_div_add_atTop_nhds_zero_nat).smallSets_mono
      (.of_forall fun k => (subset_tsupport _).trans (h.support k))) (.of_forall fun _ => by fun_prop)
    ((c.tendsto _).comp tendsto_snd.neg) tendsto_const_nhds

theorem swap (p : 0 ≤ s.re) {μ : Measure ℝ} [SFinite μ] (m : Measurable w) (i : Integrable (fun ξ => rampExponential s ξ * w ξ) μ) :
    (∀ k, Integrable fun x => rampExponential s x * ∫ ξ, b k (ξ - x) * w ξ ∂μ) ∧
    Tendsto (fun k => ∫ x, rampExponential s x * ∫ ξ, b k (ξ - x) * w ξ ∂μ) atTop (𝓝 (∫ ξ, rampExponential s ξ * w ξ ∂μ)) := by
  have le (k ξ x) : ‖rampExponential s x * (b k (ξ - x) * w ξ)‖ ≤ b k (ξ - x) * (Real.exp s.re * ‖rampExponential s ξ * w ξ‖) := by
    by_cases z : b k (ξ - x) = 0
    · simp [z]
    obtain ⟨u, v⟩ := h.mem z
    have : ‖rampExponential s x‖ ≤ ‖rampExponential s ξ‖ * Real.exp s.re := by rw [norm_rampExponential, norm_rampExponential, mul_assoc, ← Real.exp_add]; gcongr <;> nlinarith
    have q := h.nonneg k (ξ - x)
    simp only [norm_mul, Complex.norm_of_nonneg q]; grw [this]; exact le_of_eq (by ring)
  have dom (k ξ) := ((h.integrable k).comp_sub_left ξ).mul_const (Real.exp s.re * ‖rampExponential s ξ * w ξ‖)
  have total (k ξ) : ∫ x, ‖rampExponential s x * (b k (ξ - x) * w ξ)‖ ≤ Real.exp s.re * ‖rampExponential s ξ * w ξ‖ :=
    (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (dom k ξ) (.of_forall (le k ξ))).trans_eq (by
      rw [integral_mul_const, integral_sub_left_eq_self, h.one, one_mul])
  have j (k) : Integrable (Function.uncurry fun x ξ => rampExponential s x * (b k (ξ - x) * w ξ)) (volume.prod μ) := by
    have := (h.smooth k).continuous
    have m : AEStronglyMeasurable (Function.uncurry fun x ξ => rampExponential s x * (b k (ξ - x) * w ξ)) (volume.prod μ) :=
      Measurable.aestronglyMeasurable (by fun_prop)
    exact (integrable_prod_iff' m).2 ⟨.of_forall fun ξ => (dom k ξ).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall (le k ξ)),
      (i.norm.const_mul _).mono' m.norm.prod_swap.integral_prod_right' (.of_forall fun ξ =>
        (Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).trans_le (total k ξ))⟩
  simp only [← integral_const_mul, integral_integral_swap (j _)]
  refine ⟨fun k => (j k).integral_prod_left, tendsto_integral_of_dominated_convergence _ (fun k => (j k).integral_prod_right.1) (i.norm.const_mul _)
    (fun k => .of_forall fun ξ => (norm_integral_le_integral_norm _).trans (total k ξ)) (.of_forall fun ξ => ?_)⟩
  convert h.tendsto (w := fun x => rampExponential s (ξ - x) * w ξ) (by fun_prop) using 2 with k
  · rw [← integral_sub_left_eq_self _ _ ξ]; simp [mul_left_comm]
  · simp

end Bumps

theorem Obeys.sparse (h : Obeys a d r n) : Sparse fun t => n t := by
  refine ⟨fun T => (eventually_cofinite.1 (h.summable.tendsto_cofinite_zero.eventually_lt_const (show 0 < 1 / (1 + T ^ 2) by positivity))).subset
    fun t ⟨l, ne⟩ => not_lt.2 ?_, by simpa using h.summable⟩
  rw [← sq_abs t]; gcongr; exact mod_cast Nat.pos_of_ne_zero (mod_cast ne)

theorem Obeys.formula (h : Obeys a d r n) : LFun.Formula a d r fun t => n t := by
  refine ⟨h.sparse, h.measurable, h.bound, fun s l => ?_⟩
  obtain ⟨b, B⟩ := exists_bumps
  have p := one_pos.trans l
  have vol (z : ℂ) (l : z.re < s.re) := B.swap p.le (μ := volume) (w := fun ξ => exp (z * ξ)) (by fun_prop)
    (by simpa only [expTestFunction_mul_exp] using integrable_rampExponential (s := s - z) (by simpa))
  obtain ⟨i₀, t₀⟩ := vol 0 p
  obtain ⟨i₁, t₁⟩ := vol 1 l
  obtain ⟨i₂, t₂⟩ := B.swap p.le h.measurable (integrable_expTestFunction_mul h.measurable h.bound l)
  have T := tendsto_tsum_of_dominated_convergence ((summable_sq h.sparse s).norm.mul_right (Real.exp 1))
    (fun t : ℝ => (B.tendsto (w := fun ξ => exp ((1 / 2 + t * I) * ξ)) (by fun_prop)).const_mul (n t / (s - 1 / 2 - t * I) ^ 2))
    (.of_forall fun k t => norm_mul_le_of_le le_rfl ((norm_integral_le_of_norm_le ((B.integrable k).mul_const (Real.exp 1)) (.of_forall fun ξ => by
      by_cases z : b k ξ = 0
      · simp [z]
      · exact norm_mul_le_of_le (Complex.norm_of_nonneg (B.nonneg k ξ)).le (by simp [norm_exp]; linarith [(B.mem z).2]))).trans_eq (by
      rw [integral_mul_const, B.one, one_mul])))
  refine Eq.trans (by simp) ((tendsto_nhds_unique (T.congr fun k => ?_) (((t₀.add t₁).const_mul r).sub t₂)).trans ?_)
  · rw [← integral_add (i₀ k) (i₁ k), ← integral_const_mul, ← integral_sub (((i₀ k).fun_add (i₁ k)).const_mul r) (i₂ k)]
    refine HasSum.tsum_eq (.congr_fun (hasSum_integral (F := fun t x => n t * tilde (b k) t * rampExponential (s - (1 / 2 + t * I)) x)
      (h.eq (B.smooth k) (B.compact k) fun _ m => (B.support k m).1).summable.norm (integrable_rampExponential (s := s - 1 / 2) (by simp; linarith)).norm
      (fun t => by fun_prop) (by simp [norm_rampExponential]) fun x => ?_) fun t => ?_)
    · obtain q | q := le_or_gt x 0
      · simp [rampExponential, q]
      convert (h.eq (φ := fun ξ => b k (ξ - x)) ((B.smooth k).comp (by fun_prop)) ((B.compact k).comp_homeomorph (.subRight x))
        ((closure_minimal (fun ξ z => (sub_pos.1 (B.mem z).1).le) isClosed_Ici).trans (Ici_subset_Ioi.2 q))).mul_left (rampExponential s x) using 1
      · ext t; rw [tilde_sub, ← expTestFunction_mul_exp]; ring
      · simp only [ofReal_add, ← integral_complex_ofReal, zero_mul, exp_zero, mul_one, one_mul, ofReal_mul, ofReal_exp, mul_comm (exp _)]; ring
    · rw [integral_const_mul, integral_expTestFunction (by simp; linarith), tilde, sub_sub]; ring
  · simp only [expTestFunction_mul_exp]
    rw [integral_expTestFunction (by simpa), integral_expTestFunction (by simpa), integral_expTestFunction_mul_eq_LSeries h.measurable h.bound l]; ring

end GaussianFoundations.Zeros.Zeta
