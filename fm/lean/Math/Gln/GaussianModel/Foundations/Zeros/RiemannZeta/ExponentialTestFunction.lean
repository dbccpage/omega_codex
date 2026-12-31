import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.Mertens
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.IntegratedFormula

noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Complex Filter Topology Set MeasureTheory LFun
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
variable {s : ℂ} {ξ d : ℝ} {a : ℝ → ℂ}

def rampExponential (s : ℂ) (ξ : ℝ) : ℂ := (max ξ 0 : ℝ) * exp (-s * ξ)

@[fun_prop] theorem continuous_rampExponential : Continuous (rampExponential s) := by unfold rampExponential; fun_prop

theorem norm_rampExponential : ‖rampExponential s ξ‖ = max ξ 0 * Real.exp (-s.re * ξ) := by simp [rampExponential, norm_exp]

theorem expTestFunction_mul_exp (z : ℂ) : rampExponential s ξ * exp (z * ξ) = rampExponential (s - z) ξ := by rw [rampExponential, rampExponential, mul_assoc, ← exp_add]; ring_nf

theorem rampExponential_eq_indicator : rampExponential s = (Ioi 0).indicator fun ξ : ℝ => ξ * exp (-s * ξ) := by
  ext ξ; obtain h | h := le_or_gt ξ 0
  · simp [rampExponential, h]
  · simp [rampExponential, h, h.le]

theorem integrable_rampExponential (p : 0 < s.re) : Integrable (rampExponential s) := by
  rw [rampExponential_eq_indicator, integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by simp) (by simp) p).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ h => by simp [norm_exp, abs_of_pos h.out])

theorem integral_expTestFunction (p : 0 < s.re) : ∫ ξ, rampExponential s ξ = 1 / s ^ 2 := by
  have i := integrable_rampExponential p
  rw [rampExponential_eq_indicator, integrable_indicator_iff measurableSet_Ioi] at i
  have j := integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) 0
  have D (ξ : ℝ) : HasDerivAt (fun ξ : ℝ => ξ * exp (-s * ξ)) (exp (-s * ξ) - s * (ξ * exp (-s * ξ))) ξ :=
    ((hasDerivAt_id' _).fun_mul (hasDerivAt_const_mul (-s)).cexp).comp_ofReal.congr_deriv (by ring)
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (fun ξ _ => D ξ) (j.sub (i.const_mul s))
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun ξ _ => D ξ) (j.sub (i.const_mul s)) i)
  rw [integral_sub j (i.const_mul s), integral_const_mul, integral_exp_mul_complex_Ioi (by simpa)] at this
  rw [rampExponential_eq_indicator, integral_indicator measurableSet_Ioi, sq, ← div_div, eq_div_iff (ne_zero_of_re_pos p)]
  simp only [ofReal_zero, mul_zero, exp_zero] at this
  linear_combination -this

theorem vonMangoldt_smul_expTestFunction_eq_term (n : ℕ) : vonMangoldt n • (rampExponential s (Real.log n) * a (Real.log n)) =
    LSeries.term (fun k => vonMangoldt k * Real.log k * a (Real.log k)) s n := by
  obtain rfl | h := eq_or_ne n 0
  · simp
  rw [LSeries.term_of_ne_zero h, rampExponential, max_eq_left (by positivity), cpow_def_of_ne_zero (by simpa), natCast_log, neg_mul, exp_neg, real_smul]
  ring_nf

theorem eqOn_inv_smul_expTestFunction_k2 : EqOn (fun ξ => (1 - Real.exp (-2 * ξ))⁻¹ • (rampExponential s ξ * a ξ)) (fun ξ => a ξ * k2 s ξ) (Ioi 0) := fun ξ h => by
  simp [rampExponential, k2, h.out.le]; ring

theorem integrable_expTestFunction_mul (m : Measurable a) (b : ∀ ξ, ‖a ξ‖ ≤ d) (l : 1 < s.re) : Integrable (fun ξ => rampExponential s ξ * a ξ) primeMeasure := by
  refine integrable_primeMeasure.2 ⟨(dom_k2.integrable_mul m b (one_pos.trans l)).congr_fun eqOn_inv_smul_expTestFunction_k2.symm measurableSet_Ioi, ?_⟩
  refine (LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := LSeries.logMul (LSeries.logMul (logCoeff a))) (s := s)
    (by simpa using abscissa_lt b l)).norm.congr fun n => ?_
  rw [logMul_logMul, ← vonMangoldt_smul_expTestFunction_eq_term, norm_smul, Real.norm_of_nonneg vonMangoldt_nonneg]

theorem integrable_expTestFunction_primeMeasure (l : 1 < s.re) : Integrable (rampExponential s) primeMeasure := by
  simpa using integrable_expTestFunction_mul (d := 1) measurable_one (by simp) l

theorem integral_expTestFunction_mul_eq_LSeries (m : Measurable a) (b : ∀ ξ, ‖a ξ‖ ≤ d) (l : 1 < s.re) :
    ∫ ξ, rampExponential s ξ * a ξ ∂primeMeasure = arch k2 a s + LSeries (fun k => vonMangoldt k * Real.log k * a (Real.log k)) s := by
  rw [integral_primeMeasure (integrable_expTestFunction_mul m b l), setIntegral_congr_fun measurableSet_Ioi eqOn_inv_smul_expTestFunction_k2, tsum_congr vonMangoldt_smul_expTestFunction_eq_term]; rfl

theorem norm_rho_sq (t : ℝ) : ‖(1 / 2 + t * I : ℂ)‖ ^ 2 = 1 / 4 + t ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring

theorem norm_rho_pos (t : ℝ) : 0 < ‖(1 / 2 + t * I : ℂ)‖ := norm_pos_iff.2 (ne_zero_of_re_pos (by simp))

theorem summable_rho {m : ℝ → ℝ} (p : ∀ t, 0 ≤ m t) (h : Summable fun t => m t / (1 + t ^ 2)) :
    Summable fun t : ℝ => m t / ‖(1 / 2 + t * I : ℂ)‖ ^ 2 :=
  (h.mul_right 4).of_nonneg_of_le (fun t => by have := p t; positivity) fun t => by
    rw [norm_rho_sq, div_mul]; gcongr; exacts [p t, by linarith [sq_nonneg t]]

theorem hasSum_integral {F : ℝ → ℝ → ℂ} {f : ℝ → ℂ} {u v : ℝ → ℝ} (sum : Summable u) (i : Integrable v)
    (m : ∀ t, AEStronglyMeasurable (F t)) (le : ∀ t y, ‖F t y‖ ≤ u t * v y) (h : ∀ y, HasSum (F · y) (f y)) :
    HasSum (fun t => ∫ y, F t y) (∫ y, f y) := by
  have := sum.countable_support.to_subtype
  have z (t) (e : u t = 0) (y) : F t y = 0 := by simpa [e] using le t y
  exact (hasSum_subtype_iff_of_support_subset (s := u.support) fun t => mt fun e => by simp [z t e]).1 <|
    hasSum_integral_of_dominated_convergence (F := fun t : u.support => F t) (fun t y => u t * v y) (m ·) (fun t => .of_forall (le t))
      (.of_forall fun y => (sum.subtype _).mul_right _) (by simpa only [tsum_mul_right] using i.const_mul _)
      (.of_forall fun y => (hasSum_subtype_iff_of_support_subset (f := (F · y)) fun t => mt (z t · y)).2 (h y))

end GaussianFoundations.Zeros.Zeta
