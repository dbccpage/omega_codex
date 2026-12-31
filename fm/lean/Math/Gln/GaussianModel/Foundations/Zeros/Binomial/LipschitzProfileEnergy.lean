import Gln.GaussianModel.Foundations.Zeros.Binomial.RiemannSums
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.FourierTransform

noncomputable section
namespace GaussianFoundations.Zeros.Binom
open MeasureTheory Filter Topology Set Real
open Complex (I)
variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {A f Φ : ℝ → ℝ} {s : ℂ}

def plain (Z : Flow) (A : ℝ → ℝ) (z : Z) : ℝ := A (Z.pos z)

theorem mass_plain (A) : mass (plain Z A) = ∫ ξ, A ξ := integral_comp_pos A
theorem comass_plain (A) : comass (plain Z A) = ∫ ξ, exp ξ * A ξ := integral_comp_pos fun ξ => exp ξ * A ξ

def lap (f : ℝ → ℝ) (s : ℂ) : ℂ := ∫ ξ : ℝ, f ξ * Complex.exp (s * ξ)

theorem lap_add_right (f : ℝ → ℝ) (s : ℂ) (h : ℝ) : lap (fun ξ => f (ξ + h)) s = Complex.exp (-s * h) * lap f s := by
  rw [lap, lap, ← integral_add_right_eq_self (fun ξ : ℝ => f ξ * Complex.exp (s * ξ)) h, ← integral_const_mul]
  congr 1; ext ξ; rw [mul_left_comm, ← Complex.exp_add]; push_cast; ring_nf

theorem lap_eq_mellin (f : ℝ → ℝ) : lap f = mellin fun x => (f (log x) : ℂ) := by
  ext s; rw [mellin, ← integral_comp_exp, lap]; congr 1; ext ξ
  rw [Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (exp_pos _).le]
  simp only [log_exp, Complex.real_smul, smul_eq_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]; ring_nf

structure Left (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  bdd : ∃ c, ∀ ξ, |f ξ| ≤ c
  zero : ∀ ξ ≥ 1, f ξ = 0

theorem integrable_left {a : ℝ} (p : 0 < a) (c : ℝ) : Integrable fun ξ => c * (Iic 1).indicator (fun ξ => exp (a * ξ)) ξ :=
  ((integrableOn_exp_mul_Iic p 1).integrable_indicator measurableSet_Iic).const_mul c

theorem norm_left_le {x c ξ : ℝ} (h : |x| ≤ c) (z : 1 ≤ ξ → x = 0) (s : ℂ) :
    ‖x * Complex.exp (s * ξ)‖ ≤ c * (Iic 1).indicator (fun ξ => exp (s.re * ξ)) ξ := by
  by_cases l : ξ ≤ 1
  · simpa [l, Complex.norm_exp, exp_pos] using h
  · simp [l, z (le_of_not_ge l)]

namespace Left

theorem integrable (l : Left f) (p : 0 < s.re) : Integrable fun ξ : ℝ => f ξ * Complex.exp (s * ξ) :=
  have := l.continuous
  (integrable_left p _).mono' (by fun_prop) (.of_forall fun ξ => norm_left_le (l.bdd.choose_spec ξ) (l.zero ξ) s)

theorem add_right (l : Left f) {h : ℝ} (p : 0 ≤ h) : Left fun ξ => f (ξ + h) :=
  ⟨l.1.comp (by fun_prop), l.2.imp fun _ b _ => b _, fun _ _ => l.3 _ (by linarith)⟩

theorem analytic (l : Left f) : AnalyticOnNhd ℂ (lap f) {s | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd (fun s (p : 0 < s.re) => DifferentiableAt.differentiableWithinAt ?_) (isOpen_lt (by fun_prop) (by fun_prop))
  obtain ⟨c, b⟩ := l.bdd
  rw [lap_eq_mellin]
  refine mellin_differentiableAt_of_isBigO_rpow (ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi) (.of_bound 0 ?_) (lt_add_one _)
    (.of_bound c (.of_forall fun x => by simpa using b _)) p
  · exact (Complex.continuous_ofReal.comp l.1).comp_continuousOn (continuousOn_log.mono fun _ p => ne_of_gt p)
  · filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1] with x h using by simp [l.zero _ h]

theorem decay (K : NNReal) : ∃ C, ∀ f, Left f → LipschitzWith K f → ∀ t, ‖tilde f t‖ ^ 2 ≤ C / (1 + t ^ 2) := by
  refine ⟨4 * (K * ∫ ξ, (Iic 1).indicator (fun ξ => exp (1 / 2 * ξ)) ξ) ^ 2, fun f l k t => ?_⟩
  obtain ⟨s, e⟩ : ∃ s : ℂ, 1 / 2 + t * I = s := ⟨_, rfl⟩
  have re : s.re = 1 / 2 := by simp [← e]
  have p : 0 < s.re := by simp [re]
  have : ‖s‖ * ‖lap f s‖ ≤ K * ∫ ξ, (Iic 1).indicator (fun ξ => exp (s.re * ξ)) ξ := by
    have d := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-s)).cexp.mul_const (lap f s)).tendsto_slope_zero_right).norm
    refine le_trans (by simp) (le_of_tendsto d (eventually_nhdsWithin_of_forall fun h (q : 0 < h) => ?_))
    simp only [id, zero_add, ← lap_add_right, add_zero]
    rw [norm_smul, norm_inv, norm_of_nonneg q.le, inv_mul_le_iff₀ q, lap, lap, ← integral_sub ((l.add_right q.le).integrable p) (l.integrable p),
      ← mul_assoc, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_left p _) (.of_forall fun ξ => ?_)
    rw [← sub_mul, ← Complex.ofReal_sub]
    exact norm_left_le (by simpa [dist_eq, abs_of_pos q, mul_comm] using k.dist_le_mul (ξ + h) ξ)
      (fun a => by rw [l.zero _ a, l.zero _ (by linarith), sub_zero]) s
  have := pow_le_pow_left₀ (by positivity) this 2
  have n : ‖s‖ ^ 2 = 1 / 4 + t ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, ← e]; simp; ring
  rw [mul_pow, n, re] at this
  rw [le_div_iff₀ (by positivity), tilde, e, ← lap]
  nlinarith [sq_nonneg (‖lap f s‖ * t)]

theorem tilde_hasLogShiftSum (l : Left f) (k : Left Φ) (h : ∀ ξ, HasLogShiftSum f ξ (Φ ξ)) {t} (z : zetaOrder t ≠ 0) : tilde Φ t = 0 := by
  have e {s : ℂ} (p : 1 < s.re) : lap Φ s = riemannZeta s * lap f s := by
    have w (n : ℕ) : Complex.exp (-s * log (n + 1)) = 1 / (n + 1 : ℂ) ^ s := by
      rw [Complex.cpow_def_of_ne_zero n.cast_add_one_ne_zero, Complex.ofReal_log (by positivity)]; simp [Complex.exp_neg, mul_comm]
    have a := hasSum_integral_of_summable_integral_norm fun n : ℕ =>
      (l.add_right (log_nonneg (x := n + 1) (by simp))).integrable (zero_lt_one.trans p)
    simp only [fun ξ : ℝ => ((Complex.hasSum_ofReal.2 (h ξ)).mul_right (Complex.exp (s * ξ))).tsum_eq] at a
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow p, ← tsum_mul_right]
    simp only [← w, ← lap_add_right]
    refine (a ?_).tsum_eq.symm
    refine ((((summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 p)).norm).mul_right
      (∫ ξ : ℝ, ‖f ξ * Complex.exp (s * ξ)‖)).congr fun n => ?_
    rw [Nat.cast_succ, ← w, ← integral_add_right_eq_self _ (log (n + 1)), ← integral_const_mul]
    congr 1; ext ξ; rw [← norm_mul, mul_left_comm, ← Complex.exp_add, Complex.ofReal_add]; ring_nf
  have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := fun s => (s - 1) * lap Φ s) (g := fun s => riemannZeta₁ s * lap f s) (z₀ := 2)
    ((analyticOnNhd_id.sub analyticOnNhd_const).mul k.analytic) (.mul (fun s _ => differentiable_riemannZeta₁.analyticAt s) l.analytic)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) ?_ (x := 1 / 2 + t * I) (by simp)
  · have n : 1 / 2 + t * I ≠ 1 := fun h => by simpa using congrArg Complex.re h
    have z := apply_eq_zero_of_analyticOrderNatAt_ne_zero z
    rw [riemannZeta_eq_inv_sub_mul n, mul_eq_zero_iff_left (inv_ne_zero (sub_ne_zero.2 n))] at z
    simp only [z, zero_mul] at this
    exact (mul_eq_zero_iff_left (sub_ne_zero.2 n)).1 this
  · filter_upwards [(Complex.continuous_re.tendsto 2).eventually_const_lt (u := 1) (by simp)] with s p
    have n : s ≠ 1 := by rintro rfl; simp at p
    rw [e p, riemannZeta_eq_inv_sub_mul n, mul_assoc, mul_inv_cancel_left₀ (sub_ne_zero.2 n)]

end Left

theorem hasSum_plain (S : Spectrum Z) (b : IsBdd (plain Z A)) {x} :
    HasSum (fun p : (Z → ℂ) × ℝ => S.m p.1 p.2 * normSq p.1 p.2 (plain Z A)) x ↔ HasSum (fun t => zetaOrder t * ‖tilde A t‖ ^ 2) x := by
  have e (σ : URep Z) (t : ℝ) : σ.hat (1 / 2 + t * I) (plain Z A) = tilde A t • σ.mean fun _ => 1 := by
    simpa only [mul_one, Complex.ofReal_one] using! σ.hat_pos_mul (1 / 2 + t * I) A (c := fun _ => 1) (by simp)
  rw [← (Prod.mk_right_injective (1 : Z → ℂ)).hasSum_iff]
  · congr! 1; ext t
    have := (URep.one Z).normSq_eq_sum t b
    simp only [e, URep.one_char] at this
    simp [this, S.zeta, URep.mean_apply]
  · rintro ⟨χ, t⟩ n
    by_cases z : S.m χ t = 0
    · simp [z]
    obtain ⟨σ, i, rfl⟩ := S.irr z
    simp only [σ.normSq_eq_sum t b, e, i.mean_one (by simpa [eq_comm] using n)]; simp

theorem tame_plain [Riemann] (g : S.Gives 𝓔) (l : Lip A) (n : 0 ≤ A) (k : HasCompactSupport A) (z : ∀ ξ ≥ 1, A ξ = 0) :
    𝓔.Tame (plain Z A) ∧ 2 * 𝓔.E (plain Z A) = ∑' t, zetaOrder t * ‖tilde A t‖ ^ 2 := by
  have c : Continuous (plain Z A) := l.continuous.comp Z.continuous_pos
  have o : IsOpenProfile (plain Z A) := .of_continuous c (hasCompactSupport_comp_pos k) fun _ => n _
  have left : Left A := ⟨l.continuous, k.exists_bound_of_continuous l.continuous, z⟩
  obtain ⟨K, l⟩ := l
  obtain ⟨C, d⟩ := Left.decay K
  have s : Summable fun t => zetaOrder t * ‖tilde A t‖ ^ 2 := (Riemann.summable.mul_right C).of_nonneg_of_le (fun _ => by positivity) fun t => by
    grw [d A left l t]; exact le_of_eq (by ring)
  have f := g.fin o ((hasSum_plain S o.isBdd).2 s.hasSum).summable
  exact ⟨⟨f, c⟩, ((hasSum_plain S o.isBdd).1 (g.hasSum f)).tsum_eq.symm⟩

theorem Left.truncate [Riemann] (g : S.Gives 𝓔) (l : Left Φ) (k : Lip Φ) (n : 0 ≤ Φ) (z : ∀ t, zetaOrder t ≠ 0 → tilde Φ t = 0) (a : ℝ)
    {ε : ℝ} (p : 0 < ε) : ∃ Ψ, 𝓔.Tame (plain Z Ψ) ∧ 𝓔.E (plain Z Ψ) ≤ ε ∧ 0 ≤ Ψ ∧ Ψ ≤ Φ ∧ ∀ ξ ≥ a, Ψ ξ = Φ ξ := by
  obtain ⟨K, k⟩ := k
  obtain ⟨c, b⟩ := l.bdd
  let Ψ (m ξ : ℝ) := min (Φ ξ) (max (ξ + m) 0)
  have lip (m) : LipschitzWith (max K 1) (Ψ m) := k.min ((isometry_add_right m).lipschitzWith.max_const 0)
  have pos (m ξ) : 0 ≤ Ψ m ξ := le_min (n ξ) (le_max_right ..)
  have le (m ξ) : |Ψ m ξ| ≤ c := by rw [abs_of_nonneg (pos m ξ)]; exact min_le_of_left_le (le_of_abs_le (b ξ))
  have left (m) : Left (Ψ m) := ⟨(lip m).continuous, ⟨c, le m⟩, fun ξ h => by simp [Ψ, l.zero ξ h]⟩
  have eq {m ξ} (h : c - ξ ≤ m) : Ψ m ξ = Φ ξ := min_eq_left (le_max_of_le_left (by linarith [le_of_abs_le (b ξ)]))
  obtain ⟨C, d⟩ := Left.decay (max K 1)
  have t (t) : Tendsto (fun m => tilde (Ψ m) t) atTop (𝓝 (tilde Φ t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun m => ((left m).integrable (by simp)).1)
      (.of_forall fun m => .of_forall fun ξ => norm_left_le (le m ξ) ((left m).zero ξ) _) (integrable_left (by simp) c)
      (.of_forall fun ξ => tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [eventually_ge_atTop (c - ξ)] with m h using by rw [eq h]
  have := tendsto_tsum_of_dominated_convergence (Riemann.summable.mul_right C) (fun u => ((t u).norm.pow 2).const_mul (zetaOrder u : ℝ))
    (.of_forall fun m t => by rw [norm_of_nonneg (by positivity)]; grw [d _ (left m) (lip m) t]; exact le_of_eq (by ring))
  rw [tsum_congr (g := fun _ => 0) (f := fun t => zetaOrder t * ‖tilde Φ t‖ ^ 2) fun t => by simpa [or_iff_not_imp_left] using z t, tsum_zero] at this
  obtain ⟨m, small, large⟩ := ((this.eventually_lt_const p).and (eventually_ge_atTop (c - a))).exists
  obtain ⟨tame, e⟩ := tame_plain g ⟨_, lip m⟩ (pos m) (.intro (isCompact_Icc (a := -m) (b := 1)) fun ξ h => by
    rcases not_and_or.1 h with h | h
    · exact (min_le_of_right_le (max_le (by linarith) le_rfl)).antisymm (pos m ξ)
    · exact (left m).zero ξ (by linarith)) (left m).zero
  exact ⟨Ψ m, tame, by linarith, pos m, fun _ => min_le_left .., fun ξ h => eq (by linarith)⟩

end GaussianFoundations.Zeros.Binom
