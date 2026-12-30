import Gln.GaussianModel.RankTwo.Square.Zeros.Bessel
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Growth
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.IntegratedFormula
import Gln.GaussianModel.MaassForms.RamanujanSelbergSatoTate.CharacterRelation.Order

noncomputable section
namespace RankTwoForms.FewZeros
open GaussianFoundations GaussianFoundations.Zeros.LFun GaussianFoundations.Statement Filter Topology Set Complex Metric Maass.Further.Relation
open ArithmeticFunction (vonMangoldt)
variable {K : Type} [Field K] [NumberField K] {ψ : Hecke K} {m : ℕ} {τ d : ℝ} {E : ℂ → ℂ} {a : ℝ → ℂ} {r c : ℂ} {n : ℝ → ℕ}

theorem hasOrder_entire (e : Differentiable ℂ E) (z : E c ≠ 0) (s) : HasOrder E s (analyticOrderNatAt E s) := by
  have := AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (y := s) (fun s _ => e.analyticAt s) isPreconnected_univ trivial trivial
    (((e.analyticAt c).analyticOrderAt_eq_zero.2 z).trans_ne ENat.zero_ne_top)
  exact ⟨(e.analyticAt s).meromorphicAt, by rw [(e.analyticAt s).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt this]; rfl⟩

theorem exists_count_hecke : ∃ C ≥ 0, ∀ (ψ : Hecke K) (T : ℝ), ∃ m τ E, ψ.IsPoleClearedLFunction m τ E ∧ ∀ F : Finset ℝ, (∀ t ∈ F, |t - T| ≤ 1 / 2) →
    ∑ t ∈ F, (analyticOrderNatAt E (1 / 2 + t * I) : ℝ) ≤ C * ψ.logCond (T * I) := by
  obtain ⟨C, pos, g⟩ := Hecke.exists_growth
  refine ⟨C * Real.log 7 / Real.log (15 / 8 / (7 / 4)), div_nonneg (by positivity) (Real.log_nonneg (by norm_num)), fun ψ T => ?_⟩
  obtain ⟨m, τ, E, h, le⟩ := g (ψ.twist (-T))
  have q : (ψ.twist (-T)).logCond 0 = ψ.logCond (T * I) := by simp [Hecke.logCond, Hecke.level, Hecke.twist_shift, add_comm]
  let G s := E (s + (-T : ℝ) * I)
  have k : ψ.IsPoleClearedLFunction m (τ + T) G := ⟨h.le, fun z => (ψ.twist_isPower (-T)).1 (by simpa [add_mul] using h.power z), h.mild.translate _, fun l => by
    simp only [G]; rw [h.eq (by simpa), ψ.twist_series]; push_cast; ring⟩
  refine ⟨_, _, _, k, fun F near => ?_⟩
  have z := k.ne_zero (s := 2 + T * I) (by simp)
  have an U : AnalyticOnNhd ℂ (fun s => G s * (G (2 + T * I))⁻¹) U := fun s _ => (k.mild.1.mul_const _).analyticAt s
  have o := ψ.half_le_logCond (T * I)
  have j := (an _).sum_divisor_le (c := 2 + T * I) (r := 7 / 4) (R := 15 / 8) (M := Real.exp (C * ψ.logCond (T * I) * Real.log 7)) (by norm_num) (by norm_num)
    (Real.one_le_exp (mul_nonneg (by nlinarith) (by positivity))) (by simp [z]) fun s e => by
      have e : ‖s + (-T : ℝ) * I - 2‖ = 15 / 8 := .trans (by push_cast; ring_nf) ((mem_sphere_iff_norm.1 e).trans (by norm_num))
      have b := abs_le.1 ((abs_re_le_norm _).trans e.le)
      rw [← div_eq_mul_inv, norm_div, div_le_iff₀ (norm_pos_iff.2 z), ← q]
      exact le _ _ _ (by simp at b ⊢; grind) (by simp) (by linarith [norm_sub_norm_le (s + (-T : ℝ) * I) 2, Complex.norm_two])
  rw [mul_inv_cancel₀ z, norm_one, div_one, Real.log_exp, mul_right_comm, mul_div_right_comm] at j
  have f := (MeromorphicOn.divisor (fun s => G s * (G (2 + T * I))⁻¹) _).finiteSupport (isCompact_closedBall (2 + T * I) |7 / 4|)
  rw [← tsum_eq_finsum (L := .unconditional _) f] at j
  have i := (summable_of_hasFiniteSupport (L := .unconditional _) f).sum_le_tsum (F.image fun t : ℝ => 1 / 2 + t * I) fun s _ => MeromorphicOn.AnalyticOnNhd.divisor_nonneg (an _) s
  rw [Finset.sum_image fun _ _ _ _ => by simp] at i
  refine le_of_eq_of_le ?_ ((Int.cast_le.2 i).trans j)
  refine (Finset.sum_congr rfl fun t m => ?_).trans (Int.cast_sum ..).symm
  rw [MeromorphicOn.divisor_apply (an _).meromorphicOn, ((hasOrder_entire k.mild.1 z _).mul (.zero analyticAt_const (inv_ne_zero z))).eq]; simp
  have := abs_le.1 (near t m)
  rw [mem_closedBall, dist_eq_re_im, Real.sqrt_le_left (abs_nonneg _)]; norm_num; nlinarith

theorem sum_sq_sub_le (f : Formula a d r fun t => n t) (h : ψ.IsPoleClearedLFunction m τ E) (same : ∀ᶠ p : ℕ in atTop, p.Prime → a (Real.log p) = ψ.coeff p) (F : Finset ℝ) :
    ∑ t ∈ F, (2 * (analyticOrderNatAt E (1 / 2 + t * I) - n t : ℝ)) ^ 2 ≤ (d + Module.finrank ℚ K) ^ 2 := by
  obtain ⟨B, first⟩ := f.first
  have e k : LSeries.logMul (logCoeff a) k = vonMangoldt k * a (Real.log k) := by
    obtain l | l := lt_or_ge k 2; · interval_cases k <;> simp
    rw [LSeries.logMul, logCoeff, ← mul_assoc, ← natCast_log, ← ofReal_mul, mul_div_cancel₀ _ (Real.log_pos (mod_cast l)).ne']
  have la k : ‖LSeries.logMul (logCoeff a) k‖ ≤ vonMangoldt k * d := e k ▸ norm_mul_le_of_le (Complex.norm_of_nonneg (by simp)).le (f.bound _)
  let b := LSeries.logMul (logCoeff a) - ψ.mangoldt
  have l k : ‖b k‖ ≤ vonMangoldt k * (d + Module.finrank ℚ K) := (norm_sub_le_of_le (la k) (ψ.norm_mangoldt k)).trans (mul_add ..).ge
  have l₂ k := ArithmeticFunction.vonMangoldt_apply_pow (n := k) two_ne_zero ▸ l (k ^ 2)
  obtain ⟨R, an, split⟩ := exists_squares l (same.mono fun p s q => by
    refine sub_eq_zero.2 ?_; rw [e, s q, ψ.mangoldt_prime q, ArithmeticFunction.vonMangoldt_apply_prime q])
  have sp : Sparse fun t => ((n t : ℤ) : ℂ) := f.sparse
  let G s := product (fun t => n t) (up s)
  have g s : AnalyticAt ℂ G s := (sp.analyticAt_product (.inr (by simp))).comp analyticAt_up
  have arch₁ (s : ℂ) (p : 1 / 2 ≤ s.re) : AnalyticAt ℂ (arch k1 a) s := DifferentiableOn.analyticAt
    (fun s p => (hasDerivAt_archimedean_k1 f.measurable f.bound p).differentiableAt.differentiableWithinAt) ((isOpen_re 0).mem_nhds (one_half_pos.trans_le p))
  let H s := r * (s⁻¹ + (s - 1)⁻¹) + arch k1 a s + B - m / (s - τ * I - 1) - R s
  let M s := logDeriv E s - logDeriv G s + H s
  have mer (s : ℂ) (p : 1 / 2 ≤ s.re) : MeromorphicAt M s := by
    have := (arch₁ s p).meromorphicAt; have := (an s p).meromorphicAt; have x := (g s).meromorphicAt; have y := (h.mild.1.analyticAt s).meromorphicAt
    exact ((y.deriv.div y).sub (x.deriv.div x)).add (by fun_prop)
  let W s := LSeries (fun k => b (k ^ 2)) (2 * s)
  have w (s : ℂ) (p : 1 / 2 < s.re) : AnalyticAt ℂ W s := (LSeries_analyticOnNhd _ (2 * s) ((LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (x := 1) fun y l => summable_of_le_mangoldt l₂ l).trans_lt (EReal.coe_lt_coe (by simp; linarith)))).comp (by fun_prop)
  have right (s : ℂ) (p : 1 < s.re) : W s = M s := by
    have k := ((sp.hasDerivAt_logProd (up_im' p)).comp s (hasDerivAt_up s)).cexp.congr_of_eventuallyEq (f₁ := G)
      (((isOpen_re 1).eventually_mem p).mono fun z p => sp.product_eq_exp (up_im' p))
    have : logDeriv G s = _ := .trans (by rw [logDeriv_apply, k.deriv, show G s = _ from sp.product_eq_exp (up_im' p)]; exact mul_div_cancel_left₀ _ (exp_ne_zero _)) (first s p)
    simp only [W, M, H]; rw [split s p, this, h.logDeriv_eq p, LSeries_sub (summable_of_le_mangoldt la p) (ψ.summable_mangoldt p)]; ring
  have left (s : ℂ) (p : 1 / 2 < s.re) (k : AnalyticAt ℂ M s) : W s = M s := by
    have := not_imp_not.1 (MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (y := 2) (U := {s : ℂ | 1 / 2 < s.re}) (fun s p => (w s p).meromorphicAt.sub (mer s p.out.le))
      (convex_halfSpace_re_gt (1 / 2)).isPreconnected p (by norm_num)) (meromorphicOrderAt_eq_top_iff.2 (eventually_nhdsWithin_of_eventually_nhds
        (((isOpen_re 1).eventually_mem (by simp)).mono fun z p => sub_eq_zero.2 (right z p))))
    exact tendsto_nhds_unique_of_eventuallyEq (w s p).continuousAt.continuousWithinAt k.continuousAt.continuousWithinAt
      ((meromorphicOrderAt_eq_top_iff.1 this).mono fun _ => sub_eq_zero.1)
  refine bessel l₂ (mul_right_injective₀ two_ne_zero) (fun t => ?_) F
  have p : 1 / 2 ≤ (1 / 2 + t * I).re := by simp
  have o : HasOrder G (1 / 2 + t * I) (n t) := ⟨(g _).meromorphicAt, by
    have u : up (1 / 2 + t * I) = t := by simp [up, mul_left_comm I]
    rw [(g _).meromorphicOrderAt_eq, show G = product _ ∘ up from rfl, analyticOrderAt_comp_of_deriv_ne_zero analyticAt_up (by simp [(hasDerivAt_up _).deriv]), u,
      f.sparse.order_product]; rfl⟩
  have c : ContinuousAt H (1 / 2 + t * I) := by
    have := (arch₁ _ p).continuousAt; have := (an _ p).continuousAt; fun_prop (disch := norm_num [Complex.ext_iff])
  have z : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := continuous_ofReal.continuousWithinAt
  have to' : Tendsto (fun ε : ℝ => 1 / 2 + t * I + ε / 2) (𝓝[>] 0) (𝓝[≠] (1 / 2 + t * I)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (z.div_const 2).const_add (1 / 2 + t * I), eventually_mem_nhdsWithin.mono fun ε p => by simpa using p.out.ne'⟩
  have lim := ((((hasOrder_entire h.mild.1 h.at_one _).residue.sub o.residue).comp to').const_mul 2).add (z.mul (c.continuousWithinAt.tendsto.comp to'))
  refine (lim.congr' ?_).trans (by simp)
  filter_upwards [eventually_mem_nhdsWithin, to'.eventually (mer _ p).eventually_analyticAt] with ε p k
  have := left _ (by simpa using p) k
  simp only [W, M] at this
  rw [show (1 + ε + (2 * t : ℝ) * I : ℂ) = 2 * (1 / 2 + t * I + ε / 2) by push_cast; ring, this]; simp only [Function.comp_apply]; ring

variable (K d) in
theorem exists_count : ∃ C ≥ 0, ∀ (ψ : Hecke K) {a r} {n : ℝ → ℕ}, Formula a d r (fun t => n t) → (∀ᶠ p : ℕ in atTop, p.Prime → a (Real.log p) = ψ.coeff p) →
    ∀ (T : ℝ) (F : Finset ℝ), (∀ t ∈ F, |t - T| ≤ 1 / 2) → ∑ t ∈ F, (n t : ℝ) ≤ C * ψ.logCond (T * I) := by
  obtain ⟨C, pos, count⟩ := exists_count_hecke (K := K)
  refine ⟨C + 2 * (d + Module.finrank ℚ K) ^ 2, by positivity, fun ψ a r n f same T F near => ?_⟩
  obtain ⟨m, τ, E, h, le⟩ := count ψ T
  have k (x y : ℕ) : (y : ℝ) ≤ x + (2 * (x - y : ℝ)) ^ 2 := mod_cast (by nlinarith [Int.le_self_sq (y - x), sq_nonneg (y - x : ℤ)] : (y : ℤ) ≤ x + (2 * (x - y : ℤ)) ^ 2)
  refine (Finset.sum_le_sum fun t _ => k (analyticOrderNatAt E (1 / 2 + (t : ℝ) * I)) _).trans ?_
  rw [Finset.sum_add_distrib]
  nlinarith [le F near, sum_sq_sub_le f h same F, ψ.half_le_logCond (T * I), sq_nonneg (d + Module.finrank ℚ K)]

end RankTwoForms.FewZeros
