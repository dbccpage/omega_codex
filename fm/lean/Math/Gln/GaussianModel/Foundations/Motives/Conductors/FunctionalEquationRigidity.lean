import Gln.GaussianModel.Foundations.Zeros.EulerProduct.Main

noncomputable section
namespace GaussianFoundations.Motives.Conductors
open Complex Filter Topology Set MeasureTheory ComplexConjugate Zeros LFun Zeta
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
variable {a b w : ℝ → ℂ} {d d' : ℝ} {s : ℂ} {r r' : ℕ} {Λ Λ' : ℂ → ℂ}

theorem ae_zero_of_real {μ : Measure ℝ} [SFinite μ] (i : Integrable w μ) (z : ∀ ξ ≤ 0, w ξ = 0)
    (h : ∀ s : ℂ, s.re = 0 → (∫ ξ, w ξ * exp (s * ξ) ∂μ).im = 0) : ∀ᵐ ξ ∂μ, 0 < ξ → w ξ = 0 := by
  refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (i.locallyIntegrable.locallyIntegrableOn _) fun A d c p => ?_
  obtain ⟨g, S, W⟩ := exists_waves (A := fun ξ => A ξ * Real.exp (-(2 * ξ))) (by fun_prop) c.mul_right
  have m := measurableEmbedding_neg (α := ℝ)
  have e := (W.swap (μ := μ) (w := fun ξ => w ξ * exp (2 * ξ)) (by simpa [mul_assoc, ← exp_add])).2
  have e' := (W.swap (μ := μ.map Neg.neg) (w := fun ξ => conj (w (-ξ)) * exp (2 * ξ)) (by
    simpa [mul_assoc, ← exp_add, m.integrable_map_iff, Function.comp_def] using conjCLE.toContinuousLinearMap.integrable_comp i)).2
  refine Eq.trans ?_ (e.trans (Eq.trans ?_ (e'.symm.trans (integral_eq_zero_of_ae (.of_forall fun ξ => ?_)))))
  · congr 1; ext ξ; simp [exp_neg]; field_simp
  · congr 1; ext y; congr 1
    simp only [mul_assoc, ← exp_add, ← add_mul]
    rw [← conj_eq_iff_im.2 (h _ (by simp [W.re])), m.integral_map, ← integral_conj]
    congr 1; ext ξ; simp only [map_mul, ← exp_conj, neg_neg]; congr 2; simp [Complex.ext_iff, W.re]
  · obtain l | l := lt_or_ge 0 ξ
    · simp [z _ (neg_nonpos.2 l.le)]
    · simp [image_eq_zero_of_notMem_tsupport fun m => l.not_gt (p m)]

def logLocalFactorProduct (a : ℝ → ℂ) (s : ℂ) : ℂ := LSeries (logCoeff a) s + arch k0 a s

structure Completes (a : ℝ → ℂ) (r : ℕ) (Λ : ℂ → ℂ) : Prop where
  measurable : Measurable a
  bound : ∃ d, ∀ ξ, ‖a ξ‖ ≤ d
  entire : Differentiable ℂ Λ
  one : Λ 1 ≠ 0
  symm : ∃ ε, ∀ s, Λ s = ε * conj (Λ (1 - conj s))
  eq : ∃ B A, ∀ s, 1 < s.re → Λ s = (s * (s - 1)) ^ r * exp (logLocalFactorProduct a s + B * s + A)

theorem completes_product {n : ℝ → ℕ} (h : Formula a d r fun t => n t) : Completes a r fun s => product (fun t => n t) (up s) := by
  have prod {u} := LFun.Sparse.product_eq_exp (n := fun t => n t) (u := u) h.sparse
  obtain ⟨B, A, e⟩ := h.second
  refine ⟨h.measurable, ⟨d, h.bound⟩, by simpa using (h.orderOne 0 0).1, by simp [prod (up_im (s := 1) (by norm_num))], ⟨1, fun s => ?_⟩, B, A, fun s l => ?_⟩
  · rw [one_mul, conj_product]; congr 1; simp [up, map_ofNat]; ring
  · simp only [prod (up_im' l), Int.cast_natCast, e s l, logLocalFactorProduct, exp_add, exp_nat_mul, exp_log (slitPlane_ne_zero (slit l).1),
      exp_log (slitPlane_ne_zero (slit l).2)]; ring

theorem logLocalFactorProduct_sub (m : Measurable a) (m' : Measurable b) (h : ∀ ξ, ‖a ξ‖ ≤ d) (h' : ∀ ξ, ‖b ξ‖ ≤ d') (l : 1 < s.re) :
    logLocalFactorProduct (a - b) s = logLocalFactorProduct a s - logLocalFactorProduct b s := by
  have p := one_pos.trans l
  simp only [logLocalFactorProduct, arch, Pi.sub_apply, sub_mul]
  rw [show logCoeff (a - b) = logCoeff a - logCoeff b from funext fun _ => mul_sub .., LSeries_sub (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_lt h l))
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_lt h' l)), integral_sub (dom_k0.integrable_mul m h p) (dom_k0.integrable_mul m' h' p)]
  ring

theorem abscissa_small (h : ∀ ξ, ‖b ξ‖ ≤ d) (z : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, b (Real.log (p ^ j : ℕ)) = 0) (l : 0 < s.re) :
    LSeries.abscissaOfAbsConv (logCoeff b) < s.re := by
  obtain ⟨N, z⟩ := eventually_atTop.1 z
  obtain ⟨x, p, l⟩ := exists_between l
  refine (LSeriesSummable.abscissaOfAbsConv_le (s := x) ?_).trans_lt (by simpa)
  have := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (F := ℝ)
    (f := ⟨⟨fun n => (n : ℝ) ^ (-x), by simp⟩, fun _ _ => by simp [Real.mul_rpow]⟩)
    (fun hp => by simpa [abs_of_nonneg, Real.rpow_nonneg] using Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hp.one_lt) (neg_neg_of_pos p)) N).2.summable
  refine ((summable_subtype_iff_indicator (f := fun n : ℕ => (n : ℝ) ^ (-x)).1 this).mul_left d).of_norm_bounded fun n => ?_
  by_cases m : n ∈ N.smoothNumbers
  · rw [indicator_of_mem m, LSeries.norm_term_eq, ite_eq_right m.1, Real.rpow_neg n.cast_nonneg, ofReal_re, ← div_eq_mul_inv, logCoeff, ← one_mul d]
    gcongr
    refine norm_mul_le_of_le ?_ (h _)
    rw [Complex.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log (by positivity)
  suffices logCoeff b n = 0 by simp [LSeries.term, this, m]
  by_cases q : IsPrimePow n
  · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff n).1 q
    refine mul_eq_zero_of_right _ (z p (not_lt.1 fun l => m (Nat.mem_smoothNumbers'.2 fun q hq k => ?_)) hp j hj)
    exact (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow k)).trans_lt l
  · simp [logCoeff, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 q]

theorem of_const_arg {G G₁ G₂ : ℂ → ℂ} {c : ℂ} (d₁ : ∀ s, 0 < s.re → HasDerivAt G (G₁ s) s) (d₂ : ∀ s, 0 < s.re → HasDerivAt G₁ (G₂ s) s)
    (e : ∀ t : ℝ, exp (G (1 / 2 + t * I) - conj (G (1 / 2 + t * I))) = c) (l : s.re = 1 / 2) : (G₁ s).re = 0 ∧ (G₂ s).im = 0 := by
  have D {F F' : ℂ → ℂ} (d : ∀ s, 0 < s.re → HasDerivAt F (F' s) s) (t : ℝ) : HasDerivAt (fun t : ℝ => F (1 / 2 + t * I)) (F' (1 / 2 + t * I) * I) t :=
    ((d _ (by simp)).comp (t : ℂ) ((hasDerivAt_mul_const I).const_add (1 / 2))).comp_ofReal
  have one (t : ℝ) : (G₁ (1 / 2 + t * I)).re = 0 := by
    have := ((D d₁ t).fun_sub (D d₁ t).star).cexp.unique ((hasDerivAt_const t c).congr_of_eventuallyEq (.of_forall e))
    simpa using congrArg im ((mul_eq_zero.1 this).resolve_left (exp_ne_zero _))
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, s = 1 / 2 + t * I := ⟨s.im, by simp [Complex.ext_iff, l]⟩
  exact ⟨one t, by
    simpa using (reCLM.hasFDerivAt.comp_hasDerivAt t (D d₂ t)).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq (.of_forall one))⟩

namespace Completes
variable (h : Completes a r Λ) (k : Completes b r' Λ') {G : ℂ → ℂ}
include h k

theorem eq_mul (d : DifferentiableOn ℂ G {s | 0 < s.re}) (e : ∀ s, 1 < s.re → (s * (s - 1)) ^ r' * Λ s = (s * (s - 1)) ^ r * (Λ' s * exp (G s)))
    (p : 0 < s.re) : Λ s = Λ' s * exp (G s) := by
  have d₁ := h.entire; have d₂ := k.entire
  have ext (i j : ℕ) (e : ∀ s, 1 < s.re → (s * (s - 1)) ^ i * Λ s = (s * (s - 1)) ^ j * (Λ' s * exp (G s))) :
      EqOn (fun s => (s * (s - 1)) ^ i * Λ s) (fun s => (s * (s - 1)) ^ j * (Λ' s * exp (G s))) {s | 0 < s.re} :=
    (DifferentiableOn.analyticOnNhd (by fun_prop) (isOpen_re 0)).eqOn_of_preconnected_of_eventuallyEq (z₀ := 2)
      (DifferentiableOn.analyticOnNhd (by fun_prop) (isOpen_re 0)) (convex_halfSpace_re_gt 0).isPreconnected (by simp)
      (((isOpen_re 1).eventually_mem (by simp)).mono e)
  obtain ⟨n, i, j, rfl, rfl, z⟩ : ∃ n i j, r' = n + i ∧ r = n + j ∧ (i = 0 ∨ j = 0) := ⟨min r r', r' - r, r - r', by omega⟩
  have E := ext i j fun s l => mul_left_cancel₀ (pow_ne_zero n (mul_ne_zero (slitPlane_ne_zero (slit l).1) (slitPlane_ne_zero (slit l).2)))
    (by linear_combination e s l)
  have : i = 0 ↔ j = 0 := by simpa [h.one, k.one, not_iff_not] using congrArg (· = 0) (E (x := 1) (by simp))
  simpa [show i = 0 by omega, show j = 0 by omega] using E p

theorem const_arg (d : ContinuousOn G {s | 0 < s.re}) (e : ∀ s, 0 < s.re → Λ s = Λ' s * exp (G s)) :
    ∃ c, ∀ t : ℝ, exp (G (1 / 2 + t * I) - conj (G (1 / 2 + t * I))) = c := by
  obtain ⟨ε, f⟩ := h.symm
  obtain ⟨ε', f'⟩ := k.symm
  have n : ε' ≠ 0 := left_ne_zero_of_mul (f' 1 ▸ k.one)
  have line : Continuous fun t : ℝ => 1 / 2 + t * I := by fun_prop
  have c := d.comp_continuous line (by simp)
  refine ⟨ε / ε', fun t => by_contra fun ne => k.one ?_⟩
  refine (k.entire.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ _)
    (((line.continuousWithinAt (x := t) (s := {t}ᶜ)).tendsto_nhdsWithin fun _ => by simp).frequently
      (Eventually.frequently (nhdsWithin_le_nhds (((c.sub c.star).cexp.continuousAt.eventually_ne ne).mono fun u ne => ?_)))) trivial
  have fix : 1 - conj (1 / 2 + u * I) = 1 / 2 + u * I := by simp [map_ofNat]; ring
  have f := f (1 / 2 + u * I); have f' := f' (1 / 2 + u * I)
  rw [fix] at f f'
  rw [e _ (by simp), map_mul] at f
  refine by_contra fun z => ne ?_
  change exp (G _ - conj (G _)) = _
  rw [exp_sub, div_eq_div_iff (exp_ne_zero _) n, exp_conj]
  exact mul_left_cancel₀ ((map_ne_zero conj).2 z) (by linear_combination f - exp (G (1 / 2 + u * I)) * f')

theorem rigid (z : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, a (Real.log (p ^ j : ℕ)) = b (Real.log (p ^ j : ℕ))) :
    (∀ n : ℕ, IsPrimePow n → a (Real.log n) = b (Real.log n)) ∧ ∃ C > 0, ∀ x > (0 : ℝ), ‖Λ x‖ = C * ‖Λ' x‖ := by
  obtain ⟨d, ha⟩ := h.bound; obtain ⟨d', hb⟩ := k.bound
  obtain ⟨B, A, e⟩ := h.eq; obtain ⟨B', A', e'⟩ := k.eq
  have m : Measurable (a - b) := h.measurable.sub k.measurable
  have bd ξ : ‖(a - b) ξ‖ ≤ d + d' := norm_sub_le_of_le (ha ξ) (hb ξ)
  have ab {s} := abscissa_small (s := s) bd (by simpa only [Pi.sub_apply, sub_eq_zero])
  have d₁ s (p : 0 < s.re) : HasDerivAt (fun s => logLocalFactorProduct (a - b) s + (B - B') * s + (A - A')) _ s :=
    (((LSeries_hasDerivAt (ab p)).fun_add (hasDerivAt_archimedean_k0 m bd p)).fun_add (hasDerivAt_const_mul _)).add_const _
  have d₂ (s : ℂ) (p : 0 < s.re) := ((LSeries_hasDerivAt (f := LSeries.logMul (logCoeff (a - b))) (by simpa using ab p)).fun_neg.fun_add
    (hasDerivAt_archimedean_k1 m bd p)).add_const (B - B')
  have D : DifferentiableOn ℂ _ {s : ℂ | 0 < s.re} := fun s p => (d₁ s p).differentiableAt.differentiableWithinAt
  have E s := h.eq_mul k (s := s) D fun s l => by
    rw [e s l, e' s l, logLocalFactorProduct_sub h.measurable k.measurable ha hb l, mul_assoc _ (exp _), ← exp_add]; ring_nf
  obtain ⟨c, arg⟩ := h.const_arg k D.continuousOn E
  have flat {s} := of_const_arg (s := s) d₁ d₂ arg
  have int {s : ℂ} (p : 0 < s.re) : Integrable (fun ξ => rampExponential s ξ * (a - b) ξ) primeMeasure :=
    integrable_primeMeasure.2 ⟨(dom_k2.integrable_mul m bd p).congr_fun eqOn_inv_smul_expTestFunction_k2.symm measurableSet_Ioi,
      (LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := LSeries.logMul (LSeries.logMul (logCoeff (a - b)))) (s := s) (by simpa using ab p)).norm.congr
        fun n => by rw [logMul_logMul, ← vonMangoldt_smul_expTestFunction_eq_term, norm_smul, Real.norm_of_nonneg vonMangoldt_nonneg]⟩
  have ae : ∀ᵐ ξ ∂primeMeasure, a ξ = b ξ := by
    filter_upwards [primeMeasure_ae_pos, ae_zero_of_real (int (s := 1 / 2) (by simp)) (fun ξ l => by simp [rampExponential, l]) fun s l => by
      simp only [mul_right_comm _ _ (exp _), expTestFunction_mul_exp]
      rw [integral_primeMeasure (int (by simp [l])), setIntegral_congr_fun measurableSet_Ioi eqOn_inv_smul_expTestFunction_k2, tsum_congr vonMangoldt_smul_expTestFunction_eq_term, add_comm]
      simpa only [neg_neg, logMul_logMul] using! (flat (s := 1 / 2 - s) (by simp [l])).2] with ξ p z
    simpa [rampExponential, p.not_ge, sub_eq_zero] using z p
  have atoms (n : ℕ) (q : IsPrimePow n) : a (Real.log n) = b (Real.log n) := by_contra fun ne => by
    simpa [primeMeasure_log q.ne_zero, (ArithmeticFunction.vonMangoldt_pos_iff.2 q).not_ge] using
      measure_mono_null (singleton_subset_iff.2 ne) (ae_iff.1 ae)
  have z₁ : logCoeff (a - b) = 0 := funext fun n => by
    by_cases q : IsPrimePow n <;> simp [logCoeff, atoms, ArithmeticFunction.vonMangoldt_eq_zero_iff, q]
  have z₂ k s : arch k (a - b) s = 0 := integral_eq_zero_of_ae (by
    filter_upwards [(ae_withDensity_iff (by fun_prop)).1 (ae_add_measure_iff.1 ae).1, ae_restrict_mem measurableSet_Ioi] with ξ e p
    simp [e (ENNReal.ofReal_pos.2 (inv_pos.2 (primeDensity_pos p))).ne'])
  have re : B.re - B'.re = 0 := by simpa [z₁, z₂, LSeries, LSeries.term, LSeries.logMul] using (flat (s := 1 / 2) (by simp)).1
  exact ⟨atoms, _, Real.exp_pos (A - A').re, fun x p => by simp [E x p, logLocalFactorProduct, z₁, z₂, norm_exp, re, mul_comm]⟩

end Completes
end GaussianFoundations.Motives.Conductors
