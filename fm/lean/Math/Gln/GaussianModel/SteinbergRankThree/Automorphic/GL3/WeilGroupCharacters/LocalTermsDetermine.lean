import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.Rigidity

noncomputable section
namespace AutomorphicGLn.Input
open Complex ComplexConjugate Filter Topology Set GaussianFoundations.Zeros.LFun

variable {G G' Λ : ℂ → ℂ} {t t' : ℕ → ℕ → ℂ} {d x x' : ℝ} {m m' : ℤ} {s : ℂ} {c : ℝ → ℂ}

theorem summable_primes (hc : ∀ ξ, ‖c ξ‖ ≤ d) (hs : 1 < s.re) : LSeriesSummable (LSeries.logMul (logCoeff c)) s :=
  LSeriesSummable_logMul_of_lt_re (abscissa_lt hc hs)

theorem norm_logCoeff_le (hc : ∀ ξ, ‖c ξ‖ ≤ d) (q : ℕ) : ‖logCoeff c q‖ ≤ d := by
  refine (norm_mul_le_of_le ?_ (hc _)).trans_eq (one_mul d)
  rw [Complex.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
  exact div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log (by positivity)

theorem abscissa_le_zero (hc : ∀ ξ, ‖c ξ‖ ≤ d) (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j → c (j * Real.log p) = 0) :
    LSeries.abscissaOfAbsConv (logCoeff c) ≤ (0 : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
  have := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := ⟨⟨fun q : ℕ => (q : ℝ) ^ (-y), by simp⟩, by simp [Real.mul_rpow]⟩) (fun {p} hp =>
      (Real.norm_of_nonneg (Real.rpow_nonneg p.cast_nonneg _)).trans_lt
        (Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hp.one_lt) (by simpa))) N).2.summable
  refine ((summable_subtype_iff_indicator (f := fun q : ℕ => (q : ℝ) ^ (-y)) |>.1 this).mul_left d).of_norm_bounded fun q => ?_
  by_cases sm : q ∈ N.smoothNumbers
  · rw [LSeries.norm_term_eq, ite_eq_right sm.1, indicator_of_mem sm, Real.rpow_neg q.cast_nonneg]
    exact mul_le_mul_of_nonneg_right (norm_logCoeff_le hc q) (by positivity)
  suffices logCoeff c q = 0 by simp [LSeries.term, this, sm]
  by_cases pp : IsPrimePow q
  · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff _).1 pp
    simp [logCoeff, hN p (not_lt.1 fun h => sm (Nat.mem_smoothNumbers'.2 fun l hl dv =>
      (Nat.le_of_dvd hp.pos (hl.dvd_of_dvd_pow dv)).trans_lt h)) hp j hj]
  · simp [logCoeff, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 pp]

structure Expands (G : ℂ → ℂ) (t : ℕ → ℕ → ℂ) : Prop extends Skew G where
  eq : ∃ (a c : ℝ → ℂ) (d e : ℝ) (B : ℂ), Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ d) ∧ (∀ ξ, ‖c ξ‖ ≤ e) ∧
    (∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → c (j * Real.log p) = t p j) ∧
    ∀ s : ℂ, 2 < s.re → G s = arch k1 a s - LSeries (LSeries.logMul (logCoeff c)) s + B

def Agree (t t' : ℕ → ℕ → ℂ) : Prop := ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j, 0 < j → t p j = t' p j

theorem Agree.symm (h : Agree t t') : Agree t' t := h.mono fun _ h hp j hj => (h hp j hj).symm

theorem Agree.trans {u} (h : Agree t t') (h' : Agree t' u) : Agree t u :=
  (h.and h').mono fun _ h hp j hj => (h.1 hp j hj).trans (h.2 hp j hj)

theorem Expands.sub (h : Expands G t) (h' : Expands G' t') : Expands (G - G') (t - t') := by
  obtain ⟨a, c, d, e, B, am, ha, hc, ht, hG⟩ := h.eq
  obtain ⟨a', c', d', e', B', am', ha', hc', ht', hG'⟩ := h'.eq
  refine ⟨h.1.sub h'.1, a - a', c - c', _, _, B - B', am.sub am', fun ξ => norm_sub_le_of_le (ha ξ) (ha' ξ),
    fun ξ => norm_sub_le_of_le (hc ξ) (hc' ξ), fun p hp j hj => congrArg₂ (· - ·) (ht p hp j hj) (ht' p hp j hj), fun s hs => ?_⟩
  rw [Pi.sub_apply, hG s hs, hG' s hs, show arch k1 (a - a') s = arch k1 a s - arch k1 a' s by
      simpa only [arch, Pi.sub_apply, sub_mul] using
        MeasureTheory.integral_sub (dom_k1.integrable_mul am ha (two_pos.trans hs)) (dom_k1.integrable_mul am' ha' (two_pos.trans hs)),
    show LSeries.logMul (logCoeff (c - c')) = LSeries.logMul (logCoeff c) - LSeries.logMul (logCoeff c') by
      ext; simp only [LSeries.logMul, logCoeff, Pi.sub_apply]; ring,
    LSeries_sub (summable_primes hc (by linarith)) (summable_primes hc' (by linarith))]
  ring

theorem Expands.compare (h : Expands G t) (h' : Expands G' t') (e : Agree t t') :
    (∀ p, p.Prime → ∀ j, 0 < j → t p j = t' p j) ∧ ∃ C : ℂ, C.re = 0 ∧ ∀ s : ℂ, 2 < s.re → G s - G' s = C := by
  obtain ⟨sk, a, c, _, _, B, am, ha, hc, ht, hG⟩ := h.sub h'
  refine (sk.rigid am ha ?_ hG).imp_left fun H p hp j hj => ?_
  · rw [LSeries.abscissaOfAbsConv_logMul]
    exact abscissa_le_zero hc (e.mono fun p h hp j hj => (ht p hp j hj).trans (sub_eq_zero.2 (h hp j hj)))
  · simpa only [LSeries.logMul, ← natCast_log, logCoeff, Nat.cast_pow (α := ℝ), Real.log_pow, ht p hp j hj,
      ArithmeticFunction.vonMangoldt_apply_pow hj.ne', ArithmeticFunction.vonMangoldt_apply_prime hp, mul_eq_zero,
      ofReal_eq_zero, div_eq_zero_iff, (Real.log_pos (Nat.one_lt_cast.2 hp.one_lt)).ne', Nat.cast_eq_zero, hj.ne', false_or,
      Pi.sub_apply, sub_eq_zero] using H (p ^ j) (Nat.one_lt_pow hj.ne' hp.one_lt)

theorem Expands.re_eq (h : Expands G t) (h' : Expands G' t') (e : Agree t t') (hs : 2 < s.re) : (G s).re = (G' s).re := by
  obtain ⟨-, C, h0, hC⟩ := h.compare h' e
  rwa [← hC s hs, sub_re, sub_eq_zero] at h0

theorem skew_logDeriv {ε : ℂ} (h : Meromorphic Λ) (n : ε ≠ 0) (e : Λ =ᶠ[codiscrete ℂ] fun s => ε * conj (Λ (1 - conj s))) : Skew (logDeriv Λ) := by
  refine ⟨h.logDeriv, (logDeriv_congr_nhdsNE (nhdsNE_le_codiscrete _ e)).trans (.of_forall fun s => ?_)⟩
  refine (logDeriv_const_mul (f := mirror Λ) s ε n).trans ?_
  simp [logDeriv_apply, deriv_mirror, mirror, neg_div]

def Fits (t : ℕ → ℕ → ℂ) (m : ℤ) (x : ℝ) : Prop := ∃ G, Expands G t ∧ Tendsto (fun s => (s - 1) * G s) (𝓝[≠] 1) (𝓝 m) ∧ (G 10).re = x

theorem Expands.fits (h : Expands (logDeriv Λ) t) (k : Meromorphic Λ) : Fits t (meromorphicOrderAt Λ 1).untop₀ (logDeriv Λ 10).re := by
  refine ⟨_, h, ?_, rfl⟩
  cases o : meromorphicOrderAt Λ 1 with
  | top => exact tendsto_nhds_of_eventually_eq ((logDeriv_congr_nhdsNE (meromorphicOrderAt_eq_top_iff.1 o)).mono fun s e => by simp [e])
  | coe n =>
    obtain ⟨g, hg, g0, eq⟩ := (meromorphicOrderAt_eq_int_iff (k 1)).1 o
    have c : ContinuousAt (logDeriv g) 1 := hg.deriv.continuousAt.div hg.continuousAt g0
    have c : ContinuousAt (fun s => (s - 1) * logDeriv g s + n) 1 := by fun_prop
    refine ((c.tendsto.mono_left nhdsWithin_le_nhds).mono_right (by simp)).congr' ?_
    filter_upwards [logDeriv_congr_nhdsNE eq, nhdsWithin_le_nhds (hg.eventually_analyticAt.and (hg.continuousAt.eventually_ne g0)),
      self_mem_nhdsWithin] with s e a ne
    replace ne : s - 1 ≠ 0 := sub_ne_zero.2 ne
    simp only [e, smul_eq_mul]
    rw [logDeriv_fun_mul (f := fun s => (s - 1) ^ n) s (zpow_ne_zero _ ne) a.2 (.zpow (by fun_prop) (.inl ne)) a.1.differentiableAt, logDeriv_fun_zpow (by fun_prop),
      show logDeriv (· - 1) s = (s - 1)⁻¹ by simp [logDeriv_apply]]
    field_simp; ring

theorem Fits.sub : Fits t m x → Fits t' m' x' → Fits (t - t') (m - m') (x - x') := fun ⟨_, h, l, e⟩ ⟨_, h', l', e'⟩ =>
  ⟨_, h.sub h', by simpa [mul_sub] using l.sub l', by simp [e, e']⟩

theorem Fits.unique : Fits t m x → Fits t' m' x' → Agree t t' → m = m' ∧ x = x' ∧ ∀ p, p.Prime → ∀ j, 0 < j → t p j = t' p j := by
  rintro ⟨G, h, l, rfl⟩ ⟨G', h', l', rfl⟩ a
  obtain ⟨e, C, -, hC⟩ := h.compare h' a
  refine ⟨?_, h.re_eq h' a (by norm_num), e⟩
  have c : ContinuousAt (fun s => (s - 1) * C) 1 := by fun_prop
  simpa [sub_eq_zero] using tendsto_nhds_unique_of_eventuallyEq (l.sub l') (c.tendsto.mono_left nhdsWithin_le_nhds) <|
    (germ_eq (z := 1) (.const C) (h.sub h').meromorphic hC (by simp)).mono fun s e => (mul_sub ..).symm.trans (congrArg _ e)

end AutomorphicGLn.Input
