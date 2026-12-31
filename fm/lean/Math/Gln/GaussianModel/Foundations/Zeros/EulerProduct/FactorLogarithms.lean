import Gln.GaussianModel.Foundations.Zeros.Statement

noncomputable section
namespace GaussianFoundations.Zeros.LFun
open Complex Filter Topology MeasureTheory Set Statement

theorem isOpen_re (δ : ℝ) : IsOpen {s : ℂ | δ < s.re} := isOpen_lt continuous_const continuous_re

def k0 (s : ℂ) (ξ : ℝ) : ℂ := ((s - 1) * exp (-ξ) + (exp (-s * ξ) - exp (-ξ)) / ξ) / (1 - exp (-2 * ξ))
def k1 (s : ℂ) (ξ : ℝ) : ℂ := (exp (-ξ) - exp (-s * ξ)) / (1 - exp (-2 * ξ))
def k2 (s : ℂ) (ξ : ℝ) : ℂ := ξ * exp (-s * ξ) / (1 - exp (-2 * ξ))

def arch (k : ℂ → ℝ → ℂ) (a : ℝ → ℂ) (s : ℂ) : ℂ := ∫ ξ in Ioi (0 : ℝ), a ξ * k s ξ

theorem factorAtInfinity_eq (a : ℝ → ℂ) (s : ℂ) : factorAtInfinity a s = exp (arch k0 a s) := by
  simp only [factorAtInfinity, arch, k0, mul_div_assoc]

theorem hasDerivAt_k0 {ξ : ℝ} (hξ : 0 < ξ) (s : ℂ) : HasDerivAt (k0 · ξ) (k1 s ξ) s := by
  have h : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
  refine (((((hasDerivAt_id' s).sub_const 1).mul_const _).fun_add
    ((((hasDerivAt_neg' s).mul_const _).cexp.sub_const _).div_const _)).div_const _).congr_deriv ?_
  unfold k1; congr 1; field_simp; ring

theorem hasDerivAt_k1 (ξ : ℝ) (s : ℂ) : HasDerivAt (k1 · ξ) (k2 s ξ) s :=
  ((((hasDerivAt_neg' s).mul_const _).cexp.const_sub _).div_const _).congr_deriv (by unfold k2; ring)

theorem norm_k2_le {ξ δ : ℝ} {s : ℂ} (hξ : 0 < ξ) (hs : δ ≤ s.re) : ‖k2 s ξ‖ ≤ (1 + ξ) * Real.exp (-δ * ξ) := by
  have h1 : Real.exp (-2 * ξ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : (2 * ξ + 1) * Real.exp (-2 * ξ) ≤ 1 := by
    grw [Real.add_one_le_exp]; rw [← Real.exp_add]; simp
  have h3 : (1 - exp (-2 * ξ) : ℂ) = (1 - Real.exp (-2 * ξ) : ℝ) := by push_cast; rfl
  rw [k2, h3, norm_div, norm_mul, Complex.norm_of_nonneg hξ.le, Complex.norm_of_nonneg (by linarith), norm_exp,
    mul_div_right_comm]
  gcongr
  · rw [div_le_iff₀ (by linarith)]; nlinarith [Real.exp_pos (-2 * ξ)]
  · simp; gcongr

structure Dom (k : ℂ → ℝ → ℂ) : Prop where
  measurable (s) : Measurable (k s)
  bound {δ : ℝ} (R : ℝ) : 0 < δ → ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
    ∀ s : ℂ, δ < s.re → dist s 1 < R → ∀ ξ > 0, ‖k s ξ‖ ≤ b ξ

theorem dom_k2 : Dom k2 where
  measurable s := by unfold k2; fun_prop
  bound {δ} R hδ := by
    refine ⟨fun ξ => (1 + 2 / δ) * Real.exp (-(δ / 2) * ξ),
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _, fun s hs _ ξ hξ => (norm_k2_le hξ hs.le).trans ?_⟩
    have : 1 + ξ ≤ (1 + 2 / δ) * Real.exp (δ / 2 * ξ) := by
      grw [← Real.add_one_le_exp]
      rw [show (1 + 2 / δ) * (δ / 2 * ξ + 1) = 1 + ξ + (δ / 2 * ξ + 2 / δ) by field_simp; ring]
      exact le_add_of_nonneg_right (by positivity)
    grw [this]; rw [mul_assoc, ← Real.exp_add]; exact le_of_eq (by ring_nf)

variable {k k' : ℂ → ℝ → ℂ} {a : ℝ → ℂ} {d : ℝ} {s : ℂ}

theorem Dom.prim (h : Dom k') (hm : ∀ s, Measurable (k s)) (h1 : ∀ ξ, k 1 ξ = 0)
    (hd : ∀ ξ > 0, ∀ s, HasDerivAt (k · ξ) (k' s ξ) s) : Dom k where
  measurable := hm
  bound {δ} R hδ := by
    obtain ⟨b, hb, h⟩ := h.bound R (lt_min hδ one_half_pos)
    refine ⟨fun ξ => b ξ * R, hb.mul_const _, fun s hs hR ξ hξ => ?_⟩
    have hs' : min δ (1 / 2) < s.re := (min_le_left _ _).trans_lt hs
    have := ((convex_halfSpace_re_gt (min δ (1 / 2))).inter (convex_ball 1 R)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hd ξ hξ s).hasDerivWithinAt) (fun s hs => h s hs.1 hs.2 ξ hξ) (x := 1) (y := s)
      ⟨by norm_num, by simpa using dist_nonneg.trans_lt hR⟩ ⟨hs', hR⟩
    rw [h1, sub_zero, ← dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left hR.le ((norm_nonneg _).trans (h s hs' hR ξ hξ)))

theorem dom_k1 : Dom k1 := dom_k2.prim (by unfold k1; fun_prop) (by simp [k1]) fun ξ _ => hasDerivAt_k1 ξ

theorem dom_k0 : Dom k0 := dom_k1.prim (by unfold k0; fun_prop) (by simp [k0]) fun _ => hasDerivAt_k0

theorem Dom.integrable (h : Dom k) (hs : 0 < s.re) : IntegrableOn (k s) (Ioi 0) := by
  obtain ⟨b, hb, h'⟩ := h.bound (dist s 1 + 1) (half_pos hs)
  exact hb.mono' (h.measurable s).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi (h' s (half_lt_self hs) (lt_add_one _)))

theorem Dom.integrable_mul (h : Dom k) (hm : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 0 < s.re) :
    IntegrableOn (fun ξ => a ξ * k s ξ) (Ioi 0) :=
  (h.integrable hs).bdd_mul hm.aestronglyMeasurable (.of_forall ha)

theorem Dom.hasDerivAt (h : Dom k) (h' : Dom k') (hd : ∀ ξ > 0, ∀ s, HasDerivAt (k · ξ) (k' s ξ) s)
    (hm : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 0 < s.re) : HasDerivAt (arch k a) (arch k' a s) s := by
  obtain ⟨b, hb, hk⟩ := h'.bound (dist s 1 + 1) (half_pos hs)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun s ξ => a ξ * k' s ξ)
    (((isOpen_re (s.re / 2)).inter (Metric.isOpen_ball (x := 1) (ε := dist s 1 + 1))).mem_nhds
      ⟨half_lt_self hs, by simp⟩)
    (.of_forall fun s => (hm.mul (h.measurable s)).aestronglyMeasurable) (h.integrable_mul hm ha hs)
    (hm.mul (h'.measurable s)).aestronglyMeasurable ?_ (hb.const_mul d) ?_).2
  all_goals refine ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ z hz => ?_
  · exact norm_mul_le_of_le (ha ξ) (hk z hz.1 hz.2 ξ hξ)
  · exact (hd ξ hξ z).const_mul _

theorem hasDerivAt_archimedean_k0 (hm : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 0 < s.re) :
    HasDerivAt (arch k0 a) (arch k1 a s) s := dom_k0.hasDerivAt dom_k1 (fun _ => hasDerivAt_k0) hm ha hs

theorem hasDerivAt_archimedean_k1 (hm : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 0 < s.re) :
    HasDerivAt (arch k1 a) (arch k2 a s) s := dom_k1.hasDerivAt dom_k2 (fun ξ _ => hasDerivAt_k1 ξ) hm ha hs

theorem norm_archimedean_k2_le (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 1 < s.re) : ‖arch k2 a s‖ ≤ d / (s.re - 1) := by
  have h : -(s.re - 1) < 0 := by linarith
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi h 0).const_mul d)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ => norm_mul_le_of_le (ha ξ) ?_)).trans ?_
  · grw [norm_k2_le hξ le_rfl, add_comm 1, Real.add_one_le_exp, ← Real.exp_add]; exact le_of_eq (by ring_nf)
  · rw [integral_const_mul, integral_exp_mul_Ioi h, neg_div_neg_eq]; simp [div_eq_mul_inv]

def loc (b : ℕ → ℂ) (p : ℕ) (s : ℂ) : ℂ := ∑' j : ℕ+, b j / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s)

theorem factorAt_eq (a : ℝ → ℂ) (p : ℕ) (s : ℂ) : factorAt a p s = exp (loc (fun j => a (j * Real.log p)) p s) := rfl

theorem differentiableOn_loc {b : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (hb : ∀ j, 0 < j → ‖b j‖ ≤ d) :
    DifferentiableOn ℂ (loc b p) {s | 0 < s.re} := by
  intro s (hs : 0 < s.re)
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu := ((summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg h1 (neg_neg_of_pos (half_pos hs)))).mul_left d).comp_injective PNat.coe_injective
  refine ((differentiableOn_tsum_of_summable_norm hu (fun j => ?_) (isOpen_re (s.re / 2)) fun j z hz => ?_).differentiableAt
    ((isOpen_re _).mem_nhds (half_lt_self hs))).differentiableWithinAt
  · exact (DifferentiableOn.const_cpow (by fun_prop) (.inl h0)).const_mul _
  · have hj : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast j.2
    refine norm_mul_le_of_le ?_ ?_
    · rw [norm_div, Complex.norm_natCast]; exact (div_le_self (norm_nonneg _) hj).trans (hb j j.2)
    · rw [norm_natCast_cpow_of_pos hp.pos, ← Real.rpow_mul_natCast (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le h1.le ?_
      have : s.re / 2 < z.re := hz
      simp; nlinarith

def logCoeff (a : ℝ → ℂ) (k : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt k / Real.log k : ℝ) * a (Real.log k)

theorem abscissa_lt (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 1 < s.re) : LSeries.abscissaOfAbsConv (logCoeff a) < s.re := by
  refine (LSeries.abscissaOfAbsConv_le_of_le_const ⟨1 * d, fun k _ => norm_mul_le_of_le ?_ (ha _)⟩).trans_lt
    (by exact_mod_cast hs)
  rw [Complex.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
  exact div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log (by positivity)

theorem logMul_logMul (a : ℝ → ℂ) : LSeries.logMul (LSeries.logMul (logCoeff a)) =
    fun k => ArithmeticFunction.vonMangoldt k * Real.log k * a (Real.log k) := by
  ext k
  simp only [LSeries.logMul, logCoeff, ofReal_div, natCast_log]
  by_cases h : log (k : ℂ) = 0
  · simp [h]
  · field_simp

theorem hasSum_loc (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => loc (fun j => a (j * Real.log p)) p s) (LSeries (logCoeff a) s) := by
  have inj : Function.Injective fun x : Nat.Primes × ℕ+ => (x.1 : ℕ) ^ (x.2 : ℕ) := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    obtain ⟨h, h'⟩ := p.2.pow_inj' q.2 i.ne_zero j.ne_zero h
    exact Prod.ext (Subtype.ext h) (PNat.eq h')
  have h := (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_lt ha hs)).hasSum
  rw [← inj.hasSum_iff] at h
  · refine h.prod_fiberwise fun p => ?_
    convert (h.summable.prod_factor p).hasSum using 1
    refine tsum_congr fun j => ?_
    have hl : (Real.log p : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
    simp only [Function.comp, LSeries.term_of_ne_zero (pow_ne_zero _ p.2.ne_zero), logCoeff,
      ArithmeticFunction.vonMangoldt_apply_pow j.ne_zero, ArithmeticFunction.vonMangoldt_apply_prime p.2,
      Nat.cast_pow, Real.log_pow, ofReal_div, ofReal_mul, ofReal_natCast, neg_mul, cpow_neg, natCast_cpow_natCast_mul]
    field_simp
  · intro k hk
    have : ArithmeticFunction.vonMangoldt k = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.2 fun h => by
      obtain ⟨p, j, hp, hj, h⟩ := (isPrimePow_nat_iff k).1 h
      exact hk ⟨(⟨p, hp⟩, ⟨j, hj⟩), h⟩
    simp [LSeries.term, logCoeff, this]

theorem hasProd_factorAt (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 1 < s.re) (N : ℕ) :
    HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} => factorAt a p s)
      (exp (LSeries (logCoeff a) s) / ∏ p ∈ N.primesBelow, factorAt a p s) := by
  simp only [factorAt_eq, ← exp_sum, ← exp_sub]
  let f (p : ℕ) := loc (fun j => a (j * Real.log p)) p s
  refine HasSum.cexp ((hasSum_subtype_iff_indicator (s := {p : ℕ | p.Prime ∧ N ≤ p}) (f := f)).2 ?_)
  have h1 := (hasSum_subtype_iff_indicator (s := {p : ℕ | p.Prime}) (f := f)).1 (hasSum_loc ha hs)
  refine (h1.sub (hasSum_subtype_iff_indicator.1 (Finset.hasSum N.primesBelow f))).congr_fun fun p => ?_
  by_cases hp : p.Prime <;> by_cases hN : N ≤ p <;> simp [Nat.mem_primesBelow, hp, hN, ← not_le]

end GaussianFoundations.Zeros.LFun
