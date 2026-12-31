import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters

noncomputable section
namespace Automorphic.Local
open GaussianFoundations Complex Filter Topology Set MeasureTheory ComplexConjugate Zeros LFun Zeta Motives.Conductors
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
variable {a b : ℝ → ℂ} {B B' : ℂ} {Λ Λ' G : ℂ → ℂ}

def symmetric : Submonoid (ℂ → ℂ) where
  carrier := {Λ | Differentiable ℂ Λ ∧ Λ 2 ≠ 0 ∧ ∃ ε, ∀ s, Λ s = ε * conj (Λ (1 - conj s))}
  one_mem' := ⟨differentiable_const 1, one_ne_zero, 1, by simp⟩
  mul_mem' := fun ⟨d, n, ε, e⟩ ⟨d', n', ε', e'⟩ => ⟨d.mul d', mul_ne_zero n n', ε * ε', fun s => by
    simp only [Pi.mul_apply, map_mul]; rw [e s, e' s]; ring⟩

theorem poles_mem (m : Multiset ℝ) : (fun s => (m.map fun τ : ℝ => (s - τ * I) * (s - τ * I - 1)).prod) ∈ symmetric := by
  induction m using Multiset.induction with
  | empty => exact one_mem _
  | cons τ m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact symmetric.mul_mem (x := fun s => (s - τ * I) * (s - τ * I - 1)) ⟨by fun_prop, Statement.Hecke.den_ne' (by simp), 1, fun s => by simp; ring⟩ ih

theorem const_arg (h : Λ ∈ symmetric) (k : Λ' ∈ symmetric) (d : DifferentiableOn ℂ G {s | 0 < s.re}) (e : ∀ s, 1 < s.re → Λ s = Λ' s * exp (G s)) :
    ∃ c, ∀ t : ℝ, exp (G (1 / 2 + t * I) - conj (G (1 / 2 + t * I))) = c := by
  obtain ⟨d₁, -, ε, f⟩ := h
  obtain ⟨d₂, two, ε', f'⟩ := k
  replace e := (d₁.differentiableOn.analyticOnNhd (isOpen_re 0)).eqOn_of_preconnected_of_eventuallyEq (z₀ := 2)
    ((d₂.differentiableOn.fun_mul d.cexp).analyticOnNhd (isOpen_re 0)) (convex_halfSpace_re_gt 0).isPreconnected (by simp)
    (((isOpen_re 1).eventually_mem (by simp)).mono e)
  have n : ε' ≠ 0 := left_ne_zero_of_mul (f' 2 ▸ two)
  have line : Continuous fun t : ℝ => 1 / 2 + t * I := by fun_prop
  have c := d.continuousOn.comp_continuous line (by simp)
  refine ⟨ε / ε', fun t => by_contra fun ne => two ?_⟩
  refine (d₂.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ _)
    (((line.continuousWithinAt (x := t) (s := {t}ᶜ)).tendsto_nhdsWithin fun _ => by simp).frequently
      (Eventually.frequently (nhdsWithin_le_nhds (((c.sub c.star).cexp.continuousAt.eventually_ne ne).mono fun u ne => ?_)))) trivial
  have fix : 1 - conj (1 / 2 + u * I) = 1 / 2 + u * I := by simp [map_ofNat]; ring
  have f := f (1 / 2 + u * I); have f' := f' (1 / 2 + u * I)
  rw [fix] at f f'
  rw [e (by simp), map_mul] at f
  refine by_contra fun z => ne ?_
  change exp (G _ - conj (G _)) = _
  rw [exp_sub, div_eq_div_iff (exp_ne_zero _) n, exp_conj]
  exact mul_left_cancel₀ ((map_ne_zero conj).2 z) (by linear_combination f - exp (G (1 / 2 + u * I)) * f')

def HasScale (a : ℝ → ℂ) (B : ℂ) : Prop := Measurable a ∧ (∃ d, ∀ ξ, ‖a ξ‖ ≤ d) ∧
  ∃ Λ ∈ symmetric, ∃ P ∈ symmetric, ∃ A, ∀ s, 1 < s.re → Λ s = P s * exp (logLocalFactorProduct a s + B * s + A)

theorem HasScale.rigid (h : HasScale a B) (k : HasScale b B') (z : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, a (Real.log (p ^ j : ℕ)) = b (Real.log (p ^ j : ℕ))) :
    (∀ n : ℕ, IsPrimePow n → a (Real.log n) = b (Real.log n)) ∧ (∀ᵐ ξ ∂volume.restrict (Ioi 0), a ξ = b ξ) ∧ B.re = B'.re := by
  obtain ⟨ma, ⟨d, ha⟩, Λ, h, P, hP, A, e⟩ := h; obtain ⟨mb, ⟨d', hb⟩, Λ', k, P', kP, A', e'⟩ := k
  have m : Measurable (a - b) := ma.sub mb
  have bd ξ : ‖(a - b) ξ‖ ≤ d + d' := norm_sub_le_of_le (ha ξ) (hb ξ)
  have ab {s} := abscissa_small (s := s) bd (by simpa only [Pi.sub_apply, sub_eq_zero])
  have d₁ s (p : 0 < s.re) : HasDerivAt (fun s => logLocalFactorProduct (a - b) s + (B - B') * s + (A - A')) _ s :=
    (((LSeries_hasDerivAt (ab p)).fun_add (hasDerivAt_archimedean_k0 m bd p)).fun_add (hasDerivAt_const_mul _)).add_const _
  have d₂ (s : ℂ) (p : 0 < s.re) := ((LSeries_hasDerivAt (f := LSeries.logMul (logCoeff (a - b))) (by simpa using ab p)).fun_neg.fun_add
    (hasDerivAt_archimedean_k1 m bd p)).add_const (B - B')
  obtain ⟨c, arg⟩ := const_arg (mul_mem h kP) (mul_mem k hP) (fun s p => (d₁ s p).differentiableAt.differentiableWithinAt) fun s l => by
    simp only [Pi.mul_apply, e s l, e' s l, logLocalFactorProduct_sub ma mb ha hb l, sub_mul, exp_add, exp_sub]; field_simp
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
    simpa [primeMeasure_log q.ne_zero, (ArithmeticFunction.vonMangoldt_pos_iff.2 q).not_ge] using measure_mono_null (singleton_subset_iff.2 ne) (ae_iff.1 ae)
  replace ae : ∀ᵐ ξ ∂volume.restrict (Ioi 0), a ξ = b ξ := by
    filter_upwards [(ae_withDensity_iff (by fun_prop)).1 (ae_add_measure_iff.1 ae).1, ae_restrict_mem measurableSet_Ioi] with ξ e p
    exact e (ENNReal.ofReal_pos.2 (inv_pos.2 (primeDensity_pos p))).ne'
  have z₁ : logCoeff (a - b) = 0 := funext fun n => by
    by_cases q : IsPrimePow n <;> simp [logCoeff, atoms, ArithmeticFunction.vonMangoldt_eq_zero_iff, q]
  have z₂ k s : arch k (a - b) s = 0 := integral_eq_zero_of_ae (ae.mono fun ξ e => by simp [e])
  exact ⟨atoms, ae, sub_eq_zero.1 (by simpa [z₁, z₂, LSeries, LSeries.term, LSeries.logMul] using (flat (s := 1 / 2) (by simp)).1)⟩

theorem exists_gamma (m : Multiset ℂ) (h : ∀ κ ∈ m, 0 ≤ κ.re) : ∃ (a : ℝ → ℂ) (d B A : _), Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ d) ∧
    (∀ ξ > 0, a ξ = (m.map fun κ => exp (-κ * ξ)).sum) ∧ ∀ s, 0 < s.re → (m.map fun κ => Gammaℝ (s + κ)).prod = exp (arch k0 a s + B * s + A) := by
  induction m using Multiset.induction with
  | empty => exact ⟨0, 0, 0, 0, measurable_const, by simp [arch]⟩
  | cons κ m ih =>
    obtain ⟨h, k⟩ := Multiset.forall_mem_cons.1 h
    obtain ⟨a, d, B', A, ma, le, sum, e'⟩ := ih k
    obtain ⟨B, e⟩ := factorAtInfinity_exp h
    have n := Gamma_ne_zero_of_re_pos (s := (1 + κ) / 2) (by simp; linarith)
    refine ⟨decay κ + a, 1 + d, -B - log Real.pi / 2 + B', B - log Real.pi * κ / 2 + log (Gamma ((1 + κ) / 2)) + A, measurable_decay.add ma,
      fun ξ => norm_add_le_of_le (norm_decay h ξ) (le ξ), fun ξ p => by simp [sum ξ p, decay, abs_of_pos p], fun s p => ?_⟩
    have : arch k0 (decay κ + a) s = arch k0 (fun ξ => exp (-κ * ξ)) s + arch k0 a s := by
      simp only [arch, Pi.add_apply, add_mul, integral_add (dom_k0.integrable_mul measurable_decay (norm_decay h) p) (dom_k0.integrable_mul ma le p)]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun ξ h => by simp [decay, abs_of_pos h.out]
    rw [this, Multiset.map_cons, Multiset.prod_cons, e' s p, Gammaℝ_def, cpow_def_of_ne_zero (by simp), add_mul _ B',
      show log Real.pi * (-(s + κ) / 2) = (s - 1) * B + (-B - log Real.pi / 2) * s + (B - log Real.pi * κ / 2) by ring]
    simp only [exp_add, ← factorAtInfinity_eq, e s p, exp_log n]; field_simp

variable {F : Type} [Field F] [NumberField F] {ψ : Hecke F}

theorem exists_hasScale (prim : ψ.Primitive) : ∃ a B, HasScale a B ∧ (∀ n : ℕ, vonMangoldt n * a (Real.log n) = ψ.mangoldt n) ∧
    (∀ᵐ ξ : ℝ ∂volume.restrict (Ioi 0), a ξ = (ψ.shifts.map fun κ => exp (-κ * ξ)).sum) ∧
      ∀ s, 0 < s.re → B + arch k1 a s = (Real.log ψ.level / 2 : ℝ) + logDeriv ψ.gamma s := by
  classical
  obtain ⟨m, τ, Λ, h⟩ := ψ.exists_xi prim
  obtain ⟨c, d, B, A, mc, b, sum, e⟩ := exists_gamma ψ.shifts (by
    simp only [Statement.Hecke.shifts, Multiset.mem_sum, Multiset.mem_map]
    rintro _ ⟨v, -, i, -, rfl⟩; exact add_nonneg (ψ.shift_re v) (by simp))
  replace e s (p : 0 < s.re) : ψ.gamma s = exp (arch k0 c s + B * s + A) := by
    rw [← e s p, Statement.Hecke.shifts, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
    simp only [Multiset.coe_mapAddMonoidHom, Multiset.map_map]; rfl
  let a ξ := if ξ ∈ range fun n : ℕ => Real.log n then ψ.mangoldt ⌊Real.exp ξ⌋₊ / vonMangoldt ⌊Real.exp ξ⌋₊ else c ξ
  have few : {ξ | c ξ ≠ a ξ}.Countable := (countable_range fun n : ℕ => Real.log n).mono fun ξ => not_imp_comm.1 fun h => (ite_eq_right h).symm
  have terms (n : ℕ) : vonMangoldt n * a (Real.log n) = ψ.mangoldt n := by
    by_cases z : vonMangoldt n = 0
    · simpa [z, eq_comm] using ψ.norm_mangoldt n
    simp only [a, mem_range_self, ite_true]
    rw [Real.exp_log (mod_cast (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 z).pos), Nat.floor_natCast, mul_div_cancel₀ _ (mod_cast z)]
  have e₁ : logCoeff a = ψ.logCoeff := funext fun n => by
    obtain z | ⟨x, k⟩ := (HeckeCharacters₂.powers F n).eq_empty_or_nonempty <;> rw [logCoeff, ofReal_div, div_mul_eq_mul_div, terms, Statement.Hecke.mangoldt, LSeries.logMul]
    · simp [Statement.Hecke.logCoeff, z]
    have q : IsPrimePow n := HeckeCharacters₂.mem_powers.1 k ▸ (HeckeCharacters₂.isPrimePow_absNorm x.1).pow x.2.ne_zero
    rw [← natCast_log, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (Real.log_pos (mod_cast q.one_lt)).ne')]
  have e₂ k s : arch k a s = arch k c s := integral_congr_ae ((few.ae_notMem _).mono fun ξ h => by simp only [not_not.1 h])
  have eq (s : ℂ) (l : 1 < s.re) : Λ s = ((Multiset.replicate m τ).map fun τ : ℝ => (s - τ * I) * (s - τ * I - 1)).prod *
      exp (logLocalFactorProduct a s + (B + Real.log ψ.level / 2) * s + A) := by
    simp only [h.eq l, ψ.series_eq_exp l, Statement.Hecke.factor, logLocalFactorProduct, e₁, e₂, e s (one_pos.trans l), Multiset.map_replicate, Multiset.prod_replicate, ← exp_add]
    congr 2; ring
  refine ⟨a, _, ⟨mc.measurable_of_countable_ne few, ⟨max (Module.finrank ℚ F) d, fun ξ => ?_⟩, Λ,
    ⟨h.entire, eq 2 (by simp) ▸ mul_ne_zero (poles_mem _).2.1 (exp_ne_zero _), h.symm⟩, _, poles_mem _, A, eq⟩, terms, ?_, fun s p => ?_⟩
  · simp only [a]; split_ifs
    · rw [norm_div, Complex.norm_of_nonneg vonMangoldt_nonneg]
      exact le_max_of_le_left (div_le_of_le_mul₀ vonMangoldt_nonneg (by simp) ((ψ.norm_mangoldt _).trans_eq (mul_comm ..)))
    · exact le_max_of_le_right (b ξ)
  · filter_upwards [few.ae_notMem _, ae_restrict_mem measurableSet_Ioi] with ξ e p using (not_not.1 e).symm.trans (sum ξ p)
  rw [logDeriv_apply, ((((hasDerivAt_archimedean_k0 mc b p).fun_add (hasDerivAt_const_mul B)).add_const A).cexp.congr_of_eventuallyEq
    (((isOpen_re 0).eventually_mem p).mono e)).deriv, e s p, mul_div_cancel_left₀ _ (exp_ne_zero _), e₂, ofReal_div, ofReal_ofNat]; ring

end Automorphic.Local
