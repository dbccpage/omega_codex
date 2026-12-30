import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.ShortPolynomials
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Defs

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open NumberField Finset ComplexConjugate MeasureTheory Sieve Classical
open Complex (I)
open Automorphic (absNorm_pos one_le_absNorm absNorm_le_of_dvd)
open Units.dirichletUnitTheorem (w₀)
open scoped ComplexOrder

variable {F : Type} [Field F] [NumberField F] {𝔞 𝔟 𝔪 : Ideal (𝓞 F)}

theorem le_of_links {γ : F} {R : ℝ} (h : Links 𝔪 𝔞 𝔟 γ) (n : 𝔞 ≠ 𝔟) (b : 𝔟 ≠ ⊥) (l : ∀ w : InfinitePlace F, (w γ + 1) * 𝔟.absNorm ≤ R) :
    𝔪.absNorm ≤ R ^ Module.finrank ℚ F := by
  obtain ⟨a, m, e⟩ := (FractionalIdeal.mem_coeIdeal _).1 (FractionalIdeal.spanSingleton_mul_le_iff.1 h.2 _ (FractionalIdeal.mem_coeIdeal_of_mem _ 𝔟.absNorm_mem))
  have g : γ ≠ 1 := fun e => n (by simpa [e, FractionalIdeal.coeIdeal_inj] using h.1.symm)
  have z : a ≠ 0 := fun z => by simp [z, sub_eq_zero, g, Ideal.absNorm_eq_zero_iff, b] at e
  refine (absNorm_le_of_dvd (𝔫 := .span {a}) (by simpa) (Ideal.dvd_span_singleton.2 m)).trans ?_
  have : ((Ideal.span {a}).absNorm : ℝ) = ∏ w : InfinitePlace F, w (a : F) ^ w.mult := by
    simp [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  rw [this, ← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum]
  gcongr with w
  grw [← l w, RingOfIntegers.coe_eq_algebraMap, e, ← w.norm_embedding_eq, ← w.norm_embedding_eq, map_mul, norm_mul, map_sub, norm_sub_le]
  simp

theorem hat_shift (k) {y : InfinitePlace F → ℝ} (a : 𝔞 ≠ ⊥) (b : 𝔟 ≠ ⊥) (h : ∑ w, y w = Real.log 𝔞.absNorm - Real.log 𝔟.absNorm) (ψ : Hecke F) (t) :
    hat (fun x => k (x - y)) ψ t * (twistedChar ψ t 𝔞 * conj (twistedChar ψ t 𝔟)) = hat k ψ t * (Circle.exp (-∑ w, ψ.t w * y w) * (ψ.χ 𝔞 * conj (ψ.χ 𝔟))) := by
  have w {𝔞} (a : 𝔞 ≠ ⊥) : twistedChar ψ t 𝔞 = ψ.χ 𝔞 * Circle.exp (-(t * Real.log 𝔞.absNorm)) := by
    rw [twistedChar, Complex.cpow_def_of_ne_zero (by exact_mod_cast (absNorm_pos a).ne'), div_eq_mul_inv, ← Complex.exp_neg, Circle.coe_exp]
    push_cast; ring_nf
  have : hat (fun x => k (x - y)) ψ t = hat k ψ t * Circle.exp (∑ w, (t - ψ.t w) * y w) := by
    rw [hat, hat, ← integral_add_right_eq_self _ y, ← integral_mul_const]
    simp only [add_sub_cancel_right, Pi.add_apply, mul_add, sum_add_distrib, Complex.ofReal_add, add_mul, Complex.exp_add, Circle.coe_exp, mul_assoc]
  rw [this, w a, w b, map_mul, ← Circle.coe_inv_eq_conj]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, h, mul_sub, Circle.exp_sub, Circle.exp_neg, Circle.coe_div, Circle.coe_inv]
  field_simp [Circle.coe_ne_zero]

theorem link_shift {k : (InfinitePlace F → ℝ) → ℂ} (h : IsTest k) (A : ℝ) : ∃ D, ∀ L ≥ (1 : ℝ), ∀ y (𝔪 𝔞 𝔟 : Ideal (𝓞 F)), ‖y‖ ≤ A * L → 𝔞 ≠ 𝔟 → 𝔟 ≠ ⊥ →
    𝔟.absNorm ≤ Real.exp L → Real.exp (D * L) < 𝔪.absNorm → link (fun x => k (x - y)) 𝔪 𝔞 𝔟 = 0 := by
  obtain ⟨R, p, s⟩ := h.compact.exists_pos_le_norm
  refine ⟨Module.finrank ℚ F * (R + A + 2), fun L l y 𝔪 𝔞 𝔟 hy n b le big => (tsum_congr fun γ => ite_eq_right_iff.2 fun g => s _ ?_).trans tsum_zero⟩
  contrapose! big
  rw [mul_assoc, Real.exp_nat_mul]
  refine le_of_links g n b fun w => ?_
  have : Real.log (w γ) ≤ R * L + A * L := by
    have a := le_of_abs_le ((norm_le_pi_norm _ w).trans big.le)
    dsimp at a
    nlinarith [le_of_abs_le ((norm_le_pi_norm _ w).trans hy)]
  have one := Real.one_le_exp (add_nonneg (by positivity : 0 ≤ R * L) ((norm_nonneg _).trans hy))
  grw [Real.le_exp_log (w γ), this, le, show (R + A + 2) * L = R * L + A * L + L + L by ring, Real.exp_add _ L, Real.exp_add _ L]
  gcongr
  nlinarith [Real.add_one_le_exp L]

variable (F) in
theorem exists_sample [HasExpansion F] (B : ℝ) : ∃ C > 0, ∃ D, ∀ L ≥ (1 : ℝ), ∀ 𝔪 : Ideal (𝓞 F), Real.exp (D * L) < 𝔪.absNorm →
    ∃ μ, IsProbabilityMeasure μ ∧ Orthogonal 𝔪 μ L ∧ ∀ ψ ∈ evens 𝔪, (∀ w, |ψ.t w| ≤ B) → 1 ≤ C * 𝔪.absNorm * μ.real {ψ} := by
  obtain ⟨k, test, pos, hk⟩ := HasExpansion.exists_kernel (F := F) (1 + B)
  obtain ⟨D, hD⟩ := link_shift test (2 + Fintype.card (InfinitePlace F))
  have d := HasExpansion.density_pos (F := F)
  have k0 := norm_pos_iff.2 pos.ne'
  obtain ⟨C, hC⟩ := HasExpansion.link_short test
  refine ⟨‖k 0‖ / density F, by positivity, max D |C|, fun L l 𝔪 big => ?_⟩
  have large : C < 𝔪.absNorm := lt_of_le_of_lt (by grw [← Real.add_one_le_exp, ← l.le, ← le_max_right, ← le_abs_self]; simp) big
  replace big : Real.exp (D * L) < 𝔪.absNorm := lt_of_le_of_lt (by gcongr; simp) big
  have m : 𝔪 ≠ ⊥ := fun e => by simpa [e] using (Real.exp_pos _).trans big
  have := 𝔪.finiteQuotientOfFreeOfNeBot m
  have tot : (0 : ℝ) < totient 𝔪 := Nat.cast_pos.2 Nat.card_pos
  let p (ψ : evens 𝔪) : ℝ := density F / totient 𝔪 / ‖k 0‖ * ∫ t, ‖hat k ψ.1 t‖
  have nn (ψ) : 0 ≤ p ψ := by positivity
  have key {y : InfinitePlace F → ℝ} {𝔞 𝔟} (a : 𝔞 ≠ ⊥) (b : 𝔟 ≠ ⊥) (c : IsCoprime 𝔟 𝔪) (h : ∑ w, y w = Real.log (Ideal.absNorm 𝔞) - Real.log 𝔟.absNorm) :
      ∑' ψ, (p ψ : ℂ) * ((Circle.exp (-∑ w, ψ.1.t w * y w) : ℂ) * (ψ.1.χ 𝔞 * conj (ψ.1.χ 𝔟))) = link (fun x => k (x - y)) 𝔪 𝔞 𝔟 / k 0 := by
    rw [← HasExpansion.mean_twistedChar (k := fun x => k (x - y)) ⟨test.1.comp (by fun_prop), test.2.comp_homeomorph (.subRight y)⟩ m a b c, Sieve.mean,
      ← tsum_mul_left, ← tsum_div_const]
    refine tsum_congr fun ψ => ?_
    simp only [hat_shift k a b h, integral_mul_const, p, Complex.ofReal_mul, Complex.ofReal_div, ← integral_complex_ofReal,
      Complex.norm_of_nonneg' pos.le, Complex.norm_of_nonneg' (hk _ _).1]
    ring
  let μ : Measure (Hecke F) := .sum fun ψ => ENNReal.ofReal (p ψ) • .dirac ψ.1
  have sum : Summable p := (HasExpansion.summable_hat 𝔪 test).mul_left _
  have one : ∑' ψ, p ψ = 1 := by
    have := key (y := 0) (𝔞 := 1) (𝔟 := 1) one_ne_zero one_ne_zero isCoprime_one_left (by simp)
    simp only [sub_zero, hC 𝔪 1 1 one_ne_zero (by simpa using large), ite_true, div_self pos.ne'] at this
    simpa [-Ideal.one_eq_top, ← Complex.ofReal_tsum] using this
  have : IsProbabilityMeasure μ := ⟨by simp [μ, ← ENNReal.ofReal_tsum_of_nonneg nn sum, one]⟩
  have mod : ∀ᵐ ψ ∂μ, ψ.𝔪 = 𝔪 := (Measure.ae_sum_iff' .of_discrete).2 fun ψ => Measure.ae_smul_measure (by simpa using ψ.2.1) _
  refine ⟨μ, this, ⟨mod, fun 𝔞 𝔟 ξ n le x => ?_⟩, fun ψ e b => ?_⟩
  · obtain rfl | a := eq_or_ne 𝔞 0
    · simp only [map_zero, zero_mul, mul_zero, integral_zero]
    obtain rfl | b := eq_or_ne 𝔟 0
    · simp only [map_zero, mul_zero, integral_zero]
    by_cases c : IsCoprime 𝔟 𝔪; swap
    · exact integral_eq_zero_of_ae (mod.mono fun ψ e => by simp [ψ.eq_zero _ (e ▸ c)])
    have la := (absNorm_le_of_dvd (mul_ne_zero a b) (dvd_mul_right ..)).trans le
    have lb := (absNorm_le_of_dvd (mul_ne_zero a b) (dvd_mul_left ..)).trans le
    have e := key (y := Pi.single w₀ (Real.log 𝔞.absNorm - Real.log 𝔟.absNorm + ∑ w, ξ w) - ξ) a b c (by simp)
    rw [hD L l _ _ _ _ ?_ n b lb big, zero_div] at e
    · rw [← e, integral_sum_measure (.of_bound (μ := μ) Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun ψ => by
        grw [norm_mul, norm_mul, Circle.norm_coe, RCLike.norm_conj, norm_χ_le, norm_χ_le]; simp))]
      refine tsum_congr fun ψ => ?_
      simp [nn, mul_sub, Pi.single_apply, ψ.2.2.2]
    · have : |Real.log 𝔞.absNorm - Real.log 𝔟.absNorm| ≤ L := abs_sub_le_of_nonneg_of_le (by positivity) ((Real.log_le_iff_le_exp (absNorm_pos a)).2 la)
        (by positivity) ((Real.log_le_iff_le_exp (absNorm_pos b)).2 lb)
      grw [norm_sub_le, Pi.norm_single, norm_add_le, Real.norm_eq_abs, this, norm_sum_le, Pi.sum_norm_apply_le_norm, nsmul_eq_mul, x]
      linarith
  have a : p ⟨ψ, e⟩ ≤ μ.real {ψ} := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).1 (le_trans (by simp) (Measure.le_sum _ ⟨ψ, e⟩ _))
  have i : 1 ≤ ∫ t, ‖hat k ψ t‖ := by
    have i := (HasExpansion.integrable_hat ψ test).norm
    refine le_trans (le_trans (by simp) (setIntegral_ge_of_const_le_real (c := 1) (s := .Icc 0 1) measurableSet_Icc (by simp) (fun t u => ?_) i.integrableOn))
      (setIntegral_le_integral i (.of_forall fun _ => norm_nonneg _))
    exact ((hk ψ t).2 fun w => by grw [abs_sub, b, abs_of_nonneg u.1, u.2]).1.trans (Complex.re_le_norm _)
  have t : totient 𝔪 ≤ 𝔪.absNorm := Nat.card_le_card_of_injective (β := 𝓞 F ⧸ 𝔪) _ Units.val_injective
  grw [← a, ← t]
  dsimp only [p]
  grw [← i]
  exact le_of_eq (by field_simp)

end SteinbergRankThree.Analysis.Phase
