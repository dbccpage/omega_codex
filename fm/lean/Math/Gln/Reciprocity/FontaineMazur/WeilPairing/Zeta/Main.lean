import Gln.Reciprocity.FontaineMazur.WeilPairing.Zeta.ExplicitFormula

open Complex Filter MeasureTheory NumberField Set Topology

namespace FontaineMazurTheory.Weil

namespace Zeta

theorem vonMangoldt_rat (n : ℕ) : vonMangoldt ℚ n = ArithmeticFunction.vonMangoldt n := by
  refine le_antisymm (by simpa using vonMangoldt_le ℚ n) ?_
  by_cases hn : IsPrimePow n
  swap
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn]
    exact Finset.sum_nonneg fun v _ => v.1.logNorm_pos.le
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hn
  have norm : Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
    simp
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) := ⟨Ideal.span {(p : 𝓞 ℚ)},
    Ideal.isPrime_of_irreducible_absNorm (by rwa [norm]), by simpa using hp.ne_zero⟩
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]
  refine le_trans ?_ (Finset.single_le_sum (a := (v, ⟨k, hk⟩)) (fun v _ => v.1.logNorm_pos.le)
    (mem_primePowersOfNorm.2 (congrArg (· ^ k) norm)))
  exact (congrArg (fun n : ℕ => Real.log n) norm).ge

theorem entireZeta_rat {s : ℂ} (hs : s ≠ 1) : entireZeta ℚ s = (s - 1) * riemannZeta s := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := {1}ᶜ) (z₀ := 2)
    (g := fun s => (s - 1) * riemannZeta s) (fun z _ => (differentiable_entireZeta ℚ).analyticAt z)
    (fun z hz => (analyticAt_id.sub analyticAt_const).mul (analyticOn_riemannZeta z hz))
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected (by simp) ?_ hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by simp)] with z hz
  rw [entireZeta_eq_mul_exp ℚ z hz, zpow_one, ← riemannZeta_eq_exp_LSeries hz, LSeries.ofLogDeriv]
  simp only [vonMangoldt_rat]

theorem riemannZeta_eq_mul {s : ℂ} (pos : 0 < s.re) (hs : s ≠ 1) :
    riemannZeta s = dedekindXi ℚ s * ((dedekindGammaFactor ℚ s)⁻¹ / (s * (s - 1))) := by
  rw [dedekindXi_eq_mul_entireZeta ℚ pos, entireZeta_rat hs]
  field [ne_zero_of_re_pos pos, sub_ne_zero.2 hs, dedekindGammaFactor_ne_zero_of_re_pos ℚ pos]

theorem zeros_eq : zeros = fieldZeros ℚ :=
  criticalZeros_congr (differentiable_dedekindXi ℚ) (differentiable_inv_dedekindGammaFactor ℚ) fun _ hs =>
    ⟨inv_ne_zero (dedekindGammaFactor_ne_zero_of_re_pos ℚ hs.1), riemannZeta_eq_mul hs.1 (ne_of_apply_ne re hs.2.ne)⟩

theorem fieldPairing_rat (D : ℝ → ℝ) : fieldPairing ℚ D = pairing D 0 := by
  simp [fieldPairing, pairing, finiteTerm, vonMangoldt_rat]

end Zeta

open Zeta

theorem pairing_zero_eq {D : ℝ → ℝ} (hD : IsTest D) :
    pairing D 0 = deg D + wt D - ∫ t, (hat D t).re ∂zeros := by
  rw [← fieldPairing_rat, fieldPairing_eq ℚ hD, zeros_eq]

end FontaineMazurTheory.Weil
