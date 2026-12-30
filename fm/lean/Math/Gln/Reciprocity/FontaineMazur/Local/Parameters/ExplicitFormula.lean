import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.ExplicitFormula

noncomputable section

open MeasureTheory ProbabilityTheory Complex Set Filter Topology FontaineMazurTheory.Automorphy.Completion FontaineMazurTheory.Zeros FontaineMazurTheory.Zeros.Spectrum
open scoped ComplexConjugate
open FontaineMazurTheory.Weil (transform)

namespace FontaineMazurTheory.Local.Parameters.Pairing

private theorem tendsto_mellin {s z : ℂ} (hs : 1 < s.re) (hz : z.re ∈ Icc 0 1) :
    Tendsto (fun n => ∫ u, approximant s n u * exp (z * u)) atTop (𝓝 ((s - z)⁻¹ + (1 + z)⁻¹)) := by
  have h1 : 0 < (s - z).re := by simpa using hz.2.trans_lt hs
  have h2 : 0 < (1 + z).re := by simp; linarith [hz.1]
  simp only [integral_approximant]
  convert ((tendsto_transform_halfLinePlateau (w := z - s) (by simpa using h1)).mul
    (tendsto_transform_halfLinePlateau (w := -(1 + z)) (neg_neg_of_pos h2))).const_mul (s + 1) using 2
  have := ne_zero_of_re_pos h1; have := ne_zero_of_re_pos h2
  rw [neg_sub, neg_neg]; field_simp; ring

private theorem hasSum_of_limit {ι : Type} {ρ : ι → ℂ} (hρ : IsZeroFamily ρ) {L : ℂ → ℂ}
    (lim : ∀ s : ℂ, 1 < s.re → Tendsto (fun n => ∑' i, ∫ u, approximant s n u * exp (ρ i * u)) atTop (𝓝 (L s))) :
    HasSum (fun i => ‖(2 - ρ i)⁻¹‖ ^ 2) ((L 2).re / 3) ∧ ∀ s, 1 < s.re → HasSum (fun i => (s - ρ i)⁻¹ + (1 + ρ i)⁻¹) (L s) := by
  have re := hρ.re_eq
  have mem (i) : (ρ i).re ∈ Icc 0 1 := by norm_num [re]
  have cj (i) : 1 + ρ i = conj (2 - ρ i) := by apply Complex.ext <;> norm_num [re]
  have second (n i) : transform (halfLinePlateau n) (-(1 + ρ i)) = conj (transform (halfLinePlateau n) (ρ i - 2)) := by
    rw [cj, ← map_neg, neg_sub, Weil.transform_conj]
  have two (i) : ((2 - ρ i)⁻¹ + (1 + ρ i)⁻¹).re / 3 = ‖(2 - ρ i)⁻¹‖ ^ 2 := by
    rw [cj, ← map_inv₀, add_re, conj_re, inv_re, Complex.sq_norm, map_inv₀, sub_re, re, re_ofNat]; ring
  have summable : Summable fun i => ‖(2 - ρ i)⁻¹‖ ^ 2 := by
    refine summable_of_sum_le (c := (L 2).re / 3) (fun _ => sq_nonneg _) fun t => ?_
    simp only [← two, ← Finset.sum_div]
    gcongr ?_ / _
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum t fun i _ => (continuous_re.tendsto _).comp (tendsto_mellin (by simp) (mem i)))
      ((continuous_re.tendsto _).comp (lim 2 (by simp))) fun n => ?_
    have h := hρ.summable_comp (decays_transform (isTest_halfLinePlateau n)) 2
    simp only [Function.comp_apply, integral_approximant, second]
    refine sum_le_hasSum t (fun i _ => by simp [mul_conj]; linarith [normSq_nonneg (transform (halfLinePlateau n) (ρ i - 2))])
      (hasSum_re ((h.norm.mul_tendsto_const h.tendsto_cofinite_zero.star).mul_left _).hasSum)
  have bound {s : ℂ} (hs : 1 < s.re) (n i) : ‖transform (halfLinePlateau n) (ρ i - s)‖ ≤ 7 * (1 + 2 * ‖2 - s‖) * ‖(2 - ρ i)⁻¹‖ := by
    have h1 := norm_mul_transform_halfLinePlateau (w := ρ i - s) (by rw [sub_re, re]; linarith) n
    have h2 := re_le_norm (s - ρ i)
    rw [sub_re, re] at h2
    have h3 : ‖2 - ρ i‖ ≤ (1 + 2 * ‖2 - s‖) * ‖s - ρ i‖ := by
      nlinarith [norm_sub_le_norm_sub_add_norm_sub 2 s (ρ i), norm_nonneg (2 - s)]
    rw [norm_inv, le_mul_inv_iff₀ (norm_pos_iff.2 (ne_zero_of_re_pos (by norm_num [re])))]
    grw [h3, ← h1, norm_sub_rev s]
    linarith
  have all (s : ℂ) (hs : 1 < s.re) : HasSum (fun i => (s - ρ i)⁻¹ + (1 + ρ i)⁻¹) (L s) := by
    have le (n i) : ‖∫ u, approximant s n u * exp (ρ i * u)‖ ≤ ‖s + 1‖ * 49 * (1 + 2 * ‖2 - s‖) * ‖(2 - ρ i)⁻¹‖ ^ 2 := by
      grw [integral_approximant, second, norm_mul, norm_mul, norm_conj, bound hs, bound (s := 2) (by simp), sub_self, norm_zero]
      linarith
    rw [tendsto_nhds_unique (lim s hs)
      (tendsto_tsum_of_dominated_convergence (summable.mul_left _) (fun i => tendsto_mellin hs (mem i)) (.of_forall le))]
    exact ((summable.mul_left _).of_norm_bounded fun i => le_of_tendsto' (tendsto_mellin hs (mem i)).norm (le · i)).hasSum
  exact ⟨by simpa only [two] using (hasSum_re (all 2 (by simp))).div_const 3, all⟩

variable {K : Type} [Group K] [SheetGroup K] {law : Cover.FrobeniusLaw K} {χ : K → ℂ} {Λ : DepthSpace} {G : Ground Λ}
  {primes : PrimeDepths Λ} {V : Cover.Places primes law} {Q : Cover.Form K} {σ : Kernel ℝ K} [IsMarkovKernel σ]

theorem exists_isCompletion (curve : G.HasCurve V Q) (dis : Disintegrates Q σ) (hχ : IsCharacter χ) :
    IsSmoothInEntries χ ∧ ∃ c m, IsCompletion (fun u => ∫ k, χ k ∂σ u) c m ∧ ∀ D, Weil.IsTest D → atOne Q (fun k => (χ k).re) D =
      -(D 0 * c) + (∫ u, (D u - peak 2 u * D 0 : ℝ) * ∫ k, χ k ∂σ u ∂weilMeasure).re := by
  obtain ⟨he, ⟨m, hm⟩, spec⟩ : IsSmoothInEntries χ ∧ (∃ m : ℕ, m = ∫ k, χ k) ∧ HasSpectrum (spectral Q χ) := by
    obtain ⟨N, U, cont, hU⟩ := hχ.isTrace.exists_unitary hχ.continuous
    simpa only [← hU] using hasSpectrum_character curve.choose_spec.seesPrimes (Zeros.pairing_reflect_one Q) (fun _ => curve.elementary_nonneg) U cont
  obtain ⟨q, hq, one⟩ := exists_isConvSquare
  have int {D} (hD : IsComplexTest D) := integrable_mul_kernel σ (integrable_sub_peak (contDiff_infty.1 hD.1 1) hD.2) he.continuous
  obtain ⟨c, hc⟩ : ∃ c, ∀ {D}, IsComplexTest D →
      complexPairing Q χ D = D 0 * -c + ∫ u, (D u - peak 2 u • D 0) * ∫ k, χ k ∂σ u ∂weilMeasure := by
    refine ⟨(∫ u, (q u - peak 2 u • q 0) * ∫ k, χ k ∂σ u ∂weilMeasure) - complexPairing Q χ q, fun {D} hD => ?_⟩
    have h1 := (dis.complexPairing_eq (hD.add (hq.test.smul (-D 0))) he (by simp [one])).trans
      ((integral_congr_ae (.of_forall fun u => by simp [one]; ring)).trans (integral_sub (int hD) ((int hq.test).const_mul (D 0))))
    rw [complexPairing_add Q hD (hq.test.smul _) he, complexPairing_smul Q hq.test he, integral_const_mul] at h1
    linear_combination h1
  obtain ⟨C, hC⟩ := exists_norm_le_sheet he.continuous
  have lim (s : ℂ) (hs : 1 < s.re) :
      Tendsto (fun n => complexPairing Q χ (approximant s n)) atTop (𝓝 (-c + -Automorphy.Completion.laplace (fun u => ∫ k, χ k ∂σ u) s)) := by
    simpa only [hc (isComplexTest_approximant ..), complexPeak_zero, one_mul] using ((tendsto_approximant hs 0).mul_const (-c)).add
      (tendsto_integral_approximant hs he.continuous.stronglyMeasurable.integral_kernel.measurable (norm_integral_kernel_le σ hC))
  obtain ⟨ι, ρ, hρ, sum⟩ := spec.exists_zeros
  obtain ⟨h1, h2⟩ := hasSum_of_limit hρ fun s hs =>
    ((((tendsto_mellin (z := 0) hs (by simp)).add (tendsto_mellin (z := 1) hs (by simp))).const_mul (m : ℂ)).sub
      (lim s hs)).congr fun n => by
        rw [← sum (isComplexTest_approximant s n), complexTrace, hm]; simp [mul_comm]
  refine ⟨he, c.re, m, ⟨hχ.1.stronglyMeasurable.integral_kernel.measurable, ⟨C, norm_integral_kernel_le σ hC⟩, ι, ρ, hρ.re_eq, ?_,
    fun s hs => ?_⟩, fun D hD => ?_⟩
  · refine Eq.subst (motive := (HasSum _ ·)) ?_ h1
    norm_num; ring
  · have := (h2 s hs).sub (h2 2 (by simp))
    simp only [add_sub_add_right_eq_sub] at this
    refine Eq.subst (motive := (HasSum _ ·)) ?_ this
    norm_num; ring
  · have same : reOuter (fun u => D u) χ = outer D fun k => (χ k).re := by ext; simp [reOuter, outer]
    simpa [complexPairing, same, atOne] using congrArg re (hc (.of_real hD))

end FontaineMazurTheory.Local.Parameters.Pairing
