import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.Trace
import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.EulerProductContinuation
import Gln.Reciprocity.FontaineMazur.WeilPairing.Conductor.DedekindExplicitFormula
import Gln.Reciprocity.FontaineMazur.WeilPairing.Fold

noncomputable section

open MeasureTheory Complex Set Filter Topology
open scoped FourierTransform Real

namespace FontaineMazurTheory.Zeros.Spectrum

open Cover (Form FrobeniusLaw)
open ArithmeticFunction (vonMangoldt)

attribute [local fun_prop] contDiff_ofReal'

theorem IsMultiset.exists_family {Z : Measure ℝ} (h : IsMultiset Z) :
    ∃ (ι : Type) (_ : Countable ι) (γ : ι → ℝ), Z = .sum fun i => (1 : ENNReal) • .dirac (γ i) := by
  have := h.1.isFiniteMeasureOnCompacts
  choose N hN using h.exists_nat
  replace hN (t) : Z {t} = N t := by rw [← ofReal_measureReal measure_singleton_lt_top.ne, hN, ENNReal.ofReal_natCast]
  have countable : {t | 0 < Z {t}}.Countable := Measure.countable_meas_level_set_pos measurable_id
  have := countable.to_subtype
  have mem : ∀ᵐ t ∂Z, t ∈ {t | 0 < Z {t}} := measure_null_of_locally_null _ fun t ht => by
    obtain ⟨r, pos, hr⟩ := h.isolated t
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t pos), measure_mono_null_ae (t := {t}) hr (by simpa using ht)⟩
  refine ⟨Σ t : {t | 0 < Z {t}}, Fin (N t), inferInstance, fun i => i.1, Measure.ext_of_lintegral _ fun f _ => ?_⟩
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem mem]
  rw [lintegral_countable f countable, lintegral_sum_measure, ENNReal.tsum_sigma']
  exact tsum_congr fun t => by simp [hN t, mul_comm]

variable {K : Type} [Group K] [SheetGroup K] {Q : Form K} {law : FrobeniusLaw K} {e : K → ℂ} {D : ℝ → ℂ} {E : ℝ → ℝ}

theorem HasSpectrum.exists_zeros (h : HasSpectrum (spectral Q e)) : ∃ (ι : Type) (ρ : ι → ℂ), IsZeroFamily ρ ∧
    ∀ {D}, IsComplexTest D → complexTrace Q e D = ∑' i, ∫ u : ℝ, D u * exp (ρ i * u) := by
  obtain ⟨Z, hZ, eq⟩ := h
  obtain ⟨ι, _, γ, rfl⟩ := hZ.exists_family
  refine ⟨ι, fun i => 1 / 2 - (2 * π * γ i : ℝ) * I, ⟨by simp, ?_⟩, fun {D} hD => ?_⟩
  · refine hZ.1.summable_of_dirac.of_nonneg_of_le (fun _ => by positivity) fun i => ?_
    rw [ENNReal.toReal_one, one_mul, Real.norm_of_nonneg (by positivity)]
    gcongr ((1 + ?_) ^ 4)⁻¹
    simpa [abs_of_pos Real.pi_pos] using le_mul_of_one_le_left (a := 2 * π) (abs_nonneg (γ i)) (by linarith [Real.two_le_pi])
  have := eq (hD.mul_left (h := fun u : ℝ => Real.exp (u / 2)) (by fun_prop))
  rw [integral_sum_dirac (by simp)] at this
  refine (congrArg _ (funext fun u => ?_)).trans (this.trans (tsum_congr fun i => ?_))
  · simp [damping, neg_div, exp_neg]
  rw [ENNReal.toReal_one, one_smul, fourier_eq_integral_wave_mul]
  congr with u
  rw [Pi.mul_apply, realLineCharacter, ofReal_exp, ← mul_assoc, ← exp_add, mul_comm]
  push_cast
  ring_nf

variable (law) in
def primeCoeff (e : K → ℂ) (k : ℕ) : ℂ := vonMangoldt k * ∫ g, e (g ^ k.factorization k.minFac) ∂law.measure k.minFac

theorem primeCoeff_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    primeCoeff law e (p ^ (j + 1)) = Real.log p * ∫ g, e (g ^ (j + 1)) ∂law.measure p := by
  rw [primeCoeff, hp.pow_minFac j.succ_ne_zero, Nat.factorization_pow_self hp, ArithmeticFunction.vonMangoldt_apply_pow j.succ_ne_zero,
    ArithmeticFunction.vonMangoldt_apply_prime hp]

theorem isBigO_primeCoeff (he : Continuous e) : primeCoeff law e =O[⊤] ⇑vonMangoldt := by
  obtain ⟨B, hB⟩ := he.bounded_above_of_compact_support (.of_compactSpace e)
  refine Asymptotics.isBigO_top.2 ⟨B, fun k => ?_⟩
  rw [primeCoeff, mul_comm]
  refine norm_mul_le_of_le ((norm_integral_le_of_norm_le_const (.of_forall fun _ => hB _)).trans ?_) (norm_real _).le
  rw [measureReal_def, law.measure_univ]
  split_ifs <;> simp [(norm_nonneg _).trans (hB 1)]

theorem norm_complexPairing_sub_le (sees : SeesPrimes Q law) (he : IsSmoothInEntries e) (hD : IsComplexTest D) (hE : Weil.IsTest E)
    (zero : ∀ u ≤ 0, E u = 0) (le : ∀ u k, ‖D u‖ * ‖e k‖ ≤ E u) :
    ‖complexPairing Q e D - ∑' k : ℕ, D (Real.log k) * primeCoeff law e k‖ ≤
      Weil.archTerm E 0 + ∑ p ∈ law.bad with p.Prime, Real.log p * Weil.fold p E 0 := norm_le_of_re_mul fun z hz => by
  have E0 : 0 ≤ E := fun u => le_trans (by simp; positivity) (le u 1)
  have continuous := he.continuous
  obtain ⟨N, hN⟩ := exists_log_eq_zero hE
  have vanishes (k) (hk : k ∉ Finset.range N) : D (Real.log k) * primeCoeff law e k = 0 := by
    have (g : K) : D (Real.log k) * e g = 0 := norm_le_zero_iff.1 (by rw [norm_mul, ← hN k hk]; exact le _ _)
    rw [primeCoeff, mul_left_comm, ← integral_const_mul]
    simp [this]
  let f (k : ℕ) := vonMangoldt k * E (Real.log k) - (z * (D (Real.log k) * primeCoeff law e k)).re
  have sum : ∑' k, f k = Weil.finiteTerm E 0 - (z * ∑' k : ℕ, D (Real.log k) * primeCoeff law e k).re := by
    simp only [Weil.finiteTerm, zero_sub, zero _ (neg_nonpos.2 (Real.log_natCast_nonneg _)), Real.exp_zero, one_mul, zero_add, zero_div,
      add_zero]
    exact ((summable_of_ne_finset_zero (s := .range N) fun k hk => by rw [hN k hk, mul_zero]).hasSum.sub
      (hasSum_re ((summable_of_ne_finset_zero vanishes).hasSum.mul_left z))).tsum_eq
  rw [Weil.Conductor.tsum_eq_sum_primesBelow (N := N) fun k ne =>
    ⟨ArithmeticFunction.vonMangoldt_ne_zero_iff.1 fun h => ne (by simp [f, primeCoeff, h]),
      Finset.mem_range.1 (by_contra fun h => ne (by simp only [f, hN k h, vanishes k h]; simp))⟩,
    ← Finset.sum_filter_add_sum_filter_not _ (· ∈ law.bad)] at sum
  have value {p : ℕ} (hp : p.Prime) (j : ℕ) : f (p ^ (j + 1)) = Real.log p *
      (E ((j + 1 : ℕ) * Real.log p) - ∫ g, (z * D ((j + 1 : ℕ) * Real.log p) * e (g ^ (j + 1))).re ∂law.measure p) := by
    simp only [f, primeCoeff_pow hp, ArithmeticFunction.vonMangoldt_apply_pow j.succ_ne_zero, ArithmeticFunction.vonMangoldt_apply_prime hp,
      Nat.cast_pow, Real.log_pow]
    rw [← mul_assoc, mul_left_comm, re_ofReal_mul, ← integral_const_mul, mul_sub]
    congr 2
    exact (integral_re (𝕜 := ℂ) integrable_sheet).symm
  have bad : ∑ p ∈ N.primesBelow with p ∈ law.bad, ∑ j ∈ Finset.range N, f (p ^ (j + 1)) ≤
      ∑ p ∈ law.bad with p.Prime, Real.log p * Weil.fold p E 0 := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (fun p => by simp +contextual [Nat.mem_primesBelow]) fun p _ _ => mul_nonneg (by positivity) (Weil.fold_nonneg E0 ..))
    rw [Finset.mem_filter, Nat.mem_primesBelow] at hp
    simp only [value hp.1.2, law.measure_eq_zero fun h => h.2 hp.2, integral_zero_measure, sub_zero, ← Finset.mul_sum]
    gcongr _ * ?_
    refine le_trans ?_ ((hE.regular.summable_fold hp.1.2.two_le 0).sum_le_tsum ((Finset.range N).image fun j => ((j + 1 : ℕ) : ℤ)) fun _ _ => E0 _)
    rw [Finset.sum_image fun _ _ _ _ h => by simpa using h]
    simp
  have t₁ := isTest_outer (K := K) hE .one
  have t₂ := isTest_reOuter (hD.smul z) he
  have small (x) : |reOuter (z • D) e x| ≤ E x.u := (abs_re_le_norm _).trans (by simpa [hz] using le _ _)
  have good : ∑ p ∈ N.primesBelow with p ∉ law.bad, ∑ j ∈ Finset.range N, f (p ^ (j + 1)) ≤ _ := le_of_eq_of_le ?_
    (sees _ ⟨isTest_add_smul t₁ t₂ 1 (-1), fun x => by simpa [Cover.base] using le_of_abs_le (small x)⟩
      (by simpa [Cover.base, zero] using small 1) ({p ∈ N.primesBelow | p ∉ law.bad} ×ˢ (Finset.range N).image fun j => ((j + 1 : ℕ) : ℤ)))
  · rw [map_add_smul Q t₁ t₂, ← re_mul_complexPairing Q hD he, ← atOne, atOne_one Q hE, Weil.pairing] at good
    rw [mul_sub, sub_re]
    linarith
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_filter, Nat.mem_primesBelow] at hp
  have := law.isProbabilityMeasure ⟨hp.1.2, hp.2⟩
  rw [Finset.sum_image fun _ _ _ _ h => by simpa using h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [value hp.1.2, zpow_natCast, min_eq_left (one_le_pow₀ (Nat.one_le_cast (α := ℝ).2 hp.1.2.one_le)), one_smul, neg_smul,
    ← sub_eq_add_neg, Pi.sub_apply, outer, reOuter, Pi.one_apply, mul_one, Pt.pow_u, Pt.pow_sheet, Pt.frob_u, Pt.frob_sheet, Pi.smul_apply,
    smul_eq_mul]
  rw [integral_sub integrable_sheet integrable_sheet, integral_const, probReal_univ, one_smul]

theorem HasSpectrum.continues (h : HasSpectrum (spectral Q e)) (sees : SeesPrimes Q law) (he : IsSmoothInEntries e) {m : ℕ}
    (hm : m = ∫ k, e k) : ∃ M, ContinuesOn (fun s => (s - 1) ^ m * LSeries.ofLogDeriv (primeCoeff law e) s) M {s | 0 < s.re} := by
  obtain ⟨ι, ρ, hρ, eq⟩ := h.exists_zeros
  obtain ⟨B, hB⟩ := he.continuous.bounded_above_of_compact_support (.of_compactSpace e)
  have B0 := (norm_nonneg _).trans (hB 1)
  refine exists_continuesOn hρ (isBigO_primeCoeff he.continuous) (C := B * (6 + ∑ p ∈ law.bad with p.Prime, Real.log p * 3))
    (by positivity) fun n E hE E0 le s hs => ?_
  have n0 := n.cast_nonneg (α := ℝ)
  have zero (u : ℝ) (hu : u ≤ n + 1 / 4) : E u = 0 := le_antisymm ((le u).trans_eq (indicator_of_notMem (notMem_Ioc_of_le hu) _)) (E0 u)
  let D (u : ℝ) := exp (-s * u) * E u
  have hD : IsComplexTest D := (IsComplexTest.of_real hE).mul_left (by fun_prop)
  have transform (z : ℂ) : Weil.transform E (z - s) = ∫ u : ℝ, D u * exp (z * u) :=
    integral_congr_ae (.of_forall fun u => by simp only [D, sub_eq_add_neg, add_mul, exp_add]; ring)
  have term (k : ℕ) : E (Real.log k) * LSeries.term (primeCoeff law e) s k = D (Real.log k) * primeCoeff law e k := by
    obtain rfl | ne := eq_or_ne k 0
    · simp [primeCoeff]
    rw [LSeries.term_of_ne_zero ne, cpow_def_of_ne_zero (by simpa), mul_comm _ s]
    simp only [D, neg_mul, exp_neg, natCast_log]
    ring
  have rest : remainder ρ (primeCoeff law e) m E s = complexPairing Q e D - ∑' k : ℕ, D (Real.log k) * primeCoeff law e k := by
    simp only [remainder, transform, term, ← eq hD, complexTrace, hm]
    simp [mul_comm]
  have arch : Weil.archTerm E 0 ≤ 6 := by
    refine (le_of_abs_le (Weil.abs_archTerm_le (Weil.Regular.block (n + 1 / 4) (n + 1 + 1)).integrable (w := 1 / 4) (fun v => ?_)
      (by simp) fun v hv => zero v (by linarith [(abs_lt.1 hv).2]))).trans ?_
    · grw [min_le_left, Real.exp_zero, one_mul, abs_of_nonneg (E0 v), le v]
    · rw [← Weil.deg, Weil.deg_block (by linarith)]
      linarith
  have fold (p) (hp : p ∈ law.bad.filter Nat.Prime) : Weil.fold p E 0 ≤ 3 :=
    have two := (Finset.mem_filter.1 hp).2.two_le
    (Weil.fold_mono hE.regular (.block ..) le two 0).trans (Weil.fold_block_le (n := 3) two
      (by push_cast; linarith [Real.log_two_gt_d9, Real.log_le_log (y := p) two_pos (mod_cast two)]) 0)
  obtain ⟨c, hc⟩ : ∃ c, c = B * Real.exp (n * -s.re) := ⟨_, rfl⟩
  rw [rest, mul_right_comm, ← hc]
  refine (norm_complexPairing_sub_le sees he hD (hE.smul c) (fun u hu => by simp [zero u (by linarith)]) fun u k => ?_).trans ?_
  · obtain low | high := le_total u n
    · simp [D, zero u (by linarith)]
    have : 0 ≤ E u := E0 u
    rw [Pi.smul_apply, smul_eq_mul, hc, mul_rotate B, norm_mul, Complex.norm_of_nonneg this, norm_exp, re_mul_ofReal, neg_re]
    gcongr Real.exp ?_ * _ * ?_
    exacts [by nlinarith, hB k]
  · simp only [Weil.archTerm_smul, Weil.fold_smul, mul_left_comm _ c, ← Finset.mul_sum, ← mul_add]
    subst hc
    gcongr with p hp
    exact fold p hp

end FontaineMazurTheory.Zeros.Spectrum
