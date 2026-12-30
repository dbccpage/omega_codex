import Gln.Results.Clauses.EllipticCurves.SatoTate.ArithmeticSteps
import Gln.Reciprocity.FontaineMazur.SatoTate.Mean
import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.NormalisedTraces
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter Topology Set FontaineMazurTheory.SatoTate FontaineMazurTheory.Elliptic

namespace MainClauses.ArithmeticGeometry.Law

namespace NaturalPrimeMeans

variable {K : Type} [Field K] [NumberField K]

def avg (g : HeightOneSpectrum (𝓞 K) → ℝ) (X : ℕ) : ℝ := (∑ v ∈ smallPrimes K X, g v) / (smallPrimes K X).card

theorem avg_iff {g : HeightOneSpectrum (𝓞 K) → ℝ} {c : ℝ} :
    HasNaturalMean (fun v => (g v : ℂ)) c ↔ Tendsto (avg g) atTop (𝓝 c) := by
  rw [hasNaturalMean_iff_smallPrimes, ← tendsto_ofReal_iff]
  simp only [avg, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

theorem avg_mono {g h : HeightOneSpectrum (𝓞 K) → ℝ} (le : ∀ v, g v ≤ h v) (X : ℕ) : avg g X ≤ avg h X :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => le v) (Nat.cast_nonneg _)

theorem avg_add (g h : HeightOneSpectrum (𝓞 K) → ℝ) (X : ℕ) : avg (g + h) X = avg g X + avg h X := by
  simp only [avg, Pi.add_apply, Finset.sum_add_distrib, add_div]

def share (S : Set (HeightOneSpectrum (𝓞 K))) : ℕ → ℝ := avg (S.indicator 1)

theorem share_iff {S : Set (HeightOneSpectrum (𝓞 K))} {c : ℝ} : HasDensity S c ↔ Tendsto (share S) atTop (𝓝 c) := by
  have e : (fun v => ((S.indicator (1 : HeightOneSpectrum (𝓞 K) → ℝ) v : ℝ) : ℂ)) = S.indicator 1 := by
    ext v
    by_cases h : v ∈ S <;> simp [h]
  rw [hasDensity_iff, share, ← avg_iff, e]

theorem share_nonneg (S : Set (HeightOneSpectrum (𝓞 K))) (X : ℕ) : 0 ≤ share S X :=
  div_nonneg (Finset.sum_nonneg fun v _ => indicator_nonneg (fun _ _ => zero_le_one) v) (Nat.cast_nonneg _)

theorem share_mono {S T : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) (X : ℕ) : share S X ≤ share T X :=
  avg_mono (fun v => indicator_le_indicator_of_subset h (fun _ => zero_le_one) v) X

theorem share_union {S T : Set (HeightOneSpectrum (𝓞 K))} (h : Disjoint S T) (X : ℕ) :
    share (S ∪ T) X = share S X + share T X := by
  rw [share, indicator_union_of_disjoint h]
  exact avg_add _ _ X

theorem share_univ : Tendsto (share (univ : Set (HeightOneSpectrum (𝓞 K)))) atTop (𝓝 1) := by
  rw [share, indicator_univ, ← avg_iff]
  exact HasNaturalMean.const _

variable {x : HeightOneSpectrum (𝓞 K) → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem upper (h : ∀ f : ℝ → ℂ, Continuous f → HasNaturalMean (fun v => f (x v)) (∫ t, f t ∂μ))
    {F : Set ℝ} (hF : IsClosed F) {c : ℝ} (hc : μ.real F < c) : ∀ᶠ X in atTop, share (x ⁻¹' F) X < c := by
  obtain ⟨n, hn⟩ := ((tendsto_integral_thickenedIndicator_of_isClosed μ hF (δs := fun n => 1 / ((n : ℝ) + 1))
    (fun n => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt_const hc).exists
  have h1 := h (fun t => ((thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) F t : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (BoundedContinuousFunction.continuous _)))
  rw [integral_complex_ofReal, avg_iff] at h1
  filter_upwards [h1.eventually_lt_const hn] with X hX
  refine lt_of_le_of_lt (avg_mono (fun v => ?_) X) hX
  by_cases hv : v ∈ x ⁻¹' F
  · rw [indicator_of_mem hv, thickenedIndicator_one _ F hv]
    exact le_rfl
  · rw [indicator_of_notMem hv]
    exact NNReal.coe_nonneg _

theorem lower (h : ∀ f : ℝ → ℂ, Continuous f → HasNaturalMean (fun v => f (x v)) (∫ t, f t ∂μ))
    {G : Set ℝ} (hG : IsOpen G) {c : ℝ} (hc : c < μ.real G) : ∀ᶠ X in atTop, c < share (x ⁻¹' G) X := by
  have h1 : μ.real Gᶜ < 1 - (μ.real G + c) / 2 := by
    rw [probReal_compl_eq_one_sub hG.measurableSet]
    linarith
  filter_upwards [upper h hG.isClosed_compl h1,
    (share_univ (K := K)).eventually_const_lt (show 1 - (μ.real G - c) / 2 < 1 by linarith)] with X h2 h3
  rw [← union_compl_self (x ⁻¹' G), share_union disjoint_compl_right] at h3
  rw [preimage_compl] at h2
  linarith

theorem point {t c d : ℝ} {S : Set (HeightOneSpectrum (𝓞 K))} (hS : HasDensity S c) (hx : ∀ᶠ v in cofinite, v ∈ S → x v = t)
    (hd : d < c) : ∀ᶠ X in atTop, d < share (x ⁻¹' {t}) X := by
  have h1 : HasDensity (S ∩ x ⁻¹' {t}) c := hS.congr (hx.mono fun v hv => ⟨fun h => ⟨h, hv h⟩, fun h => h.1⟩)
  filter_upwards [(share_iff.mp h1).eventually_const_lt hd] with X hX
  exact hX.trans_le (share_mono inter_subset_right X)

end NaturalPrimeMeans

open NaturalPrimeMeans in
theorem st_density : St_density := by
  intro K _ _ x μ _ h
  refine ⟨fun t S c hS hx => ?_, fun a b hab => ?_⟩
  · by_contra hc
    obtain ⟨d, h1, h2⟩ := exists_between (not_le.mp hc)
    obtain ⟨X, h3, h4⟩ := ((upper h isClosed_singleton h1).and (point hS hx h2)).exists
    exact lt_asymm h3 h4
  · have pt : ∀ t, t = a ∨ t = b → ∀ d < μ.real {t}, ∀ᶠ X in atTop, d < share (x ⁻¹' {t}) X := fun t ht d hd => by
      rcases hab t ht with h0 | ⟨S, hS, hx⟩
      · rw [Measure.real, h0, ENNReal.toReal_zero] at hd
        exact Eventually.of_forall fun X => hd.trans_le (share_nonneg _ X)
      · exact point hS hx hd
    refine share_iff.mpr (tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => upper h isClosed_Icc hc⟩)
    change ∀ᶠ X in atTop, c < share (x ⁻¹' Icc a b) X
    rcases lt_trichotomy a b with lt | rfl | gt
    · have d1 : Disjoint (Ioo a b) {a} := by simp
      have d2 : Disjoint (Ioo a b ∪ {a}) {b} := by simp [lt.ne']
      have e : Icc a b = Ioo a b ∪ {a} ∪ {b} := by rw [Ioo_union_left lt, Ico_union_right lt.le]
      rw [e, measureReal_union d2 (measurableSet_singleton b), measureReal_union d1 (measurableSet_singleton a)] at hc
      obtain ⟨ε, hε, he⟩ : ∃ ε > 0, c + 3 * ε = μ.real (Ioo a b) + μ.real {a} + μ.real {b} :=
        ⟨(μ.real (Ioo a b) + μ.real {a} + μ.real {b} - c) / 3, by linarith, by ring⟩
      filter_upwards [lower h (isOpen_Ioo (a := a) (b := b)) (sub_lt_self _ hε), pt a (Or.inl rfl) _ (sub_lt_self _ hε),
        pt b (Or.inr rfl) _ (sub_lt_self _ hε)] with X h1 h2 h3
      rw [e, preimage_union, share_union (d2.preimage x), preimage_union, share_union (d1.preimage x)]
      linarith
    · rw [Icc_self] at hc ⊢
      exact pt a (Or.inl rfl) c hc
    · rw [Icc_eq_empty_of_lt gt, measureReal_empty] at hc
      exact Eventually.of_forall fun X => hc.trans_le (share_nonneg _ X)

end MainClauses.ArithmeticGeometry.Law
