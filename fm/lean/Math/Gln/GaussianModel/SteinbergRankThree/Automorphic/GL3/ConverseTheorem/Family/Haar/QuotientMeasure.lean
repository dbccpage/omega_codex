import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Basic

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n n' r s : ℕ} {H H' H'' S : Set (G k n)} {μ μ' ν : Measure (G k n)}
  {E : Type*} [NormedAddCommGroup E] {a : G k n}

theorem SameOn.symm (h : SameOn H μ μ') : SameOn H μ' μ := fun S a b => (h S a b).symm

theorem SameOn.trans (h : SameOn H μ μ') (h' : SameOn H μ' ν) : SameOn H μ ν := fun S a b => (h S a b).trans (h' S a b)

theorem SameOn.smul (h : SameOn H μ μ') (c : ℝ≥0) : SameOn H (c • μ) (c • μ') := fun S a b => by
  simp only [Measure.smul_apply, h S a b]

theorem SameOn.restrict (h : SameOn H μ μ') (hS : MeasurableSet S) (inv : LeftInv H (· ∈ S)) :
    SameOn H (μ.restrict S) (μ'.restrict S) := fun T a b => by
  rw [Measure.restrict_apply a, Measure.restrict_apply a]
  exact h _ (a.inter hS) fun u hu g => congrArg₂ And (b u hu g) (inv u hu g)

theorem SameOn.map_eq (h : SameOn H μ μ') {X : Type*} [MeasurableSpace X] {F : G k n → X} (hF : Measurable F)
    (inv : LeftInv H F) : μ.map F = μ'.map F := by
  ext S hS
  rw [Measure.map_apply hF hS, Measure.map_apply hF hS]
  exact h _ (hF hS) fun u hu g => congrArg (· ∈ S) (inv u hu g)

theorem SameOn.identDistrib (h : SameOn H μ μ') {X : Type*} [MeasurableSpace X] {F : G k n → X} (hF : Measurable F)
    (inv : LeftInv H F) : ProbabilityTheory.IdentDistrib F F μ μ' := ⟨hF.aemeasurable, hF.aemeasurable, h.map_eq hF inv⟩

theorem SameOn.lintegral (h : SameOn H μ μ') {F : G k n → ℝ≥0∞} (hF : Measurable F) (inv : LeftInv H F) :
    ∫⁻ g, F g ∂μ = ∫⁻ g, F g ∂μ' := (h.identDistrib hF inv).lintegral_eq

theorem SameOn.integral (h : SameOn H μ μ') {F : G k n → ℂ} (hF : Measurable F) (inv : LeftInv H F) :
    ∫ g, F g ∂μ = ∫ g, F g ∂μ' := (h.identDistrib hF inv).integral_eq

theorem SameOn.integrable (h : SameOn H μ μ') {F : G k n → ℂ} (hF : Measurable F) (inv : LeftInv H F) :
    Integrable F μ ↔ Integrable F μ' := (h.identDistrib hF inv).integrable_iff

theorem SameOn.eLpNorm (h : SameOn H μ μ') {F : G k n → ℂ} (hF : Measurable F) (inv : LeftInv H F) (p : ℝ≥0∞) :
    eLpNorm F p μ = eLpNorm F p μ' := (h.identDistrib hF inv).eLpNorm_eq p

namespace Haar

theorem lintegral_mconv_symm [SFinite ν] [SFinite μ] {F : G k n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F g ∂(ν ∗ₘ μ) = ∫⁻ g, ∫⁻ h, F (h * g) ∂ν ∂μ := by
  rw [Measure.lintegral_mconv hF]
  exact lintegral_lintegral_swap (hF.comp measurable_mul).aemeasurable

theorem mconv_apply [SFinite μ] (hS : MeasurableSet S) : (ν ∗ₘ μ) S = ∫⁻ h, μ ((h * ·) ⁻¹' S) ∂ν := by
  rw [Measure.mconv, Measure.map_apply measurable_mul hS, Measure.prod_apply (measurable_mul hS)]
  rfl

theorem mconv_apply_symm [SFinite ν] [SFinite μ] (hS : MeasurableSet S) : (ν ∗ₘ μ) S = ∫⁻ g, ν ((· * g) ⁻¹' S) ∂μ := by
  rw [Measure.mconv, Measure.map_apply measurable_mul hS, Measure.prod_apply_symm (measurable_mul hS)]
  rfl

theorem smul_mconv [SFinite μ] (c : ℝ≥0) : (c • ν) ∗ₘ μ = c • (ν ∗ₘ μ) := Measure.mconv_smul_left ν μ c

theorem mconv_smul [SFinite ν] [SFinite μ] (c : ℝ≥0) : ν ∗ₘ (c • μ) = c • (ν ∗ₘ μ) := by
  ext S hS
  rw [Measure.smul_apply, mconv_apply_symm hS, mconv_apply_symm hS, lintegral_smul_measure]

theorem measure_mul_right (hH : Unimodular H) (hν : IsHaar H ν) (ha : a ∈ H) (S) : ν ((· * a) ⁻¹' S) = ν S := by
  rw [← (measurableEmbedding_mulRight a).map_apply, hH.map_mul_right hν a ha]

theorem measure_slice_le (hH : Unimodular H) (hν : IsHaar H ν) (C : Set (G k n)) (g) : ν ((· * g) ⁻¹' C) ≤ ν (C * C⁻¹) := by
  by_cases h : ∃ a ∈ H, a * g ∈ C
  · obtain ⟨a, ha, hg⟩ := h
    rw [← measure_mul_right hH hν ha]
    exact measure_mono fun b hb => ⟨b * a * g, hb, (a * g)⁻¹, Set.inv_mem_inv.2 hg, by group⟩
  · exact (measure_mono_null (fun a ha m => h ⟨a, m, ha⟩) hν.compl).trans_le bot_le

theorem exists_section (hH : Unimodular H) (hν : IsHaar H ν) :
    ∃ β : G k n → ℝ≥0∞, Measurable β ∧ ∀ g, ∫⁻ h, β (h * g) ∂ν = 1 := by
  have := hν.finite
  have cpt := isCompact_compactCovering (G k n)
  obtain ⟨δ, pos, lt⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable ENNReal.top_ne_zero _
    fun i => ((cpt i).mul (cpt i).inv).measure_ne_top (μ := ν)
  let φ (g : G k n) : ℝ≥0∞ := ∑' i, (compactCovering (G k n) i).indicator (fun _ => (δ i : ℝ≥0∞)) g
  have mi (i) : Measurable ((compactCovering (G k n) i).indicator fun _ => (δ i : ℝ≥0∞)) :=
    measurable_const.indicator (cpt i).measurableSet
  have mφ : Measurable φ := .tsum mi
  let Φ (g : G k n) := ∫⁻ h, φ (h * g) ∂ν
  have mΦ : Measurable Φ := (mφ.comp measurable_mul).lintegral_prod_left'
  have fin (g) : Φ g ≠ ∞ := by
    refine (lt_of_le_of_lt ?_ lt).ne
    refine (lintegral_tsum fun i => ((mi i).comp (measurable_mul_const g)).aemeasurable).trans_le (ENNReal.tsum_le_tsum fun i => ?_)
    refine (lintegral_indicator_const_comp (measurable_mul_const g) (cpt i).measurableSet _).trans_le ?_
    rw [mul_comm]
    gcongr ?_ * _
    exact measure_slice_le hH hν _ g
  have ne (g) : Φ g ≠ 0 := by
    refine ((lintegral_pos_iff_support (mφ.comp (measurable_mul_const g))).2
      ((Measure.measure_univ_pos.2 hν.ne_zero).trans_le (measure_mono fun h _ e => ?_))).ne'
    obtain ⟨i, hi⟩ := exists_mem_compactCovering (h * g)
    have := ENNReal.tsum_eq_zero.1 e i
    simp [hi, (pos i).ne'] at this
  refine ⟨fun g => φ g * (Φ g)⁻¹, mφ.mul mΦ.inv, fun g => ?_⟩
  rw [← ENNReal.mul_inv_cancel (ne g) (fin g), ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ne g))]
  refine lintegral_congr_ae ((isHaar_ae_mem hν).mono fun h hh => ?_)
  have : Φ (h * g) = Φ g := by simpa only [mul_assoc] using hH.lintegral_mul_right hν hh fun x => φ (x * g)
  simp only [this]

theorem exists_density (hH : Unimodular H) (hν : IsHaar H ν) : ∃ β : G k n → ℝ≥0∞, ∀ μ : Measure (G k n), SFinite μ →
    ∀ S, MeasurableSet S → LeftInv H (· ∈ S) → μ S = ∫⁻ g in S, β g ∂(ν ∗ₘ μ) := by
  obtain ⟨β, mβ, one⟩ := exists_section hH hν
  have := hν.finite
  refine ⟨β, fun μ _ S hS inv => ?_⟩
  rw [← lintegral_indicator hS, lintegral_mconv_symm (mβ.indicator hS), ← lintegral_indicator_one hS]
  refine lintegral_congr fun g => ?_
  by_cases hg : g ∈ S
  · rw [Set.indicator_of_mem hg, Pi.one_apply, ← one g]
    exact lintegral_congr_ae ((isHaar_ae_mem hν).mono fun h hh => (Set.indicator_of_mem ((inv h hh g).mpr hg) β).symm)
  · rw [Set.indicator_of_notMem hg, ← lintegral_zero (μ := ν)]
    exact lintegral_congr_ae ((isHaar_ae_mem hν).mono fun h hh => (Set.indicator_of_notMem (mt (inv h hh g).mp hg) β).symm)

theorem sameOn_of_mconv (hH : Unimodular H) (hν : IsHaar H ν) [SFinite μ] [SFinite μ'] (e : ν ∗ₘ μ = ν ∗ₘ μ') :
    SameOn H μ μ' := fun S hS inv => by
  obtain ⟨β, h⟩ := exists_density hH hν
  rw [h μ ‹_› S hS inv, h μ' ‹_› S hS inv, e]

end Haar

theorem Unimodular.isQuot (hH : Unimodular H) (hH' : IsClosedSub H') (sub : H ⊆ H') : IsQuot H H' (quot H H') := by
  obtain ⟨β, mβ, one⟩ := Haar.exists_section hH hH.isHaar
  have e : haarOn H ∗ₘ (haarOn H').withDensity β = haarOn H' := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [Measure.lintegral_mconv hF]
    calc _ = ∫⁻ h, ∫⁻ g, β (h⁻¹ * g) * F g ∂haarOn H' ∂haarOn H := ?_
      _ = _ := ?_
    · refine lintegral_congr_ae ((isHaar_ae_mem hH.isHaar).mono fun h hh => ?_)
      refine (lintegral_withDensity_eq_lintegral_mul _ mβ (hF.comp (measurable_const_mul h))).trans ?_
      simpa using isHaar_lintegral_mul_left hH'.isHaar (sub hh) fun g => β (h⁻¹ * g) * F g
    · rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun g => ?_
      rw [lintegral_mul_const _ (by fun_prop), hH.lintegral_inv hH.isHaar fun h => β (h * g), one, one_mul]
  have := Classical.epsilon_spec (p := fun μ : Measure (G k n) => SFinite μ ∧ ∃ ν, IsHaar H ν ∧ IsHaar H' (ν ∗ₘ μ))
    ⟨(haarOn H').withDensity β, inferInstance, _, hH.isHaar, e.symm ▸ hH'.isHaar⟩
  exact ⟨hH, hH', sub, this.1, this.2⟩

theorem IsQuot.isHaar (h : IsQuot H H' μ) (hν : IsHaar H ν) : IsHaar H' (ν ∗ₘ μ) := by
  have := h.sfinite
  obtain ⟨ν', h1, h2⟩ := h.conv
  obtain ⟨c, hc, rfl⟩ := h.small.unique hν h1
  rw [Haar.smul_mconv]
  exact isHaar_smul h2 hc

theorem IsQuot.unique (h : IsQuot H H' μ) (h' : IsQuot H H' μ') : ∃ c : ℝ≥0, 0 < c ∧ SameOn H μ (c • μ') := by
  have := h.sfinite
  have := h'.sfinite
  obtain ⟨c, hc, e⟩ := h.large.unique (h.isHaar h.small.isHaar) (h'.isHaar h.small.isHaar)
  exact ⟨c, hc, Haar.sameOn_of_mconv h.small h.small.isHaar (by rw [e, Haar.mconv_smul])⟩

theorem IsQuot.smul (h : IsQuot H H' μ) {c : ℝ≥0} (hc : 0 < c) : IsQuot H H' (c • μ) := by
  have := h.sfinite
  refine ⟨h.small, h.large, h.subset, inferInstance, _, h.small.isHaar, ?_⟩
  rw [Haar.mconv_smul]
  exact isHaar_smul (h.isHaar h.small.isHaar) hc

theorem IsQuot.ae_mem (h : IsQuot H H' μ) : ∀ᵐ g ∂μ, g ∈ H' := by
  obtain ⟨β, e⟩ := Haar.exists_density h.small h.small.isHaar
  refine (e μ h.sfinite H'ᶜ h.large.closed.measurableSet.compl fun a ha g => ?_).trans
    (setLIntegral_measure_zero _ _ (h.isHaar h.small.isHaar).compl)
  exact propext (h.large.mul_mem_iff_left (h.subset ha) g).not

theorem IsQuot.trans (h : IsQuot H H' μ) (h' : IsQuot H' H'' μ') : IsQuot H H'' (μ ∗ₘ μ') := by
  have := h.sfinite
  have := h'.sfinite
  refine ⟨h.small, h'.large, h.subset.trans h'.subset, inferInstance, _, h.small.isHaar, ?_⟩
  rw [← Measure.mconv_assoc]
  exact h'.isHaar (h.isHaar h.small.isHaar)

theorem IsQuot.sameOn_mul_right (h : IsQuot H H' μ) (hH' : Unimodular H') (ha : a ∈ H') : SameOn H (μ.map (· * a)) μ := by
  have := h.sfinite
  refine Haar.sameOn_of_mconv h.small h.small.isHaar ?_
  rw [← Measure.mconv_dirac, ← Measure.mconv_assoc, Measure.mconv_dirac, hH'.map_mul_right (h.isHaar h.small.isHaar) a ha]

theorem IsQuot.integral_mul_right (h : IsQuot H H' μ) (hH' : Unimodular H') (ha : a ∈ H') {F : G k n → ℂ}
    (hF : Measurable F) (inv : LeftInv H F) : ∫ g, F (g * a) ∂μ = ∫ g, F g ∂μ := by
  rw [← (h.sameOn_mul_right hH' ha).integral hF inv, (measurableEmbedding_mulRight a).integral_map]

theorem IsQuot.measure_pos (h : IsQuot H H' μ) (hS : IsOpen S) (inv : LeftInv H (· ∈ S)) (ne : (S ∩ H').Nonempty) : 0 < μ S := by
  have := h.sfinite
  refine pos_iff_ne_zero.2 fun z => (h.large.measure_pos (h.isHaar h.small.isHaar) hS ne).ne' ?_
  rw [Haar.mconv_apply hS.measurableSet]
  exact lintegral_eq_zero_of_ae_eq_zero ((isHaar_ae_mem h.small.isHaar).mono fun a ha =>
    measure_mono_null (fun g hg => (inv a ha g).mp hg) z)

theorem IsQuot.measure_lt_top (h : IsQuot H H' μ) {C : Set (G k n)} (hC : IsCompact C)
    (sub : ∀ g ∈ S, g ∈ H' → ∃ u ∈ H, u * g ∈ C) : μ S < ∞ := by
  have := h.sfinite
  have := (h.isHaar h.small.isHaar).finite
  obtain ⟨V, hV, nh⟩ := exists_compact_mem_nhds (1 : G k n)
  have pos : 0 < haarOn H V := (h.small.measure_pos h.small.isHaar isOpen_interior
    ⟨1, mem_interior_iff_mem_nhds.2 nh, h.small.one_mem⟩).trans_le (measure_mono interior_subset)
  have fin := (hV.mul hC).measure_lt_top (μ := haarOn H ∗ₘ μ)
  rw [Haar.mconv_apply_symm (hV.mul hC).measurableSet] at fin
  have m : Measurable fun g => haarOn H ((· * g) ⁻¹' (V * C)) :=
    measurable_measure_prodMk_right (measurable_mul (hV.mul hC).measurableSet)
  refine lt_of_le_of_lt (measure_mono_ae (h.ae_mem.mono fun g hg hS => ?_))
    (ENNReal.lt_top_of_mul_ne_top_right ((mul_meas_ge_le_lintegral m (haarOn H V)).trans_lt fin).ne pos.ne')
  obtain ⟨u, hu, hc⟩ := sub g hS hg
  refine le_of_le_of_eq (measure_mono ?_) (Haar.measure_mul_right h.small h.small.isHaar hu ((· * g) ⁻¹' (V * C)))
  exact fun v hv => ⟨v, hv, u * g, hc, (mul_assoc _ _ _).symm⟩

theorem IsQuot.integrable (h : IsQuot H H' μ) {F : G k n → ℂ} (hF : Continuous F) (inv : LeftInv H (‖F ·‖))
    {C : Set (G k n)} (hC : IsCompact C) (sub : ∀ g ∈ H', F g ≠ 0 → ∃ u ∈ H, u * g ∈ C) : Integrable F μ := by
  obtain ⟨A, hA⟩ := hC.exists_bound_of_continuousOn hF.continuousOn
  refine (integrableOn_iff_integrable_of_support_subset subset_rfl).1 (Measure.integrableOn_of_bounded (M := A)
    (h.measure_lt_top hC fun g a b => sub g b a).ne hF.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_of_ae h.ae_mem, ae_restrict_mem hF.isOpen_support.measurableSet] with g a b
  obtain ⟨u, hu, hc⟩ := sub g a b
  exact (inv u hu g).symm.trans_le (hA _ hc)

theorem IsQuot.map (h : IsQuot H H' μ) (φ : G k n →* G k n') (cont : Continuous φ) {H₁ H₁' : Set (G k n')}
    (closed : IsClosed H₁) (closed' : IsClosed H₁') (image : φ '' H = H₁) (bij : Set.BijOn φ H' H₁') :
    IsQuot H₁ H₁' (μ.map φ) := by
  have := h.sfinite
  subst image
  obtain rfl := bij.image_eq
  have h1 := h.small.isHaar_map h.small.isHaar φ cont closed (bij.injOn.mono h.subset).bijOn_image
  refine ⟨⟨h.small.image φ closed, ?_⟩, h.large.image φ closed', Set.image_mono h.subset, inferInstance, _, h1, ?_⟩
  · rintro ν hν _ ⟨a, ha, rfl⟩
    obtain ⟨c, -, rfl⟩ := (h.small.image φ closed).unique hν h1
    ext S hS
    rw [Measure.map_apply (measurable_mul_const _) hS, Measure.smul_apply, Measure.smul_apply,
      Measure.map_apply cont.measurable hS, Measure.map_apply cont.measurable (measurable_mul_const _ hS),
      ← Haar.measure_mul_right h.small h.small.isHaar ha (φ ⁻¹' S)]
    simp only [Set.preimage_preimage, map_mul]
  · rw [← Measure.map_mconv_monoidHom φ cont.measurable]
    exact h.large.isHaar_map (h.isHaar h.small.isHaar) φ cont closed' bij

end AutomorphicGLn.Family
