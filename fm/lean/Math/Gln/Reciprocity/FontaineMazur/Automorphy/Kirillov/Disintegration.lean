import Mathlib

open MeasureTheory Measure Set Filter Topology
open scoped Pointwise ENNReal

namespace FontaineMazurTheory.Automorphy.Kirillov

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] {Γ Q Q' : Subgroup G} {l μ ν : Measure G}
  {D U V : Set G}

structure IsHaarOn (Q : Subgroup G) (l : Measure G) : Prop where
  finite : IsFiniteMeasureOnCompacts l
  invariant : ∀ q ∈ Q, MeasurePreserving (q * ·) l l
  ae_mem : ∀ᵐ y ∂l, y ∈ Q

theorem IsHaarOn.smul (h : IsHaarOn Q l) {c : ℝ≥0∞} (hc : c ≠ ∞) : IsHaarOn Q (c • l) :=
  have := h.finite
  ⟨.smul l hc, fun q hq => (h.invariant q hq).smul_measure c, ae_smul_measure h.ae_mem c⟩

theorem exists_isHaarOn (hQ : IsClosed (Q : Set G)) : ∃ l, IsHaarOn Q l ∧ ∀ s ∈ 𝓝 (1 : G), l s ≠ 0 := by
  have emb : IsClosedEmbedding (Subtype.val : Q → G) := hQ.isClosedEmbedding_subtypeVal
  have : LocallyCompactSpace Q := emb.locallyCompactSpace
  have me := emb.measurableEmbedding
  refine ⟨(haar : Measure Q).map Subtype.val, ⟨⟨fun s hs => ?_⟩, fun q hq => ?_, ?_⟩, fun s hs => ?_⟩
  · rw [me.map_apply]; exact (emb.isCompact_preimage hs).measure_lt_top
  · exact (me.measurable.measurePreserving _).of_semiconj (measurePreserving_mul_left haar (⟨q, hq⟩ : Q))
      (fun _ => rfl) (measurable_const_mul q)
  · exact me.ae_map_iff.2 (.of_forall Subtype.prop)
  · rw [me.map_apply]; exact (measure_pos_of_mem_nhds _ (emb.continuous.tendsto 1 hs)).ne'

theorem exists_eq_mconv (hQ : IsClosed (Q : Set G)) [IsFiniteMeasureOnCompacts μ]
    (inv : ∀ q ∈ Q, MeasurePreserving (q * ·) μ μ) (hU : U ∈ 𝓝 1) (hV : IsCompact V) (sub : U * U ⊆ V)
    (ae : ∀ᵐ y ∂μ, ∃ q ∈ Q, q * y ∈ U) :
    ∃ l ν, IsHaarOn Q l ∧ IsProbabilityMeasure ν ∧ (∀ᵐ k ∂ν, k ∈ V) ∧ μ = l ∗ₘ ν := by
  obtain ⟨l, hl, pos⟩ := exists_isHaarOn hQ
  have := hl.finite
  have mV := hV.measurableSet
  let m (y : G) := l ((·⁻¹ * y) ⁻¹' V)
  have ms (y : G) : MeasurableSet ((·⁻¹ * y) ⁻¹' V) := mV.preimage (by fun_prop)
  have mm : Measurable m :=
    measurable_measure_prodMk_left (s := (fun x : G × G => x.2⁻¹ * x.1) ⁻¹' V) (mV.preimage (by fun_prop))
  have im (q) (hq : q ∈ Q) (y) : m (q * y) = m y := by
    refine ((hl.invariant q hq).measure_preimage (ms _).nullMeasurableSet).symm.trans (congrArg l ?_)
    ext p; simp [mul_assoc]
  obtain ⟨b, hb⟩ : ∃ b, b = V.indicator fun y => (m y)⁻¹ := ⟨_, rfl⟩
  have mb : Measurable b := hb ▸ mm.inv.indicator mV
  have one : ∀ᵐ y ∂μ, ∫⁻ p, b (p⁻¹ * y) ∂l = 1 := by
    filter_upwards [ae] with y ⟨q, hq, hy⟩
    have h0 : m y ≠ 0 := im q hq y ▸ pos _ (mem_of_superset (inv_mem_nhds_one G hU) fun p hp => sub (mul_mem_mul hp hy))
    have h1 : m y ≠ ∞ := (((Homeomorph.inv G).trans (.mulRight y)).isCompact_preimage.2 hV).measure_ne_top
    rw [← ENNReal.inv_mul_cancel h0 h1, ← lintegral_indicator_const (ms y)]
    refine lintegral_congr_ae (hl.ae_mem.mono fun p hp => ?_)
    by_cases h : p⁻¹ * y ∈ V <;> simp [hb, h, im _ (inv_mem hp)]
  have eq : μ = l ∗ₘ μ.withDensity b := ext_of_lintegral _ fun f hf => calc
    _ = ∫⁻ y, ∫⁻ p, b (p⁻¹ * y) * f y ∂l ∂μ := lintegral_congr_ae <| one.mono fun y hy => by
      dsimp only; rw [lintegral_mul_const _ (by fun_prop), hy, one_mul]
    _ = _ := by
      rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop)), lintegral_mconv hf]
      refine lintegral_congr_ae (hl.ae_mem.mono fun p hp => ?_)
      dsimp only
      rw [lintegral_withDensity_eq_lintegral_mul _ mb (by fun_prop), ← (inv p hp).lintegral_comp (by fun_prop)]
      simp
  have mem : ∀ᵐ k ∂μ.withDensity b, k ∈ V :=
    (ae_withDensity_iff mb).2 (.of_forall fun k hk => mem_of_indicator_ne_zero (hb ▸ hk))
  have : SFinite (μ.withDensity b) := inferInstance
  generalize μ.withDensity b = ν at eq mem this
  have hV1 : V ∈ 𝓝 1 := mem_of_superset hU ((subset_mul_left U (mem_of_mem_nhds hU)).trans sub)
  rcases eq_zero_or_neZero ν with rfl | h0
  · exact ⟨_, dirac 1, hl.smul ENNReal.zero_ne_top, inferInstance, by simpa using mem_of_mem_nhds hV1, by simp [eq]⟩
  have : IsFiniteMeasure ν := by
    refine ⟨ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top ((hV.mul hV).measure_ne_top (μ := μ)) ?_) (pos V hV1)⟩
    rw [← measure_congr (ae_eq_univ.2 mem : V =ᵐ[ν] univ), ← prod_prod, eq, mconv,
      map_apply (by fun_prop) (hV.mul hV).measurableSet]
    exact measure_mono fun x hx => mul_mem_mul hx.1 hx.2
  refine ⟨ν univ • l, (ν univ)⁻¹ • ν, hl.smul (measure_ne_top ν univ), inferInstance, ae_smul_measure mem _, ?_⟩
  rw [mconv_smul_left, mconv_smul_right, smul_smul, ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top ν univ), one_smul, eq]

structure IsDomain (Γ : Subgroup G) (D : Set G) : Prop where
  countable : Countable Γ
  measurable : MeasurableSet D
  existsUnique : ∀ y : G, ∃! γ : Γ, (γ : G) * y ∈ D

theorem IsDomain.map_restrict_mconv (hD : IsDomain Γ D) (le : Γ ≤ Q) (hl : IsHaarOn Q l) [SFinite ν] {X : Type*}
    [MeasurableSpace X] {f : G → X} (hf : Measurable f) (inv : ∀ γ ∈ Γ, ∀ y, f (γ * y) = f y) :
    ((l ∗ₘ ν).restrict D).map f = (l.restrict D ∗ₘ ν).map f := by
  have := hl.finite; have := hD.countable
  have : SMulInvariantMeasure Γ G l := ⟨fun γ s hs => (hl.invariant γ (le γ.2)).measure_preimage hs.nullMeasurableSet⟩
  ext s hs
  have h1 := hf hs; have h2 := h1.inter hD.measurable
  rw [map_apply hf hs, map_apply hf hs, restrict_apply h1, mconv, mconv, map_apply measurable_mul h1,
    map_apply measurable_mul h2, prod_apply_symm (measurable_mul h1), prod_apply_symm (measurable_mul h2)]
  refine lintegral_congr fun k => ?_
  rw [restrict_apply' hD.measurable]
  have d1 : IsFundamentalDomain Γ ((· * k) ⁻¹' D) l := .mk' (measurable_mul_const k hD.measurable).nullMeasurableSet
    fun y => by simpa [Subgroup.smul_def, mul_assoc] using hD.existsUnique (y * k)
  refine d1.measure_set_eq (.mk' hD.measurable.nullMeasurableSet hD.existsUnique) (measurable_mul_const k h1) fun γ => ?_
  ext y
  change f (γ * y * k) ∈ s ↔ f (y * k) ∈ s
  rw [mul_assoc, inv γ γ.2]

theorem IsHaarOn.exists_fibre (hl : IsHaarOn Q' l) (hD : IsDomain Γ D) (hQ : IsClosed (Q : Set G)) (le : Γ ≤ Q)
    (le' : Q ≤ Q') (hU : U ∈ 𝓝 1) (hV : IsCompact V) (sub : U * U ⊆ V) {φ : G → ℝ} (mφ : Measurable φ)
    (bound : ∀ y, φ y ∈ Icc 0 1) (inv : ∀ q ∈ Q, ∀ y ∈ Q', φ (q * y) = φ y)
    (support : ∀ y ∈ Q', φ y ≠ 0 → ∃ q ∈ Q, q * y ∈ U) :
    ∃ l' ν : Measure G, IsHaarOn Q l' ∧ IsProbabilityMeasure ν ∧ (∀ᵐ k ∂ν, k ∈ V) ∧
      (∀ s, MeasurableSet s → (∀ γ ∈ Γ, ∀ y, γ * y ∈ s ↔ y ∈ s) →
        ∫⁻ y in s, .ofReal (φ y) ∂l.restrict D = ∫⁻ k, l'.restrict D ((· * k) ⁻¹' s) ∂ν) ∧
      ∀ f : G → ℂ, Measurable f → (∀ γ ∈ Γ, ∀ y, f (γ * y) = f y) → IntegrableOn f D l →
        ∫ y in D, φ y * f y ∂l = ∫ k, ∫ p in D, f (p * k) ∂l' ∂ν := by
  have := hl.finite
  have md := mφ.ennreal_ofReal
  have small : l.withDensity (fun y => .ofReal (φ y)) ≤ l :=
    (withDensity_mono (g := 1) (.of_forall fun y => ENNReal.ofReal_le_one.2 (bound y).2)).trans withDensity_one.le
  have : IsFiniteMeasureOnCompacts (l.withDensity fun y => .ofReal (φ y)) := ⟨fun s hs => (small s).trans_lt hs.measure_lt_top⟩
  obtain ⟨l', ν, hl', hν, mem, eq⟩ := exists_eq_mconv (μ := l.withDensity fun y => .ofReal (φ y)) hQ
    (fun q hq => ⟨measurable_const_mul q, Measure.ext fun s hs => by
      rw [map_apply (measurable_const_mul q) hs, withDensity_apply _ hs, withDensity_apply _ (measurable_const_mul q hs),
        ← (hl.invariant q (le' hq)).setLIntegral_comp_preimage hs md]
      exact lintegral_congr_ae (ae_restrict_of_ae (hl.ae_mem.mono fun y hy => by simp only [inv q hq y hy]))⟩)
    hU hV sub ((ae_withDensity_iff md).2 (hl.ae_mem.mono fun y hy h => support y hy fun e => h (by simp [e])))
  have := hl'.finite
  refine ⟨l', ν, hl', hν, mem, fun s hs is => ?_, fun f hf fi int => ?_⟩
  · have h := congr($(hD.map_restrict_mconv (ν := ν) le hl' hs.mem fun γ hγ y => propext (is γ hγ y)) {p | p})
    rw [map_apply hs.mem .of_discrete, map_apply hs.mem .of_discrete] at h
    rw [← withDensity_apply _ hs, ← restrict_withDensity hD.measurable, eq]
    exact h.trans ((map_apply measurable_mul hs).trans (prod_apply_symm (measurable_mul hs)))
  · have id : ProbabilityTheory.IdentDistrib f (fun x : G × G => f (x.1 * x.2))
        ((l.withDensity fun y => .ofReal (φ y)).restrict D) ((l'.restrict D).prod ν) :=
      ⟨hf.aemeasurable, (hf.comp measurable_mul).aemeasurable,
        eq ▸ (hD.map_restrict_mconv le hl' hf fi).trans (map_map hf measurable_mul)⟩
    refine Eq.trans ?_ (id.integral_eq.trans (integral_prod_symm _ (id.integrable_snd (int.mono_measure small))))
    rw [restrict_withDensity hD.measurable, integral_withDensity_eq_integral_toReal_smul md (by simp)]
    simp [ENNReal.toReal_ofReal (bound _).1]

end FontaineMazurTheory.Automorphy.Kirillov
