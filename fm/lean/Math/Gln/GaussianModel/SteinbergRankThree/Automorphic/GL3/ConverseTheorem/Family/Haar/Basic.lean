import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n n' r s : ℕ} {H H' H'' S : Set (G k n)} {μ μ' ν : Measure (G k n)}
  {E : Type*} [NormedAddCommGroup E] {a : G k n}

theorem isHaar_smul (h : IsHaar H μ) {c : ℝ≥0} (hc : 0 < c) : IsHaar H (c • μ) := by
  have := h.finite
  refine ⟨fun e => h.ne_zero ?_, by simp [h.compl], inferInstance, fun a ha => ?_⟩
  · simpa [smul_smul, hc.ne'] using congrArg (c⁻¹ • ·) e
  · rw [Measure.map_smul, h.invariant a ha]
    try fun_prop

theorem isHaar_sigmaFinite (h : IsHaar H μ) : SigmaFinite μ := have := h.finite; inferInstance

instance sigmaFinite_haarOn (H : Set (G k n)) : SigmaFinite (haarOn H) := inferInstance

theorem isHaar_ae_mem (h : IsHaar H μ) : ∀ᵐ g ∂μ, g ∈ H := h.compl

theorem isHaar_lintegral_mul_left (h : IsHaar H μ) (ha : a ∈ H) (F : G k n → ℝ≥0∞) : ∫⁻ g, F (a * g) ∂μ = ∫⁻ g, F g ∂μ :=
  MeasurePreserving.lintegral_comp_emb ⟨measurable_const_mul a, h.invariant a ha⟩ (measurableEmbedding_mulLeft a) F

theorem Unimodular.lintegral_mul_right (hH : Unimodular H) (h : IsHaar H μ) (ha : a ∈ H) (F : G k n → ℝ≥0∞) :
    ∫⁻ g, F (g * a) ∂μ = ∫⁻ g, F g ∂μ :=
  MeasurePreserving.lintegral_comp_emb ⟨measurable_mul_const a, hH.map_mul_right h a ha⟩ (measurableEmbedding_mulRight a) F

theorem Unimodular.integral_mul_right [NormedSpace ℝ E] (hH : Unimodular H) (h : IsHaar H μ) (ha : a ∈ H) (F : G k n → E) :
    ∫ g, F (g * a) ∂μ = ∫ g, F g ∂μ :=
  MeasurePreserving.integral_comp ⟨measurable_mul_const a, hH.map_mul_right h a ha⟩ (measurableEmbedding_mulRight a) F

namespace Haar

theorem exists_model (P : Subgroup (G k n)) (hP : IsClosed (P : Set (G k n))) : ∃ m, IsHaar (P : Set (G k n)) m ∧
    (∀ S, IsOpen S → (S ∩ (P : Set (G k n))).Nonempty → 0 < m S) ∧
    ∀ μ, IsHaar (P : Set (G k n)) μ → ∃ c : ℝ≥0, 0 < c ∧ μ = c • m := by
  have : LocallyCompactSpace P := hP.locallyCompactSpace
  have : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology (P : Set (G k n)))
  have cl : Topology.IsClosedEmbedding (Subtype.val : P → G k n) := hP.isClosedEmbedding_subtypeVal
  have emb := cl.measurableEmbedding
  have comm (m : Measure P) (p : P) : (m.map (p * ·)).map Subtype.val = (m.map Subtype.val).map (p.1 * ·) := by
    rw [Measure.map_map emb.measurable (measurable_const_mul p), Measure.map_map (measurable_const_mul _) emb.measurable]
    rfl
  have pos (S) (hS : IsOpen S) (ne : (S ∩ (P : Set (G k n))).Nonempty) : 0 < (Measure.haar : Measure P).map Subtype.val S := by
    obtain ⟨g, h1, h2⟩ := ne
    rw [emb.map_apply]
    exact (hS.preimage cl.continuous).measure_pos _ ⟨⟨g, h2⟩, h1⟩
  refine ⟨(Measure.haar : Measure P).map Subtype.val, ⟨fun e => ?_, ?_, ⟨fun C hC => ?_⟩, fun p hp => ?_⟩, pos, fun μ h => ?_⟩
  · simpa [e] using pos .univ isOpen_univ ⟨1, trivial, P.one_mem⟩
  · rw [emb.map_apply]
    exact measure_mono_null (fun p hp => hp p.2) measure_empty
  · rw [emb.map_apply]
    exact (cl.isCompact_preimage hC).measure_lt_top
  · rw [← comm _ ⟨p, hp⟩, map_mul_left_eq_self]
  · have e : (μ.comap (Subtype.val : P → G k n)).map Subtype.val = μ := by
      rw [emb.map_comap]
      exact Measure.restrict_eq_self_of_ae_mem ((isHaar_ae_mem h).mono fun g hg => ⟨⟨g, hg⟩, rfl⟩)
    have := h.finite
    have : IsFiniteMeasureOnCompacts (μ.comap (Subtype.val : P → G k n)) :=
      ⟨fun C hC => by rw [emb.comap_apply]; exact (hC.image cl.continuous).measure_lt_top⟩
    have : (μ.comap (Subtype.val : P → G k n)).IsMulLeftInvariant :=
      ⟨fun p => emb.map_injective (by rw [comm, e, h.invariant _ p.2])⟩
    rw [Measure.isMulLeftInvariant_eq_smul (μ.comap (Subtype.val : P → G k n)) .haar, Measure.map_smul] at e
    · refine ⟨_, pos_iff_ne_zero.2 fun z => h.ne_zero ?_, e.symm⟩
      rw [← e, z, zero_smul]
    all_goals fun_prop

end Haar

theorem IsClosedSub.isHaar (hH : IsClosedSub H) : IsHaar H (haarOn H) := by
  have h : ∃ μ, IsHaar H μ := (Haar.exists_model hH.subgroup hH.closed).imp fun _ h => h.1
  rw [haarOn, dif_pos h]
  exact h.choose_spec

theorem IsClosedSub.unique (hH : IsClosedSub H) (h : IsHaar H μ) (h' : IsHaar H μ') : ∃ c : ℝ≥0, 0 < c ∧ μ = c • μ' := by
  obtain ⟨m, -, -, u⟩ := Haar.exists_model hH.subgroup hH.closed
  obtain ⟨c, hc, rfl⟩ := u μ h
  obtain ⟨c', hc', rfl⟩ := u μ' h'
  exact ⟨c / c', by positivity, by rw [smul_smul, div_mul_cancel₀ _ hc'.ne']⟩

theorem IsClosedSub.measure_pos (hH : IsClosedSub H) (h : IsHaar H μ) (hS : IsOpen S) (ne : (S ∩ H).Nonempty) : 0 < μ S := by
  obtain ⟨m, -, pos, u⟩ := Haar.exists_model hH.subgroup hH.closed
  obtain ⟨c, hc, rfl⟩ := u μ h
  exact ENNReal.mul_pos (ENNReal.coe_ne_zero.2 hc.ne') (pos S hS ne).ne'

theorem IsClosedSub.image (hH : IsClosedSub H) (φ : G k n →* G k n') (closed : IsClosed (φ '' H)) : IsClosedSub (φ '' H) :=
  .of (hH.subgroup.map φ) closed

theorem IsClosedSub.isHaar_map (hH : IsClosedSub H) (h : IsHaar H μ) (φ : G k n →* G k n') (cont : Continuous φ)
    {H₁ : Set (G k n')} (closed : IsClosed H₁) (bij : Set.BijOn φ H H₁) : IsHaar H₁ (μ.map φ) := by
  obtain rfl := bij.image_eq
  refine ⟨(Measure.map_ne_zero_iff cont.aemeasurable).2 h.ne_zero, ?_, ⟨fun C hC => ?_⟩, ?_⟩
  · rw [Measure.map_apply cont.measurable closed.measurableSet.compl]
    exact measure_mono_null (fun g hg m => hg ⟨g, m, rfl⟩) h.compl
  · have : LocallyCompactSpace (hH.subgroup.map φ) := closed.locallyCompactSpace
    have : SigmaCompactSpace hH.subgroup := hH.closed.sigmaCompactSpace
    have c : Continuous (φ.subgroupMap hH.subgroup) := (cont.comp continuous_subtype_val).subtype_mk _
    have su := φ.subgroupMap_surjective hH.subgroup
    have ho : IsHomeomorph (φ.subgroupMap hH.subgroup) := ⟨c, MonoidHom.isOpenMap_of_sigmaCompact _ su c,
      fun a b e => Subtype.ext (bij.injOn a.2 b.2 (congrArg Subtype.val e)), su⟩
    have cl : Topology.IsClosedEmbedding (Subtype.val : hH.subgroup.map φ → G k n') := closed.isClosedEmbedding_subtypeVal
    have := h.finite
    rw [Measure.map_apply cont.measurable hC.measurableSet]
    refine lt_of_le_of_lt (measure_mono_ae ((isHaar_ae_mem h).mono fun g hg hg' => ?_))
      (((cl.comp ho.isClosedEmbedding).isCompact_preimage hC).image continuous_subtype_val).measure_lt_top
    exact ⟨⟨g, hg⟩, hg', rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    conv_rhs => rw [← h.invariant a ha]
    rw [Measure.map_map (measurable_const_mul _) cont.measurable, Measure.map_map cont.measurable (measurable_const_mul _)]
    simp only [Function.comp_def, map_mul]

theorem IsClosedSub.mul_mem_iff_left (hH : IsClosedSub H) (ha : a ∈ H) (g) : a * g ∈ H ↔ g ∈ H :=
  hH.subgroup.mul_mem_cancel_left ha

theorem IsClosedSub.isHaar_mul_right (hH : IsClosedSub H) (h : IsHaar H μ) (ha : a ∈ H) : IsHaar H (μ.map (· * a)) := by
  have := h.finite
  refine ⟨(Measure.map_ne_zero_iff (measurable_mul_const a).aemeasurable).2 h.ne_zero, ?_,
    Measure.IsFiniteMeasureOnCompacts.map μ (Homeomorph.mulRight a), fun b hb => ?_⟩
  · rw [(measurableEmbedding_mulRight a).map_apply]
    exact measure_mono_null (fun g hg m => hg (hH.mul_mem m ha)) h.compl
  · conv_rhs => rw [← h.invariant b hb]
    rw [Measure.map_map (measurable_const_mul _) (measurable_mul_const _),
      Measure.map_map (measurable_mul_const _) (measurable_const_mul _)]
    simp only [Function.comp_def, mul_assoc]

theorem Haar.eq_one_of_smul (h : IsHaar H μ) {c : ℝ≥0} (e : μ = c • μ) : c = 1 := by
  have := isHaar_sigmaFinite h
  obtain ⟨S, -, -, pos, fin⟩ := Measure.exists_subset_measure_lt_top (μ := μ) MeasurableSet.univ (Measure.measure_univ_pos.2 h.ne_zero)
  have : (c : ℝ≥0∞) * μ S = μ S := (congrArg (· S) e).symm
  exact_mod_cast (ENNReal.mul_eq_right pos.ne' fin.ne).1 this

theorem Unimodular.map_inv (hH : Unimodular H) (h : IsHaar H μ) : μ.map (·⁻¹) = μ := by
  have := h.finite
  have h' : IsHaar H (μ.map (·⁻¹)) := by
    refine ⟨(Measure.map_ne_zero_iff measurable_inv.aemeasurable).2 h.ne_zero, ?_,
      Measure.IsFiniteMeasureOnCompacts.map μ (Homeomorph.inv _), fun b hb => ?_⟩
    · rw [measurableEmbedding_inv.map_apply]
      exact measure_mono_null (fun g hg m => hg (hH.inv_mem m)) h.compl
    · conv_rhs => rw [← hH.map_mul_right h _ (hH.inv_mem hb)]
      rw [Measure.map_map (measurable_const_mul _) measurable_inv, Measure.map_map measurable_inv (measurable_mul_const _)]
      simp only [Function.comp_def, mul_inv_rev, inv_inv]
  obtain ⟨c, hc, e⟩ := hH.unique h' h
  have : μ = (c ^ 2) • μ := by
    ext S hS
    have e' (S : Set (G k n)) : μ S⁻¹ = c * μ S := (measurableEmbedding_inv.map_apply μ S).symm.trans (congrArg (· S) e)
    have := e' S⁻¹
    rw [inv_inv, e' S] at this
    simpa [sq, mul_assoc] using this
  rw [e, (pow_eq_one_iff_of_nonneg hc.le two_ne_zero).1 (Haar.eq_one_of_smul h this), one_smul]

theorem Unimodular.lintegral_inv (hH : Unimodular H) (h : IsHaar H μ) (F : G k n → ℝ≥0∞) : ∫⁻ g, F g⁻¹ ∂μ = ∫⁻ g, F g ∂μ :=
  MeasurePreserving.lintegral_comp_emb ⟨measurable_inv, hH.map_inv h⟩ measurableEmbedding_inv F

theorem IsClosedSub.unimodular_of_comm (hH : IsClosedSub H) (h : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) : Unimodular H :=
  ⟨hH, fun hμ a ha => (Measure.map_congr ((isHaar_ae_mem hμ).mono fun g hg => h g hg a ha)).trans (hμ.invariant a ha)⟩

theorem IsClosedSub.unimodular_of_isCompact (hH : IsClosedSub H) (h : IsCompact H) : Unimodular H := by
  refine ⟨hH, fun {μ} hμ a ha => ?_⟩
  obtain ⟨c, -, e⟩ := hH.unique (hH.isHaar_mul_right hμ ha) hμ
  have := hμ.finite
  have fin : μ .univ < ∞ := lt_of_le_of_lt (measure_mono_ae ((isHaar_ae_mem hμ).mono fun g hg _ => hg)) h.measure_lt_top
  have : (c : ℝ≥0∞) * μ .univ = μ .univ := (congrArg (· .univ) e).symm.trans ((measurableEmbedding_mulRight a).map_apply μ _)
  have : c = 1 := by exact_mod_cast (ENNReal.mul_eq_right (Measure.measure_univ_pos.2 hμ.ne_zero).ne' fin.ne).1 this
  rw [e, this, one_smul]

end AutomorphicGLn.Family
