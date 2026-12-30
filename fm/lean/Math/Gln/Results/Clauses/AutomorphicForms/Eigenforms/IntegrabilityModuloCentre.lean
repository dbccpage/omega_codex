import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Defs

set_option autoImplicit false

open MeasureTheory Matrix Topology Filter
open scoped Pointwise ENNReal

namespace MainClauses.ArithmeticGeometry.Eigen

section Abstract

variable {S P : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P]
  [SecondCountableTopology P] [T2Space P] [MeasurableSpace P] [BorelSpace P]

theorem haar_map (q : S →* P) (hq : Continuous q) (hs : Function.Surjective q)
    (hk : IsCompact (q.ker : Set S)) (μ : Measure S) [μ.IsHaarMeasure] : (μ.map q).IsHaarMeasure := by
  have ho : IsOpenMap q := q.isOpenMap_of_sigmaCompact hs hq
  have : IsLocallyFiniteMeasure (μ.map q) := ⟨fun y => by
    obtain ⟨s, rfl⟩ := hs y
    obtain ⟨C, hC, hsC⟩ := exists_compact_mem_nhds s
    refine ⟨q '' C, ho.image_mem_nhds hsC, ?_⟩
    rw [Measure.map_apply hq.measurable (hC.image hq).measurableSet]
    refine lt_of_le_of_lt (measure_mono ?_) (hC.mul hk).measure_lt_top
    rintro x ⟨y, hy, hxy⟩
    exact ⟨y, hy, y⁻¹ * x, by simp [MonoidHom.mem_ker, hxy], by simp⟩⟩
  have := hq.isOpenPosMeasure_map (μ := μ) hs
  have : (μ.map q).IsMulLeftInvariant := isMulLeftInvariant_map (q : S →ₙ* P) hq.measurable hs
  exact {}

theorem map_eq_restrict (q : S →* P) (hq : Continuous q) (ho : IsOpen (q.range : Set P))
    (hk : IsCompact (q.ker : Set S)) (μ : Measure S) [μ.IsHaarMeasure] (ν : Measure P) [ν.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ μ.map q = c • ν.restrict q.range := by
  have he : IsOpenEmbedding q.range.subtype := ho.isOpenEmbedding_subtypeVal
  have : LocallyCompactSpace q.range := he.locallyCompactSpace
  have : SecondCountableTopology q.range := he.isEmbedding.secondCountableTopology
  have hq' : Continuous q.rangeRestrict := hq.subtype_mk _
  have h1 := haar_map q.rangeRestrict hq' q.rangeRestrict_surjective
    (by rwa [MonoidHom.ker_rangeRestrict]) μ
  have h2 : (ν.comap q.range.subtype).IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) ν he
  have h3 := Measure.isMulLeftInvariant_eq_smul (μ.map q.rangeRestrict) (ν.comap q.range.subtype)
  have h4 := Measure.haarScalarFactor_pos_of_isHaarMeasure (μ.map q.rangeRestrict) (ν.comap q.range.subtype)
  generalize Measure.haarScalarFactor (μ.map q.rangeRestrict) (ν.comap q.range.subtype) = c at h3 h4
  refine ⟨c, by simpa using h4.ne', ENNReal.coe_ne_top, ?_⟩
  have h5 : μ.map q = (μ.map q.rangeRestrict).map q.range.subtype := by
    rw [Measure.map_map he.continuous.measurable hq'.measurable]; rfl
  have h6 : Set.range q.range.subtype = q.range := Subtype.range_coe
  rw [h5, h3, Measure.map_smul, he.measurableEmbedding.map_comap, h6]
  · rfl
  · exact he.continuous.measurable.aemeasurable

theorem integrable_iff (q : S →* P) (hq : Continuous q) (ho : IsOpen (q.range : Set P))
    [q.range.FiniteIndex] (hk : IsCompact (q.ker : Set S)) (μ : Measure S) [μ.IsHaarMeasure]
    (ν : Measure P) [ν.IsHaarMeasure] (f : P → ℝ) (hf : Continuous f) :
    Integrable f ν ↔ ∀ x : P, Integrable (fun s => f (x * q s)) μ := by
  obtain ⟨c, h0, h1, h⟩ := map_eq_restrict q hq ho hk μ ν
  have key : ∀ x : P, Integrable (fun s => f (x * q s)) μ ↔
      IntegrableOn f ((fun y => x⁻¹ * y) ⁻¹' q.range) ν := fun x => by
    have hc : Continuous fun y => f (x * y) := by fun_prop
    rw [← (measurePreserving_mul_left ν x).integrableOn_comp_preimage (measurableEmbedding_mulLeft x)]
    have e : (fun y => x * y) ⁻¹' ((fun y => x⁻¹ * y) ⁻¹' (q.range : Set P)) = q.range := by
      ext y; simp
    rw [e, IntegrableOn, ← integrable_smul_measure h0 h1 (μ := ν.restrict _), ← h]
    exact (integrable_map_measure hc.aestronglyMeasurable hq.measurable.aemeasurable).symm
  simp only [key]
  refine ⟨fun h x => h.integrableOn, fun h => ?_⟩
  have e : (⋃ r : P ⧸ q.range, (fun y => (r.out)⁻¹ * y) ⁻¹' (q.range : Set P)) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨y, ?_⟩
    exact QuotientGroup.eq.1 (QuotientGroup.out_eq' (y : P ⧸ q.range))
  rw [← integrableOn_univ, ← e, integrableOn_finite_iUnion]
  exact fun r => h _

theorem memLp_iff (q : S →* P) (hq : Continuous q) (ho : IsOpen (q.range : Set P))
    [q.range.FiniteIndex] (hk : IsCompact (q.ker : Set S)) (μ : Measure S) [μ.IsHaarMeasure]
    (ν : Measure P) [ν.IsHaarMeasure] (f : P → ℝ) (hf : Continuous f) {p : ℝ≥0∞} (h0 : p ≠ 0) (h1 : p ≠ ∞) :
    MemLp f p ν ↔ ∀ x : P, MemLp (fun s => f (x * q s)) p μ := by
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable h0 h1,
    integrable_iff q hq ho hk μ ν _ (hf.norm.rpow_const fun _ => Or.inr ENNReal.toReal_nonneg)]
  refine forall_congr' fun x => integrable_norm_rpow_iff (f := fun s => f (x * q s)) ?_ h0 h1
  exact Continuous.aestronglyMeasurable (by fun_prop)

end Abstract

section Powers

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F] {n : ℕ}

theorem isOpen_powers (hn : 0 < n) : IsOpen ((powMonoidHom n : Fˣ →* Fˣ).range : Set Fˣ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h := (hasStrictDerivAt_pow n (1 : F)).map_nhds_eq (by simpa using hn.ne')
  have h2 : Set.range (fun x : F => x ^ n) ∈ 𝓝 ((1 : Fˣ) : F) := by
    have := range_mem_map (f := 𝓝 (1 : F)) (m := fun x : F => x ^ n)
    rw [h] at this
    simpa using this
  filter_upwards [Units.continuous_val.continuousAt.preimage_mem_nhds h2] with u hu
  obtain ⟨x, hx⟩ := hu
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simpa [hn.ne'] using hx.symm)
  exact ⟨Units.mk0 x hx0, Units.ext (by simpa using hx)⟩

theorem finiteIndex_powers (hn : 0 < n) : (powMonoidHom n : Fˣ →* Fˣ).range.FiniteIndex := by
  set R := (powMonoidHom n : Fˣ →* Fˣ).range with hR
  have := QuotientGroup.discreteTopology (isOpen_powers (F := F) hn)
  obtain ⟨t, ht⟩ := NormedField.exists_one_lt_norm F
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht
  set u : Fˣ := Units.mk0 t ht0 ^ n with hu
  have huR : u ∈ R := ⟨_, rfl⟩
  have hu1 : 1 < ‖(u : F)‖ := by simpa [hu] using one_lt_pow₀ ht hn.ne'
  have hK : IsCompact (Metric.closedBall (0 : F) ‖(u : F)‖ \ Metric.ball 0 1) :=
    (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hK' := (Units.isEmbedding_val₀ (G₀ := F)).isInducing.isCompact_preimage' hK (by
    rintro x ⟨-, hx⟩
    exact ⟨Units.mk0 x (by rintro rfl; simp at hx), rfl⟩)
  have hfin := (hK'.image (QuotientGroup.continuous_mk (N := R))).finite_of_discrete
  have : Finite (Fˣ ⧸ R) := by
    refine Set.finite_univ_iff.1 (hfin.subset fun y _ => ?_)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨k, h1, h2⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 x.ne_zero) hu1
    have hp : 0 < ‖(u : F)‖ ^ k := zpow_pos (by linarith) k
    have e : ‖((x * (u ^ k)⁻¹ : Fˣ) : F)‖ = ‖(x : F)‖ / ‖(u : F)‖ ^ k := by
      simp [div_eq_mul_inv]
    refine ⟨x * (u ^ k)⁻¹, ⟨?_, ?_⟩, QuotientGroup.mk_mul_of_mem _ (R.inv_mem (R.zpow_mem huR k))⟩
    · rw [mem_closedBall_zero_iff, e, div_le_iff₀ hp]
      rw [zpow_add_one₀ (by linarith)] at h2
      linarith
    · rw [mem_ball_zero_iff, e, not_lt, le_div_iff₀ hp]
      linarith
  exact Subgroup.finiteIndex_of_finite_quotient

end Powers

theorem centre_aux {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F] {n : ℕ}
    (c : GL (Fin n) F → ℂ) (hn : 0 < n) (hc : Continuous c)
    (hz : ∀ (z : Fˣ) g, ‖c (GeneralLinearGroup.scalar (Fin n) z * g)‖ = ‖c g‖) :
    IsAlmostSquareIntegrable c ↔ ∀ g : GL (Fin n) F, IsAlmostSquareIntegrableOnSL fun h : GL (Fin n) F => c (g * h) := by
  set S := (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ).ker with hS
  let _ : MeasurableSpace (PGL F n) := borel _
  let _ : MeasurableSpace S := borel _
  have : BorelSpace (PGL F n) := ⟨rfl⟩
  have : BorelSpace S := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (GL (Fin n) F) := Units.isEmbedding_embedProduct.secondCountableTopology
  have : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  have hdet : Continuous (GeneralLinearGroup.det : GL (Fin n) F → Fˣ) := GeneralLinearGroup.continuous_det
  have : LocallyCompactSpace S :=
    (isClosed_singleton.preimage hdet : IsClosed (S : Set (GL (Fin n) F))).locallyCompactSpace
  have : IsClosed (Subgroup.center (GL (Fin n) F) : Set (GL (Fin n) F)) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]; exact Set.isClosed_centralizer _
  let π : GL (Fin n) F →* PGL F n := QuotientGroup.mk' _
  let q : S →* PGL F n := π.comp S.subtype
  have hq : Continuous q := QuotientGroup.continuous_mk.comp continuous_subtype_val
  have hsc : ∀ z : Fˣ, π (GeneralLinearGroup.scalar (Fin n) z) = 1 := fun z =>
    (QuotientGroup.eq_one_iff _).2 (by rw [GeneralLinearGroup.center_eq_range_scalar]; exact ⟨z, rfl⟩)
  have hle : (powMonoidHom n : Fˣ →* Fˣ).range.comap GeneralLinearGroup.det ≤ q.range.comap π := by
    rintro g ⟨z, hg⟩
    refine ⟨⟨GeneralLinearGroup.scalar (Fin n) z⁻¹ * g, ?_⟩, ?_⟩
    · rw [hS, MonoidHom.mem_ker, map_mul, GeneralLinearGroup.det_scalar, ← hg]; simp
    · change π (_ * g) = π g
      rw [map_mul, hsc, one_mul]
  have ho : IsOpen (q.range : Set (PGL F n)) :=
    (QuotientGroup.isQuotientMap_mk _).isOpen_preimage.1
      (Subgroup.isOpen_mono hle ((isOpen_powers hn).preimage hdet))
  have := finiteIndex_powers (F := F) hn
  have : q.range.FiniteIndex := ⟨by
    rw [← Subgroup.index_comap_of_surjective (f := π) _ (QuotientGroup.mk'_surjective _)]
    exact (Subgroup.finiteIndex_of_le hle).index_ne_zero⟩
  have hk : IsCompact (q.ker : Set S) := by
    have : NeZero n := ⟨hn.ne'⟩
    have : Finite (rootsOfUnity n F : Set Fˣ) := inferInstanceAs (Finite (rootsOfUnity n F))
    refine Set.Finite.isCompact (Set.Finite.subset (((Set.toFinite (rootsOfUnity n F : Set Fˣ)).image
      (GeneralLinearGroup.scalar (Fin n))).preimage Subtype.val_injective.injOn) ?_)
    intro s hs
    have h1 : s.1 ∈ Subgroup.center (GL (Fin n) F) := (QuotientGroup.eq_one_iff _).1 hs
    rw [GeneralLinearGroup.center_eq_range_scalar] at h1
    obtain ⟨z, h1⟩ := h1
    refine ⟨z, ?_, h1⟩
    have h2 : GeneralLinearGroup.det s.1 = 1 := s.2
    rw [← h1, GeneralLinearGroup.det_scalar, Fintype.card_fin] at h2
    exact (mem_rootsOfUnity n z).2 h2
  have key : ∀ a : PGL F n → ℝ, (∀ g : GL (Fin n) F, a g = ‖c g‖) → ∀ (μ : Measure S) [μ.IsHaarMeasure]
      (ν : Measure (PGL F n)) [ν.IsHaarMeasure] (p : ℝ), 2 < p →
      (MemLp a (ENNReal.ofReal p) ν ↔ ∀ g, MemLp (fun x : S => c (g * x.1)) (ENNReal.ofReal p) μ) := by
    intro a ha μ _ ν _ p hp
    have hac : Continuous a := by
      rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
      exact hc.norm.congr fun g => (ha g).symm
    rw [memLp_iff q hq ho hk μ ν a hac (by simp; linarith) ENNReal.ofReal_ne_top,
      QuotientGroup.mk_surjective.forall]
    refine forall_congr' fun g => ?_
    rw [← memLp_norm_iff (f := fun x : S => c (g * x.1)) (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [← ha]
    rfl
  constructor
  · rintro ⟨⟨ν, hν⟩, a, ha, h⟩ g μ hμ p hp
    exact (key a ha μ ν p hp).1 (h ν hν p hp) g
  · intro h
    refine ⟨⟨Measure.haar, inferInstance⟩, fun x => Quotient.liftOn' x (fun g => ‖c g‖) ?_, fun _ => rfl, ?_⟩
    · intro g g' hg
      rw [QuotientGroup.leftRel_apply] at hg
      have h1 := Subgroup.mem_center_iff.1 hg g
      rw [GeneralLinearGroup.center_eq_range_scalar] at hg
      obtain ⟨z, hg⟩ := hg
      rw [← hz z g, hg, ← h1, mul_inv_cancel_left]
    · intro ν hν p hp
      exact (key _ (fun _ => rfl) Measure.haar ν p hp).2 fun g => h g _ inferInstance p hp

theorem s_centre : St_centre := by
  intro F _ _ _ ht n c hn hc hz
  let _ : NontriviallyNormedField F := NontriviallyNormedField.ofNormNeOne (by
    obtain ⟨t, ht⟩ := ht
    exact ⟨t, t.ne_zero, ht.ne⟩)
  exact centre_aux c hn hc hz

end MainClauses.ArithmeticGeometry.Eigen
