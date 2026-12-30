import Gln.GaussianModel.QuaternionForms.Disc.Group.Haar

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

variable {D D' : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ τ : D} {a b c ℓ ε : ℝ} {K U V : Set D} {μ ν : Measure D} {A B B' C C' P P' Q Q' : Profile D}

theorem Scaled.finiteIndex_of_isOpen (J : Subgroup D) (h : IsOpen (J : Set D)) (m : σ ∈ J) (k : pos σ ≠ 0) : J.FiniteIndex := by
  wlog p : 0 < Scaled.pos σ generalizing σ
  · exact this (inv_mem m) (by simpa) (by simpa using k.lt_of_le (not_lt.1 p))
  have := QuotientGroup.discreteTopology h
  have : Finite (D ⧸ J) := finite_univ_iff.1 <| ((isCompact_pos (D := D) 0 (Scaled.pos σ)).image
    (QuotientGroup.continuous_mk (N := J))).finite_of_discrete.subset fun x _ => by
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n, i, -⟩ := existsUnique_add_zsmul_mem_Ico p (Scaled.pos τ) 0
    exact ⟨τ * σ ^ n, by simpa using Ico_subset_Icc_self i, QuotientGroup.mk_mul_of_mem _ (zpow_mem m n)⟩
  exact Subgroup.finiteIndex_of_finite_quotient

theorem Scaled.le_inertia (N : Subgroup D) [CompactSpace N] : N ≤ inertia D := fun σ m => by
  obtain ⟨τ, n, k⟩ := (isCompact_iff_compactSpace.2 ‹_› : IsCompact (N : Set D)).exists_isMaxOn ⟨σ, m⟩ continuous_pos.continuousOn
  exact mem_inertia.2 (le_antisymm (by simpa using k (N.mul_mem n m)) (by simpa using k (N.mul_mem n (inv_mem m))))

instance Scaled.subgroup (J : Subgroup D) [J.FiniteIndex] [h : IsClosed (J : Set D)] : Scaled J where
  pos σ := pos σ.1
  pos_mul σ τ := pos_mul σ.1 τ.1
  continuous_pos := by fun_prop
  isCompact_pos a b := h.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_pos a b)
  exists_pos := by
    obtain ⟨σ, k⟩ := exists_pos (D := D)
    obtain ⟨n, p, -, m⟩ := J.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero σ
    exact ⟨⟨_, m⟩, by simpa using mul_pos (Nat.cast_pos.2 p) k⟩
  second := inferInstanceAs (SecondCountableTopology (J : Set D))
  borel := inferInstanceAs (BorelSpace (J : Set D))

instance Scaled.quotient (N : Subgroup D) [N.Normal] [h : CompactSpace N] : Scaled (D ⧸ N) :=
  haveI : IsClosed (N : Set D) := (isCompact_iff_compactSpace.2 h).isClosed
  { pos σ := (QuotientGroup.lift N (posHom D) (le_inertia N) σ).toAdd
    pos_mul σ τ := by simp
    continuous_pos := (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 (continuous_pos (D := D))
    isCompact_pos a b := by
      rw [← QuotientGroup.mk_surjective.image_preimage (_ ⁻¹' Icc a b)]
      exact (isCompact_pos a b).image continuous_quot_mk
    exists_pos := let ⟨σ, k⟩ := exists_pos (D := D); ⟨σ, k⟩ }

def ScaledHom.subtype (J : Subgroup D) [J.FiniteIndex] [IsClosed (J : Set D)] : ScaledHom J D :=
  ⟨⟨J.subtype, continuous_subtype_val⟩, fun _ => rfl⟩

def ScaledHom.quotient (N : Subgroup D) [N.Normal] [CompactSpace N] : ScaledHom D (D ⧸ N) :=
  ⟨⟨QuotientGroup.mk' N, continuous_quot_mk⟩, fun _ => rfl⟩

section
variable (J N : Subgroup D) [J.FiniteIndex] [IsClosed (J : Set D)] [N.Normal] [CompactSpace N]

@[simp] theorem pos_subgroup (σ : J) : pos σ = pos σ.1 := rfl
@[simp] theorem discExp_subgroup_coe (σ : J) : expo σ = expo σ.1 := rfl
@[simp] theorem pos_quotient (σ : D) : pos (σ : D ⧸ N) = pos σ := rfl
@[simp] theorem discExp_quotient_mk (σ : D) : expo (σ : D ⧸ N) = expo σ := rfl
@[simp] theorem ScaledHom.coe_subtype : ⇑(subtype J) = Subtype.val := rfl
@[simp] theorem ScaledHom.coe_quotient : ⇑(quotient N) = QuotientGroup.mk := rfl
theorem ScaledHom.surjective_quotient : Surjective (quotient N) := QuotientGroup.mk_surjective

theorem ScaledHom.isOpenEmbedding_subtype : IsOpenEmbedding (subtype J) := (J.isOpen_of_isClosed_of_finiteIndex ‹_›).isOpenEmbedding_subtypeVal
theorem ScaledHom.index_subtype : (subtype J).index = J.relIndex (inertia D) := congrArg (Subgroup.relIndex · _) J.range_subtype

end

namespace ScaledHom

theorem isProperMap (π : ScaledHom D D') : IsProperMap π := isProperMap_iff_isCompact_preimage.2 ⟨π.continuous, fun _ => π.isCompact_preimage⟩
theorem isCompact_ker (π : ScaledHom D D') : IsCompact ((π : D →* D').ker : Set D) := π.isCompact_preimage (isCompact_singleton (x := 1))
theorem isOpenMap (π : ScaledHom D D') (h : Surjective π) : IsOpenMap π := (π : D →* D').isOpenMap_of_sigmaCompact h π.continuous
theorem isOpenQuotientMap (π : ScaledHom D D') (h : Surjective π) : IsOpenQuotientMap π := ⟨h, π.continuous, π.isOpenMap h⟩

instance isClosed_range (π : ScaledHom D D') : IsClosed ((π : D →* D').range : Set D') := π.isProperMap.isClosed_range

def toRange (π : ScaledHom D D') [(π : D →* D').range.FiniteIndex] : ScaledHom D (π : D →* D').range :=
  ⟨⟨(π : D →* D').rangeRestrict, π.continuous.subtype_mk _⟩, π.pos_map⟩

theorem isOpenMap_iff (π : ScaledHom D D') : IsOpenMap π ↔ (π : D →* D').range.FiniteIndex :=
  let ⟨σ, p⟩ := Scaled.exists_pos (D := D)
  ⟨fun h => Scaled.finiteIndex_of_isOpen _ h.isOpen_range ⟨σ, rfl⟩ (by simpa using p.ne'),
    fun _ => (isOpenEmbedding_subtype _).isOpenMap.comp (π.toRange.isOpenMap (π : D →* D').rangeRestrict_surjective)⟩

theorem line_iff (π : ScaledHom D D') (h : IsOpenMap π) : Scaled.Line D ↔ Scaled.Line D' := by
  refine ⟨fun k a => let ⟨σ, e⟩ := k a; ⟨π σ, by simpa⟩, fun k a => ?_⟩
  obtain ⟨σ, e⟩ := k (a / (π : D →* D').range.index.factorial)
  obtain ⟨τ, m⟩ := Subgroup.pow_mem_of_index_ne_zero_of_dvd (π.isOpenMap_iff.1 h).index_ne_zero σ fun _ => Nat.dvd_factorial
  exact ⟨τ, by simpa [e, mul_div_cancel₀, Nat.factorial_ne_zero] using congrArg pos m⟩

theorem range_pos (π : ScaledHom D D') (h : Surjective π) : range (pos : D → ℝ) = range (pos : D' → ℝ) := by
  simp [← h.range_comp pos, comp_def]

theorem cyclic_iff (π : ScaledHom D D') (h : Surjective π) : Scaled.Cyclic D ℓ ↔ Scaled.Cyclic D' ℓ :=
  ⟨fun k => ⟨k.1, π.range_pos h ▸ k.2⟩, fun k => ⟨k.1, π.range_pos h ▸ k.2⟩⟩

theorem index_pos (π : ScaledHom D D') (h : IsOpenMap π) : 0 < π.index :=
  have := π.isOpenMap_iff.1 h
  Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

theorem index_eq_one (π : ScaledHom D D') (h : Surjective π) : π.index = 1 := Subgroup.relIndex_eq_one.2 fun σ _ => h σ

theorem map_haar (π : ScaledHom D D') (h : Surjective π) : (haar D).map π = haar D' := by
  have : ((haar D).map π).IsMulLeftInvariant := isMulLeftInvariant_map (π : D →ₙ* D') π.measurable h
  apply haar_unique
  simp only [Measure.map_map measurable_pos π.measurable, comp_def, pos_map, map_pos_haar, Scaled.posMeasure]
  rw [π.line_iff (π.isOpenMap h), π.range_pos h]

theorem measurePreserving (π : ScaledHom D D') (h : Surjective π) : MeasurePreserving π (haar D) (haar D') := ⟨π.measurable, π.map_haar h⟩

theorem index_mul_haar (J : Subgroup D) [J.FiniteIndex] [c : IsClosed (J : Set D)] {s : Set ℝ} (m : MeasurableSet s) :
    J.relIndex (inertia D) * haar D (J ∩ pos ⁻¹' s) = haar D (pos ⁻¹' (s ∩ range (pos : J → ℝ))) := by
  have e : pos ⁻¹' (s ∩ range (pos : J → ℝ)) = ⋃ i : inertia D ⧸ J.subgroupOf (inertia D), (i.out.1⁻¹ * ·) ⁻¹' (J ∩ pos ⁻¹' s) := by
    ext σ
    have z (i : inertia D) : pos i.1 = 0 := i.2
    refine ⟨fun ⟨k, τ, e⟩ => ?_, fun k => let ⟨i, j, k⟩ := mem_iUnion.1 k; ⟨by simpa [z] using k, ⟨_, j⟩, by simp [z]⟩⟩
    let i : inertia D := ⟨σ * τ.1⁻¹, by simp [← e]⟩
    obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf (inertia D)) i
    exact mem_iUnion.2 ⟨i, by rw [e]; simpa [i, mul_assoc] using J.mul_mem (J.inv_mem j.2) τ.2, by simpa [z] using k⟩
  rw [e, measure_iUnion _ fun _ => (c.measurableSet.inter (measurable_pos m)).preimage (by fun_prop)]
  · simp only [measure_preimage_mul]
    simp [ENat.card_eq_coe_natCard, Subgroup.relIndex, Subgroup.index]
  · refine fun i j n => disjoint_left.2 fun σ a b => n ?_
    rw [← i.out_eq', ← j.out_eq']
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf, mul_assoc] using J.mul_mem a.1 (J.inv_mem b.1))

theorem map_haar_subtype (J : Subgroup D) [J.FiniteIndex] [IsClosed (J : Set D)] :
    (haar J).map Subtype.val = (J.relIndex (inertia D) : ℝ≥0∞) • (haar D).restrict J := by
  have e : MeasurableEmbedding (Subtype.val : J → D) := (isOpenEmbedding_subtype J).measurableEmbedding
  have : ((haar D).comap (Subtype.val : J → D)).IsMulLeftInvariant := .comap (f := J.subtype) _ e
  rw [← haar_unique (μ := (J.relIndex (inertia D) : ℝ≥0∞) • (haar D).comap (Subtype.val : J → D)), Measure.map_smul, e.map_comap]
  · simp
  · fun_prop
  ext s m
  rw [Measure.map_apply measurable_pos m, Measure.smul_apply, e.comap_apply]
  refine .trans (by rw [smul_eq_mul]; congr 2; ext; simp [and_comm]) ((index_mul_haar J m).trans ?_)
  rw [Scaled.haar_preimage (m.inter isProperMap_pos.isClosed_range.measurableSet)]
  rw [Scaled.posMeasure, Scaled.posMeasure, ← (subtype J).line_iff (isOpenEmbedding_subtype J).isOpenMap]
  split_ifs with h
  · rw [h.range_eq, inter_univ]
  · rw [Measure.restrict_apply m, Measure.restrict_eq_self]
    exact fun _ ⟨_, σ, k⟩ => ⟨σ, k⟩

theorem map_haar_of_isOpenMap (π : ScaledHom D D') (h : IsOpenMap π) :
    (haar D).map π = (π.index : ℝ≥0∞) • (haar D').restrict (range π) := by
  have := π.isOpenMap_iff.1 h
  have k := map_haar_subtype (π : D →* D').range
  rwa [← π.toRange.map_haar (π : D →* D').rangeRestrict_surjective, Measure.map_map measurable_subtype_coe π.toRange.measurable] at k

theorem exists_comp_eq {D'' : Type} [Group D''] [TopologicalSpace D''] [MeasurableSpace D''] [Scaled D''] (π : ScaledHom D D')
    (h : Surjective π) (ρ : ScaledHom D D'') (k : ∀ σ, π σ = 1 → ρ σ = 1) : ∃ φ : ScaledHom D' D'', φ.comp π = ρ := by
  let φ := (π : D →* D').liftOfSurjective h ⟨(ρ : D →* D''), k⟩
  have e (σ : D) : φ (π σ) = ρ σ := MonoidHom.liftOfRightInverse_comp_apply (π : D →* D') ..
  exact ⟨⟨⟨φ, (π.isOpenQuotientMap h).isQuotientMap.continuous_iff.2 (ρ.continuous.congr fun σ => (e σ).symm)⟩,
    h.forall.2 fun σ => by simp [e]⟩, ext e⟩

end ScaledHom
end QuaternionForms
