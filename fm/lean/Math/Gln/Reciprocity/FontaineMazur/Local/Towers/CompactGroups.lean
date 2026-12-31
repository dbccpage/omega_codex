import Gln.Reciprocity.FontaineMazur.Local.Point
import Gln.Reciprocity.FontaineMazur.Local.Level

noncomputable section

open MeasureTheory Set TopologicalSpace Topology

namespace FontaineMazurTheory.Local

theorem exists_borel_section {Y Z : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {q : Y → Z} (hq : Continuous q) : ∃ s : Z → Y, Measurable s ∧ ∀ z ∈ range q, q (s z) = z := by
  let := metrizableSpaceMetric Y
  obtain ⟨φ, c, onto⟩ : ∃ φ : cantorSet → Y, Continuous φ ∧ Function.Surjective φ :=
    have ⟨_, c, s⟩ := exists_nat_bool_continuous_surjective_of_compact Y
    ⟨_, c.comp cantorSetHomeomorphNatToBool.continuous, s.comp cantorSetHomeomorphNatToBool.surjective⟩
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.1 isCompact_cantorSet
  have ex (z : range q) : ∃ t ∈ {t | q (φ t) = z}, IsMinOn Subtype.val {t | q (φ t) = z} t :=
    (isClosed_eq (hq.comp c) continuous_const).isCompact.exists_isMinOn (onto.exists.1 z.2) continuous_subtype_val.continuousOn
  choose m eq least using ex
  have meas : Measurable fun z => (m z : ℝ) := measurable_of_Iic fun a => by
    convert ((isClosed_le continuous_subtype_val (continuous_const (y := a))).isCompact.image
      (hq.comp c)).measurableSet.preimage (measurable_subtype_coe (p := (· ∈ range q)))
    exact Set.ext fun z => ⟨fun h => ⟨_, h, eq z⟩, fun ⟨t, h, e⟩ => le_trans (α := ℝ) (least z e) h⟩
  obtain ⟨s, hs, e⟩ := (MeasurableEmbedding.subtype_coe (isCompact_range hq).measurableSet).exists_measurable_extend
    (c.measurable.comp (show Measurable m from meas.subtype_mk)) fun _ => ‹_›
  exact ⟨s, hs, fun z h => (congrArg q (congrFun e ⟨z, h⟩)).trans (eq _)⟩

section

variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MetrizableSpace K]

theorem exists_invariant_embedding : ∃ (X : Type) (_ : MetricSpace X) (e : K → X), IsEmbedding e ∧
    ∀ g h a b, dist (e (g * a * h)) (e (g * b * h)) = dist (e a) (e b) := by
  let := metrizableSpaceMetric K
  let e : C(K, C(K × K, K)) := .curry ⟨fun p => p.2.1 * p.1 * p.2.2, by fun_prop⟩
  have le g h a b : dist (e (g * a * h)) (e (g * b * h)) ≤ dist (e a) (e b) :=
    (ContinuousMap.dist_le dist_nonneg).2 fun p => by
      simpa [e, mul_assoc] using ContinuousMap.dist_apply_le_dist (f := e a) (g := e b) (p.1 * g, h * p.2)
  refine ⟨_, inferInstance, e, (e.continuous.isClosedEmbedding fun a b h => ?_).isEmbedding, fun g h a b => (le ..).antisymm ?_⟩
  · simpa [e] using DFunLike.congr_fun h (1, 1)
  · simpa [mul_assoc] using le g⁻¹ h⁻¹ (g * a * h) (g * b * h)

@[reducible] def TowerGroup.ofCompact [MeasurableSpace K] [BorelSpace K] : TowerGroup K :=
  letI := (exists_invariant_embedding K).choose_spec.choose
  have h := (exists_invariant_embedding K).choose_spec.choose_spec.choose_spec
  letI := h.1.comapMetricSpace
  have prob : IsProbabilityMeasure (Measure.haarMeasure (⊤ : PositiveCompacts K)) := ⟨Measure.haarMeasure_self⟩
  { volume := Measure.haarMeasure ⊤
    isometricLeft := ⟨fun g => .of_dist_eq fun a b => by have := h.2 g 1 a b; rwa [mul_one, mul_one] at this⟩
    isometricRight := ⟨fun g => .of_dist_eq fun a b => by have := h.2 1 g.unop a b; rwa [one_mul, one_mul] at this⟩
    isProbabilityMeasure := prob
    isHaarMeasure := Measure.isHaarMeasure_haarMeasure ⊤
    isInvInvariant := by
      have unique (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : μ = Measure.haarMeasure ⊤ := by
        simpa using Measure.haarMeasure_unique μ ⊤
      have : (Measure.haarMeasure (⊤ : PositiveCompacts K)).IsMulRightInvariant := ⟨fun g =>
        have := Measure.isProbabilityMeasure_map (μ := Measure.haarMeasure ⊤) (measurable_mul_const g).aemeasurable
        unique _⟩
      have : IsProbabilityMeasure (Measure.haarMeasure (⊤ : PositiveCompacts K)).inv := ⟨by simp⟩
      exact ⟨unique _⟩ }

end

namespace Level

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]

instance countable : Countable (Level Ω) := by
  have : Countable Ω := countable_univ_iff.1 <| (Algebraic.countable ℚ Ω).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  have fg (N : Level Ω) : (IntermediateField.fixedField N.toSubgroup).FG := by
    have := (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField N.toSubgroup)).1
      (by rw [fixingSubgroup_eq]; exact N.isOpen)
    exact IntermediateField.essFiniteType_iff.1 inferInstance
  choose s e using fg
  exact Function.Injective.countable (f := s) fun N M h => OpenNormalSubgroup.toSubgroup_injective <| by
    change N.toSubgroup = M.toSubgroup
    rw [← N.fixingSubgroup_eq, ← e, h, e, fixingSubgroup_eq]

instance inhabited : Inhabited (Level Ω) := ⟨⟨⊤, Subgroup.normal_top⟩⟩

theorem eq_one_of_forall_mem {g : Gal(Ω/ℚ)} (h : ∀ N : Level Ω, g ∈ N) : g = 1 := by
  by_contra ne
  obtain ⟨N, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := g)) (Ne.symm ne)
  exact sub (h N) rfl

instance metrizableSpace : MetrizableSpace Gal(Ω/ℚ) :=
  ((continuous_pi fun N : Level Ω => N.continuous_res).isClosedEmbedding fun a b h => inv_mul_eq_one.1 <|
    eq_one_of_forall_mem fun N => by rw [← res_eq_one, map_mul, map_inv, inv_mul_eq_one]; exact congrFun h N).metrizableSpace

end Level

end FontaineMazurTheory.Local
