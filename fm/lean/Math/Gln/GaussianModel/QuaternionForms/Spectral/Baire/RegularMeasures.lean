import Gln.GaussianModel.QuaternionForms.Spectral.Baire.Defs

set_option linter.unusedSectionVars false

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {X Y Z T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [MeasurableSpace T]

theorem Baire.of_real {f : X → ℝ} (c : Continuous f) : Baire f :=
  .of_comap_le (le_iSup (fun f : C(X, ℝ) => MeasurableSpace.comap f inferInstance) ⟨f, c⟩)

theorem _root_.Continuous.baire [TopologicalSpace T] [TopologicalSpace.PseudoMetrizableSpace T] [BorelSpace T] {f : X → T} (c : Continuous f) :
    Baire f := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric T
  let := QuaternionForms.baire X
  refine measurable_of_isClosed' fun V k n _ => ?_
  convert Baire.of_real ((Metric.continuous_infDist_pt V).comp c) (measurableSet_singleton 0) using 1
  exact Set.ext fun x => k.mem_iff_infDist_zero n

theorem Baire.measurable_to {f : T → Y} (h : ∀ u : Y → ℝ, Continuous u → Measurable (u ∘ f)) : Measurable[_, baire Y] f := by
  rw [measurable_iff_comap_le, baire, MeasurableSpace.comap_iSup]
  exact iSup_le fun u => MeasurableSpace.comap_comp.trans_le (h u u.2).comap_le

theorem _root_.Continuous.measurable_baire {f : X → Y} (c : Continuous f) : Measurable[baire X, baire Y] f :=
  let := baire X; Baire.measurable_to fun _ d => (d.comp c).baire

theorem Baire.comp_continuous {u : Y → T} {f : X → Y} (h : Baire u) (c : Continuous f) : Baire fun x => u (f x) :=
  Measurable.comp h c.measurable_baire

theorem baire_le [m : MeasurableSpace X] [OpensMeasurableSpace X] : baire X ≤ m := iSup_le fun u => u.2.measurable.comap_le
theorem Baire.borel [MeasurableSpace X] [OpensMeasurableSpace X] {u : X → T} (h : Baire u) : Measurable u := h.mono baire_le le_rfl

theorem Baire.induction {P : ∀ V : Set X, MeasurableSet[baire X] V → Prop}
    (basic : ∀ (f : X → ℝ) (c : Continuous f), P {x | 0 < f x} (c.baire measurableSet_Ioi))
    (compl : ∀ V m, P univ .univ → P V m → P Vᶜ m.compl)
    (iUnion : ∀ (V : ℕ → Set X) (m : ∀ n, MeasurableSet[baire X] (V n)), Pairwise (Disjoint on V) → (∀ n, P (V n) (m n)) → P _ (.iUnion m))
    (V m) : P V m := by
  let C := {V : Set X | ∃ f : X → ℝ, Continuous f ∧ V = {x | 0 < f x}}
  refine MeasurableSpace.induction_on_inter (m := baire X) (s := C) (le_antisymm ?_ ?_) ?_ (by simpa using basic 0 continuous_const) ?_
    (fun V m => compl V m (by simpa using basic 1 continuous_const)) (fun V d m => iUnion V m d) V m
  · let := MeasurableSpace.generateFrom C
    refine iSup_le fun f => Measurable.comap_le (measurable_of_Ioi fun t => MeasurableSpace.measurableSet_generateFrom ?_)
    exact ⟨fun x => f x - t, by fun_prop, by ext; simp⟩
  · exact MeasurableSpace.generateFrom_le fun _ ⟨f, c, e⟩ => e ▸ c.baire measurableSet_Ioi
  · rintro _ ⟨f, c, rfl⟩ _ ⟨g, d, rfl⟩ -
    exact ⟨_, c.min d, by ext; simp⟩
  · rintro _ ⟨f, c, rfl⟩; exact basic f c

theorem Baire.exists_between [NormalSpace X] {K U : Set X} (k : IsClosed K) (o : IsOpen U) (l : K ⊆ U) :
    ∃ W, MeasurableSet[baire X] W ∧ K ⊆ W ∧ W ⊆ U := by
  obtain ⟨f, p, q, -⟩ := exists_continuous_zero_one_of_isClosed k o.isClosed_compl (disjoint_compl_right_iff_subset.2 l)
  exact ⟨f ⁻¹' {0}, f.continuous.baire (measurableSet_singleton 0), p, fun x e => by_contra fun n => by simp [q n] at e⟩

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]

omit [T2Space Y] in
theorem Baire.integrable {μ : Measure Y} [IsFiniteMeasure μ] {u : Y → ℝ} (c : Continuous u) : Integrable u μ :=
  c.integrable_of_hasCompactSupport (.of_compactSpace u)

variable {μ ν : Measure Y} [μ.Regular] {f : Y → Z}

theorem regular_map (c : Continuous f) : (μ.map f).Regular :=
  have := Measure.InnerRegular.map_of_continuous (μ := μ) c; inferInstance

theorem Baire.regular_of_small [IsFiniteMeasure ν] (h : ∀ V, MeasurableSet V → ∀ ε ≠ 0, ∃ K ⊆ V, IsCompact K ∧ ν (V \ K) < ε) : ν.Regular := by
  have : ν.InnerRegular := ⟨fun V m r l => by
    obtain ⟨K, i, c, e⟩ := h V m _ (tsub_pos_of_lt l).ne'
    exact ⟨K, i, c, lt_of_tsub_lt_tsub_left (le_measure_sdiff.trans_lt e)⟩⟩
  infer_instance

theorem regular_of_le (l : ν ≤ μ) : ν.Regular :=
  have := isFiniteMeasure_of_le μ l
  Baire.regular_of_small fun V m _ n => (m.exists_isCompact_sdiff_lt (measure_ne_top μ V) n).imp fun _ h => ⟨h.1, h.2.1, (l _).trans_lt h.2.2⟩

theorem regular_add [ν.Regular] : (μ + ν).Regular := Baire.regular_of_small fun V m ε n => by
  obtain ⟨K, i, c, e⟩ := m.exists_isCompact_sdiff_lt (measure_ne_top μ V) (ENNReal.half_pos n).ne'
  obtain ⟨L, j, d, f⟩ := m.exists_isCompact_sdiff_lt (measure_ne_top ν V) (ENNReal.half_pos n).ne'
  refine ⟨K ∪ L, union_subset i j, c.union d, lt_of_le_of_lt ?_ ((ENNReal.add_lt_add e f).trans_eq ε.add_halves)⟩
  rw [Measure.add_apply]; gcongr <;> simp

theorem regular_dirac (y : Y) : (Measure.dirac y).Regular := Baire.regular_of_small fun V _ ε n =>
  ⟨V ∩ {y}, inter_subset_left, ((finite_singleton y).inter_of_right V).isCompact, by simpa using n.bot_lt⟩

theorem support_map (c : Continuous f) : (μ.map f).support = f '' μ.support := by
  have k := (μ.isClosed_support.isCompact.image c).isClosed
  refine (Measure.support_subset_of_isClosed k ?_).antisymm ?_
  · exact (mem_ae_map_iff c.aemeasurable k.measurableSet).2 (mem_of_superset μ.support_mem_ae_of_regular (subset_preimage_image _ _))
  · simp only [Measure.support_eq_forall_isOpen]
    rintro _ ⟨y, m, rfl⟩ U i o
    exact (m _ i (o.preimage c)).trans_le (Measure.le_map_apply c.aemeasurable U)

theorem measure_le_of_continuous [ν.Regular] (h : ∀ u : Y → ℝ, Continuous u → 0 ≤ u → ∫ y, u y ∂μ ≤ ∫ y, u y ∂ν) : μ ≤ ν := by
  refine Measure.le_iff.2 fun V m => ?_
  rw [m.measure_eq_iSup_isCompact μ, m.measure_eq_iSup_isCompact ν]
  refine iSup₂_mono fun K _ => iSup_mono fun k => ?_
  rw [k.measure_eq_biInf_integral_hasCompactSupport μ, k.measure_eq_biInf_integral_hasCompactSupport ν]
  exact iInf₂_mono fun u c => iInf₂_mono fun _ _ => iInf_mono fun p => ENNReal.ofReal_le_ofReal (h u c p)

theorem measure_ext_of_continuous [ν.Regular] (h : ∀ u : Y → ℝ, Continuous u → ∫ y, u y ∂μ = ∫ y, u y ∂ν) : μ = ν :=
  Measure.ext_of_integral_eq_on_compactlySupported fun u => h u u.continuous

theorem measure_ext_of_baire [ν.Regular] (h : ∀ V, MeasurableSet[baire Y] V → μ V = ν V) : μ = ν := measure_ext_of_continuous fun u c => by
  have s : StronglyMeasurable[baire Y] u := Measurable.stronglyMeasurable c.baire
  have : μ.trim baire_le = ν.trim baire_le := @Measure.ext _ (baire Y) _ _ fun V m => by simp only [trim_measurableSet_eq _ m, h V m]
  rw [integral_trim baire_le s, this, ← integral_trim baire_le s]

variable (μ) in
theorem exists_baire_ae_eq {V : Set Y} (m : MeasurableSet V) : ∃ W, MeasurableSet[baire Y] W ∧ ∀ᵐ y ∂μ, y ∈ V ↔ y ∈ W := by
  obtain ⟨ε, p, s⟩ := ENNReal.exists_pos_sum_of_countable' ENNReal.top_ne_zero ℕ
  have (n : ℕ) : ∃ W, MeasurableSet[baire Y] W ∧ μ {y | ¬(y ∈ V ↔ y ∈ W)} ≤ ε n := by
    obtain ⟨K, i, c, e⟩ := m.exists_isCompact_sdiff_lt (measure_ne_top μ V) (ENNReal.half_pos (p n).ne').ne'
    obtain ⟨U, j, o, -, f⟩ := m.exists_isOpen_sdiff_lt (measure_ne_top μ V) (ENNReal.half_pos (p n).ne').ne'
    obtain ⟨W, b, k, l⟩ := Baire.exists_between c.isClosed o (i.trans j)
    exact ⟨W, b, (measure_mono fun y => by grind).trans ((measure_union_le _ _).trans ((add_le_add e.le f.le).trans_eq (ε n).add_halves))⟩
  choose W b l using this
  refine ⟨⋃ n, ⋂ i ≥ n, W i, .iUnion fun _ => .iInter fun i => .iInter fun _ => b i, ?_⟩
  filter_upwards [ae_eventually_notMem ((ENNReal.tsum_le_tsum l).trans_lt s).ne] with y h
  simpa using eventually_const.symm.trans (eventually_congr (h.mono fun _ => not_not.1))

end QuaternionForms
