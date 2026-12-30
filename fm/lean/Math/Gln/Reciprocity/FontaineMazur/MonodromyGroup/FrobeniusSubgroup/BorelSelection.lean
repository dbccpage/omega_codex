import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Defs

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open TopologicalSpace

theorem exists_selector (Y : Type) [TopologicalSpace Y] [MetrizableSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y]
    [BorelSpace Y] : ∃ select : Set Y → Y, ∀ {T W : Type} [MeasurableSpace T] [TopologicalSpace W] [MeasurableSpace W]
      [OpensMeasurableSpace W] (R : W → Y → Prop) {f : T → W}, IsClosed {a : W × Y | R a.1 a.2} → Measurable f →
      (∀ t, ∃ y, R (f t) y) → (Measurable fun t => select {y | R (f t) y}) ∧ ∀ t, R (f t) (select {y | R (f t) y}) := by
  obtain ⟨c, continuous, onto⟩ : ∃ c : cantorSet → Y, Continuous c ∧ c.Surjective := by
    let _ := metrizableSpaceMetric Y
    obtain ⟨c, continuous, onto⟩ := exists_nat_bool_continuous_surjective_of_compact Y
    exact ⟨_, continuous.comp cantorSetHomeomorphNatToBool.continuous, onto.comp cantorSetHomeomorphNatToBool.surjective⟩
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.1 isCompact_cantorSet
  have : Nonempty cantorSet := onto.nonempty
  refine ⟨fun F => c (Classical.epsilon (IsLeast (c ⁻¹' F))), fun {T W} _ _ _ _ R f closed hf nonempty => ?_⟩
  have least (t : T) := Classical.epsilon_spec (IsCompact.exists_isLeast (s := c ⁻¹' {y | R (f t) y})
    (closed.preimage ((continuous_const (y := f t)).prodMk continuous)).isCompact (onto.exists.1 (nonempty t)))
  refine ⟨continuous.measurable.comp (Measurable.subtype_mk (measurable_of_Iic fun r => ?_)), fun t => (least t).1⟩
  have : IsClosed (Prod.fst '' {a : W × cantorSet | R a.1 (c a.2) ∧ a.2.1 ≤ r}) := isClosedMap_fst_of_compactSpace _
    ((closed.preimage (continuous_id.prodMap continuous)).inter (isClosed_le continuous_snd.subtype_val (continuous_const (y := r))))
  convert hf this.measurableSet using 1
  refine Set.ext fun t => ⟨fun h => ⟨(f t, _), ⟨(least t).1, h⟩, rfl⟩, ?_⟩
  rintro ⟨⟨_, a⟩, h, rfl⟩
  exact le_trans (α := ℝ) ((least t).2 h.1) h.2

variable {H K : Type} [Group H] [CompactGroup H] [Group K] [CompactGroup K]

theorem exists_measurable_nearest {j : H → K} (continuous : Continuous j) :
    ∃ r : K → H, Measurable r ∧ ∀ g k, dist g (j (r g)) ≤ dist g (j k) := by
  obtain ⟨select, h⟩ := exists_selector H
  refine ⟨_, h (fun (g : K) r => ∀ k, dist g (j r) ≤ dist g (j k)) ?_ measurable_id fun g => ?_⟩
  · rw [setOf_forall]
    exact isClosed_iInter fun k => isClosed_le (by fun_prop) (by fun_prop)
  · exact (isCompact_univ.exists_isMinOn univ_nonempty (f := fun k => dist g (j k)) (by fun_prop)).imp fun _ h _ => h.2 trivial

variable (K)

theorem exists_measurable_equivariant (W : Type) [TopologicalSpace W] [MetrizableSpace W] [CompactSpace W] [Nonempty W]
    [MeasurableSpace W] [BorelSpace W] [MulAction K W] [ContinuousSMul K W] :
    ∃ φ : W → K, Measurable φ ∧ ∀ w : W, (fun k : K => k • w).Injective → ∀ g : K, φ (g • w) = g * φ w := by
  obtain ⟨s, ⟨measurable, orbit⟩, invariant⟩ :
      ∃ s : W → W, (Measurable s ∧ ∀ w, ∃ k : K, k • s w = w) ∧ ∀ (g : K) w, s (g • w) = s w := by
    obtain ⟨select, h⟩ := exists_selector W
    refine ⟨_, h (fun w w' : W => ∃ k : K, k • w' = w) ?_ measurable_id fun w => ⟨w, 1, one_smul ..⟩, fun g w => ?_⟩
    · convert (isCompact_range (f := fun a : K × W => (a.1 • a.2, a.2)) (by fun_prop)).isClosed using 1
      ext ⟨a, b⟩
      simp
    · exact congrArg select (Set.ext fun w' => (Equiv.mulLeft g).surjective.exists.trans (by simp [mul_smul]))
  obtain ⟨φ, hφ, eq⟩ : ∃ φ : W → K, Measurable φ ∧ ∀ w, φ w • s w = w := by
    obtain ⟨select, h⟩ := exists_selector K
    exact ⟨_, h (fun (a : W × W) (k : K) => k • a.1 = a.2) (isClosed_eq (by fun_prop) (by fun_prop))
      (measurable.prodMk measurable_id) orbit⟩
  refine ⟨φ, hφ, fun w free g => mul_inv_eq_iff_eq_mul.1 (free ?_)⟩
  dsimp only
  rw [mul_smul, inv_smul_eq_iff.2 (eq w).symm, ← invariant g, eq]

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (𝔪 : Measure X) [IsProbabilityMeasure 𝔪]

abbrev sequenceLaw : Measure (ℕ → X) := .infinitePi fun _ => 𝔪

theorem ae_denseRange [𝔪.IsOpenPosMeasure] : ∀ᵐ w ∂sequenceLaw 𝔪, DenseRange w := by
  have meets (U) (mem : U ∈ countableBasis X) : ∀ᵐ w ∂sequenceLaw 𝔪, ∃ j, w j ∈ U := by
    have isOpen := isOpen_of_mem_countableBasis mem
    have lt : 𝔪 Uᶜ < 1 := prob_le_one.lt_of_ne fun eq =>
      isOpen.measure_ne_zero 𝔪 (nonempty_of_mem_countableBasis mem) ((prob_compl_eq_one_iff isOpen.measurableSet).1 eq)
    refine ae_iff.2 (nonpos_iff_eq_zero.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one lt) fun n => ?_))
    refine le_of_le_of_eq (b := sequenceLaw 𝔪 ((Finset.range n : Set ℕ).pi fun _ => Uᶜ)) (measure_mono fun w h j _ k => h ⟨j, k⟩) ?_
    rw [Measure.infinitePi_pi _ fun _ _ => isOpen.measurableSet.compl]
    simp
  filter_upwards [(ae_ball_iff (countable_countableBasis X)).2 meets] with w h
  exact (isBasis_countableBasis X).dense_iff.2 fun U mem _ => have ⟨j, h⟩ := h U mem; ⟨_, h, j, rfl⟩

variable {K 𝔪} [MulAction K X] [ContinuousSMul K X]

theorem measurePreserving_sequenceLaw {g : K} (h : MeasurePreserving (g • ·) 𝔪 𝔪) :
    MeasurePreserving (g • ·) (sequenceLaw 𝔪) (sequenceLaw 𝔪) :=
  ⟨(continuous_const_smul g).measurable, (Measure.infinitePi_map_pi (fun _ : ℕ => 𝔪) fun _ => h.1).trans (by simp only [h.2])⟩

theorem exists_measurePreserving_equivariant [𝔪.IsOpenPosMeasure] [FaithfulSMul K X] (keeps : ∀ g : K, MeasurePreserving (g • ·) 𝔪 𝔪) :
    ∃ φ : (ℕ → X) → K, MeasurePreserving φ (sequenceLaw 𝔪) ∧ ∀ g : K, ∀ᵐ w ∂sequenceLaw 𝔪, φ (g • w) = g * φ w := by
  have := nonempty_of_isProbabilityMeasure 𝔪
  obtain ⟨φ, measurable, eq⟩ := exists_measurable_equivariant K (ℕ → X)
  have equivariant (g : K) : ∀ᵐ w ∂sequenceLaw 𝔪, φ (g • w) = g * φ w := (ae_denseRange 𝔪).mono fun w dense =>
    eq w (fun a b h => eq_of_smul_eq_smul (α := X) (congrFun (dense.equalizer (continuous_const_smul a) (continuous_const_smul b) h))) g
  refine ⟨φ, ⟨measurable, ?_⟩, equivariant⟩
  have := Measure.isProbabilityMeasure_map (μ := sequenceLaw 𝔪) measurable.aemeasurable
  have : ((sequenceLaw 𝔪).map φ).IsMulLeftInvariant := ⟨fun g => by
    have keeps := measurePreserving_sequenceLaw (keeps g)
    conv_rhs => rw [← keeps.2]
    rw [Measure.map_map (measurable_const_mul g) measurable, Measure.map_map measurable keeps.1]
    exact (Measure.map_congr (equivariant g)).symm⟩
  have := Measure.isHaarMeasure_of_isCompact_nonempty_interior ((sequenceLaw 𝔪).map φ) univ isCompact_univ (by simp)
    (by rw [measure_univ]; simp) (measure_ne_top _ _)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end FontaineMazurTheory.Monodromy
