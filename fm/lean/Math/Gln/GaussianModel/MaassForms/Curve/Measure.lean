import Gln.GaussianModel.MaassForms.Curve.Divisor

noncomputable section

namespace Maass

open MeasureTheory Filter Topology Pointwise Function MulAction TopologicalSpace CompactlySupported NNReal ENNReal Set

variable (G : HaarGroup) (P : Type) [MulAction G P]

@[instance_reducible] def pointTopology : TopologicalSpace P := ⨆ x : P, .coinduced (· • x : G → P) inferInstance

class PointTopology [TopologicalSpace P] : Prop where
  isOpen_iff {s : Set P} : IsOpen s ↔ ∀ x : P, IsOpen ((· • x : G → P) ⁻¹' s)

instance : @PointTopology G P _ (pointTopology G P) := @PointTopology.mk G P _ (pointTopology G P) isOpen_iSup_iff

instance : PointTopology G G := ⟨⟨fun h x => h.preimage (continuous_mul_const x), fun h => by simpa using h 1⟩⟩

variable {P} [TopologicalSpace P] [PointTopology G P]

namespace PointTopology

theorem continuous_orbit (x : P) : Continuous (· • x : G → P) := ⟨fun _ h => (isOpen_iff (G := G)).1 h x⟩

theorem continuous_iff {X} [TopologicalSpace X] {f : P → X} : Continuous f ↔ ∀ x : P, Continuous fun g : G => f (g • x) :=
  ⟨fun h x => h.comp (continuous_orbit G x), fun h => ⟨fun _ o => (isOpen_iff (G := G)).2 fun x => o.preimage (h x)⟩⟩

theorem isOpenMap_orbit (x : P) : IsOpenMap (· • x : G → P) := fun V o => (isOpen_iff (G := G)).2 fun y => isOpen_iff_mem_nhds.2 <| by
  rintro g ⟨u, m, (e : u • x = g • y)⟩
  filter_upwards [(o.preimage (continuous_mul_const (g⁻¹ * u))).mem_nhds (by simpa)] with v h
  exact ⟨_, h, by simp [mul_smul, e]⟩

theorem nhds_eq (x : P) : 𝓝 x = map (· • x : G → P) (𝓝 1) := by
  simpa using ((isOpenMap_orbit G x).map_nhds_eq (x := 1) (continuous_orbit G x).continuousAt).symm

instance : ContinuousSMul G P := ⟨continuous_iff_continuousAt.2 fun (g, x) => by
  rw [ContinuousAt, nhds_prod_eq, nhds_eq G x, prod_map_right, tendsto_map'_iff, ← nhds_prod_eq]
  simpa [Function.comp_def, mul_smul] using ((continuous_orbit G x).comp continuous_mul).tendsto (g, 1)⟩

theorem isOpen_orbit (x : P) : IsOpen (orbit G x) := (isOpenMap_orbit G x).isOpen_range

theorem isClosed_orbit (x : P) : IsClosed (orbit G x) := isClosed_of_closure_subset fun y h => by
  obtain ⟨z, a, b⟩ := mem_closure_iff.1 h _ (isOpen_orbit G y) (mem_orbit_self y)
  exact orbit_eq_iff.1 ((orbit_eq_iff.2 a).symm.trans (orbit_eq_iff.2 b))

theorem isSigmaCompact_orbit (x : P) : IsSigmaCompact (orbit G x) := isSigmaCompact_range (continuous_orbit G x)

instance (x : P) : SecondCountableTopology (orbit G x) :=
  IsOpenQuotientMap.secondCountableTopology (π := rangeFactorization (· • x : G → P))
    ⟨rangeFactorization_surjective, (continuous_orbit G x).subtype_mk _, (isOpenMap_orbit G x).subtype_mk _⟩

variable (P)

include G in
theorem locallyCompactSpace : LocallyCompactSpace P := ⟨fun x s h => by
  rw [nhds_eq G] at h ⊢
  obtain ⟨K, n, l, c⟩ := local_compact_nhds (mem_map.1 h)
  exact ⟨_, image_mem_map n, image_subset_iff.2 l, c.image (continuous_orbit G x)⟩⟩

theorem far_eq_cocompact : far G P = cocompact P := by
  ext s; rw [mem_far, mem_cocompact']
  refine ⟨fun ⟨K, F, c, f, h⟩ => ⟨_, c.smul_set f.isCompact, h⟩, fun ⟨L, c, h⟩ => ?_⟩
  obtain ⟨K, k, n⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨t, -, l⟩ := c.elim_nhds_subcover (fun x => (· • x) '' K) fun x _ => nhds_eq G x ▸ image_mem_map n
  exact ⟨K, t, k, t.finite_toSet, (h.trans l).trans (iUnion_image_right _).le⟩

variable [LocallyFree G P]

include G in
theorem t2Space : T2Space P := ⟨fun x y h => by
  obtain ⟨K, c, n⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨ψ, one, s, -⟩ := exists_profile_nhds (inter_mem n ((finite_smul_eq c x y).isClosed.compl_mem_nhds (by simp [h])))
  refine separated_by_continuous ((continuous_iff G).2 (ψ.about x).continuous_orbit) fun e => ?_
  obtain ⟨u, p, k⟩ := Divisor.about_pos.1 ((Divisor.about_pos.2 ⟨1, by simp [one.self_of_nhds], one_smul ..⟩).trans_eq e)
  exact (s p.ne').2 ⟨(s p.ne').1, k⟩⟩

include G in
theorem metrizableSpace : MetrizableSpace P := by
  have := t2Space G P; have := locallyCompactSpace G P
  let X (o : orbitRel.Quotient G P) : Type := orbit G o.out
  have : MetrizableSpace (Sigma X) := by
    let := fun o => metrizableSpaceMetric (X o)
    let := Metric.Sigma.metricSpace (E := X)
    infer_instance
  exact ((selfEquivSigmaOrbits G P).symm.toHomeomorphOfContinuousOpen (continuous_sigma fun _ => continuous_subtype_val)
    (isOpenMap_sigma.2 fun _ => (isOpen_orbit G _).isOpenMap_subtype_val)).symm.isEmbedding.metrizableSpace

variable {P}

omit [TopologicalSpace P] [PointTopology G P] in
theorem exists_isOpen_injOn (x : P) (g : G) : ∃ V : Set G, IsOpen V ∧ g ∈ V ∧ V.InjOn (· • x) := by
  obtain ⟨V, n, h⟩ := exists_injOn_smul G P
  exact ⟨(· / g) ⁻¹' interior V, isOpen_interior.preimage (by fun_prop), by simpa [mem_interior_iff_mem_nhds],
    fun u a v b e => div_left_injective (h (g • x) (interior_subset a) (interior_subset b) (by simpa [smul_smul] using e))⟩

omit [LocallyFree G P] in
theorem isOpenEmbedding {x : P} {V : Set G} (o : IsOpen V) (h : V.InjOn (· • x)) : IsOpenEmbedding fun u : V => u.1 • x :=
  .of_continuous_injective_isOpenMap (by fun_prop) h.injective ((isOpenMap_orbit G x).comp o.isOpenMap_subtype_val)

theorem isLocalHomeomorph (x : P) : IsLocalHomeomorph (· • x : G → P) := isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun g =>
  (exists_isOpen_injOn G x g).imp fun _ ⟨o, m, h⟩ => ⟨o.mem_nhds m, isOpenEmbedding G o h⟩

end PointTopology

open PointTopology

namespace Divisor

def ofContinuous (f : P → ℝ) (n : ∀ x, 0 ≤ f x) (c : Continuous f) (s : HasCompactSupport f) : Divisor G P :=
  ⟨f, n, (continuous_iff G).1 c, far_eq_cocompact G P ▸ cocompact_le_coclosedCompact (hasCompactSupport_iff_eventuallyEq.1 s)⟩

@[simp] theorem coe_ofContinuous (f : P → ℝ) (n c s) : ⇑(ofContinuous G f n c s) = f := rfl

variable {G}

@[fun_prop] theorem continuous_points (E : Divisor G P) : Continuous E := (continuous_iff G).2 E.continuous_orbit

variable [LocallyFree G P]

theorem hasCompactSupport_points (E : Divisor G P) : HasCompactSupport E := by
  have := t2Space G P
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact, ← far_eq_cocompact G]; exact E.eventually_zero

variable (G) in
def equivCc : C_c(P, ℝ≥0) ≃+ Divisor G P where
  toFun f := ofContinuous G (fun x => f x) (by simp) (by fun_prop) (f.hasCompactSupport.comp_left NNReal.coe_zero)
  invFun E := ⟨⟨fun x => (E x).toNNReal, by fun_prop⟩, E.hasCompactSupport_points.comp_left Real.toNNReal_zero⟩
  left_inv f := DFunLike.ext _ _ fun x => Real.toNNReal_coe
  right_inv E := by ext; simp
  map_add' _ _ := rfl

@[simp] theorem equivCc_apply (f : C_c(P, ℝ≥0)) (x) : equivCc G f x = f x := rfl

end Divisor

variable (P) [LocallyFree G P] [MeasurableSpace P] [BorelSpace P]

def pointMeasure : Measure P :=
  have := t2Space G P; have := locallyCompactSpace G P
  NNRealRMK.rieszMeasure ⟨⟨fun f => (Divisor.equivCc G f).mass.toNNReal, fun f g => by simp [Real.toNNReal_add]⟩, fun c f => by
    have : Divisor.equivCc G (c • f) = (c : ℝ) • Divisor.equivCc G f := by ext; simp
    simp [this, Real.toNNReal_mul]⟩

instance : (pointMeasure G P).Regular := by unfold pointMeasure; infer_instance

variable {G P}

theorem Divisor.integral_points (E : Divisor G P) : ∫ x, E x ∂pointMeasure G P = E.mass := by
  have := t2Space G P; have := locallyCompactSpace G P
  obtain ⟨f, rfl⟩ := (equivCc G).surjective E
  exact (NNRealRMK.integral_rieszMeasure _ f).trans (Real.coe_toNNReal _ (mass_nonneg _))

@[fun_prop] theorem Divisor.integrable_points (E : Divisor G P) : Integrable E (pointMeasure G P) :=
  E.continuous_points.integrable_of_hasCompactSupport E.hasCompactSupport_points

theorem Divisor.lintegral_points (E : Divisor G P) : ∫⁻ x, .ofReal (E x) ∂pointMeasure G P = .ofReal E.mass := by
  rw [← E.integral_points, ofReal_integral_eq_lintegral_ofReal E.integrable_points (.of_forall E.nonneg)]

theorem pointMeasure_unique {μ : Measure P} [μ.Regular] (h : ∀ E : Divisor G P, ∫ x, E x ∂μ = E.mass) : pointMeasure G P = μ :=
  have := t2Space G P; have := locallyCompactSpace G P
  Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f => (Divisor.equivCc G f).integral_points.trans (h _).symm

@[simp] theorem pointMeasure_self : pointMeasure G G = volume := pointMeasure_unique fun ψ => ψ.mass_eq_integral.symm

instance : SMulInvariantMeasure G P (pointMeasure G P) := ⟨fun g s m => by
  have := Measure.Regular.map (μ := pointMeasure G P) (.smul g)
  refine (Measure.map_apply (measurable_const_smul g) m).symm.trans (congrArg (· s) (pointMeasure_unique (μ := .map (Homeomorph.smul g) _) fun E => ?_).symm)
  rw [(Homeomorph.smul g).measurableEmbedding.integral_map]
  simpa using (g⁻¹ • E).integral_points⟩

theorem Divisor.map_withDensity (ψ : Profile G) (x : P) :
    (volume.withDensity fun u => .ofReal (ψ u)).map (· • x) = (pointMeasure G P).withDensity fun y => .ofReal (ψ.about x y) := by
  have := PointTopology.metrizableSpace G P
  have := isFiniteMeasure_withDensity_ofReal ψ.integrable.2
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  let φ := ofFun (fun u => ψ u * f (u • x)) (fun u => mul_nonneg (ψ.nonneg u) (f _).2) (by fun_prop) ψ.hasCompactSupport.mul_right
  have e (y) : φ.about x y = ψ.about x y * f y := by
    refine .trans ?_ (finsum_mem_mul (s := {u : G | u • x = y}) ψ _).symm
    exact finsum_congr fun u => finsum_congr fun e => by rw [← e]; rfl
  have k := (φ.about x).lintegral_points
  rw [mass_about, ← φ.lintegral_points] at k
  simp only [e] at k
  simpa [φ, ofReal_mul] using k.symm

theorem Divisor.lintegral_about_mul (ψ : Profile G) (x : P) {f : P → ℝ≥0∞} (m : Measurable f) :
    ∫⁻ y, .ofReal (ψ.about x y) * f y ∂pointMeasure G P = ∫⁻ u, .ofReal (ψ u) * f (u • x) := by
  have := congrArg (∫⁻ y, f y ∂·) (ψ.map_withDensity x).symm
  rwa [lintegral_map m (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)] at this

theorem Divisor.integral_about_smul {F} [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : Profile G) (x : P) {f : P → F}
    (m : AEStronglyMeasurable f (pointMeasure G P)) : ∫ y, ψ.about x y • f y ∂pointMeasure G P = ∫ u, ψ u • f (u • x) := by
  have := congrArg (∫ y, f y ∂·) (ψ.map_withDensity x).symm
  rw [integral_map (by fun_prop) (ψ.map_withDensity x ▸ m.mono_ac (withDensity_absolutelyContinuous ..)),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp), integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)] at this
  simpa using this

variable {x : P} {s : Set G}

theorem pointMeasure_image (m : MeasurableSet s) (h : s.InjOn (· • x)) :
    MeasurableSet ((· • x) '' s) ∧ pointMeasure G P ((· • x) '' s) = volume s := by
  have k (g : G) : ∃ K ∈ 𝓝 g, MeasurableSet K ∧ ∀ s ⊆ K, MeasurableSet s →
      MeasurableSet ((· • x) '' s) ∧ pointMeasure G P ((· • x) '' s) = volume s := by
    obtain ⟨V, o, m, i⟩ := exists_isOpen_injOn G x g
    obtain ⟨K, n, l, c⟩ := local_compact_nhds (o.mem_nhds m)
    obtain ⟨ψ, one, sub, -⟩ := exists_profile c o l
    refine ⟨K, n, c.measurableSet, fun s r m => ?_⟩
    have a : MeasurableSet ((· • x) '' s) := by
      have := (isOpenEmbedding G o i).measurableEmbedding.measurableSet_image.2 (measurable_subtype_coe m)
      rwa [← image_image (· • x : G → P), Subtype.image_preimage_coe, inter_eq_right.2 (r.trans l)] at this
    rw [← lintegral_indicator_one a, ← lintegral_indicator_one m]
    refine ⟨a, .trans (lintegral_congr fun y => ?_) ((ψ.lintegral_about_mul x (measurable_one.indicator a)).trans (lintegral_congr fun u => ?_))⟩
    · by_cases z : y ∈ (· • x) '' s
      · obtain ⟨u, b, rfl⟩ := z
        simp [Divisor.about_eq_single fun v p => i (sub p.ne') (l (r b)), one u (r b)]
      · simp [indicator_of_notMem z]
    · by_cases z : u ∈ s
      · simp [indicator_of_mem (mem_image_of_mem (· • x) z), z, one u (r z)]
      · rw [indicator_of_notMem z, mul_eq_zero, or_iff_not_imp_left]
        exact fun p => indicator_of_notMem (mt (i.mem_image_iff (r.trans l) (sub fun e => p (by simp [e]))).1 z) _
  choose K n mK k using k
  obtain ⟨t, c, e⟩ := _root_.countable_cover_nhds n
  obtain ⟨g, l⟩ := countable_iff_exists_subset_range.1 c
  let S := disjointed fun n => s ∩ K (g n)
  have mS : ∀ n, MeasurableSet (S n) := .disjointed fun n => m.inter (mK _)
  have sub (n) : S n ⊆ s ∩ K (g n) := disjointed_subset _ n
  have u : ⋃ n, S n = s := by
    rw [iUnion_disjointed, ← inter_iUnion, inter_eq_left, ← biUnion_range]
    exact ((subset_univ s).trans e.ge).trans (biUnion_subset_biUnion_left l)
  have k (n) := k (g n) (S n) (fun _ a => (sub n a).2) (mS n)
  rw [← u, image_iUnion, measure_iUnion (disjoint_disjointed _) mS, measure_iUnion _ fun n => (k n).1]
  · exact ⟨.iUnion fun n => (k n).1, tsum_congr fun n => (k n).2⟩
  · exact fun a b d => (disjoint_disjointed _ d).image h (fun _ m => (sub a m).1) fun _ m => (sub b m).1

theorem measurePreserving_orbit (m : MeasurableSet s) (h : s.InjOn (· • x)) :
    MeasurePreserving (· • x) (volume.restrict s) ((pointMeasure G P).restrict ((· • x) '' s)) := by
  have c := (continuous_orbit G x).measurable
  refine ⟨c, Measure.ext fun t n => ?_⟩
  rw [Measure.map_apply c n, Measure.restrict_apply' m, Measure.restrict_apply n, ← image_preimage_inter,
    (pointMeasure_image ((c n).inter m) (h.mono inter_subset_right)).2]

theorem pointMeasure_image_eq_zero : pointMeasure G P ((· • x) '' s) = 0 ↔ volume s = 0 := by
  choose V o m i using exists_isOpen_injOn G x
  obtain ⟨t, c, e⟩ := _root_.countable_cover_nhds fun g => (o g).mem_nhds (m g)
  rw [← inter_univ s, ← e, inter_iUnion₂, image_iUnion₂, measure_biUnion_null_iff c, measure_biUnion_null_iff c]
  refine forall₂_congr fun g _ => ⟨fun h => ?_, fun h => ?_⟩
  · have := (measurePreserving_orbit (o g).measurableSet (i g)).preimage_null (Measure.absolutelyContinuous_restrict h)
    rw [Measure.restrict_apply' (o g).measurableSet] at this
    exact measure_mono_null (subset_inter (subset_preimage_image ..) inter_subset_right) this
  · obtain ⟨N, l, n, z⟩ := exists_measurable_superset_of_null h
    exact measure_mono_null (image_mono (subset_inter l inter_subset_right))
      ((pointMeasure_image (n.inter (o g).measurableSet) ((i g).mono inter_subset_right)).2.trans (measure_mono_null inter_subset_left z))

theorem ae_orbit_iff {p : P → Prop} : (∀ᵐ y ∂(pointMeasure G P).restrict (orbit G x), p y) ↔ ∀ᵐ g : G, p (g • x) := by
  rw [ae_iff, ae_iff, Measure.restrict_apply' (isOpen_orbit G x).measurableSet, orbit, ← image_preimage_eq_inter_range]
  exact pointMeasure_image_eq_zero

variable (G) in
theorem quasiMeasurePreserving_orbit (x : P) : Measure.QuasiMeasurePreserving (· • x : G → P) volume (pointMeasure G P) := by
  refine ⟨by fun_prop, .mk fun t m z => ?_⟩
  rw [Measure.map_apply (by fun_prop) m]
  exact pointMeasure_image_eq_zero.1 (measure_mono_null (image_preimage_subset ..) z)

instance : (pointMeasure G P).IsOpenPosMeasure := ⟨fun _ o ⟨x, m⟩ z =>
  (o.preimage (continuous_orbit G x)).measure_ne_zero volume ⟨1, by simpa⟩ ((quasiMeasurePreserving_orbit G x).preimage_null z)⟩

instance (x : P) : SigmaFinite ((pointMeasure G P).restrict (orbit G x)) := by
  obtain ⟨K, c, e⟩ := isSigmaCompact_orbit G x
  refine ⟨⟨⟨fun n => K n ∪ (orbit G x)ᶜ, fun _ => trivial, fun n => ?_, by rw [← iUnion_union, e, union_compl_self]⟩⟩⟩
  rw [Measure.restrict_apply' (isOpen_orbit G x).measurableSet]
  exact (measure_mono fun y m => m.1.resolve_right (not_not.2 m.2)).trans_lt (c n).measure_lt_top

end Maass
