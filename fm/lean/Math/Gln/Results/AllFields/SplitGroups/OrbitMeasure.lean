import Mathlib

set_option autoImplicit false
namespace SectionsAndComplements.Close.SplitReductiveGroups
open MeasureTheory Measure Filter Topology
open scoped ENNReal
variable {A S T X Y : Type} [Group A] [MulAction A X] [MeasurableSpace X]

section
variable [Group S] [MeasurableSpace S] [MeasurableMul S] [MeasurableConstSMul A X] (σ : Measure S) [SFinite σ] [NeZero σ] [σ.IsMulRightInvariant]
  {φ : S →* A} (meas : Measurable fun p : X × S => φ p.2 • p.1) {O : Set X} (orbit : ∀ x ∈ O, ∀ y ∈ O, ∃ s, φ s • x = y)
include σ meas orbit

theorem exists_eq_smul {m m' : Measure X} [IsFiniteMeasure m] [IsFiniteMeasure m'] [NeZero m'] (ac : m ≪ m') (on : ∀ᵐ x ∂m', x ∈ O)
    (p : ∀ s, m.map (φ s • ·) = m) (q : ∀ s, m'.map (φ s • ·) = m') : ∃ c : ℝ≥0∞, m = c • m' := by
  have mρ := measurable_rnDeriv m m'
  have h : ∀ᵐ x ∂m', ∀ᵐ s ∂σ, m.rnDeriv m' (φ s • x) = m.rnDeriv m' x :=
    (ae_ae_comm (p := fun x s => m.rnDeriv m' (φ s • x) = m.rnDeriv m' x)
      (measurableSet_eq_fun (mρ.comp meas) (mρ.comp measurable_fst))).2 (.of_forall fun s => by
        have := (measurableEmbedding_const_smul (α := X) (φ s)).rnDeriv_map m m'
        rwa [p s, q s] at this)
  obtain ⟨x₀, h₀, o₀⟩ := (h.and on).exists
  refine ⟨m.rnDeriv m' x₀, ?_⟩
  rw [← withDensity_const]
  refine (withDensity_rnDeriv_eq m m' ac).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [h, on] with x h o
  obtain ⟨r, rfl⟩ := orbit x₀ o₀ x o
  obtain ⟨s, a, b⟩ := (h.and ((measurePreserving_mul_right σ r).quasiMeasurePreserving.ae h₀)).exists
  rw [map_mul, mul_smul] at b
  exact a.symm.trans b

theorem eq_of_orbit {m m' : Measure X} [IsProbabilityMeasure m] [IsProbabilityMeasure m'] (on : ∀ᵐ x ∂m, x ∈ O) (on' : ∀ᵐ x ∂m', x ∈ O)
    (p : ∀ s, m.map (φ s • ·) = m) (q : ∀ s, m'.map (φ s • ·) = m') : m = m' := by
  have : NeZero (m + m') := ⟨fun e => by simpa using congr($e .univ)⟩
  have both : ∀ᵐ x ∂(m + m'), x ∈ O := ae_add_measure_iff.2 ⟨on, on'⟩
  have r (s) : (m + m').map (φ s • ·) = m + m' := by rw [Measure.map_add _ _ (measurable_const_smul _), p, q]
  obtain ⟨c, e⟩ := exists_eq_smul σ meas orbit (absolutelyContinuous_of_le (Measure.le_add_right le_rfl) : m ≪ m + m') both p r
  obtain ⟨c', e'⟩ := exists_eq_smul σ meas orbit (absolutelyContinuous_of_le (Measure.le_add_left le_rfl) : m' ≪ m + m') both q r
  have a : m .univ = c * (m + m') .univ := congr($e .univ)
  have b : m' .univ = c' * (m + m') .univ := congr($e' .univ)
  rw [measure_univ] at a b
  obtain rfl : c = c' := (ENNReal.mul_left_inj (by simp) (measure_ne_top _ _)).1 (a.symm.trans b)
  exact e.trans e'.symm

end

variable [TopologicalSpace X] [TopologicalSpace T]

theorem isClosed_measure_le [FirstCountableTopology T] (ν : Measure X) {f : T → X → X} (cont : ∀ x, Continuous (f · x)) {U : Set X} (o : IsOpen U) (c : ℝ≥0∞) :
    IsClosed {t | ν (f t ⁻¹' U) ≤ c} := by
  refine isSeqClosed_iff_isClosed.1 fun u t le lim => ?_
  have sub : f t ⁻¹' U ⊆ ⋃ N, ⋂ n ≥ N, f (u n) ⁻¹' U := fun x h => by
    obtain ⟨N, h⟩ := eventually_atTop.1 ((((cont x).tendsto t).comp lim).eventually (o.mem_nhds h))
    exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 h⟩
  refine (measure_mono sub).trans ?_
  rw [Monotone.measure_iUnion fun M N l => Set.biInter_subset_biInter_left fun n (h : n ≥ N) => l.trans h]
  exact iSup_le fun N => (measure_mono (Set.iInter₂_subset N le_rfl)).trans (le N)

theorem exists_measure_of_orbit [CommGroup T] [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T] [T2Space X] [BorelSpace X]
    [ContinuousConstSMul A X] [TopologicalSpace Y] [SigmaCompactSpace Y] {τ : T →* A} (cont : Continuous fun p : T × X => τ p.1 • p.2)
    {j : Y → X} (cj : Continuous j) (cover : ∀ x, ∃ t y, τ t • j y = x) (N : Subgroup A) [normal : N.Normal] (factors : ∀ a, ∃ t, ∃ s ∈ N, τ t * s = a)
    (ν : Measure X) [IsProbabilityMeasure ν] (on : ∀ᵐ x ∂ν, x ∈ Set.range j) (inv : ∀ s ∈ N, ν.map (s • ·) = ν)
    (fix : ∀ t y y', τ t • j y = j y' → ν.map (τ t • ·) = ν) : ∃ m : Measure X, m ≠ 0 ∧ SigmaFinite m ∧ SMulInvariantMeasure A X m := by
  have mul (a b : A) : ν.map ((a * b) • ·) = (ν.map (b • ·)).map (a • ·) := by
    rw [map_map (measurable_const_smul a) (measurable_const_smul b)]
    exact congrArg (ν.map ·) (funext (mul_smul a b))
  let H : Subgroup T :=
    { carrier := {t | ν.map (τ t • ·) = ν}
      one_mem' := by simp
      mul_mem' := fun {a b} (p : ν.map (τ a • ·) = ν) (q : ν.map (τ b • ·) = ν) => show ν.map (τ (a * b) • ·) = ν by rw [map_mul, mul, q, p]
      inv_mem' := fun {a} (p : ν.map (τ a • ·) = ν) => show ν.map (τ a⁻¹ • ·) = ν by
        have := mul (τ a⁻¹) (τ a)
        rw [p, ← map_mul] at this
        simpa using this.symm }
  obtain ⟨k, hk⟩ : ∃ k : T ⧸ H → Measure X, ∀ t : T, k t = ν.map (τ t • ·) :=
    ⟨Quotient.lift (fun t => ν.map (τ t • ·)) fun a b r => by
      have : ν.map (τ (a⁻¹ * b) • ·) = ν := QuotientGroup.leftRel_apply.1 r
      have e := mul (τ a) (τ (a⁻¹ * b))
      rw [this, ← map_mul, mul_inv_cancel_left] at e
      exact e.symm, fun _ => rfl⟩
  have app (t : T) {s} (m : MeasurableSet s) : k t s = ν ((τ t • ·) ⁻¹' s) := by rw [hk, map_apply (measurable_const_smul _) m]
  have prob : ∀ q, IsProbabilityMeasure (k q) := QuotientGroup.forall_mk.2 fun t => ⟨by rw [app t .univ]; simp⟩
  let _ : MeasurableSpace (T ⧸ H) := borel _
  have : BorelSpace (T ⧸ H) := ⟨rfl⟩
  have mk : Measurable k := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq isPiSystem_isOpen fun U (o : IsOpen U) => ?_
    refine measurable_of_Iic fun c => IsClosed.measurableSet ((QuotientGroup.isQuotientMap_mk H).isClosed_preimage.1 ?_)
    convert isClosed_measure_le ν (f := fun t x => τ t • x) (fun x => cont.comp (Continuous.prodMk_left x)) o c using 1
    exact Set.ext fun t => by simp [app t o.measurableSet]
  have val {s} (m : MeasurableSet s) : (haar.bind k) s = ∫⁻ q, k q s ∂haar := bind_apply m mk.aemeasurable
  refine ⟨haar.bind k, fun e => ?_, ?_, ⟨fun a s m => ?_⟩⟩
  · have := val .univ
    simp [e, eq_comm (a := (0 : ℝ≥0∞)), NeZero.ne] at this
  · let Θ (p : T × Y) := τ p.1 • j p.2
    have cΘ : Continuous Θ := cont.comp (continuous_id.prodMap cj)
    refine ⟨⟨⟨fun i => Θ '' compactCovering (T × Y) i, fun _ => trivial, fun i => ?_, ?_⟩⟩⟩
    · have c := isCompact_compactCovering (T × Y) i
      have m := (c.image cΘ).isClosed.measurableSet
      rw [val m]
      refine lt_of_le_of_lt ((lintegral_mono (QuotientGroup.forall_mk.2 fun t => ?_)).trans (lintegral_indicator_one_le _))
        (c.image (f := fun p => (p.1 : T ⧸ H)) (QuotientGroup.continuous_mk.comp continuous_fst)).measure_lt_top
      by_cases z : k t (Θ '' compactCovering (T × Y) i) = 0
      · exact z.trans_le zero_le
      rw [app t m] at z
      obtain ⟨_, ⟨p, mem, e⟩, y, rfl⟩ := exists_mem_of_measure_ne_zero_of_ae z (ae_restrict_of_ae on)
      suffices h : (t : T ⧸ H) ∈ (fun p : T × Y => (p.1 : T ⧸ H)) '' compactCovering (T × Y) i from
        prob_le_one.trans_eq (Set.indicator_of_mem h (1 : T ⧸ H → ℝ≥0∞)).symm
      refine ⟨p, mem, QuotientGroup.eq.2 (fix _ y p.2 ?_)⟩
      rw [map_mul, mul_smul, map_inv, inv_smul_eq_iff]
      exact e.symm
    · rw [← Set.image_iUnion, iUnion_compactCovering, Set.image_univ]
      exact Set.eq_univ_of_forall fun x => let ⟨t, y, e⟩ := cover x; ⟨(t, y), e⟩
  · obtain ⟨t, r, mem, rfl⟩ := factors a
    rw [val m, val (measurable_const_smul _ m), ← lintegral_mul_left_eq_self (fun q => k q s) (t : T ⧸ H)]
    refine lintegral_congr (QuotientGroup.forall_mk.2 fun u => ?_)
    rw [← map_apply (measurable_const_smul _) m, ← QuotientGroup.mk_mul, hk, hk, ← mul,
      show τ t * r * τ u = τ (t * u) * ((τ u)⁻¹ * r * τ u) by simp [mul_assoc], mul, inv _ (normal.conj_mem' r mem _)]

end SectionsAndComplements.Close.SplitReductiveGroups
