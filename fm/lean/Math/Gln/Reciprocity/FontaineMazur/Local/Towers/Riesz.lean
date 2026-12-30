import Gln.Reciprocity.FontaineMazur.Local.Defs

noncomputable section

open MeasureTheory Set Filter Topology
open scoped CompactlySupported

namespace FontaineMazurTheory.Local.Riesz

open Cover

variable {K : Type} [Group K] [TowerGroup K] {f g : Pt K → ℝ} {C : Set (Pt K)} {κ : Measure (Pt K)}
  {𝒜 : Set (Pt K → ℝ)} {ℓ : (Pt K → ℝ) → ℝ} {a b : ℕ → Pt K → ℝ}

theorem tsupport_mono {X : Type} [TopologicalSpace X] {f g : X → ℝ} (nonneg : 0 ≤ g) (le : g ≤ f) :
    tsupport g ⊆ tsupport f :=
  closure_mono fun x h e => h (le_antisymm ((le x).trans e.le) (nonneg x))

theorem isOff_of_le (h : IsOff f) (c : Continuous g) (nonneg : 0 ≤ g) (le : g ≤ f) : IsOff g :=
  ⟨nonneg, c, h.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_mono nonneg le),
    fun m => h.one_notMem (tsupport_mono nonneg le m)⟩

theorem isOff_sub (h : IsOff f) (k : IsOff g) (le : g ≤ f) : IsOff (f - g) :=
  isOff_of_le h (h.continuous.sub k.continuous) (sub_nonneg.2 le) (sub_le_self _ k.nonneg)

theorem exists_isOff (hC : IsCompact C) (one : 1 ∉ C) : ∃ f, IsOff f ∧ EqOn f 1 C := by
  obtain ⟨f, e, c, s, r⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hC
    (isOpen_compl_singleton (x := 1)) (subset_compl_singleton_iff.2 one)
  exact ⟨f, ⟨fun x => (r x).1, f.continuous, c, fun m => s m rfl⟩, e⟩

theorem isOff_reflect (h : IsOff f) : IsOff (reflect f) where
  nonneg x := mul_nonneg (by positivity) (h.nonneg _)
  continuous := (TowerGroup.continuous_frequency₂.inv₀ fun x => x.frequency_pos₂.ne').mul (h.continuous.comp continuous_inv)
  hasCompactSupport := (h.hasCompactSupport.comp_homeomorph (.inv _)).mul_left
  one_notMem := notMem_tsupport_iff_eventuallyEq.2 <| by
    filter_upwards [(continuous_inv.tendsto' (1 : Pt K) 1 inv_one).eventually
      (notMem_tsupport_iff_eventuallyEq.1 h.one_notMem)] with x e
    simp [reflect, e]

def shell (K : Type) [Group K] [TowerGroup K] (n : ℕ) : Set (Pt K) := Metric.closedBall 1 n \ Metric.ball 1 (1 / (n + 1))

theorem isCompact_shell (n : ℕ) : IsCompact (shell K n) := (isCompact_closedBall ..).diff Metric.isOpen_ball

theorem one_notMem_shell (n : ℕ) : 1 ∉ shell K n := fun h => h.2 (Metric.mem_ball_self (by positivity))

theorem monotone_shell : Monotone (shell K) := fun _ _ h =>
  diff_subset_diff (Metric.closedBall_subset_closedBall (by gcongr)) (Metric.ball_subset_ball (by gcongr))

theorem exists_subset_shell (hC : IsCompact C) (one : 1 ∉ C) : ∃ n, C ⊆ shell K n := by
  obtain ⟨r, pos, sub⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl 1 one
  obtain ⟨R, le⟩ := hC.isBounded.subset_closedBall 1
  obtain ⟨n, h, k⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop R).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pos)).exists
  exact ⟨n, fun x m => ⟨Metric.closedBall_subset_closedBall h (le m), fun b => sub (Metric.ball_subset_ball k b) m⟩⟩

structure IsRadon (κ : Measure (Pt K)) : Prop where
  measure_one : κ {1} = 0
  finite : ∀ {C}, IsCompact C → 1 ∉ C → κ C < ⊤

theorem IsRadon.integrable (h : IsRadon κ) (hf : IsOff f) : Integrable f κ := by
  obtain ⟨B, le⟩ := hf.continuous.bounded_above_of_compact_support hf.hasCompactSupport
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1 <|
    Measure.integrableOn_of_bounded (h.finite hf.hasCompactSupport hf.one_notMem).ne
      hf.continuous.aestronglyMeasurable (.of_forall le)

structure IsDense (𝒜 : Set (Pt K → ℝ)) : Prop where
  isOff : ∀ {f}, f ∈ 𝒜 → IsOff f
  zero : 0 ∈ 𝒜
  add : ∀ {f g}, f ∈ 𝒜 → g ∈ 𝒜 → f + g ∈ 𝒜
  smul : ∀ {c : ℝ} {f}, 0 ≤ c → f ∈ 𝒜 → c • f ∈ 𝒜
  dense : ∀ {f ε}, IsOff f → 0 < ε → ∃ g ∈ 𝒜, g ≤ f ∧ ∀ x, f x ≤ g x + ε

structure Approaches (𝒜 : Set (Pt K → ℝ)) (a : ℕ → Pt K → ℝ) (f : Pt K → ℝ) : Prop where
  mem : ∀ n, a n ∈ 𝒜
  le : ∀ n, a n ≤ f
  tendsto : ∀ x, Tendsto (a · x) atTop (𝓝 (f x))

theorem Approaches.integral (h : Approaches 𝒜 a f) (off : ∀ {f}, f ∈ 𝒜 → IsOff f) (hf : IsOff f) (r : IsRadon κ) :
    Tendsto (fun n => ∫ x, a n x ∂κ) atTop (𝓝 (∫ x, f x ∂κ)) :=
  tendsto_integral_of_dominated_convergence f (fun n => (off (h.mem n)).continuous.aestronglyMeasurable) (r.integrable hf)
    (fun n => .of_forall fun x => (abs_of_nonneg ((off (h.mem n)).nonneg x)).trans_le (h.le n x)) (.of_forall h.tendsto)

namespace IsDense

variable (d : IsDense 𝒜)
include d

theorem exists_one_le (hC : IsCompact C) (one : 1 ∉ C) : ∃ g ∈ 𝒜, ∀ x ∈ C, 1 ≤ g x := by
  obtain ⟨f, off, e⟩ := exists_isOff hC one
  obtain ⟨g, m, -, le⟩ := d.dense off one_half_pos
  refine ⟨g + g, d.add m m, fun x hx => ?_⟩
  have : f x = 1 := e hx
  change 1 ≤ g x + g x
  linarith [le x]

theorem exists_approaches (hf : IsOff f) : ∃ a, Approaches 𝒜 a f ∧ ∀ (n : ℕ) x, f x ≤ a n x + 1 / (n + 1) := by
  choose a m le ge using fun n : ℕ => d.dense hf (ε := 1 / (n + 1)) (by positivity)
  refine ⟨a, ⟨m, le, fun x => ?_⟩, ge⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => f x - 1 / (n + 1))
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (f x)) tendsto_const_nhds
    (fun n => sub_le_iff_le_add.2 (ge n x)) (le · x)

theorem approaches_sum {a : ℕ → ℕ → Pt K → ℝ} {f : ℕ → Pt K → ℝ} (h : ∀ i, Approaches 𝒜 (a i) (f i)) (s : Finset ℕ) :
    Approaches 𝒜 (fun n => ∑ i ∈ s, a i n) (∑ i ∈ s, f i) :=
  ⟨fun n => Finset.sum_induction _ (· ∈ 𝒜) (fun _ _ => d.add) d.zero fun i _ => (h i).mem n,
    fun n => Finset.sum_le_sum fun i _ => (h i).le n,
    fun x => by simpa using tendsto_finset_sum s fun i _ => (h i).tendsto x⟩

theorem exists_measure (add : ∀ f ∈ 𝒜, ∀ g ∈ 𝒜, ℓ (f + g) = ℓ f + ℓ g)
    (smul : ∀ c ≥ (0 : ℝ), ∀ f ∈ 𝒜, ℓ (c • f) = c * ℓ f) (mono : MonotoneOn ℓ 𝒜) :
    ∃ κ, IsRadon κ ∧ ∀ f ∈ 𝒜, ∫ x, f x ∂κ = ℓ f := by
  let U : Set (Pt K) := {1}ᶜ
  have : LocallyCompactSpace U := isOpen_compl_singleton.locallyCompactSpace
  have zero : ℓ 0 = 0 := by simpa using smul 0 le_rfl 0 d.zero
  have compact {C : Set (Pt K)} (hC : IsCompact C) (one : 1 ∉ C) : IsCompact (((↑) : U → _) ⁻¹' C) :=
    IsInducing.subtypeVal.isCompact_preimage' hC (by rw [Subtype.range_coe]; exact subset_compl_singleton_iff.2 one)
  let s : PointedCone ℝ (C_c(U, ℝ) × ℝ) :=
    { carrier := {p | ∃ g ∈ 𝒜, ∃ h ∈ 𝒜, (∀ x : U, h x ≤ p.1 x + g x) ∧ ℓ g ≤ ℓ h + p.2}
      zero_mem' := ⟨0, d.zero, 0, d.zero, by simp⟩
      add_mem' := fun ⟨g, mg, h, mh, l, r⟩ ⟨g', mg', h', mh', l', r'⟩ => ⟨_, d.add mg mg', _, d.add mh mh',
        fun x => by simp; linarith [l x, l' x], by rw [add _ mg _ mg', add _ mh _ mh']; simp; linarith⟩
      smul_mem' := fun c p ⟨g, mg, h, mh, l, r⟩ => ⟨_, d.smul c.2 mg, _, d.smul c.2 mh,
        fun x => (mul_le_mul_of_nonneg_left (l x) c.2).trans (mul_add ..).le, by
          rw [smul _ c.2 _ mg, smul _ c.2 _ mh]; exact (mul_le_mul_of_nonneg_left r c.2).trans (mul_add ..).le⟩ }
  obtain ⟨L, ext, pos⟩ := riesz_extension s ((LinearMap.snd ℝ C_c(U, ℝ) ℝ).toPMap (LinearMap.ker (.fst ℝ C_c(U, ℝ) ℝ)))
    (by
      rintro ⟨⟨f, t⟩, (rfl : f = 0)⟩ ⟨g, mg, h, mh, l, r⟩
      have := mono mh mg fun x => by
        by_cases e : x = 1
        · rw [e, image_eq_zero_of_notMem_tsupport (d.isOff mh).one_notMem]; exact (d.isOff mg).nonneg 1
        · simpa using l ⟨x, e⟩
      change 0 ≤ t
      change _ ≤ _ + t at r
      linarith)
    (by
      rintro ⟨f, t⟩
      obtain ⟨B, le⟩ := (map_continuous f).bounded_above_of_compact_support f.hasCompactSupport
      obtain ⟨g, mg, ge⟩ := d.exists_one_le (f.hasCompactSupport.image continuous_subtype_val) fun ⟨x, _, e⟩ => x.2 e
      refine ⟨⟨(0, ℓ (|B| • g) - t), rfl⟩, _, d.smul (abs_nonneg B) mg, 0, d.zero, fun x => ?_, by simp [zero]⟩
      change 0 ≤ 0 + f x + |B| * g x
      by_cases m : x ∈ tsupport f
      · nlinarith [ge x ⟨x, m, rfl⟩, abs_nonneg B, le_abs_self B, (abs_le.1 (le x)).1]
      · have : 0 ≤ g x := (d.isOff mg).nonneg x
        rw [image_eq_zero_of_notMem_tsupport m]; positivity)
  let L₀ : C_c(U, ℝ) →ₚ[ℝ] ℝ := .mk₀ (L ∘ₗ .inl ℝ _ ℝ) fun f h =>
    pos _ ⟨0, d.zero, 0, d.zero, fun x => by simpa using h x, by simp⟩
  have emb : MeasurableEmbedding (Subtype.val : U → Pt K) := .subtype_coe isOpen_compl_singleton.measurableSet
  refine ⟨(RealRMK.rieszMeasure L₀).map Subtype.val, ⟨?_, fun hC one => ?_⟩, fun f m => ?_⟩
  · rw [emb.map_apply]; exact measure_mono_null (fun x e => x.2 e) measure_empty
  · rw [emb.map_apply]; exact (compact hC one).measure_lt_top
  have off := d.isOff m
  let F : C_c(U, ℝ) := ⟨⟨fun x => f x, off.continuous.comp continuous_subtype_val⟩,
    .intro (compact off.hasCompactSupport off.one_notMem) fun _ h => image_eq_zero_of_notMem_tsupport (f := f) h⟩
  rw [emb.integral_map]
  refine (RealRMK.integral_rieszMeasure L₀ F).trans ?_
  have e : L (0, ℓ f) = ℓ f := ext ⟨(0, ℓ f), rfl⟩
  have l := pos ((F, 0) - (0, ℓ f)) ⟨0, d.zero, f, m, fun x => by simp [F], by simp [zero]⟩
  have r := pos ((0, ℓ f) - (F, 0)) ⟨f, m, 0, d.zero, fun x => by simp [F], by simp [zero]⟩
  rw [map_sub] at l r
  change L (F, 0) = _
  linarith

theorem isLocalKernel (r : IsRadon κ) (symm : ∀ f ∈ 𝒜, ∫ φ, reflect f φ ∂κ = ∫ φ, f φ ∂κ)
    (triangle : ∀ (n : ℕ) {E} {f D : ℕ → Pt K → ℝ}, E ∈ 𝒜 → (∀ i, f i ∈ 𝒜) → (∀ i, D i ∈ 𝒜) →
      Antitone f → Monotone D → f (n + 1) = 0 → D 0 = 0 → (∀ i, Swallows E (f i) (D i)) →
      ∃ i ≤ n, ∫ φ, D i φ ∂κ + ∫ φ, f (i + 1) φ ∂κ ≤ ∫ φ, E φ ∂κ) : IsLocalKernel κ := by
  refine ⟨r.1, r.2, fun {f} hf => ?_, fun n E f D hE hf hD anti mono last first sw => ?_⟩
  · obtain ⟨a, h, -⟩ := d.exists_approaches hf
    have k : Approaches {f | IsOff f} (fun n => reflect (a n)) (reflect f) :=
      ⟨fun n => isOff_reflect (d.isOff (h.mem n)), fun n x => mul_le_mul_of_nonneg_left (h.le n _) (by positivity),
        fun x => (h.tendsto _).const_mul _⟩
    exact tendsto_nhds_unique ((k.integral id (isOff_reflect hf) r).congr fun n => symm _ (h.mem n)) (h.integral d.isOff hf r)
  choose a ha _ using fun i : ℕ => d.exists_approaches (isOff_sub (hD (i + 1)) (hD i) (mono i.le_succ))
  choose b hb _ using fun i : ℕ => d.exists_approaches (isOff_sub (hf i) (hf (i + 1)) (anti i.le_succ))
  obtain ⟨e, he, near⟩ := d.exists_approaches hE
  obtain ⟨g, mg, ge⟩ := d.exists_one_le hE.hasCompactSupport hE.one_notMem
  have A i : Approaches 𝒜 (fun m => ∑ j ∈ .range i, a j m) (D i) := by
    simpa only [Finset.sum_range_sub, first, sub_zero] using d.approaches_sum ha (.range i)
  have B i : Approaches 𝒜 (fun m => ∑ j ∈ .Ico i (n + 1), b j m) (f i) := by
    convert d.approaches_sum hb (.Ico i (n + 1))
    rcases le_total i (n + 1) with h | h
    · rw [Finset.sum_Ico_eq_sub _ h, Finset.sum_range_sub', Finset.sum_range_sub', last]; abel
    · rw [Finset.Ico_eq_empty_of_le h]; exact le_antisymm ((anti h).trans last.le) (hf i).nonneg
  have lim : Tendsto (fun m : ℕ => ∫ x, (e m + (1 / (m + 1) : ℝ) • g) x ∂κ) atTop (𝓝 (∫ x, E x ∂κ)) := by
    have := (he.integral d.isOff hE r).add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (∫ x, g x ∂κ))
    rw [zero_mul, add_zero] at this
    refine this.congr fun m => ?_
    rw [integral_add' (r.integrable (d.isOff (he.mem m))) ((r.integrable (d.isOff mg)).smul _), ← integral_const_mul]; rfl
  by_contra! lt
  obtain ⟨m, hm⟩ := ((finite_Iic n).eventually_all.2 fun i hi =>
    lim.eventually_lt (((A i).integral d.isOff (hD i) r).add ((B (i + 1)).integral d.isOff (hf _) r)) (lt i hi)).exists
  have mem := d.add (he.mem m) (d.smul (c := 1 / (m + 1)) (by positivity) mg)
  have above x : E x ≤ (e m + (1 / (m + 1) : ℝ) • g) x := by
    by_cases h : x ∈ tsupport E
    · exact (near m x).trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (ge x h)))
    · rw [image_eq_zero_of_notMem_tsupport h]; exact (d.isOff mem).nonneg x
  obtain ⟨i, hi, le⟩ := triangle n mem (fun i => (B i).mem m) (fun i => (A i).mem m)
    (fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left h) fun j _ _ => (d.isOff ((hb j).mem m)).nonneg)
    (fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j _ _ => (d.isOff ((ha j).mem m)).nonneg)
    (by simp) (by simp) fun i φ hφ x hx =>
      ((add_le_add ((A i).le m x) (div_le_div_of_nonneg_right ((B i).le m φ) x.frequency_pos₂.le)).trans_lt
        (sw i φ (tsupport_mono (d.isOff ((B i).mem m)).nonneg ((B i).le m) hφ) x
          (tsupport_mono (d.isOff ((A i).mem m)).nonneg ((A i).le m) hx))).trans_le (above _)
  exact (hm i hi).not_ge le

variable {X : Type} [MeasurableSpace X] {κ : X → Measure (Pt K)}

theorem measurable_integral (r : ∀ v, IsRadon (κ v)) (m : ∀ f ∈ 𝒜, Measurable fun v => ∫ x, f x ∂κ v) (hf : IsOff f) :
    Measurable fun v => ∫ x, f x ∂κ v :=
  have ⟨_, h, _⟩ := d.exists_approaches hf
  measurable_of_tendsto_metrizable (fun n => m _ (h.mem n)) (tendsto_pi_nhds.2 fun v => h.integral d.isOff hf (r v))

theorem measurable (r : ∀ v, IsRadon (κ v)) (m : ∀ f ∈ 𝒜, Measurable fun v => ∫ x, f x ∂κ v) : Measurable κ := by
  have compact {C : Set (Pt K)} (hC : IsCompact C) (one : 1 ∉ C) : Measurable fun v => κ v C := by
    obtain ⟨f, off, e⟩ := exists_isOff hC one
    let a (n : ℕ) x := f x * (hC.isClosed.apprSeq n x : ℝ)
    have le n : a n ≤ f := fun x => mul_le_of_le_one_right (off.nonneg x) (HasOuterApproxClosed.apprSeq_apply_le_one _ n x)
    have ha n : IsOff (a n) := isOff_of_le off (off.continuous.mul (by fun_prop))
      (fun x => mul_nonneg (off.nonneg x) (by positivity)) (le n)
    have : Measurable fun v => ∫ x, C.indicator (1 : Pt K → ℝ) x ∂κ v :=
      measurable_of_tendsto_metrizable (fun n => d.measurable_integral r m (ha n)) <| tendsto_pi_nhds.2 fun v =>
        tendsto_integral_of_dominated_convergence f (fun n => (ha n).continuous.aestronglyMeasurable) ((r v).integrable off)
          (fun n => .of_forall fun x => (abs_of_nonneg ((ha n).nonneg x)).trans_le (le n x)) <| .of_forall fun x => by
            convert (NNReal.tendsto_coe.2 (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hC.isClosed) x)).const_mul (f x) using 2
            by_cases h : x ∈ C
            · simp [h, e h]
            · simp [h]
    convert this.ennreal_ofReal using 2 with v
    rw [integral_indicator_one hC.measurableSet, ofReal_measureReal ((r v).finite hC one).ne]
  have each n : Measurable fun v => (κ v).restrict (shell K n) := by
    have fin v : IsFiniteMeasure ((κ v).restrict (shell K n)) :=
      isFiniteMeasure_restrict.2 ((r v).finite (isCompact_shell n) (one_notMem_shell n)).ne
    have closed s (h : IsClosed s) : Measurable fun v => (κ v).restrict (shell K n) s := by
      simpa only [Measure.restrict_apply h.measurableSet] using
        compact ((isCompact_shell n).inter_left h) fun k => one_notMem_shell n k.2
    exact .measure_of_isPiSystem (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
      closed (closed _ isClosed_univ)
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  convert Measurable.iSup fun n => (Measure.measurable_coe hs).comp (each n) using 2 with v
  simp only [Function.comp_apply]
  rw [← Measure.restrict_iUnion_apply_eq_iSup monotone_shell.directed_le hs, Measure.restrict_eq_self_of_ae_mem]
  filter_upwards [compl_mem_ae_iff.2 (r v).measure_one] with x h
  exact mem_iUnion.2 ((exists_subset_shell isCompact_singleton (Ne.symm h)).imp fun _ k => k rfl)

theorem exists_ge (hf : IsOff f) : ∃ g ∈ 𝒜, f ≤ g := by
  obtain ⟨g, mg, ge⟩ := d.exists_one_le hf.hasCompactSupport hf.one_notMem
  obtain ⟨e, me, -, near⟩ := d.dense hf one_pos
  refine ⟨_, d.add me mg, fun x => ?_⟩
  by_cases h : x ∈ tsupport f
  · exact (near x).trans (add_le_add le_rfl (ge x h))
  · rw [image_eq_zero_of_notMem_tsupport h]; exact (d.isOff (d.add me mg)).nonneg x

theorem exists_seq : ∃ g : ℕ → Pt K → ℝ, (∀ n, g n ∈ 𝒜) ∧ ∀ f, IsOff f → ∃ n, ∃ c ≥ (0 : ℝ), f ≤ c • g n := by
  choose g m ge using fun n => d.exists_one_le (isCompact_shell n) (one_notMem_shell n)
  refine ⟨g, m, fun f hf => ?_⟩
  obtain ⟨n, sub⟩ := exists_subset_shell hf.hasCompactSupport hf.one_notMem
  obtain ⟨B, le⟩ := hf.continuous.bounded_above_of_compact_support hf.hasCompactSupport
  have pos := (norm_nonneg _).trans (le 1)
  refine ⟨n, B, pos, fun x => ?_⟩
  by_cases h : x ∈ tsupport f
  · exact (abs_le.1 (le x)).2.trans (le_mul_of_one_le_right pos (ge n x (sub h)))
  · rw [image_eq_zero_of_notMem_tsupport h]; exact (d.isOff (d.smul pos (m n))).nonneg x

end IsDense

end FontaineMazurTheory.Local.Riesz
