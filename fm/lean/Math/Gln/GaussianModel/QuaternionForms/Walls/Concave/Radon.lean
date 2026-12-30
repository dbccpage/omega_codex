import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Main

noncomputable section
namespace QuaternionForms.Walls.Concave
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal CompactlySupported

set_option linter.unusedSectionVars false

variable {X : Type} [TopologicalSpace X] {U V K S : Set X} {φ χ f : X → ℝ}

structure IsCompactlySupportedIn (V : Set X) (φ : X → ℝ) : Prop where
  cont : Continuous φ
  compact : HasCompactSupport φ
  sub : tsupport φ ⊆ V

theorem IsCompactlySupportedIn.mono (c : IsCompactlySupportedIn U φ) (s : U ⊆ V) : IsCompactlySupportedIn V φ := ⟨c.1, c.2, c.3.trans s⟩
theorem IsCompactlySupportedIn.zero (c : IsCompactlySupportedIn V φ) {x} (n : x ∉ V) : φ x = 0 := image_eq_zero_of_notMem_tsupport fun m => n (c.3 m)

theorem IsCompactlySupportedIn.mul (c : IsCompactlySupportedIn V φ) (k : ∀ x ∈ V, ContinuousAt f x) : IsCompactlySupportedIn V (φ * f) :=
  have s : tsupport (φ * f) ⊆ V := tsupport_mul_subset_left.trans c.3
  ⟨continuous_of_tsupport fun x m => c.1.continuousAt.mul (k x (s m)), c.2.mul_right, s⟩

variable [T2Space X] [LocallyCompactSpace X]

theorem exists_cutoff (k : IsCompact K) (o : IsOpen V) (s : K ⊆ V) : ∃ χ, IsCompactlySupportedIn V χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨χ, a, b, c, d⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k o s
  exact ⟨χ, ⟨χ.2, b, c⟩, d, a⟩

variable [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} {m m' : ℕ → Measure X}

theorem restrict_eq_of_compact [μ.InnerRegular] [ν.InnerRegular] (s : MeasurableSet S) (e : ∀ K ⊆ S, IsCompact K → μ K = ν K) :
    μ.restrict S = ν.restrict S := by
  ext A a
  rw [μ.restrict_apply a, ν.restrict_apply a, (a.inter s).measure_eq_iSup_isCompact μ, (a.inter s).measure_eq_iSup_isCompact ν]
  exact iSup_congr fun K => iSup_congr fun h => iSup_congr (e K (h.trans inter_subset_right))

theorem restrict_eq_of_local (a : μ.InnerRegular) (b : ν.InnerRegular) (s : MeasurableSet S)
    (e : ∀ x ∈ S, ∃ V ∈ 𝓝 x, μ.restrict V = ν.restrict V) : μ.restrict S = ν.restrict S := by
  refine restrict_eq_of_compact s fun K l k => ?_
  suffices μ.restrict K = ν.restrict K by simpa using congr($this univ)
  refine k.induction_on (p := fun A => μ.restrict A = ν.restrict A) (by simp) (fun _ _ => Measure.restrict_congr_mono)
    (fun _ _ p q => Measure.restrict_union_congr.2 ⟨p, q⟩) fun x m => ?_
  obtain ⟨V, v, h⟩ := e x (l m)
  exact ⟨V, mem_nhdsWithin_of_mem_nhds v, h⟩

theorem inner_restrict (a : μ.InnerRegular) (s : MeasurableSet S) : (μ.restrict S).InnerRegular := by
  refine ⟨fun A m r l => ?_⟩
  rw [μ.restrict_apply m] at l
  obtain ⟨K, p, k, l⟩ := (m.inter s).exists_lt_isCompact l
  exact ⟨K, p.trans inter_subset_left, k, by rwa [μ.restrict_eq_self (p.trans inter_subset_right)]⟩

theorem IsCompactlySupportedIn.integral_congr (c : IsCompactlySupportedIn V φ) (e : μ.restrict V = ν.restrict V) : ∫ x, φ x ∂μ = ∫ x, φ x ∂ν := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun _ => c.zero, e, setIntegral_eq_integral_of_forall_compl_eq_zero fun _ => c.zero]

theorem IsCompactlySupportedIn.integrable (c : IsCompactlySupportedIn V φ) [IsFiniteMeasure μ] : Integrable φ μ := c.1.integrable_of_hasCompactSupport c.2

theorem real_le_integral [IsFiniteMeasure μ] (i : Integrable φ μ) (p : ∀ x, 0 ≤ φ x) (l : ∀ x ∈ K, 1 ≤ φ x) : μ.real K ≤ ∫ x, φ x ∂μ :=
  ENNReal.toReal_le_of_le_ofReal (integral_nonneg p) (i.measure_le_integral (.of_forall p) l)

structure Radon (V : Set X) (ν : Measure X) : Prop where
  inner : ν.InnerRegular
  finite {K : Set X} : IsCompact K → K ⊆ V → ν K < ⊤

theorem Radon.integrableOn (r : Radon V ν) (k : IsCompact K) (s : K ⊆ V) (c : ContinuousOn f K) : IntegrableOn f K ν :=
  c.integrableOn_of_subset_isCompact k k.measurableSet subset_rfl (r.finite k s).ne

theorem Radon.integrable (r : Radon V ν) (c : IsCompactlySupportedIn V φ) : Integrable φ ν :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport φ)).1 (r.integrableOn c.2 c.3 c.1.continuousOn)

theorem Radon.le (a : Radon V μ) (e : ∀ φ, IsCompactlySupportedIn V φ → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) (o : IsOpen U) (s : U ⊆ V) : μ U ≤ ν U := by
  have := a.1
  rw [o.measurableSet.measure_eq_iSup_isCompact μ]
  refine iSup₂_le fun K l => iSup_le fun k => ?_
  obtain ⟨χ, c, i, h⟩ := exists_cutoff k o l
  refine ((a.integrable (c.mono s)).measure_le_integral (.of_forall fun x => (i x).1) fun x m => (h x m).ge).trans ?_
  rw [e _ (c.mono s)]
  exact integral_le_measure (fun x _ => (i x).2) fun x n => (c.zero n).le

theorem Radon.ext (a : Radon V μ) (b : Radon V ν) (o : IsOpen V) (e : ∀ φ, IsCompactlySupportedIn V φ → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) :
    μ.restrict V = ν.restrict V := by
  have := a.1
  have := b.1
  have h {U} (o : IsOpen U) (s : U ⊆ V) : μ U = ν U := (a.le e o s).antisymm (b.le (fun φ c => (e φ c).symm) o s)
  refine restrict_eq_of_compact o.measurableSet fun K s k => ?_
  obtain ⟨L, l, p, q⟩ := exists_compact_between k o s
  have d : interior L \ K ⊆ L := fun x m => interior_subset m.1
  have := h isOpen_interior (interior_subset.trans q)
  rw [← measure_inter_add_sdiff _ k.measurableSet, ← measure_inter_add_sdiff (interior L) k.measurableSet, inter_eq_right.2 p,
    h (isOpen_interior.sdiff k.isClosed) (d.trans q)] at this
  exact (ENNReal.add_left_inj ((measure_mono d).trans_lt (b.finite l q)).ne).1 this

theorem exists_glue {α : Type} {W : α → Set X} {ν : α → Measure X} (o : ∀ a, MeasurableSet (W a)) (r : ∀ a, (ν a).InnerRegular)
    (e : ∀ a b, (ν a).restrict (W a ∩ W b) = (ν b).restrict (W a ∩ W b)) :
    ∃ μ : Measure X, μ.InnerRegular ∧ ∀ a, μ.restrict (W a) = (ν a).restrict (W a) := by
  obtain ⟨ρ, h⟩ : ∃ ρ : Measure X, ∀ a, ρ.restrict (W a) = (ν a).restrict (W a) := by
    refine ⟨⨆ b, (ν b).restrict (W b), fun a => le_antisymm ?_ ?_⟩
    · have : ⨆ b, (ν b).restrict (W b) ≤ ν a + (⊤ : Measure X).restrict (W a)ᶜ := iSup_le fun b => by
        rw [← Measure.restrict_add_restrict_compl (μ := (ν b).restrict (W b)) (o a), Measure.restrict_restrict (o a), ← e]
        exact add_le_add Measure.restrict_le_self (Measure.restrict_mono le_rfl le_top)
      simpa [Measure.restrict_restrict (o a)] using Measure.restrict_mono (le_refl (W a)) this
    · simpa [Measure.restrict_restrict (o a)] using Measure.restrict_mono (le_refl (W a)) (le_iSup (fun b => (ν b).restrict (W b)) a)
  obtain ⟨μ, k⟩ := Elem.exists_measure_iSup (ν := fun O : {O // MeasurableSet O ∧ (ρ.restrict O).InnerRegular} => ρ.restrict O) <| by
    rintro ⟨A, a, p⟩ ⟨B, b, q⟩
    refine ⟨⟨A ∪ B, a.union b, ?_⟩, Measure.restrict_mono subset_union_left le_rfl, Measure.restrict_mono subset_union_right le_rfl⟩
    have := inner_restrict q a.compl
    rw [show A ∪ B = A ∪ Aᶜ ∩ B by grind, Measure.restrict_union (by grind) (a.compl.inter b), ← Measure.restrict_restrict a.compl]
    infer_instance
  refine ⟨μ, ⟨fun A m r l => ?_⟩, fun a => ?_⟩
  · obtain ⟨O, l⟩ := lt_iSup_iff.1 (k A m ▸ l)
    obtain ⟨K, s, c, l⟩ := O.2.2.1 m r l
    exact ⟨K, s, c, k K c.measurableSet ▸ lt_iSup_iff.2 ⟨O, l⟩⟩
  · ext A m
    rw [← h, μ.restrict_apply m, ρ.restrict_apply m, k _ (m.inter (o a))]
    exact (iSup_le fun O => Measure.restrict_le_self _).antisymm <|
      le_iSup_of_le ⟨W a, o a, h a ▸ inner_restrict (r a) (o a)⟩ (ρ.restrict_eq_self inter_subset_right).ge

structure Conv (V : Set X) (m : ℕ → Measure X) (ν : Measure X) : Prop extends Radon V ν where
  isFinite (n) : IsFiniteMeasure (m n)
  tendsto {φ : X → ℝ} : IsCompactlySupportedIn V φ → Tendsto (fun n => ∫ x, φ x ∂m n) atTop (𝓝 (∫ x, φ x ∂ν))

theorem conv_const (a : IsFiniteMeasure μ) (r : μ.InnerRegular) : Conv V (fun _ => μ) μ :=
  ⟨⟨r, fun _ _ => measure_lt_top ..⟩, fun _ => a, fun _ => tendsto_const_nhds⟩

namespace Conv

theorem mono (c : Conv V m ν) (s : U ⊆ V) : Conv U m ν :=
  ⟨⟨c.inner, fun k l => c.finite k (l.trans s)⟩, c.isFinite, fun t => c.tendsto (t.mono s)⟩

theorem unique (a : Conv V m μ) (b : Conv V m' ν) (o : IsOpen V) (e : ∀ᶠ n in atTop, (m n).restrict V = (m' n).restrict V) :
    μ.restrict V = ν.restrict V :=
  a.1.ext b.1 o fun _ c => tendsto_nhds_unique ((a.tendsto c).congr' (e.mono fun _ => c.integral_congr)) (b.tendsto c)

theorem add (a : Conv V m μ) (b : Conv V m' ν) : Conv V (fun n => m n + m' n) (μ + ν) := by
  have := a.inner; have := b.inner; have := a.isFinite; have := b.isFinite
  refine ⟨⟨inferInstance, fun k s => ENNReal.add_lt_top.2 ⟨a.finite k s, b.finite k s⟩⟩, inferInstance, fun c => ?_⟩
  rw [integral_add_measure (a.integrable c) (b.integrable c)]
  exact ((a.tendsto c).add (b.tendsto c)).congr fun n => (integral_add_measure c.integrable c.integrable).symm

theorem smul (a : Conv V m μ) (r : ℝ≥0) : Conv V (fun n => r • m n) (r • μ) := by
  have := a.inner; have := a.isFinite
  refine ⟨⟨inferInstance, fun k s => ENNReal.mul_lt_top ENNReal.coe_lt_top (a.finite k s)⟩, inferInstance, fun c => ?_⟩
  simpa only [integral_smul_nnreal_measure] using (a.tendsto c).const_smul r

theorem tendsto_of_near (a : Conv V m μ) (c : IsCompactlySupportedIn V φ) (k : IsCompactlySupportedIn V χ) {F : ℕ → X → ℝ} {δ : ℕ → ℝ} (i : ∀ n, Integrable (F n) (m n))
    (d : Tendsto δ atTop (𝓝 0)) (l : ∀ n x, |F n x - φ x| ≤ δ n * χ x) : Tendsto (fun n => ∫ x, F n x ∂m n) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  have := a.isFinite
  refine (a.tendsto c).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using d.mul (a.tendsto k)))
  rw [dist_comm, dist_eq_norm, ← integral_sub (i n) c.integrable, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (k.integrable.const_mul _) (.of_forall (l n))

end Conv

theorem exists_local [∀ n, IsFiniteMeasure (m n)] (o : IsOpen V) (c : ∀ φ, IsCompactlySupportedIn V φ → CauchySeq fun n => ∫ x, φ x ∂m n) (k : IsCompact K)
    (s : K ⊆ V) : ∃ W ν, K ⊆ W ∧ IsOpen W ∧ W ⊆ V ∧ Conv W m ν := by
  obtain ⟨L, l, p, q⟩ := exists_compact_between k o s
  obtain ⟨χ, t, i, h⟩ := exists_cutoff l o q
  have u (φ : C_c(X, ℝ)) : IsCompactlySupportedIn V fun x => χ x * φ x := t.mul fun _ _ => φ.continuous.continuousAt
  choose T w using fun φ => cauchySeq_tendsto_of_complete (c _ (u φ))
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := {
    toFun := T
    map_add' φ ψ := tendsto_nhds_unique (w _) <| ((w φ).add (w ψ)).congr fun n => by
      simp [mul_add, integral_add (u φ).integrable (u ψ).integrable]
    map_smul' r φ := tendsto_nhds_unique (w _) <| ((w φ).const_mul r).congr fun n => by simp [mul_left_comm _ r, integral_const_mul]
    monotone' φ ψ l := le_of_tendsto_of_tendsto' (w φ) (w ψ) fun n =>
      integral_mono (u φ).integrable (u ψ).integrable fun x => mul_le_mul_of_nonneg_left (l x) (i x).1 }
  have : Fact (RealRMK.rieszMeasure Λ (interior L) < ⊤) := ⟨(measure_mono interior_subset).trans_lt l.measure_lt_top⟩
  refine ⟨_, (RealRMK.rieszMeasure Λ).restrict (interior L), p, isOpen_interior, interior_subset.trans q,
    ⟨inferInstance, fun _ _ => measure_lt_top ..⟩, ‹_›, fun {φ} c => ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun _ => c.zero]
  convert w ⟨⟨φ, c.1⟩, c.2⟩ using 2
  · refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases n : x ∈ interior L
    · simp [h x (interior_subset n)]
    · simp [c.zero n]
  · exact RealRMK.integral_rieszMeasure Λ ⟨⟨φ, c.1⟩, c.2⟩

theorem exists_conv {α : Type} {V : α → Set X} {m : α → ℕ → Measure X} (f : ∀ a n, IsFiniteMeasure (m a n)) (o : ∀ a, IsOpen (V a))
    (c : ∀ a b φ, IsCompactlySupportedIn (V a ∩ V b) φ → Tendsto (fun p : ℕ × ℕ => dist (∫ x, φ x ∂m a p.1) (∫ x, φ x ∂m b p.2)) atTop (𝓝 0)) :
    ∃ μ : Measure X, μ.InnerRegular ∧ ∀ a, Conv (V a) (m a) μ := by
  choose W ν s w l h using fun p : {p : α × Set X // IsCompact p.2 ∧ p.2 ⊆ V p.1} => exists_local (m := m p.1.1) (o _)
    (fun φ t => cauchySeq_iff_tendsto_dist_atTop_0.2 (c _ _ φ (t.mono (by simp)))) p.2.1 p.2.2
  obtain ⟨μ, r, e⟩ := exists_glue (fun p => (w p).measurableSet) (fun p => (h p).inner) fun p q => by
    have a := (h p).mono (inter_subset_left (t := W q))
    have b := (h q).mono (inter_subset_right (s := W p))
    refine a.1.ext b.1 ((w p).inter (w q)) fun φ t => tendsto_nhds_unique ((a.tendsto t).congr_dist ?_) (b.tendsto t)
    exact (c _ _ φ (t.mono (inter_subset_inter (l p) (l q)))).comp tendsto_atTop_diagonal
  refine ⟨μ, r, fun a => ⟨⟨r, fun {K} k t => ?_⟩, f a, fun {φ} t => ?_⟩⟩
  · have := s ⟨(a, K), k, t⟩
    rw [← μ.restrict_eq_self this, e, Measure.restrict_eq_self _ this]
    exact (h _).finite k this
  · have : IsCompactlySupportedIn _ φ := ⟨t.1, t.2, s ⟨(a, tsupport φ), t.2, t.3⟩⟩
    rw [this.integral_congr (e _)]
    exact (h ⟨(a, tsupport φ), t.2, t.3⟩).tendsto this

end QuaternionForms.Walls.Concave
