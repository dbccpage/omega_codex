import Gln.Reciprocity.FontaineMazur.Local.Towers.Lifting
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.PlacesByFrobenius
import Gln.Reciprocity.FontaineMazur.Cover.FrobeniusElements

noncomputable section

open MeasureTheory Set Filter Topology FontaineMazurTheory.Monodromy

namespace FontaineMazurTheory.Local

variable {Λ Λ' : DepthSpace} {P : PrimeDepths Λ} {p : ℕ} {X K H : Type} [Group K] [CompactGroup K] [Group H] [SheetGroup H]

def LiesOver (F : Frobenius P K) (π : K → H) {law : Cover.FrobeniusLaw H} (W : Cover.Places P law) : Prop :=
  ∀ p, law.Good p → ∀ C, MeasurableSet C → W.above p C = F.above p (π ⁻¹' C)

def pushFrobenius (F : Frobenius P K) (φ : DepthHom Λ Λ') : Frobenius (P.map φ) K :=
  ⟨F.law, F.law_univ, fun p => (F.chart p).map φ, fun p => congrArg φ (F.chart_one p)⟩

theorem LiesOver.map {F : Frobenius P K} {π : K → H} {law} {W : Cover.Places P law} (h : LiesOver F π W) (φ : DepthHom Λ Λ') :
    LiesOver (pushFrobenius F φ) π (W.map φ) := fun p good C m => congrArg φ (h p good C m)

namespace Lifting

section

variable [MeasurableSpace X] {μ : Measure X} (c c' : Chart Λ μ) {f : X → ℝ}

def restrictChart {A : Set X} (hA : MeasurableSet A) : Chart Λ (μ.restrict A) where
  toFun f := c (A.indicator f)
  map_add hf hg := by rw [indicator_add', c.map_add (IntegrableOn.integrable_indicator hf hA) (IntegrableOn.integrable_indicator hg hA)]
  map_smul a f hf := by rw [← c.map_smul a (IntegrableOn.integrable_indicator hf hA)]; exact congrArg c (indicator_const_smul A a f)
  map_inf hf hg := by
    rw [← c.map_inf (IntegrableOn.integrable_indicator hf hA) (IntegrableOn.integrable_indicator hg hA)]
    exact congrArg c (funext fun x => by by_cases h : x ∈ A <;> simp [h])
  size_eq hf := c.size_indicator hf hA

theorem chart_eq_of_indicator (h : ∀ A, MeasurableSet A → c (A.indicator 1) = c' (A.indicator 1)) (hf : Integrable f μ) : c f = c' f := by
  have iso (c : Chart Λ μ) : Isometry fun F : Lp ℝ 1 μ => c F := .of_dist_eq fun F G => by
    rw [dist_eq_norm, c.norm_sub_eq (L1.integrable_coeFn F) (L1.integrable_coeFn G), L1.dist_eq_integral_dist]; rfl
  refine Integrable.induction (fun f => c f = c' f) (fun a A m fin => ?_) (fun f g _ hf hg a b => ?_)
    (isClosed_eq (iso c).continuous (iso c').continuous) (fun f g e hf a => ?_) hf
  · rw [c.indicator_const m fin.ne, c'.indicator_const m fin.ne, h A m]
  · rw [c.map_add hf hg, c'.map_add hf hg, a, b]
  · rwa [← c.congr_ae hf e, ← c'.congr_ae hf e]

theorem chart_eq_of_continuous [MetricSpace X] [BorelSpace X] [IsFiniteMeasure μ] (h : ∀ f, Continuous f → c f = c' f)
    (hf : Integrable f μ) : c f = c' f := eq_of_forall_dist_le fun ε pos => by
  obtain ⟨g, le, hg⟩ := hf.exists_boundedContinuous_integral_sub_le (half_pos pos)
  have near (c : Chart Λ μ) : dist (c f) (c g) ≤ ε / 2 := by rw [dist_eq_norm, c.norm_sub_eq hf hg]; exact le
  linarith [near c', h g g.continuous ▸ near c, dist_triangle_right (c f) (c' f) (c' g)]

end

theorem exists_point [TopologicalSpace X] [CompactSpace X] [Nonempty X] (φ : C(X, ℝ) →ₗ[ℝ] ℝ) (one : φ 1 = 1)
    (inf : ∀ f g, φ (f ⊓ g) = min (φ f) (φ g)) : ∃ x, ∀ f, φ f = f x := by
  suffices (⋂ f : C(X, ℝ), {x | φ f = f x}).Nonempty from this.imp fun _ => mem_iInter.1
  refine CompactSpace.iInter_nonempty (fun f => isClosed_eq continuous_const f.continuous) fun s => ?_
  let d (f : C(X, ℝ)) := -((f - φ f • 1) ⊓ (φ f • 1 - f))
  have eq f x : d f x = |φ f - f x| := by simp [d]; grind
  obtain ⟨x, -, least⟩ := isCompact_univ.exists_isMinOn univ_nonempty (∑ f ∈ s, d f).continuous.continuousOn
  have := Monotone.of_map_inf inf (show (∑ f ∈ s, d f) x • (1 : C(X, ℝ)) ≤ ∑ f ∈ s, d f from
    ContinuousMap.le_def.2 fun y => by simpa using least (mem_univ y))
  have zero f : φ (d f) = 0 := by simp [d, inf, one]
  simp only [map_smul, one, map_sum, zero, smul_eq_mul, mul_one, Finset.sum_const_zero, ContinuousMap.sum_apply, eq] at this
  exact ⟨x, mem_iInter₂.2 fun f m => sub_eq_zero.1 <| abs_nonpos_iff.1 <|
    (Finset.single_le_sum (f := fun f : C(X, ℝ) => |φ f - f x|) (fun _ _ => abs_nonneg _) m).trans this⟩

variable (L : Lifting P)

theorem measurableSet_prime (p : ℕ) : MeasurableSet {v | L.prime v = p} := L.measurable_prime (.singleton p)

theorem isFiniteMeasure (hp : p.Prime) : IsFiniteMeasure (volume.restrict {v | L.prime v = p}) :=
  isFiniteMeasure_restrict.2 (by simp [L.volume_prime hp])

abbrev chartAt (p : ℕ) := restrictChart L.chart (L.measurableSet_prime p)

theorem exists_map [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (c : Chart Λ μ) (hp : p.Prime) (one : c 1 = P p) :
    ∃ s, MeasurePreserving s (volume.restrict {v | L.prime v = p}) μ ∧ ∀ f, Integrable f μ → c f = L.chartAt p (f ∘ s) := by
  have := L.isFiniteMeasure hp
  have int (f : C(X, ℝ)) : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let C : C(X, ℝ) →ₗ[ℝ] Λ := ⟨⟨fun f => c f, fun f g => c.map_add (int f) (int g)⟩, fun a f => c.map_smul a (int f)⟩
  have inf f g : C (f ⊓ g) = C f ⊓ C g := c.map_inf (int f) (int g)
  change C 1 = _ at one
  have le f : C f ≤ ‖f‖ • P p := by
    rw [← one, ← map_smul]
    exact Monotone.of_map_inf inf (ContinuousMap.le_def.2 fun x => by simpa using f.apply_le_norm x)
  have mul (a : ℝ) := L.dom.smul_mem a (L.prime_mem p)
  have mem f : C f ∈ L.dom := (L.dom.sub_mem_iff_right (mul ‖f‖)).1 <|
    L.mem_of_le (add_mem (mul ‖f‖) (mul ‖f‖)) (sub_nonneg.2 (le f)) (by simpa [sub_eq_add_neg] using le (-f))
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have ex v : ∃ x, ∀ f : C(X, ℝ), f x = if L.prime v = p then L.ev (C f) v else f x₀ := by
    by_cases e : L.prime v = p
    · exact (exists_point (LinearMap.proj v ∘ₗ L.ev ∘ₗ C) (by simp [one, L.ev_prime hp, e])
        fun f g => by simp [inf, L.ev_inf (mem f) (mem g)]).imp fun x h f => (h f).symm.trans (if_pos e).symm
    · exact ⟨x₀, by simp [e]⟩
  choose s hs using ex
  have meas : Measurable s := measurable_of_isClosed' fun A closed ne _ => by
    have : Measurable fun v => (⟨_, Metric.continuous_infDist_pt A⟩ : C(X, ℝ)) (s v) := by
      simp only [hs]; exact .ite (L.measurableSet_prime p) (L.measurable _) measurable_const
    convert this (.singleton 0)
    exact Set.ext fun v => closed.mem_iff_infDist_zero ne
  have key (f : C(X, ℝ)) : c f = L.chartAt p (f ∘ s) := (L.chart_ev (mem f)).symm.trans <| congrArg _ <| funext fun v => by
    by_cases e : L.prime v = p
    · simp [e, hs]
    have neg f : L.ev (C f) v ≤ 0 := by simpa [L.ev_prime hp, e] using L.ev_mono (mem f) (mul _) (le f) v
    simpa [e] using (neg f).antisymm (by simpa using neg (-f))
  have pres : MeasurePreserving s (volume.restrict {v | L.prime v = p}) μ :=
    ⟨meas, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => by
      rw [integral_map meas.aemeasurable f.continuous.aestronglyMeasurable, ← c.size_eq (f.integrable _)]
      exact ((congrArg size (key f.1)).trans ((L.chartAt p).size_eq ((f.integrable _).comp_measurable meas))).symm⟩
  exact ⟨s, pres, fun f => chart_eq_of_continuous c ((L.chartAt p).comp pres) fun f h => key ⟨f, h⟩⟩

structure Gives (s : L.Place → K) (F : Frobenius P K) : Prop where
  measurable : Measurable s
  above_eq : ∀ {p : ℕ}, p.Prime → ∀ {C}, MeasurableSet C → F.above p C = L.chartAt p ((s ⁻¹' C).indicator 1)

theorem ae_weighted (F : Frobenius P K) (hp : p.Prime) : ae ((Real.log p).toNNReal • F.law p) = ae (F.law p) :=
  Measure.ae_smul_measure_eq (Real.toNNReal_pos.2 (Real.log_pos (mod_cast hp.one_lt))).ne' _

theorem exists_gives (F : Frobenius P K) {A : ℕ → K → Prop} (h : ∀ p, p.Prime → ∀ᵐ k ∂F.law p, A p k) :
    ∃ s, L.Gives s F ∧ ∀ v, (L.prime v).Prime → A (L.prime v) (s v) := by
  classical
  have ex (p : ℕ) : ∃ s : L.Place → K, Measurable s ∧ (p.Prime → (∀ v, A p (s v)) ∧
      ∀ C, MeasurableSet C → F.above p C = L.chartAt p ((s ⁻¹' C).indicator 1)) := by
    by_cases hp : p.Prime
    swap; · exact ⟨1, measurable_const, (hp · |>.elim)⟩
    have : IsProbabilityMeasure (F.law p) := ⟨by simp [F.law_univ, hp]⟩
    obtain ⟨s, pres, eq⟩ := L.exists_map (F.chart p) hp (F.chart_one p)
    obtain ⟨B, full, m, sub⟩ := (h p hp).exists_measurable_mem
    obtain ⟨k₀, h₀⟩ := (h p hp).exists
    refine ⟨fun v => if s v ∈ B then s v else k₀, .ite (pres.1 m) pres.1 measurable_const, fun _ => ⟨fun v => by grind, fun C hC => ?_⟩⟩
    have int : Integrable (C.indicator (1 : K → ℝ)) ((Real.log p).toNNReal • F.law p) := (integrable_const _).indicator hC
    refine (eq _ int).trans (Chart.congr_ae _ (pres.integrable_comp_of_integrable int) ?_)
    filter_upwards [pres.quasiMeasurePreserving.ae (p := (· ∈ B)) (by rw [ae_weighted F hp]; exact full)] with v e
    simp [indicator_apply, e]
  choose s meas hs using ex
  refine ⟨fun v => s (L.prime v) v, ⟨(measurable_from_prod_countable_left (f := fun z : L.Place × ℕ => s z.2 z.1) meas).comp
    (measurable_id.prodMk L.measurable_prime), fun {p} hp C m => ?_⟩, fun v hp => (hs _ hp).1 v⟩
  exact ((hs p hp).2 C m).trans (congrArg L.chart (indicator_congr fun v (e : _ = _) => by subst e; rfl))

theorem exists_frobenius {s : L.Place → K} (hs : Measurable s) : ∃ F, L.Gives s F := by
  have ex (p : ℕ) : ∃ (μ : Measure K) (c : Chart Λ ((Real.log p).toNNReal • μ)), μ univ = (if p.Prime then 1 else 0) ∧
      c 1 = P p ∧ (p.Prime → ∀ f, c f = L.chartAt p (f ∘ s)) := by
    by_cases hp : p.Prime
    · have ne := (Real.toNNReal_pos.2 (Real.log_pos (Nat.one_lt_cast.2 hp.one_lt))).ne'
      refine ⟨(Real.log p).toNNReal⁻¹ • (volume.restrict {v | L.prime v = p}).map s,
        (L.chartAt p).comp ⟨hs, (smul_inv_smul₀ ne _).symm⟩, ?_, ?_, fun _ _ => rfl⟩
      · rw [Measure.smul_apply, Measure.map_apply hs .univ, preimage_univ, Measure.restrict_apply_univ, L.volume_prime hp, if_pos hp]
        exact congrArg ENNReal.ofNNReal (inv_mul_cancel₀ ne)
      · rw [← L.chart_ev (L.prime_mem p), L.ev_prime hp]; rfl
    · exact ⟨0, ⟨0, by simp, by simp, by simp, by simp⟩, by simp [hp], (P.eq_zero hp).symm, (hp · |>.elim)⟩
  choose μ c univ one eq using ex
  exact ⟨⟨μ, univ, c, one⟩, hs, fun hp _ _ => eq _ hp _⟩

variable {L}

theorem measurePreserving_of_chart [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] (c : Chart Λ μ) (hp : p.Prime)
    {s : L.Place → X} (hs : Measurable s) (h : ∀ C, MeasurableSet C → c (C.indicator 1) = L.chartAt p ((s ⁻¹' C).indicator 1)) :
    MeasurePreserving s (volume.restrict {v | L.prime v = p}) μ := by
  have := L.isFiniteMeasure hp
  refine ⟨hs, Measure.ext fun C m => (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_⟩
  rw [map_measureReal_apply hs m, ← integral_indicator_one m, ← integral_indicator_one (hs m),
    ← c.size_eq (f := C.indicator 1) ((integrable_const _).indicator m), h C m]
  exact (Chart.size_eq _ ((integrable_const _).indicator (hs m))).symm

variable {s : L.Place → K} {F : Frobenius P K} (h : L.Gives s F)
include h

theorem Gives.ae_iff (hp : p.Prime) {C : Set K} (m : MeasurableSet C) :
    (∀ᵐ k ∂F.law p, k ∈ C) ↔ ∀ᵐ v ∂volume.restrict {v | L.prime v = p}, s v ∈ C := by
  rw [← ae_weighted F hp, ← (measurePreserving_of_chart (F.chart p) hp h.1 fun _ => h.2 hp).map_eq]
  exact ae_map_iff h.1.aemeasurable m

theorem Gives.chart_eq {π : K → H} (hπ : Measurable π) {law} {W : Cover.Places P law} (k : LiesOver F π W) (good : law.Good p)
    {f} (hf : Integrable f (law.weighted p)) : W.chart p f = L.chart ({v | L.prime v = p}.indicator fun v => f (π (s v))) :=
  have e C m := (k p good C m).trans (h.2 good.1 (hπ m))
  chart_eq_of_indicator _ ((L.chartAt p).comp (measurePreserving_of_chart (W.chart p) good.1 (hπ.comp h.1) e)) e hf

end Lifting

end FontaineMazurTheory.Local
