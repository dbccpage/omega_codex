import Gln.GaussianModel.QuaternionForms.Disc.Potential.ProperFunctions

set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {F D B B' R R' ι : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing B'] [NRing R] [NRing R']
  [HasConst B] [HasConst B'] {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {y : Pt B} {K : Set (Pt B)}
  {s m n : ℝ} {u w : Pt R → ℝ≥0∞}

variable {V : Vars c d Unit} {ψ χ : Pt R → ℝ≥0∞} {N ε : ℝ≥0} {U C : Set (Pt R)}

namespace DiscPotential

variable {T : SeriesSpace F} {μ ν : Measure (Pt R)} {b b' : ℝ≥0}

theorem le_of_compact {X : Set (Pt R)} [μ.InnerRegular] [ν.InnerRegular] (a : ∀ᵐ p ∂μ, p ∈ X) (f : ∀ p ∈ X, ν.FiniteAtFilter (𝓝 p))
    (h : ∀ C U, IsCompact C → IsOpen U → C ⊆ U → C ⊆ X → μ C ≤ ν U) : μ ≤ ν := by
  obtain ⟨Y, y, m, l⟩ := a.exists_measurable_mem
  refine Measure.le_iff.2 fun A k => ?_
  rw [← measure_inter_conull y, (k.inter m).measure_eq_iSup_isCompact]
  refine iSup₂_le fun C s => iSup_le fun c => ?_
  have x : C ⊆ X := fun p i => l p (s i).2
  obtain ⟨W, w, o, t⟩ := c.exists_open_superset_measure_lt_top' fun p i => f p (x i)
  have := Fact.mk t
  refine le_trans ?_ ((Measure.restrict_le_self (s := W) C).trans (measure_mono fun p i => (s i).1))
  rw [C.measure_eq_iInf_isOpen (ν.restrict W)]
  refine le_iInf₂ fun U u => le_iInf fun p => ?_
  rw [Measure.restrict_apply p.measurableSet]
  exact h _ _ c (p.inter o) (subset_inter u w) x

theorem notMem_support {x} (o : U ∈ 𝓝 x) (h : ∀ g : Pt R → ℝ, Continuous g → 0 ≤ g → (∀ p ∉ U, g p = 0) → ∫⁻ p, .ofReal (g p) ∂μ = 0) :
    x ∉ μ.support := by
  obtain ⟨g, g₀, g₁, i⟩ := exists_continuous_zero_one_of_isClosed (isOpen_interior (s := U)).isClosed_compl (isClosed_singleton (x := x))
    (by simpa [mem_interior_iff_mem_nhds] using o)
  have := (lintegral_eq_zero_iff (by fun_prop)).1 (h g g.2 (fun p => (i p).1) fun p m => g₀ fun k => m (interior_subset k))
  refine Measure.notMem_support_iff_exists.2 ⟨{p | 0 < g p}, (isOpen_lt continuous_const g.2).mem_nhds (by simp [g₁ rfl]), ?_⟩
  exact measure_eq_zero_iff_ae_notMem.2 (this.mono fun p e => by simpa using e)

theorem restrict_le (p : 0 < ε) : μ.restrict {x | ε < min (V.t x) 1} ≤ (ε : ℝ≥0∞)⁻¹ • μ.withDensity fun x => min (V.t x) 1 := by
  rw [← withDensity_indicator_one (measurableSet_lt measurable_const (by fun_prop)), ← withDensity_smul _ (by fun_prop)]
  refine withDensity_mono (.of_forall (indicator_le fun x m => ?_))
  simpa using (ENNReal.inv_mul_cancel (by simp [p.ne']) (by simp)).ge.trans (mul_le_mul_right m.out.le (ε : ℝ≥0∞)⁻¹)

theorem finiteAt (h : T.IsRiesz V y u b μ) {x} (m : x ∈ V.space y) : μ.FiniteAtFilter (𝓝 x) := by
  have := h.regular
  obtain ⟨ε, p, q⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min (t_pos m) one_pos)
  refine ⟨_, (isOpen_lt continuous_const ((V.var ()).continuous_depthAt.min continuous_const)).mem_nhds q, ?_⟩
  rw [← Measure.restrict_apply_univ]
  exact (restrict_le (by simpa using p) _).trans_lt (ENNReal.mul_lt_top (by simpa using p) (measure_lt_top _ _))

theorem exists_exhaustion (h : T.IsRiesz V y u b μ) :
    ∃ X : ℕ → Set (Pt R), Monotone X ∧ (∀ᵐ p ∂μ, p ∈ ⋃ k, X k) ∧ ∀ k, (μ.restrict (X k)).Regular := by
  have := h.regular
  obtain ⟨ε, a, p, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  refine ⟨fun k => {x | ε k < min (V.t x) 1}, fun i j l x m => (ENNReal.coe_le_coe.2 (a.antitone l)).trans_lt m,
    h.ae_mem.mono fun x m => mem_iUnion.2 ((ENNReal.tendsto_coe.2 t).eventually_lt_const (lt_min (t_pos m) one_pos)).exists, fun k => ?_⟩
  have := this.smul (x := (ε k : ℝ≥0∞)⁻¹) (by simp [(p k).ne'])
  exact regular_of_le (restrict_le (p k))

theorem innerRegular (h : T.IsRiesz V y u b μ) : μ.InnerRegular := by
  obtain ⟨X, m, a, _⟩ := exists_exhaustion h
  refine ⟨fun A k r l => ?_⟩
  rw [← Measure.restrict_eq_self_of_ae_mem a, Measure.restrict_iUnion_apply_eq_iSup m.directed_le k, lt_iSup_iff] at l
  obtain ⟨j, l⟩ := l
  obtain ⟨C, s, c, l⟩ := k.exists_lt_isCompact l
  exact ⟨C, s, c, l.trans_le (Measure.restrict_le_self _)⟩

theorem sigmaFinite (h : T.IsRiesz V y u b μ) : SigmaFinite μ := by
  obtain ⟨X, m, a, _⟩ := exists_exhaustion h
  refine Measure.sigmaFinite_of_countable ((countable_range X).insert (⋃ k, X k)ᶜ) ?_ (by rw [sUnion_insert, sUnion_range, compl_union_self])
  rintro _ (rfl | ⟨k, rfl⟩)
  · exact (mem_ae_iff.1 a).trans_lt (by simp)
  · simpa using measure_lt_top (μ.restrict (X k)) univ

variable [y.IsAnchored]

theorem isRiesz_of_smooth (p : IsPot (V.space y) u) (a : ∀ᵐ p ∂μ, p ∈ V.space y) (r : (μ.withDensity fun p => min (V.t p) 1).Regular)
    (h : ∀ (N ε : ℝ≥0) g, 0 < N → 0 < ε → Continuous g → IsContinuousPotential (V.space y) g →
      ∫⁻ p, u p ∂pz T V y (smooth V N ε g) = b * N + ∫⁻ p, smooth V N ε g p ∂μ) : T.IsRiesz V y u b μ :=
  ⟨a, r, fun k _ => formula_of_smooth p a h k⟩

theorem exists_ratio {g} (q : 0 < ε) (h : Continuous g) : ∃ f : Pt R → ℝ, Continuous f ∧ 0 ≤ f ∧ (∀ p, V.t p = 0 → ENNReal.ofReal (f p) = N) ∧
    ∀ p, smooth V N ε g p = min (V.t p) 1 * .ofReal (f p) := by
  obtain ⟨δ, p, l, k⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ≥0∞) ≤ 1 ∧ (N : ℝ≥0∞) * δ ≤ ε :=
    let ⟨δ, p, l⟩ := exists_pos_mul_lt q N; ⟨min δ 1, by positivity, by simp, mod_cast le_trans (by gcongr; simp) l.le⟩
  have c : Continuous fun x => max (V.t x) δ := (V.var ()).continuous_depthAt.max continuous_const
  let f (x : Pt R) : ℝ≥0∞ := min (N * max (V.t x) δ) (ε + .ofReal (g x)) / min (max (V.t x) δ) 1
  have z x : min (max (V.t x) δ) 1 ≠ 0 := by simp [p.ne']
  have t x : f x ≠ ∞ := ENNReal.div_ne_top (by simp) (z x)
  have c : Continuous f := continuous_iff_continuousAt.2 fun x => ENNReal.Tendsto.div
    (((ENNReal.continuous_const_mul (by simp)).comp c).min (continuous_const.add (ENNReal.continuous_ofReal.comp h))).continuousAt (.inr (z x))
    (c.min continuous_const).continuousAt (by simp)
  have e x (m : V.t x ≤ δ) : f x = N := by
    simp only [f, max_eq_right m, min_eq_left l, min_eq_left (le_add_right k)]
    exact ENNReal.mul_div_cancel_right (by simp [p.ne']) (by simp)
  refine ⟨fun x => (f x).toReal, ENNReal.continuousOn_toReal.comp_continuous c t, fun _ => by simp, ?_⟩
  simp only [ENNReal.ofReal_toReal (t _)]
  refine ⟨fun x m => e x (by simp [m]), fun x => ?_⟩
  rcases le_total (V.t x) δ with m | m
  · rw [e x m, min_eq_left (m.trans l), smooth, min_eq_left (le_add_right (le_trans (by gcongr) k)), mul_comm]
  · have := z x
    simp only [f, max_eq_left m] at this ⊢
    exact (ENNReal.mul_div_cancel this (by simp)).symm

theorem exists_weak (l : Ultrafilter ι) {κ : ι → Measure (Pt R)} {M : ℝ≥0∞} (f : M ≠ ∞) (h : ∀ k, κ k univ ≤ M) : ∃ ν : Measure (Pt R), ν.Regular ∧
    ∀ g : Pt R → ℝ, Continuous g → 0 ≤ g → Tendsto (fun k => ∫⁻ p, .ofReal (g p) ∂κ k) l (𝓝 (∫⁻ p, .ofReal (g p) ∂ν)) := by
  have _ (k) : IsFiniteMeasure (κ k) := ⟨(h k).trans_lt f.lt_top⟩
  obtain ⟨ν, r, t⟩ := Pt.exists_limit (l := (l : Filter ι)) (μ := κ) fun g b => by
    obtain ⟨C, c⟩ := (b.isContinuousPotential₂ (K := univ)).bounded
    refine ((isCompact_closedBall (0 : ℝ) (|C| * M.toReal)).ultrafilter_le_nhds' (l.map fun k => ∫ x, g x ∂κ k) ?_).imp fun _ => And.right
    refine univ_mem' (f := (l : Filter ι)) fun k => mem_closedBall_zero_iff.2 ?_
    refine (norm_integral_le_of_norm_le_const (C := |C|) (.of_forall fun x => abs_le_abs_of_nonneg (b.nonneg x) (c x trivial))).trans ?_
    gcongr; exact ENNReal.toReal_mono f (h k)
  refine ⟨ν, r, fun g c p => ?_⟩
  have e (μ : Measure (Pt R)) [IsFiniteMeasure μ] := ofReal_integral_eq_lintegral_ofReal (μ := μ) (Baire.integrable c) (.of_forall p)
  simpa only [e] using ENNReal.tendsto_ofReal (t g c)

theorem exists_approx (h : IsPot (V.space y) u) : ∃ ε : ℕ → ℝ≥0, (∀ k, ε k ∈ Ioo 0 1) ∧ ∀ ψ, ∫⁻ p, u p ∂pz T V y ψ < ∞ →
    Tendsto (fun k => ∫⁻ p, cut V (ε k) u k p ∂pz T V y ψ) atTop (𝓝 (∫⁻ p, u p ∂pz T V y ψ)) := by
  obtain ⟨ε, -, p, t⟩ := exists_seq_strictAnti_tendsto' (one_pos (α := ℝ≥0))
  refine ⟨ε, p, fun ψ f => tendsto_lintegral_of_dominated_convergence' (fun p => 1 + u p)
    (fun k => (proper_isPot (proper_cut (p k).1 h k)).aemeasurable ae_rieszMeasure_mem_space) (fun k => .of_forall fun x => min_le_of_right_le ?_) ?_ (ae_rieszMeasure_mem_space.mono fun x m => ?_)⟩
  · exact add_le_add (mod_cast (p k).2.le) le_rfl
  · rw [lintegral_const_add]; finiteness
  · have a : Tendsto (fun k : ℕ => (k + 1 : ℝ≥0∞)) atTop (𝓝 ∞) := ENNReal.tendsto_nat_nhds_top.add_const 1
    simpa [cut, ENNReal.top_mul (t_pos m).ne'] using (ENNReal.Tendsto.mul_const (b := V.t x) a (by simp)).min ((ENNReal.tendsto_coe.2 t).add_const (u x))

theorem exists_limit (l : Ultrafilter ι) {w : ι → Pt R → ℝ≥0∞} {b : ι → ℝ≥0} {μ : ι → Measure (Pt R)} (h : IsPot (V.space y) u) (P : ∀ i, T.IsRiesz V y (w i) (b i) (μ i))
    {C : ℝ≥0∞} (f : C ≠ ∞) (le : ∀ i, ∫⁻ p, w i p ∂T.gauss V y 1 ≤ C)
    (t : ∀ N ψ, Test y V N ψ → Tendsto (fun i => ∫⁻ p, w i p ∂pz T V y ψ) l (𝓝 (∫⁻ p, u p ∂pz T V y ψ))) :
    ∃ q : _ × _, T.IsRiesz V y u q.1 q.2 ∧ ∀ g : Pt R → ℝ, Continuous g → 0 ≤ g → (∀ p, p.comap V.alg = y → V.t p = 0 → g p = 0) →
      Tendsto (fun i => ∫⁻ p, min (V.t p) 1 * .ofReal (g p) ∂μ i) l (𝓝 (∫⁻ p, min (V.t p) 1 * .ofReal (g p) ∂q.2)) := by
  have M : Measurable fun x => min (V.t x) 1 := by fun_prop
  replace le i : b i + ∫⁻ p, min (V.t p) 1 ∂μ i ≤ C := by simpa [gauss_eq, (P i).lintegral test_one.1 test_one.2] using le i
  obtain ⟨β, β₁, β₂⟩ := (isClosed_Iic (a := C)).isCompact.ultrafilter_le_nhds' (l.map fun i => (b i : ℝ≥0∞))
    (univ_mem' (f := (l : Filter ι)) fun i => le_self_add.trans (le i))
  lift β to ℝ≥0 using ne_top_of_le_ne_top f β₁
  obtain ⟨ν, r, L⟩ := exists_weak l (κ := fun i => (μ i).withDensity fun x => min (V.t x) 1) f fun i => by simpa using le_add_self.trans (le i)
  replace L (g : Pt R → ℝ) (c : Continuous g) (z : 0 ≤ g) :=
    (L g c z).congr fun k => lintegral_withDensity_eq_lintegral_mul _ M (by fun_prop)
  have a : ∀ᵐ x ∂ν, x.comap V.alg = y := mem_of_superset ν.support_mem_ae_of_regular fun x m => by_contra fun n => by
    refine notMem_support ((isOpen_ne_fun (Pt.continuous_comap V.alg) continuous_const).mem_nhds n) (fun g c z e => ?_) m
    refine tendsto_nhds_unique (L g c z) (tendsto_const_nhds.congr fun k => .symm ?_)
    exact lintegral_eq_zero_of_ae_eq_zero ((P k).1.mono fun x m => by simp [e x (not_not_intro m.1)])
  have Z : MeasurableSet {x | V.t x = 0} := measurable_t (measurableSet_singleton 0)
  let ρ := (ν.restrict {x | V.t x = 0}ᶜ).withDensity fun x => (min (V.t x) 1)⁻¹
  have e : ρ.withDensity (fun x => min (V.t x) 1) = ν.restrict {x | V.t x = 0}ᶜ := by
    simpa using! withDensity_inv_same (μ := ν.restrict {x | V.t x = 0}ᶜ) M.inv (by simp) ((ae_restrict_mem Z.compl).mono fun x m => by simpa using m)
  have I (g : Pt R → ℝ) (c : Continuous g) (N) (k : ∀ p, p.comap V.alg = y → V.t p = 0 → ENNReal.ofReal (g p) = N) :
      ∫⁻ p, .ofReal (g p) ∂ν = N * ν {x | V.t x = 0} + ∫⁻ p, min (V.t p) 1 * .ofReal (g p) ∂ρ := by
    rw [← lintegral_add_compl _ Z, setLIntegral_congr_fun_ae Z (a.mono k), ← e, lintegral_withDensity_eq_lintegral_mul _ M (by fun_prop)]
    simp
  refine ⟨(β + (ν {x | V.t x = 0}).toNNReal, ρ), isRiesz_of_smooth h (withDensity_absolutelyContinuous _ _ |>.ae_le ?_)
    (e.symm ▸ regular_of_le Measure.restrict_le_self) fun N δ g n q c k => ?_, fun g c z k => ?_⟩
  · filter_upwards [ae_restrict_of_ae a, ae_restrict_mem Z.compl] with x a b using ⟨a, fun _ => pos_iff_ne_zero.2 b⟩
  · obtain ⟨f, c, z, f₀, f₁⟩ := exists_ratio (V := V) (N := N) q c
    have s := test_smooth n q k
    have := t _ _ s
    simp only [(P _).lintegral s.1 s.2, f₁] at this
    rw [tendsto_nhds_unique this ((ENNReal.Tendsto.mul_const β₂ (by simp)).add (L f c z)), I f c N fun p _ => f₀ p]
    simp [f₁]; ring
  · simpa [I g c 0 fun p a b => by simp [k p a b]] using L g c z

theorem isRiesz_rieszMeasure (h : IsProper (V.space y) V.t N ψ) : T.IsRiesz V y ψ 0 (pz T V y ψ) :=
  ⟨ae_rieszMeasure_mem_space, regular_of_le ((withDensity_mono (g := 1) (.of_forall fun _ => min_le_right ..)).trans withDensity_one.le), fun k _ => by simpa using lintegral_pz_comm h k⟩

theorem exists_riesz (h : T.Integrable V y u) : ∃ q : _ × _, T.IsRiesz V y u q.1 q.2 := by
  obtain ⟨ε, p, t⟩ := exists_approx (T := T) h.1
  exact (exists_limit (hyperfilter ℕ) h.1 (fun k => isRiesz_rieszMeasure (proper_cut (p k).1 h.1 k)) (C := ∫⁻ x, 1 + u x ∂T.gauss V y 1)
    (by have := h.2; rw [lintegral_const_add]; finiteness) (fun k => lintegral_mono fun x => min_le_of_right_le (add_le_add (ENNReal.coe_le_one_iff.2 (p k).2.le) le_rfl))
    fun N ψ s => (t _ (s.lt_top h)).mono_left Nat.hyperfilter_le_atTop).imp fun _ => And.left

theorem exists_estimate (k : IsCompact C) (o : IsOpen U) (l : C ⊆ U) (d : C ⊆ V.space y) : ∃ N ψ χ, Test y V N ψ ∧ Test y V N χ ∧
    ∀ {u b μ}, T.IsRiesz V y u b μ → μ C + ∫⁻ p, u p ∂pz T V y χ ≤ ∫⁻ p, u p ∂pz T V y ψ ∧ ∫⁻ p, u p ∂pz T V y ψ ≤ μ U + ∫⁻ p, u p ∂pz T V y χ := by
  obtain ⟨N, ψ, χ, p, q, e⟩ := exists_isProper_urysohn k o l d
  refine ⟨N, ψ, χ, p, q, fun {u b μ} h => ?_⟩
  have i {A} (m : MeasurableSet A) : μ A + (b * N + ∫⁻ p, χ p ∂μ) = b * N + ∫⁻ p, A.indicator 1 p + χ p ∂μ := by
    rw [lintegral_add_left (measurable_one.indicator m), lintegral_indicator_one m, add_left_comm]
  rw [h.lintegral p.1 p.2, h.lintegral q.1 q.2, i k.measurableSet, i o.measurableSet]
  constructor <;> gcongr with x
  exacts [(e x).1, (e x).2]

theorem riesz_le (i : T.Integrable V y u) (h : T.IsRiesz V y u b μ) (k : T.IsRiesz V y u b' ν) : μ ≤ ν := by
  have := innerRegular h; have := innerRegular k
  refine le_of_compact h.ae_mem (fun _ => finiteAt k) fun C U c o l d => ?_
  obtain ⟨N, ψ, χ, p, q, e⟩ := exists_estimate (T := T) c o l d
  exact ENNReal.le_of_add_le_add_right (q.lt_top i).ne ((e h).1.trans (e k).2)

end DiscPotential

namespace SeriesSpace
open DiscPotential

variable (T : SeriesSpace F)

private theorem spec (h : ∃ q : _ × _, T.IsRiesz V y u q.1 q.2) : T.IsRiesz V y u (T.boundary V y u) (T.zeros V y u) := by
  simpa only [boundary, zeros, riesz, h, ↓reduceDIte] using h.choose_spec

private theorem cases {P : Measure (Pt R) → Prop} (z : P 0) (k : ∀ {b μ}, T.IsRiesz V y u b μ → P μ) : P (T.zeros V y u) := by
  by_cases h : ∃ q : _ × _, T.IsRiesz V y u q.1 q.2
  · exact k (T.spec h)
  · simpa only [zeros, riesz, h, ↓reduceDIte] using! z

instance sigmaFinite_zeros : SigmaFinite (T.zeros V y u) := T.cases inferInstance DiscPotential.sigmaFinite
instance innerRegular_zeros : (T.zeros V y u).InnerRegular := T.cases inferInstance DiscPotential.innerRegular

variable [y.IsAnchored]

theorem isRiesz (h : T.Integrable V y u) : T.IsRiesz V y u (T.boundary V y u) (T.zeros V y u) := T.spec (exists_riesz h)

theorem riesz_eq (h : T.Integrable V y u) {b μ} (k : T.IsRiesz V y u b μ) : T.boundary V y u = b ∧ T.zeros V y u = μ := by
  have r := T.isRiesz h
  obtain rfl := (riesz_le h r k).antisymm (riesz_le h k r)
  have t := test_one (V := V) (y := y)
  have f := t.lt_top h
  have e := r.lintegral t.1 t.2
  rw [k.lintegral t.1 t.2] at e f
  simpa using (ENNReal.add_left_inj (ENNReal.add_lt_top.1 f).2.ne).1 e.symm

theorem riesz_congr (h : EqOn u w (V.space y)) : T.boundary V y u = T.boundary V y w ∧ T.zeros V y u = T.zeros V y w := by
  have e ψ : ∫⁻ p, u p ∂pz T V y ψ = ∫⁻ p, w p ∂pz T V y ψ := lintegral_congr_ae (ae_rieszMeasure_mem_space.mono h)
  have : T.IsRiesz V y u = T.IsRiesz V y w := by
    ext b μ; exact ⟨fun k => ⟨k.1, k.2, fun p q => e _ ▸ k.3 p q⟩, fun k => ⟨k.1, k.2, fun p q => (e _).trans (k.3 p q)⟩⟩
  unfold boundary zeros riesz
  rw [this]; exact ⟨rfl, rfl⟩

theorem ae_zeros : ∀ᵐ p ∂T.zeros V y u, p ∈ V.space y := T.cases (P := fun μ => ∀ᵐ p ∂μ, p ∈ V.space y) (by simp) (·.1)

end SeriesSpace
end QuaternionForms
