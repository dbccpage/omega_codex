import Gln.Reciprocity.FontaineMazur.Automorphy.Spectral.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Smoothing
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Degree
import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.ConstantTerm
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.ConstantTerms
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Volume
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Global

open MeasureTheory Filter Topology

namespace FontaineMazurTheory.Automorphy.Spectral.Facts

variable {K : Type} [Field K] [NumberField K] {n k N m m' : ℕ} {M M' : ℝ} {F : G K n → ℂ} {u r : G K n}

theorem conj_mem (hr : r ∈ ball K n N) (hu : u ∈ near K n (N ^ 3)) : r⁻¹ * u * r ∈ near K n N :=
  conj_mem_near (by rwa [← pow_succ']) hr

theorem comm (hu : ∀ v, component v u = 1) (hr : displacement r = 0) : r * u = u * r :=
  Hecke.ext_components (by simp [Hecke.displacement_eq_zero.1 hr]) fun v => by simp [hu v]

private noncomputable def archPart : G K n →* G K n :=
  .mk' (fun g => productEquiv K n (((productEquiv K n).symm g).1, 1)) fun g h => by rw [← map_mul]; simp

private theorem component_archPart (u : G K n) (v : Place K) : component v (archPart u) = 1 :=
  map_one (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v))

private theorem hasLevel_of_component (hu : ∀ v, component v u = 1) : HasLevel N u := by
  have e {u : G K n} (hu : ∀ v, component v u = 1) (v i j) : at_ v (u.val i j) = at_ v ((1 : G K n).val i j) :=
    congrArg (·.val i j) ((hu v).trans (map_one (component v)).symm)
  exact ⟨fun v i j => by simp [e hu], fun v i j => by rw [e (by simpa using hu)]; exact IsIntegral.one v i j⟩

private theorem finitePart (h : HasLevel N u) : HasLevel N ((archPart u)⁻¹ * u) ∧ displacement ((archPart u)⁻¹ * u) = 0 :=
  ⟨(hasLevel_of_component (component_archPart u)).symm.mul h, Hecke.displacement_eq_zero.2 (by
    rw [map_mul, map_inv, inv_mul_eq_one]; rfl)⟩

theorem exists_arch (h : HasLevel N u) :
    ∃ y r, u = y * r ∧ (∀ v, component v y = 1) ∧ HasLevel N r ∧ displacement r = 0 :=
  ⟨archPart u, _, by simp, component_archPart u, finitePart h⟩

theorem displacement_single (v : Place K) (t : GL (Fin n) (v.adicCompletion K)) : displacement (single v t) = 0 :=
  Hecke.displacement_eq_zero.2 (Hecke.infinite_single t)

theorem hasLevel_single {v : Place K} (hv : ¬Divides v N) {t} (ht : t ∈ RamanujanSelberg.KO v n) : HasLevel N (single v t) :=
  Hecke.hasLevel_of_away (Hecke.single_mem_away hv t) (Hecke.single_mem_unitsOff ht)

theorem oscillation_mono (h : HasOscillation N m M F) (hm : m' ≤ m) (hM : M ≤ M') : HasOscillation N m' M' F := (h.of_le hm).mono hM

theorem continuous_of_oscillation (h : HasOscillation N (m + 1) M F) (hN : 0 < N) : Continuous F := h.continuous m.succ_pos hN

theorem level_of_oscillation (h : HasOscillation N (m + 1) M F) : Level N F := fun _ => h.level m.succ_pos

theorem oscillation_integral {σ : Measure (G K n)} [IsProbabilityMeasure σ] {F : G K n → G K n → ℂ}
    (int : ∀ g, Integrable (F · g) σ) (h : ∀ᵐ u ∂σ, HasOscillation N m M (F u)) : HasOscillation N m M fun g => ∫ u, F u g ∂σ := by
  simpa using HasOscillation.integral h (integrable_const M) fun g => (int g).1

theorem measurable_radical (k : ℕ) : Measurable (radical k : _ → G K n) := (continuous_radical k).measurable

theorem isParabolic (h : IsAutomorphic F) (c : Continuous F) (k : ℕ) : IsParabolic k (constantTerm k F) :=
  ⟨h.constantTerm_radical k, fun γ hγ => h.fixedBy.constantTerm c γ (mem_parabolic.2 fun i j _ _ => hγ i j (by omega))⟩

theorem finite_orbit (v : Place K) (t : GL (Fin n) (v.adicCompletion K)) :
    (MulAction.orbit (RamanujanSelberg.KO v n) (t : _ ⧸ RamanujanSelberg.KO v n)).Finite :=
  Hecke.finite_orbit' t

theorem level_act {t} (ht : t ∈ Hecke.algebra K n N) (h : Level N F) : Level N (Hecke.act t F) := fun u l d g => by
  rw [Hecke.act_right ht (Hecke.isSpherical_of_level h) (Hecke.mem_unitsOff_of_hasLevel l), funext (h u l d)]

theorem level_heckeAt {v : Place K} (hv : ¬Divides v N) (t) (h : Level N F) : Level N (heckeAt v t F) :=
  Hecke.heckeAt_eq t F ▸ level_act (Hecke.push_mem_algebra hv (Hecke.doubleCoset_mem t)) h

theorem act_heckeAt {s} (hs : s ∈ Hecke.algebra K n N) {v : Place K} (hv : ¬Divides v N) (t) (h : Level N F) :
    Hecke.act s (heckeAt v t F) = heckeAt v t (Hecke.act s F) := by
  simp only [Hecke.heckeAt_eq]
  exact Hecke.act_comm hs (Hecke.push_mem_algebra hv (Hecke.doubleCoset_mem t)) (Hecke.isSpherical_of_level h)

theorem heckeAt_comm {v w : Place K} (hv : ¬Divides v N) (hw : ¬Divides w N) (s t) (h : Level N F) :
    heckeAt v s (heckeAt w t F) = heckeAt w t (heckeAt v s F) := by
  simp only [Hecke.heckeAt_eq s]
  exact act_heckeAt (Hecke.push_mem_algebra hv (Hecke.doubleCoset_mem s)) hw t h

variable (K n)

attribute [local instance high] instSFiniteOfSigmaFinite IsFiniteMeasure.toSigmaFinite

theorem exists_smoothing : ∃ c > 0, ∀ m, ∀ᶠ N in divisible, ∃ σ : Measure (G K n), IsSmoothing N (N ^ c) m σ := by
  obtain ⟨c, hc, smooth⟩ := Smoothing.exists_measure K n
  obtain ⟨C, hC⟩ := (isCompact_ball (K := K) (n := n) two_pos).exists_bound_of_continuousOn continuous_degree.continuousOn
  refine ⟨4 * c, by omega, fun m => ?_⟩
  filter_upwards [(tendsto_pow_divisible four_ne_zero).eventually (smooth m), eventually_ge_nat 3, eventually_ge C]
  rintro N ⟨σ, _, supp, osc⟩ three big
  have pos : 0 < N := by omega
  let φ (p : G K n × G K n) := archPart (p.1 * p.2⁻¹)
  have meas : Measurable φ := ((map_continuous (productEquiv K n)).comp (((map_continuous (productEquiv K n).symm).comp
    (continuous_fst.mul continuous_snd.inv)).fst.prodMk continuous_const)).measurable
  have close : ∀ᵐ p ∂σ.prod σ, p.1 * p.2⁻¹ ∈ near K n (N ^ 2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae supp, Measure.quasiMeasurePreserving_snd.ae supp] with p h h'
    exact mul_mem_near (near_anti (M := N ^ 2 * N * N) (dvd_mul_right ..) (by positivity) h)
      (inv_mem_near (k := N) h' (by positivity) (by omega)) (by positivity) three
  refine ⟨(σ.prod σ).map φ, Measure.isProbabilityMeasure_map meas.aemeasurable, ⟨?_⟩, ?_, fun {F M} cont level le => ?_⟩
  · conv_rhs => rw [← Measure.prod_swap, Measure.map_map meas measurable_swap]
    rw [Measure.inv, Measure.map_map measurable_inv meas]
    exact congrArg (Measure.map · _) (funext fun p => by simp [φ])
  · have closed : IsClosed {u : G K n | (∀ v, component v u = 1) ∧ u ∈ near K n (N ^ 2)} := by
      refine IsClosed.and ?_ (isClosed_near (by positivity))
      rw [Set.setOf_forall]
      exact isClosed_iInter fun v => isClosed_eq (continuous_at v).generalLinearGroup_map continuous_const
    filter_upwards [(ae_map_iff meas.aemeasurable closed.measurableSet).2
      (close.mono fun p h => ⟨component_archPart _, hasLevel_of_component (component_archPart _), h.2⟩)] with u hu
    exact ⟨hu.1, hu.2, (hC u (near_subset_ball (by nlinarith) le_rfl hu.2)).trans big⟩
  have hF : Bounded F := ⟨cont, M, le⟩
  rw [pow_mul]
  refine (osc (fun y => ∫ u, F (y * u⁻¹) ∂σ) M
    (hF.integral σ measurable_inv.const_mul fun _ => continuous_mul_const _).1.measurable
    fun g => (norm_integral_le_of_norm_le_const (.of_forall fun _ => le _)).trans (by simp)).congr (fun g => ?_) le_rfl
  rw [mean, integral_map meas.aemeasurable (hF.integrable_comp _ (measurable_const_mul g)).1,
    integral_integral (hF.integrable_comp _ ((measurable_fst.const_mul g).mul measurable_snd.inv))]
  refine integral_congr_ae (close.mono fun p h => ?_)
  obtain ⟨l, d⟩ := finitePart (h.1.of_dvd (dvd_pow_self N two_ne_zero))
  simpa only [φ, mul_assoc, mul_inv_cancel_left] using level _ l d (g * φ p)

theorem exists_dichotomy (hn : 0 < n) : ∃ a : ℝ → G K n, IsRay a ∧ ∃ c > 0, ∀ m > 0, ∀ᶠ N : ℕ in divisible, ∀ g,
    IsUnstable N m ((N : ℝ) ^ m)⁻¹ g ∨ ∃ γ t, ∃ y ∈ ball K n (N ^ c), g = rat K γ * (a t * y) := by
  obtain ⟨c, hc, h⟩ := exists_unstable_or_stable (K := K) (n := n)
  refine ⟨fun t => lines K fun _ => t / n, ⟨by fun_prop, fun s t => by simp only [add_div]; exact lines_add ..,
    fun t => lines_const_comm _, fun t => by simp; field_simp⟩, c, hc, fun m hm => ?_⟩
  filter_upwards [h, eventually_ge_nat 1] with N h pos g
  refine (h g).imp (fun ⟨k, γ, h0, lt, short⟩ => ⟨k, h0, lt, rat K γ * g, fun F M aut osc => ?_⟩)
    fun ⟨_, _, γ, y, hy, e⟩ => ⟨γ⁻¹, degree g, y, hy, by simp [← e]⟩
  rw [← aut γ g, inv_mul_eq_div]
  exact short.norm_sub_constantTerm_le pos hm osc (osc.continuous hm pos) aut

theorem volume_ne_top (hn : 0 < n) (s t : ℝ) : quotientMeasure ⊤ (degree ⁻¹' Set.Ioc s t : Set (G K n)) ≠ ⊤ :=
  let ⟨_, _, h⟩ := exists_quotientMeasure_degree_Icc_le K n hn
  measure_ne_top_of_subset (Set.preimage_mono Set.Ioc_subset_Icc_self) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h s t))

theorem exists_measure (hn : 0 < n) : ∃ ν : Measure (G K n), (∀ s t, ν (degree ⁻¹' Set.Ioc s t) ≠ ⊤) ∧
    (∀ F : G K n → ℂ, IsAutomorphic F → ∀ h, ∫ g, F (g * h) ∂ν = ∫ g, F g ∂ν) ∧
    ∃ c : ℕ, ∀ᶠ N : ℕ in divisible, ∀ S, MeasurableSet S → (∀ γ g, rat K γ * g ∈ S ↔ g ∈ S) → near K n N ⊆ S →
      ((N : ℝ) ^ c)⁻¹ ≤ ν.real (S ∩ degree ⁻¹' Set.Ioc (-1) 1) := by
  obtain ⟨c, low⟩ := Volume.exists_bounds (groupMeasure K n)
  refine ⟨quotientMeasure ⊤, volume_ne_top K n hn, fun F h => h.fixedBy.integral_mul_right, c, ?_⟩
  obtain ⟨U, hU, apart⟩ := exists_nhds_split_inv (inter_mem (near_mem_nhds (K := K) (n := n) two_pos)
    ((((finite_rat_mem (isCompact_near le_rfl)).image (rat K)).diff (t := {1})).isClosed.compl_mem_nhds (by simp)))
  filter_upwards [divisible_le_atTop low, eventually_near_subset hU, eventually_ge_nat 1, eventually_near_subset
    (continuous_degree.tendsto' (1 : G K n) 0 degree_one (Ioc_mem_nhds neg_one_lt_zero one_pos))]
    with N low sub pos slab S mS inv hS
  refine low.1.trans (ENNReal.toReal_mono (measure_ne_top_of_subset Set.inter_subset_right (volume_ne_top K n hn _ _)) ?_)
  have meas := (isClosed_near (K := K) (n := n) pos).measurableSet
  rw [← tiles_quotientMeasure ⊤ _ meas]
  refine (tsum_meas_le_meas_iUnion_of_disjoint _ (fun γ => measurable_const_mul _ meas)
    fun γ δ ne => Set.disjoint_left.2 fun g h h' => ?_).trans (measure_mono (Set.iUnion_subset fun γ g h =>
      ⟨(inv γ.1 g).1 (hS h), by simpa using slab h⟩))
  have := apart _ (sub h) _ (sub h')
  rw [mul_div_mul_right_eq_div, ← map_div] at this
  exact this.2 ⟨⟨_, this.1, rfl⟩, fun e => ne (Subtype.ext (div_eq_one.1 ((map_eq_one_iff _ injective_rat).1 e)))⟩

end FontaineMazurTheory.Automorphy.Spectral.Facts
