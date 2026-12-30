import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.WhittakerRepresentation
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.CongruenceSubgroups

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal Pointwise
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {a : E} {F φ : GA n E → ℂ} {ε : ℝ≥0∞} {V : Set (GA n E)} {b : GA n E → ℝ}

namespace Series
open Bounded

theorem exists_narrow (s : IsSeed a F) (u : IsUnramified v F) (p : 0 < ε) :
    ∃ G, IsSeed a G ∧ Narrow G ∧ IsUnramified v G ∧ (∀ g, ‖G g‖ₑ ≤ ‖F g‖ₑ) ∧ ∫⁻ g, ‖series G g - series F g‖ₑ ∂vol n E < ε := by
  let K := CompactExhaustion.choice (GA n E)
  let A (k) := ⋃ (y) (x : maximalCompact n v), (upper y * · * matrixAt v x) ⁻¹' interior (K k)
  have mem {k g} : g ∈ A k ↔ ∃ (y : _) (x : maximalCompact n v), upper y * g * matrixAt v x ∈ interior (K k) := Set.mem_iUnion₂
  have inv (k g y) (x : maximalCompact n v) : upper y * g * matrixAt v x ∈ A k ↔ g ∈ A k := by
    rw [mem, mem]
    exact ⟨fun ⟨z, w, m⟩ => ⟨umul z y, x * w, by simpa [upper_unipotentMul, mul_assoc] using m⟩,
      fun ⟨z, w, m⟩ => ⟨umul z (uinv y), x⁻¹ * w, by simpa [upper_unipotentMul, upper_unipotentInv, mul_assoc] using m⟩⟩
  have le (k g) : ‖(A k).indicator F g‖ₑ ≤ ‖F g‖ₑ := enorm_indicator_le_enorm_self ..
  obtain ⟨T, l⟩ := s.slab
  obtain ⟨C, b⟩ := s.bounded
  have bound (k g) : series (‖(A k).indicator F ·‖ₑ) g ≤ C := (ENNReal.tsum_le_tsum fun _ => le ..).trans (b g)
  have sd (k) : IsSeed a ((A k).indicator F) := by
    refine ⟨s.measurable.indicator (isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_interior.preimage ((continuous_const_mul _).mul_const _)).measurableSet,
      fun y g => ?_, ⟨T, Set.support_indicator.trans_subset (Set.inter_subset_right.trans l)⟩, C, bound k⟩
    have : upper y * g ∈ A k ↔ g ∈ A k := by simpa using inv k g y 1
    classical simp [Set.indicator_apply, this, s.left]
  have := tendsto_lintegral_norm_of_dominated_convergence (μ := vol n E) (f := series F) (fun k => (sd k).measurable_series.aestronglyMeasurable)
    ((integrableOn_const (C := (C : ℝ)) (vol_slab_lt_top T).ne).integrable_indicator isClosed_boundedDeterminantSet₂.measurableSet).2
    (fun k => .of_forall fun g => ?_) (.of_forall fun g => ?_)
  · obtain ⟨k, lt⟩ := (this.eventually_lt_const p).exists
    refine ⟨_, sd k, ⟨_, (K.isCompact k).mul ((isCompact_maximalCompact (v := v)).image continuous_matrixAt), fun g ne => ?_⟩, fun x m g => ?_, le k,
      by simpa using lt⟩
    · obtain ⟨y, x, m⟩ := mem.1 (Set.mem_of_indicator_ne_zero ne)
      exact ⟨y, _, interior_subset m, _, ⟨_, x⁻¹.2, rfl⟩, by simp⟩
    have : g * matrixAt v x ∈ A k ↔ g ∈ A k := by simpa using inv k g 0 ⟨x, m⟩
    classical simp [Set.indicator_apply, this, u x m]
  · refine Set.le_indicator_apply (fun _ => enorm_le_coe.1 (enorm_tsum_le_tsum_enorm.trans (bound k g))) fun o => ?_
    refine norm_le_zero_iff.2 ((tsum_congr fun _ => Set.indicator_apply_eq_zero.2 fun _ => Function.support_subset_iff'.1 l _ ?_).trans tsum_zero)
    rwa [mem_boundedDeterminantSet_iff, detPos_mul, detPos_global, zero_add]
  refine tendsto_tsum_of_dominated_convergence (tsum_enorm_ne_top_iff_summable_norm.1 ((b g).trans_lt ENNReal.coe_lt_top).ne) (fun q => ?_)
    (.of_forall fun _ _ => norm_indicator_le_norm_self ..)
  obtain ⟨k, m⟩ := K.exists_mem (global q.out⁻¹ * g)
  exact tendsto_atTop_of_eventually_const (i₀ := k + 1) fun j l => Set.indicator_of_mem (mem.2 ⟨0, 1, by simpa using K.subset_interior l m⟩) _

theorem tendsto_translate (c : Measurable φ) (i : Integrable φ (vol n E)) (left : ∀ γ g, φ (global γ * g) = φ g) :
    Tendsto (fun x => ∫⁻ g, ‖φ (g * x) - φ g‖ₑ ∂vol n E) (𝓝 1) (𝓝 0) := by
  let f := (region n E).indicator φ
  have m : Measurable f := c.indicator measurableSet_region
  have s (g) : HasSum (fun γ => f (global γ * g)) (φ g) := by
    obtain ⟨γ, m, u⟩ := existsUnique_region g
    rw [← left γ, ← Set.indicator_of_mem m φ]
    exact hasSum_single γ fun δ ne => Set.indicator_of_notMem (mt (u δ) ne) _
  have l : MemLp f 1 .haar := memLp_one_iff_integrable.2 (IntegrableOn.integrable_indicator i measurableSet_region)
  have t := ((continuous_const (y := l.toLp)).compMeasurePreservingLp (g := ContinuousMap.mulRight)
    (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.mul continuous_fst)) (measurePreserving_mul_right .haar) ENNReal.one_ne_top).edist
    (continuous_const (y := l.toLp))
  replace t : Continuous fun x => ∫⁻ g, ‖f (g * x) - f g‖ₑ ∂.haar := t.congr fun x => by
    rw [Lp.toLp_compMeasurePreserving, Lp.edist_toLp_toLp]
    exact eLpNorm_one_eq_lintegral_enorm ((m.comp (measurable_mul_const x)).sub m).aestronglyMeasurable
  refine tendsto_nhds_bot_mono' (t.tendsto' 1 0 (by simp)) fun x => ?_
  rw [← Change.lintegral_unfold (by fun_prop)]
  refine lintegral_mono fun g => ?_
  grw [← ((s (g * x)).sub (s g)).tsum_eq, enorm_tsum_le_tsum_enorm]
  simp only [mul_assoc, le_refl]

theorem exists_unramified_bump (m : V ∈ 𝓝 1) :
    ∃ b, IsBump V b ∧ ∀ᶠ p in cofinite, ∀ x ∈ maximalCompact n p, ∀ g, b ((matrixAt p x)⁻¹ * g) = b g := by
  obtain ⟨W, w, mul⟩ := exists_nhds_one_split m
  obtain ⟨N, ne, l⟩ := Spectrum.exists_principal_subset w
  obtain ⟨b, one, zero, compact, pos⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : GA n E)))
    (isOpen_interior (s := W)).isClosed_compl (by simpa [mem_interior_iff_mem_nhds])
  let K := Spectrum.principal n N E
  have : CompactSpace K := isCompact_iff_compactSpace.1 Spectrum.isCompact_principal
  let f (g) := ∫ x : K, b (x.1⁻¹ * g) ∂.haar
  have z (g) (ne : f g ≠ 0) : ∃ x : K, b (x.1⁻¹ * g) ≠ 0 := by contrapose! ne; simp [f, ne]
  have k : IsKernel f := by
    refine ⟨?_, .of_support_subset_isCompact ((Spectrum.isCompact_principal (N := N)).mul compact) fun g ne =>
      (z g ne).elim fun x m => ⟨_, x.2, _, subset_tsupport _ m, mul_inv_cancel_left _ g⟩⟩
    unfold f
    rw [← Measure.haar.restrict_univ]; exact continuous_parametric_integral_of_continuous (by fun_prop) isCompact_univ
  refine ⟨_, k.isBump (fun _ => integral_nonneg fun _ => (pos _).1) (ne_of_gt ?_) fun g ne => ?_, ?_⟩
  · exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
      (b.2.comp (continuous_subtype_val.inv.mul_const 1)) (.of_compactSpace _) (fun _ => (pos _).1) (by simp [one rfl])
  · obtain ⟨x, m⟩ := z g ne
    simpa using mul _ (l x.2) _ (interior_subset (not_imp_comm.1 (zero ·) m))
  filter_upwards [eventually_norm_nat E ne] with p e x m g
  congr 1
  simpa [f, mul_assoc] using integral_mul_left_eq_self (μ := .haar) (fun x : K => b (x.1⁻¹ * g)) ⟨_, Spectrum.matrixAt_mem_of_norm e m⟩

theorem series_conv (s : IsSeed a F) (k : IsKernel b) : series (conv b F) = conv b (series F) := by
  obtain ⟨C, l⟩ := s.bounded
  have := s.measurable
  have := k.continuous
  ext g
  simp only [series, conv, ← tsum_const_smul'', mul_assoc]
  have m (x) : Measurable fun h => b h • F (x * (g * h)) := by fun_prop
  refine (integral_tsum (fun _ => (m _).aestronglyMeasurable) (ne_of_lt ?_)).symm
  rw [← lintegral_tsum fun _ => (m _).enorm.aemeasurable]
  simp only [enorm_smul, ENNReal.tsum_mul_left, series] at l ⊢
  grw [l, lintegral_mul_const _ (by fun_prop)]
  exact ENNReal.mul_lt_top (k.1.integrable_of_hasCompactSupport k.2).2 ENNReal.coe_lt_top

theorem lintegral_conv_sub (B : IsBump V b) (c : Measurable φ) (i : LocallyIntegrable φ .haar) (l : ∀ x ∈ V, ∫⁻ g, ‖φ (g * x) - φ g‖ₑ ∂vol n E ≤ ε) :
    ∫⁻ g, ‖conv b φ g - φ g‖ₑ ∂vol n E ≤ ε := by
  have := B.continuous
  have j : Integrable b .haar := this.integrable_of_hasCompactSupport B.compact
  have : SFinite (vol n E) := inferInstanceAs (SFinite (.restrict ..))
  calc
    _ ≤ ∫⁻ g, ∫⁻ x, ‖b x • (φ (g * x) - φ g)‖ₑ ∂.haar ∂vol n E := lintegral_mono fun g => by
      grw [← enorm_integral_le_lintegral_enorm]
      simp only [smul_sub]
      rw [integral_sub (B.integrable i g) (j.smul_const _), integral_smul_const, B.mass, one_smul, conv]
    _ ≤ ∫⁻ x, ‖b x‖ₑ * ε ∂.haar := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_mono fun x => ?_
      by_cases z : b x = 0
      · simp [z]
      simp only [enorm_smul]
      grw [lintegral_const_mul _ (by fun_prop), l x (B.mem x z)]
    _ = ε := by
      rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_norm_eq_lintegral_enorm j]
      simp only [Real.norm_of_nonneg (B.nonneg _), B.mass, ENNReal.ofReal_one, one_mul]

end Series

open Series Bounded in
theorem IsSeed.dense (s : IsSeed a F) (u : IsUnramified v F) (p : 0 < ε) :
    ∃ F', IsCompactSeed a F' ∧ IsUnramified v F' ∧ eLpNorm (series F - series F') 2 (vol n E) < ε := by
  obtain ⟨C, l⟩ := s.bounded
  obtain ⟨δ, q, lt⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 4 * C) (by finiteness) (pow_ne_zero 2 p.ne')
  obtain ⟨G, t, ⟨K, k, r⟩, w, le, near⟩ := exists_narrow s u (ENNReal.coe_pos.2 q)
  obtain ⟨b, B, inv⟩ := exists_unramified_bump ((eventually_away v).and ((tendsto_translate t.measurable_series
    (memLp_one_iff_integrable.1 (t.series_memLp 1)) t.series_global).eventually_le_const (ENNReal.coe_pos.2 q)))
  have loc {f : GA n E → ℂ} (m : Measurable f) (l : ∀ g, ‖f g‖ₑ ≤ C) : LocallyIntegrable f .haar :=
    (memLp_top_of_bound_enorm m.aestronglyMeasurable C (.of_forall l)).locallyIntegrable le_top
  have i := loc t.measurable fun g => (le g).trans <| by
    simpa using (ENNReal.le_tsum (QuotientGroup.mk 1)).trans (l (global (QuotientGroup.mk 1 : _ ⧸ unipotents n E).out * g))
  have bd (g) : ‖series G g‖ₑ ≤ C := enorm_tsum_le_tsum_enorm.trans ((ENNReal.tsum_le_tsum fun _ => le _).trans (l g))
  have j := loc t.measurable_series bd
  refine ⟨conv b G, ⟨B.continuous_conv i, fun y => conv_left (.of_forall (t.left y)), ⟨_, k.mul B.compact.isCompact.inv, fun g ne => ?_⟩,
    inv.mono fun p e x m g => by simp only [conv_mul, e x m]⟩, isUnramified_conv (fun x ne => (B.mem x ne).1) w, ?_⟩
  · obtain ⟨x, ne⟩ := exists_ne_zero_of_integral_ne_zero ne
    obtain ⟨y, m⟩ := r _ (right_ne_zero_of_smul ne)
    exact ⟨y, _, m, _, Set.inv_mem_inv.2 (subset_tsupport _ (left_ne_zero_of_smul ne)), by simp [mul_assoc]⟩
  have bd' (g) : ‖conv b (series G) g‖ₑ ≤ C := enorm_le_coe.2 <| by
    simpa using! B.norm_sub_le j (g := g) (z := 0) (ε := C) fun x _ => by simpa using! enorm_le_coe.1 (bd (g * x))
  have := s.measurable_series
  have := t.measurable_series
  rw [series_conv t B.1]
  refine lt_of_pow_lt_pow_left' 2 (lt.trans_le' ?_)
  calc
    _ = ∫⁻ g, ‖series F g - conv b (series G) g‖ₑ ^ 2 ∂vol n E := by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (f := series F - conv b (series G)) (μ := vol n E) two_ne_zero
        (s.measurable_series.sub (B.continuous_conv j).measurable).aestronglyMeasurable
    _ ≤ ∫⁻ g, (C + C) * (‖series G g - series F g‖ₑ + ‖conv b (series G) g - series G g‖ₑ) ∂vol n E := lintegral_mono fun g => by
      rw [sq]
      refine mul_le_mul' (enorm_sub_le.trans (add_le_add (enorm_tsum_le_tsum_enorm.trans (l g)) (bd' g))) ?_
      grw [← enorm_add_le, sub_add_sub_cancel', enorm_sub_rev]
    _ ≤ _ := by
      grw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left (by fun_prop), near,
        lintegral_conv_sub B t.measurable_series j fun _ m => m.2]
      exact le_of_eq (by ring)

end RamanujanBound.Change
