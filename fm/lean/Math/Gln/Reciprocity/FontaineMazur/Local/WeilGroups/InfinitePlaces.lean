import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.ComplexConjugation

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

namespace FontaineMazurTheory.Local.Tower

open Groups

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
  {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (T : Tower K Ω G) {S : Set K} {s : Set ℝ} {v : T.Place} {φ ψ : Pt K}

theorem isClosed_ker_gal : IsClosed (T.gal.ker : Set K) := isClosed_eq T.continuous_gal continuous_const

theorem measurable_flatten (hS : MeasurableSet S) (hs : MeasurableSet s) : Measurable fun v => flatten (T.kernel v) S s := by
  simp only [flatten_apply hs, ← lintegral_indicator (measurableSet_rectangle hs hS)]
  exact (Measure.measurable_lintegral ((Continuous.measurable (by fun_prop)).ennreal_ofReal.indicator
    (measurableSet_rectangle hs hS))).comp T.measurable_kernel

theorem lintegral_flatten (hS : MeasurableSet S) (hs : MeasurableSet s) :
    ∫⁻ v in {v | T.prime v = 0}, flatten (T.kernel v) S s = flatten T.archTotal S s := by
  simp only [flatten_apply hs, ← lintegral_indicator (measurableSet_rectangle hs hS)]
  exact (Measure.lintegral_bind T.measurable_kernel.aemeasurable ((Continuous.measurable (by fun_prop)).ennreal_ofReal.indicator
    (measurableSet_rectangle hs hS)).aemeasurable).symm

theorem archMass_eq : T.archMass = {v | T.prime v = 0}.indicator fun v => (flatten (T.kernel v) T.gal.ker (Iic 1)).toReal := by
  ext v
  rw [indicator_apply, flatten_Iic, flatten_apply measurableSet_Ioc]
  rfl

theorem archMass_nonneg (v : T.Place) : 0 ≤ T.archMass v := T.archMass_eq ▸ indicator_nonneg (by simp) v

theorem measurable_archMass : Measurable T.archMass := T.archMass_eq ▸
  (T.measurable_flatten T.isClosed_ker_gal.measurableSet measurableSet_Iic).ennreal_toReal.indicator T.measurableSet_noPrime

theorem prime_eq_zero (pos : 0 < T.archMass v) : T.prime v = 0 := by_contra fun ne => pos.ne' (if_neg ne)

structure IsSpread (v : T.Place) : Prop where
  conj : ∀ φ ∈ localSet (T.kernel v), 0 < φ.u → T.gal φ.sheet ≠ 1 → T.gal φ.sheet ∈ conjugations Ω
  kernel_eq : ∀ {s}, MeasurableSet s → s ⊆ Ioi 0 →
    T.kernel v (rectangle s T.gal.ker) = ∫⁻ t in s, .ofReal (T.archMass v / (1 - exp (-t)))

variable {T}

theorem rectangle_ae_eq {N : Level Ω} (hN : ∀ c ∈ conjugations Ω, c ∉ N)
    (conj : ∀ φ ∈ localSet (T.kernel v), 0 < φ.u → T.gal φ.sheet ≠ 1 → T.gal φ.sheet ∈ conjugations Ω) (sub : s ⊆ Ioi 0) :
    rectangle s T.gal.ker =ᵐ[T.kernel v] rectangle s (T.gal ⁻¹' N) :=
  eventuallyEq_set.2 <| (ae_mem_localSet _).mono fun φ mem => and_congr_right fun u =>
    ⟨fun (e : T.gal φ.sheet = 1) => by simp [e], fun m => by_contra fun ne => hN _ (conj φ mem (sub u) ne) m⟩

variable [IsAlgClosed Ω]

namespace IsSpread

variable (h : T.IsSpread v)
include h

theorem gal_mul (hφ : φ ∈ localSet (T.kernel v)) (hψ : ψ ∈ localSet (T.kernel v)) (a : 0 < φ.u) (b : 0 < ψ.u)
    (c : T.gal φ.sheet ≠ 1) (d : T.gal ψ.sheet ≠ 1) : T.gal (φ * ψ).sheet = 1 := by_contra fun ne =>
  mul_notMem_conjugations (h.conj φ hφ a c) (h.conj ψ hψ b d)
    (by simpa using h.conj _ ((T.isLocalKernel v).mul_mem hφ hψ) (add_pos a b) ne)

theorem pos (mem : φ ∈ localSet (T.kernel v)) (ne : φ.u ≠ 0) : 0 < T.archMass v := by
  wlog pos : 0 < φ.u generalizing φ
  · exact this ((T.isLocalKernel v).inv_mem mem) (by simpa) (by simpa using ne.lt_of_le (not_lt.1 pos))
  wlog one : T.gal φ.sheet = 1 generalizing φ
  · exact this ((T.isLocalKernel v).mul_mem mem mem) (add_pos pos pos).ne' (add_pos pos pos) (h.gal_mul mem mem pos pos one one)
  obtain ⟨N, hN⟩ := exists_complex_level Ω
  have := (Measure.mem_support_iff_forall _).1 (mem.resolve_left (by rintro rfl; simp at pos)) (rectangle (Ioi 0) (T.gal ⁻¹' N))
    (((isOpen_Ioi.preimage TowerGroup.continuous_u).inter ((N.isOpen.preimage T.continuous_gal).preimage
      TowerGroup.continuous_sheet)).mem_nhds ⟨pos, by simp [one]⟩)
  rw [← measure_congr (rectangle_ae_eq hN h.conj subset_rfl), h.kernel_eq measurableSet_Ioi subset_rfl] at this
  exact (T.archMass_nonneg v).lt_of_ne' fun zero => by simp [zero] at this

theorem le_kernel (hs : MeasurableSet s) (sub : s ⊆ Ioi 0) : .ofReal (T.archMass v) * volume s ≤ T.kernel v (rectangle s T.gal.ker) := by
  rw [h.kernel_eq hs sub, ← setLIntegral_const]
  exact setLIntegral_mono' hs fun t ht => ENNReal.ofReal_le_ofReal
    (le_div_self (T.archMass_nonneg v) (one_sub_exp_pos (sub ht)) (sub_le_self _ (exp_pos _).le))

theorem real_le {R a l : ℝ} (pos : 0 < R) (le : R ≤ a) (l0 : 0 ≤ l) :
    (T.kernel v).real (rectangle (Icc a (a + l)) T.gal.ker) ≤ T.archMass v / (1 - exp (-R)) * l := by
  have := T.archMass_nonneg v
  have := one_sub_exp_pos pos
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [h.kernel_eq measurableSet_Icc fun _ m => pos.trans_le (le.trans m.1)]
  exact (setLIntegral_mono' (g := fun _ => .ofReal (T.archMass v / (1 - exp (-R)))) measurableSet_Icc
    fun t ht => by gcongr; exact le.trans ht.1).trans (by simp [ENNReal.ofReal_mul' l0])

theorem exists_u_eq (pos : 0 < T.archMass v) (t : ℝ) : ∃ φ ∈ localSet (T.kernel v), φ.u = t ∧ T.gal φ.sheet = 1 := by
  wlog le : 0 ≤ t generalizing t
  · obtain ⟨φ, mem, u, one⟩ := this (-t) (by linarith)
    exact ⟨_, (T.isLocalKernel v).inv_mem mem, by simp [u], by simp [one]⟩
  suffices t ∈ Pt.u '' (localSet (T.kernel v) ∩ Pt.sheet ⁻¹' T.gal.ker) from this.imp fun _ m => ⟨m.1.1, m.2, m.1.2⟩
  refine (isClosedMap_u _ ((isClosed_localSet _).inter (T.isClosed_ker_gal.preimage TowerGroup.continuous_sheet))).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨φ, ⟨near, one⟩, mem⟩ := exists_mem_localSet (lt_of_lt_of_le (by simp [pos, hε])
    (h.le_kernel (s := Ioo t (t + ε)) measurableSet_Ioo fun _ m => le.trans_lt m.1)).ne'
  exact ⟨_, ⟨φ, ⟨mem, one⟩, rfl⟩, by rw [Real.dist_eq]; grind⟩

theorem isRealPlace (pos : 0 < T.archMass v) (mem : φ ∈ localSet (T.kernel v)) (ne : T.gal φ.sheet ≠ 1) : T.IsRealPlace v := by
  have move {φ} (mem : φ ∈ localSet (T.kernel v)) (t : ℝ) : ∃ ψ ∈ localSet (T.kernel v), ψ.u = t ∧ T.gal ψ.sheet = T.gal φ.sheet :=
    let ⟨ψ, hψ, u, one⟩ := h.exists_u_eq pos (t - φ.u)
    ⟨_, (T.isLocalKernel v).mul_mem hψ mem, by simp [u], by simp [one]⟩
  obtain ⟨j, hj, u, same⟩ := move mem 0
  obtain ⟨a, ha, ua, ea⟩ := move mem 1
  rw [← ea] at ne same
  refine ⟨pos, h.kernel_eq, h.exists_u_eq pos, j, hj, u, same ▸ h.conj a ha (by simp [ua]) ne,
    fun ψ hψ => or_iff_not_imp_left.2 fun ne' => ?_⟩
  obtain ⟨b, hb, ub, eb⟩ := move ((T.isLocalKernel v).inv_mem hψ) 1
  simpa [eb, same, inv_mul_eq_one] using h.gal_mul hb ha (by simp [ub]) (by simp [ua]) (by simpa [eb]) ne

theorem real_far_le {n : ℕ} (pos : 0 < n) : (T.kernel v).real (rectangle (Icc n (n + n)) univ) ≤
    (T.archMass v + {v | T.kernel v {φ | T.gal φ.sheet ≠ 1} ≠ 0}.indicator T.archMass v) *
      ((n + 1) * (1 + n * exp (-n)) / (1 - exp (-n))) := by
  obtain ⟨N, hN⟩ := exists_complex_level Ω
  have n0 : (0 : ℝ) < n := by positivity
  have := T.archMass_nonneg v
  have := one_sub_exp_pos n0
  have ne {k : K} (out : k ∈ (T.gal ⁻¹' N)ᶜ) : T.gal k ≠ 1 := fun e => out (by simp [e])
  rw [add_mul, show rectangle (Icc (n : ℝ) (n + n)) univ =
    rectangle (Icc n (n + n)) (T.gal ⁻¹' N) ∪ rectangle (Icc n (n + n)) (T.gal ⁻¹' N)ᶜ by ext; simp; tauto]
  refine (measureReal_union_le ..).trans (add_le_add ?_ ?_)
  · grw [← measureReal_congr (rectangle_ae_eq hN h.conj fun _ m => n0.trans_le m.1), h.real_le n0 le_rfl n0.le,
      div_mul_eq_mul_div, mul_div_assoc]
    gcongr
    nlinarith [mul_pos n0 (exp_pos (-n))]
  by_cases zero : T.kernel v {φ | T.gal φ.sheet ≠ 1} = 0
  · rw [indicator_of_notMem (by exact not_not.2 zero), zero_mul, Measure.real, measure_mono_null (fun _ m => ne m.2) zero]
    rfl
  rw [indicator_of_mem (by exact zero)]
  refine real_other_le (T.isLocalKernel v) T.isClosed_ker_gal (N.isOpen.preimage T.continuous_gal).isClosed_compl pos
    (fun φ hφ ψ hψ a b c d => h.gal_mul hφ hψ a b (ne c) (ne d)) fun a le => ?_
  grw [h.real_le n0 le (by positivity)]
  exact le_of_eq (by ring)

end IsSpread

theorem IsRealPlace.isSpread (h : T.IsRealPlace v) : T.IsSpread v :=
  let ⟨_, _, _, conj, all⟩ := h.exists_conj
  ⟨fun φ mem _ ne => (all φ mem).resolve_left ne ▸ conj, h.kernel_eq⟩

variable (h : T.CarriesInfinity)
include h

theorem CarriesInfinity.archTotal_level {N : Level Ω} (hN : ∀ c ∈ conjugations Ω, c ∉ N) (hs : MeasurableSet s) (sub : s ⊆ Ioi 0) :
    T.archTotal (rectangle s (T.gal ⁻¹' N)) = ∫⁻ t in s, .ofReal (2⁻¹ / (1 - exp (-t))) := by
  convert h.archTotal_subgroup N ⊥ (by simpa) hs sub
  ext
  simp

theorem CarriesInfinity.ae_isSpread_and : (∀ᵐ v, T.prime v = 0 → T.IsSpread v) ∧ ∫ v, T.archMass v = 2⁻¹ := by
  obtain ⟨N, hN⟩ := exists_complex_level Ω
  have isOpen : IsOpen (T.gal ⁻¹' N) := N.isOpen.preimage T.continuous_gal
  have meas (U : ℝ) := T.measurable_flatten isOpen.measurableSet (measurableSet_Iic (a := U))
  have total (U : ℝ) := (T.lintegral_flatten isOpen.measurableSet measurableSet_Iic).trans
    (flatten_of_measure (fun _ => h.archTotal_level hN) U)
  have key := ae_eq_smul_volume ENNReal.ofReal_ne_top meas
    (fun v => exists_isFlattened (T.isLocalKernel v) (S := N.toSubgroup.comap T.gal) isOpen) total
  have mass : ∀ᵐ v, T.prime v = 0 → flatten (T.kernel v) T.gal.ker (Iic 1) = flatten (T.kernel v) (T.gal ⁻¹' N) (Iic 1) := by
    filter_upwards [h.ae_mem_conjugations] with v conj zero
    simp only [flatten_Iic, flatten_apply measurableSet_Ioc]
    exact setLIntegral_congr (rectangle_ae_eq hN (conj zero) fun _ m => m.1)
  constructor
  · filter_upwards [h.ae_mem_conjugations, mass, (ae_restrict_iff' T.measurableSet_noPrime).1 key] with v conj mass key zero
    refine ⟨conj zero, fun hs sub => (measure_congr (rectangle_ae_eq hN (conj zero) sub)).trans (measure_of_flatten ?_ hs sub)⟩
    rw [archMass_eq, indicator_of_mem (by exact zero), mass zero, ENNReal.ofReal_toReal (key zero).1]
    exact (key zero).2
  · rw [archMass_eq, integral_indicator T.measurableSet_noPrime,
      setIntegral_congr_ae T.measurableSet_noPrime (mass.mono fun v e zero => congrArg ENNReal.toReal (e zero)),
      integral_toReal (meas 1).aemeasurable (key.mono fun _ k => k.1.lt_top), total]
    simp

theorem CarriesInfinity.integral_archMass : ∫ v, T.archMass v = 2⁻¹ := h.ae_isSpread_and.2

theorem CarriesInfinity.integrable_archMass : Integrable T.archMass := .of_integral_ne_zero (by simp [h.integral_archMass])

theorem CarriesInfinity.ae_isRealPlace : ∀ᵐ v, 0 < T.archMass v → T.IsRealPlace v := by
  let B := {v | T.kernel v {φ | T.gal φ.sheet ≠ 1} ≠ 0}
  have int := h.integrable_archMass
  have int' : Integrable (B.indicator T.archMass) := int.indicator (T.measurable_kernel_apply
    (T.isClosed_ker_gal.preimage TowerGroup.continuous_sheet).measurableSet.compl (measurableSet_singleton 0).compl)
  have lim := (((((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1).mul ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_add 1)).div
    (tendsto_exp_neg_atTop_nhds_zero.const_sub 1) (by simp)).const_mul (2⁻¹ + ∫ v, B.indicator T.archMass v)).comp
      tendsto_natCast_atTop_atTop
  have le := ge_of_tendsto (b := 1) lim <| (eventually_gt_atTop 0).mono fun n pos => by
    have n0 : (0 : ℝ) < n := by positivity
    have := one_sub_exp_pos n0
    have away := isAway_Icc (K := K) isClosed_univ n0 (n + n)
    have lower : .ofReal n ≤ T.archTotal (rectangle (Icc n (n + n)) univ) := by
      rw [h.archTotal_base measurableSet_Icc fun _ m => n0.trans_le m.1]
      refine le_trans (by simp) (setLIntegral_mono' (f := fun _ => 1) measurableSet_Icc fun t ht => ?_)
      rw [ENNReal.one_le_ofReal, archDensity, zero_mul, sub_zero, neg_mul, one_le_inv₀ (one_sub_exp_pos (by linarith [ht.1]))]
      exact sub_le_self _ (exp_pos _).le
    rw [T.archTotal_apply away.measurableSet] at lower
    have upper := (lower.trans (setLIntegral_mono_ae' T.measurableSet_noPrime (h.ae_isSpread_and.1.mono fun v hv zero =>
      (ofReal_measureReal ((T.isLocalKernel v).ne_top_of_isAway away)).ge.trans
        (ENNReal.ofReal_le_ofReal ((hv zero).real_far_le pos))))).trans (setLIntegral_le_lintegral ..)
    rw [← ofReal_integral_eq_lintegral_ofReal (by exact (int.add int').mul_const _) (.of_forall fun v =>
      mul_nonneg (add_nonneg (T.archMass_nonneg v) (indicator_nonneg (fun _ _ => T.archMass_nonneg _) v)) (by positivity)),
      ENNReal.ofReal_le_ofReal_iff', or_iff_left n0.not_ge, integral_mul_const, integral_add int int', h.integral_archMass] at upper
    exact ((one_le_div n0).2 upper).trans_eq (by dsimp; field)
  have sub := indicator_le_self' (s := B) fun v _ => T.archMass_nonneg v
  filter_upwards [h.ae_isSpread_and.1, (integral_eq_iff_of_ae_le int' int (.of_forall sub)).1
    ((integral_mono int' int sub).antisymm (by rw [h.integral_archMass]; simp at le; linarith))] with v hv eq pos
  obtain ⟨φ, ne, mem⟩ := exists_mem_localSet (show v ∈ B from mem_of_indicator_ne_zero (eq.trans_ne pos.ne'))
  exact (hv (T.prime_eq_zero pos)).isRealPlace pos mem ne

theorem CarriesInfinity.ae_archMass_pos :
    ∀ᵐ v, T.prime v = 0 → ∀ φ ∈ localSet (T.kernel v), φ.u ≠ 0 → 0 < T.archMass v :=
  h.ae_isSpread_and.1.mono fun _ hv zero _ => (hv zero).pos

theorem CarriesInfinity.volume_ne_zero : volume {v | 0 < T.archMass v} ≠ 0 := fun zero => by
  have := integral_nonpos_of_ae (f := T.archMass) ((measure_eq_zero_iff_ae_notMem.1 zero).mono fun _ m => not_lt.1 m)
  linarith [h.integral_archMass]

theorem CarriesInfinity.exists_places {B : Set T.Place} (hB : MeasurableSet B) (ne : volume (B ∩ {v | 0 < T.archMass v}) ≠ 0) :
    ∃ A ⊆ B, ∃ m > 0, MeasurableSet A ∧ volume A ≠ 0 ∧ volume A ≠ ⊤ ∧ ∀ v ∈ A, T.IsRealPlace v ∧ m ≤ T.archMass v := by
  obtain ⟨C, full, hC, real⟩ := h.ae_isRealPlace.exists_measurable_mem
  obtain ⟨n, pos⟩ := exists_measure_pos_of_not_measure_iUnion_null (μ := volume)
    (s := fun n : ℕ => B ∩ {v | 1 / (n + 1) ≤ T.archMass v}) fun zero => ne (measure_mono_null
      (by exact fun v m => mem_iUnion.2 ((exists_nat_one_div_lt (show 0 < T.archMass v from m.2)).imp fun _ lt => ⟨m.1, lt.le⟩)) zero)
  have m0 : (0 : ℝ) < 1 / (n + 1) := by positivity
  exact ⟨B ∩ {v | 1 / (n + 1) ≤ T.archMass v} ∩ C, fun _ m => m.1.1, _, m0,
    (hB.inter (T.measurable_archMass measurableSet_Ici)).inter hC, (measure_inter_conull full).trans_ne pos.ne',
    measure_ne_top_of_subset (fun _ m => m.1.2) (h.integrable_archMass.measure_ge_lt_top m0).ne,
    fun v m => ⟨real v m.2 (m0.trans_le m.1.2), m.1.2⟩⟩

end FontaineMazurTheory.Local.Tower
