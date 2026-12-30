import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.CurveCount
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.LevelPairings
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.ParameterChoice

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local.Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ} {g : Gauge K}
  {𝒱 U : Set T.Place} {Φ Ψ : Set (Pt K)} {S : ℝ → (Pt K → ℝ) → G.Sub} {y : Pt K → RealFiltration G.Sub} {x : Pt K}
  {t δ ε R ω r : ℝ}

theorem smul_depth_split (m : MeasurableSet 𝒱) (fin : volume 𝒱 ≠ ⊤) (mU : MeasurableSet U) (ht : 0 ≤ t) :
    t • T.depth 𝒱 = t • T.depth (𝒱 ∩ U) + t • T.depth (𝒱 \ U) ∧ t • T.depth (𝒱 ∩ U) ⊓ t • T.depth (𝒱 \ U) = 0 := by
  have f₁ := measure_ne_top_of_subset (inter_subset_left (t := U)) fin
  have f₂ := measure_ne_top_of_subset (diff_subset (t := U)) fin
  have i₁ := (integrableOn_const (C := t) f₁).integrable_indicator (m.inter mU)
  have i₂ := (integrableOn_const (C := t) f₂).integrable_indicator (m.diff mU)
  unfold Sites.depth
  rw [← T.chart.indicator_const m fin, ← T.chart.indicator_const (m.inter mU) f₁, ← T.chart.indicator_const (m.diff mU) f₂,
    ← T.chart.map_add i₁ i₂, ← T.chart.map_inf i₁ i₂, ← T.chart.map_zero]
  constructor <;> congr 1 <;> ext v <;> by_cases h : v ∈ 𝒱 <;> by_cases k : v ∈ U <;> simp [h, k, ht]

theorem pairing_split (m : MeasurableSet 𝒱) (fin : volume 𝒱 ≠ ⊤) (mU : MeasurableSet U) (ht : 0 ≤ t) (u z : RealFiltration G.Sub) :
    pairing (t • T.depth 𝒱) u z = pairing (t • T.depth (𝒱 ∩ U)) u z + pairing (t • T.depth (𝒱 \ U)) u z := by
  rw [(smul_depth_split m fin mU ht).1, pairing_add_depth (smul_depth_split m fin mU ht).2]

theorem neg_le_pairing (m : MeasurableSet 𝒱) (fin : volume 𝒱 ≠ ⊤) (ht : 0 ≤ t) (u z : RealFiltration G.Sub) :
    -(t * volume.real 𝒱 * ‖z‖ * ‖u‖) ≤ pairing (t • T.depth 𝒱) u z := by
  have i := integrableOn_const (C := (1 : ℝ)) fin
  have nonneg : 0 ≤ T.depth 𝒱 := T.chart.nonneg (i.integrable_indicator m) (indicator_nonneg (by simp))
  have e : size (T.depth 𝒱) = volume.real 𝒱 := (T.chart.size_indicator i m).trans (by simp)
  simpa only [size_smul, e] using (abs_le.1 (abs_pairing_le (smul_nonneg ht nonneg) u z)).1

def Passes (y : Pt K → RealFiltration G.Sub) (x : Pt K) (Φ : Set (Pt K)) (δ ε : ℝ) (𝒱 : Set T.Place) : Prop :=
  ∀ᶠ l in atTop, ∀ (u : RealFiltration G.Sub) (I : ℝ), (∀ φ ∈ Φ, I ≤ ⟪u, y (.central l * (φ * x))⟫) →
    exp l * δ * volume.real 𝒱 * (I - ε * ‖u‖) ≤ pairing ((exp l * δ) • T.depth 𝒱) u (y (.central l * x))

theorem Passes.of_cover {ι : Type} [Countable ι] {U : ι → Set T.Place} {ε' N : ℝ} (band : IsBand 𝒱) (δ0 : 0 < δ) (ε0 : 0 ≤ ε)
    (pos : 0 < ε') (ne : Φ.Nonempty) (norm : ∀ z, ∀ᶠ l in atTop, ‖y (.central l * z)‖ ≤ N) (mU : ∀ i, MeasurableSet (U i))
    (cover : ∀ v ∈ 𝒱, ∃ i, v ∈ U i) (each : ∀ i, ∀ 𝒲 ⊆ U i, IsBand 𝒲 → Passes y x Φ δ ε 𝒲) : Passes y x Φ δ (ε + ε') 𝒱 := by
  classical
  have null {𝒲 : Set T.Place} (m : MeasurableSet 𝒲) (fin : volume 𝒲 ≠ ⊤) (zero : volume.real 𝒲 = 0) : Passes y x Φ δ ε 𝒲 :=
    .of_forall fun l u I _ => by simpa [zero] using neg_le_pairing (t := exp l * δ) m fin (by positivity) u (y (.central l * x))
  have finite (s : Finset ι) : ∀ 𝒲 ⊆ ⋃ i ∈ s, U i, MeasurableSet 𝒲 → volume 𝒲 ≠ ⊤ → Passes y x Φ δ ε 𝒲 := by
    induction s using Finset.induction with
    | empty => exact fun 𝒲 sub m fin => null m fin (by simp [show 𝒲 = ∅ by simpa using sub])
    | insert i s _ ih =>
      intro 𝒲 sub m fin
      have first : Passes y x Φ δ ε (𝒲 ∩ U i) := (measureReal_nonneg (μ := volume) (s := 𝒲 ∩ U i)).eq_or_lt'.elim
        (null (m.inter (mU i)) (measure_ne_top_of_subset inter_subset_left fin)) fun h => each i _ inter_subset_right ⟨m.inter (mU i), h⟩
      filter_upwards [first, ih (𝒲 \ U i) (diff_subset_iff.2 (by simpa using sub)) (m.diff (mU i))
        (measure_ne_top_of_subset diff_subset fin)] with l h₁ h₂ u I le
      rw [pairing_split m fin (mU i) (by positivity), ← measureReal_inter_add_diff (mU i) fin]
      linarith [h₁ u I le, h₂ u I le]
  have ms (s : Finset ι) := s.measurableSet_biUnion fun i _ => mU i
  have lim := tendsto_measure_iInter_atTop (μ := volume) (fun s => (band.measurable.diff (ms s)).nullMeasurableSet)
    (fun s t le => diff_subset_diff_right (biUnion_subset_biUnion_left le)) ⟨∅, by simpa using band.ne_top⟩
  rw [show ⋂ s : Finset ι, 𝒱 \ ⋃ i ∈ s, U i = ∅ from eq_empty_of_forall_notMem fun v h =>
    (cover v (mem_iInter.1 h ∅).1).elim fun i hi => (mem_iInter.1 h {i}).2 (by simpa), measure_empty] at lim
  obtain ⟨s, (small : volume.real _ * _ ≤ _)⟩ := ((((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).mul_const
    (2 * N)).eventually_le_const (u := ε' * volume.real 𝒱) (by simpa using mul_pos pos band.pos)).exists
  obtain ⟨φ, hφ⟩ := ne
  filter_upwards [finite s _ inter_subset_right (band.measurable.inter (ms s)) (measure_ne_top_of_subset inter_subset_left band.ne_top),
    norm x, norm (φ * x)] with l h n₁ n₂ u I le
  have t0 : 0 ≤ exp l * δ := by positivity
  have u0 : 0 ≤ ‖u‖ := dist_nonneg
  have rest := neg_le_pairing (band.measurable.diff (ms s)) (measure_ne_top_of_subset diff_subset band.ne_top) t0 u (y (.central l * x))
  have bound : I - ε * ‖u‖ ≤ ‖u‖ * N := by
    grw [le φ hφ, EuclideanCone.inner_le_norm_mul_norm, n₂]; linarith [mul_nonneg ε0 u0]
  grw [n₁] at rest
  rw [pairing_split band.measurable band.ne_top (ms s) t0]
  rw [← measureReal_inter_add_diff (ms s) band.ne_top] at small ⊢
  linarith [h u I le, mul_le_mul_of_nonneg_left small (mul_nonneg t0 u0),
    mul_le_mul_of_nonneg_left bound (mul_nonneg t0 (measureReal_nonneg (μ := volume) (s := 𝒱 \ ⋃ i ∈ s, U i)))]

theorem dist_self_mul (φ x : Pt K) : g.dist x (φ * x) = g.len φ := by rw [Gauge.dist, g.len_comm, mul_inv_cancel_right]

section

variable (hS : HasMeasures T g S) (band : IsBand 𝒱) (far : HasFarSections T g S y ε R ω r)
  (continuous : ∃ u₀ : ℝ, ∀ x x' : Pt K, u₀ ≤ x.u → g.dist x x' ≤ r → dist (y x) (y x') ≤ ε) (compact : IsCompact Φ)
  (ε0 : 0 < ε) (δ0 : 0 < δ) (ω0 : 0 < ω) (ωR : ω ≤ R) (half : r ≤ 1 / 2) (small : 18 * R * ω ≤ ε ^ 2)
include hS band far continuous compact ε0 δ0 ω0 ωR half small

theorem Source.passes {r₁ ρ Γ c : ℝ} (P : Source g ((· * x) '' Φ) Ψ r r₁) (hr : r₁ ≤ r) (ρ0 : 0 < ρ) (ρr : ρ ≤ r)
    (away : ∀ φ ∈ Φ, r₁ + 2 * ρ ≤ g.len φ) (deep : 2 * R * δ ≤ Γ) (c0 : 0 ≤ c) (mass : ∀ v ∈ 𝒱, T.kernel v Ψ ≤ .ofReal c)
    (green : ∀ w, g.dist x w < ρ → ∀ v ∈ 𝒱, T.green P.total w v ∈ Icc ((1 - ω / R / 5) * Γ) Γ) : Passes y x Φ δ (7 * ε) 𝒱 := by
  have R0 := ω0.trans_le ωR
  have Γ0 : 0 < Γ := lt_of_lt_of_le (by positivity) deep
  have v0 := band.pos
  have cB := compact.image (f := (· * x)) (by fun_prop)
  obtain ⟨u₀, continuous⟩ := continuous
  obtain ⟨_, F, freq⟩ := exists_u_bounds cB
  have ball := volume_ball_pos (g := g) x (half_pos ρ0)
  obtain ⟨k, k0, large⟩ := ((eventually_gt_atTop 0).and (((tendsto_id.atTop_mul_const ball).const_mul_atTop
    (r := ω / R / 5 * Γ) (by positivity)).eventually_ge_atTop ((∫ w, P.total w) * (2 * exp F * (r * c))))).exists
  obtain ⟨D, hD, -, above, near⟩ := exists_bump g (Z := g.ball x (ρ / 2))
    (fun _ hw => Gauge.u_mem_of_dist_le (le_of_lt (α := ℝ) hw)) (half_pos ρ0) k0.le
  replace near w (hw : w ∈ tsupport D) : g.dist x w < ρ :=
    (near w hw).elim fun z h => (g.dist_triangle _ z _).trans_lt ((add_lt_add h.1 h.2).trans_eq (add_halves ρ))
  have degree := mul_real_le_integral hD.integrable hD.nonneg k0 above
  have pos := (mul_pos k0 ball).trans_le degree
  grw [id, degree] at large
  obtain ⟨A, lip⟩ := (eventually_isLip hD).exists
  filter_upwards [far (e := ω / R / 5 * (Γ * volume.real 𝒱 * ∫ w, D w)) (IsCompact.union hD.hasCompactSupport cB) lip
    subset_union_left band.measurable band.ne_top Γ0 (by positivity), eventually_ge_atTop (u₀ - x.u)]
    with l ⟨η, μ, hη, sections⟩ late u I le
  obtain ⟨Q, total⟩ := P.exists_shift l
  have moved w (hw : w ∈ tsupport (Cover.left (.central l) D)) : ∃ z ∈ tsupport D, .central l * z = w :=
    ⟨_, mem_tsupport_left.1 hw, mul_inv_cancel_left ..⟩
  obtain ⟨m, n, hm, hn, levels⟩ := Q.exists_levels hS band (τ := ω / R / 5) (x := .central l * x) (F := exp l * exp F) (by positivity)
    (by positivity) (by linarith [(div_le_one R0).2 ωR]) ρ0 sections (image_mono subset_union_right) le_rfl hr (isDivisor_left hD _)
    (by rwa [integral_left]) (by rintro - ⟨-, ⟨φ, hφ, rfl⟩, rfl⟩; simpa [dist_self_mul] using away φ hφ)
    (fun w hw => by obtain ⟨z, hz, rfl⟩ := moved w hw; simpa using near z hz)
    (fun w hw v hv => by
      obtain ⟨z, hz, rfl⟩ := moved w hw
      rw [total, green_left, mul_left_comm]
      exact ⟨by grw [(green z (near z hz) v hv).1], by grw [(green z (near z hz) v hv).2]⟩)
    (hr.trans half) (by rintro - ⟨z, hz, rfl⟩; grw [Pt.frequency_mul, Pt.frequency_central, Pt.freq, (freq z hz).2]) c0 mass
    (by rw [total, integral_left, integral_left]; linarith [mul_le_mul_of_nonneg_left large (exp_pos l).le])
    (by rw [integral_left]; linarith)
  have source z hz := hη z (image_mono subset_union_right hz)
  have target w hw := hη w (image_mono subset_union_left (moved w hw))
  have depth := smul_depth_pos (mul_pos (exp_pos l) δ0) band.depth_pos
  have main := inner_le_of_levels hm hn (Γ := Γ / δ) (ε := 2 * ε) depth (fun z hz => (source z hz).1) (fun w hw => (target w hw).1)
    ω0 ωR ((le_div_iff₀ δ0).2 deep) (by positivity) (by linarith)
    (by linarith [hm.le_const fun z hz => sub_le_iff_le_add.1 (abs_le.1 (source z hz).2.2).2,
      hn.const_le fun w hw => le_sub_iff_add_le.1 (abs_le.1 (target w hw).2.2).1])
    (by rwa [smul_smul, show Γ / δ * (exp l * δ) = exp l * Γ by field_simp, show ω / R = 5 * (ω / R / 5) by ring]) u
  have u0 : 0 ≤ ‖u‖ := dist_nonneg
  have h₁ := hm.const_le (c := I - ‖u‖ * ε) (f := fun z => ⟪u, η z⟫) fun z hz => by
    have := EuclideanCone.inner_sub_inner_le u (y z) (η z)
    grw [dist_comm, (source z hz).2.1] at this
    obtain ⟨-, ⟨φ, hφ, rfl⟩, rfl⟩ := hz
    linarith [le φ hφ]
  have h₂ := hn.le_const fun w hw => pairing_div_le depth ((dist_triangle_right _ (y (.central l * x)) _).trans
    (add_le_add (target w hw).2.1 (continuous _ _ (by simpa using late) (by
      obtain ⟨z, hz, rfl⟩ := moved w hw
      simpa using (near z hz).le.trans ρr)))) u
  rw [← band.size_depth, ← size_smul, ← le_div_iff₀' (size_pos depth)]
  linarith

theorem HasFarSections.passes {a N : ℝ} (r0 : 0 < r) (off : ∀ φ ∈ Φ, 0 < g.len φ) (mass : ∀ v ∈ 𝒱, .ofReal a ≤ T.kernel v Φ)
    (norm : ∀ z, ∀ᶠ l in atTop, ‖y (.central l * z)‖ ≤ N) (deep : 4 * R * δ ≤ r * x.freq * a) : Passes y x Φ δ (7 * ε + ε) 𝒱 := by
  have R0 := ω0.trans_le ωR
  have a0 : 0 < a := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) deep) (by positivity)
  have ne : Φ.Nonempty := (nonempty_of_measureReal_ne_zero band.pos.ne').elim fun v hv =>
    nonempty_of_measure_ne_zero ((ENNReal.ofReal_pos.2 a0).trans_le (mass v hv)).ne'
  obtain ⟨r₁, pos, hr, away⟩ : ∃ r₁ > 0, r₁ ≤ r ∧ ∀ φ ∈ Φ, r₁ + 2 * r₁ ≤ g.len φ := by
    obtain ⟨t, t0, le⟩ := compact.exists_forall_le' g.continuous.continuousOn off
    exact ⟨min r (t / 3), by positivity, min_le_left .., fun φ hφ => by linarith [le φ hφ, min_le_right r (t / 3)]⟩
  obtain ⟨_, _, bounds⟩ := exists_u_bounds (compact.image (f := (· * x)) (by fun_prop))
  obtain ⟨Ψ, P, hΨ, fills⟩ := exists_sources g bounds pos r0.le
  have div m := (P m).isDivisor_sum le_rfl
  have apart m := (P m).far_total (x := x) (a := 2 * r₁) (by rintro - ⟨φ, hφ, rfl⟩; simpa [dist_self_mul] using away φ hφ)
  have off m := isOff_translate (div m) (notMem_of_far (y := x) (apart m) (by simpa))
  choose b _ mb modulus using fun m => exists_modulus T (div m) pos (apart m)
  set τ := ω / R / 5 with hτ
  have τ0 : 0 < τ := by positivity
  have τ1 : τ ≤ 1 := by linarith [(div_le_one R0).2 ωR]
  refine .of_cover (U := fun i : ℕ × ℕ × ℚ => {v | r * (a / 2) ≤ i.2.2 ∧ b i.1 v ≤ i.2.1 ∧ T.kernel v (Ψ i.1) ≤ i.2.1 ∧
      potential T (P i.1).total x v ∈ Icc ((1 - τ / 2) * i.2.2) ((1 - τ / 4) * i.2.2)}) band δ0 (by positivity) ε0 ne norm
    (fun i => (MeasurableSet.const _).inter ((mb _ measurableSet_Iic).inter
      (((Measure.measurable_coe (hΨ _).1.measurableSet).comp T.measurable_kernel measurableSet_Iic).inter
        (measurable_integral_kernel (off _).continuous measurableSet_Icc)))) (fun v hv => ?_) fun ⟨m, n, γ⟩ 𝒲 sub band => ?_
  · have k := T.isLocalKernel v
    obtain ⟨m, (le : _ ≤ potential T (P m).total x v)⟩ := exists_le_integral (fun m => k.integrable_of_isOff (off m))
      (fun m => (off m).nonneg) r0 (fun φ hφ => fills _ ⟨φ, hφ, rfl⟩)
      (((ENNReal.ofReal_lt_ofReal_iff a0).2 (half_lt_self a0)).trans_le (mass v hv))
    have p0 := lt_of_lt_of_le (by positivity) le
    obtain ⟨γ, h₁, h₂⟩ := exists_rat_btwn (div_lt_div_of_pos_left p0 (by linarith) (by linarith : 1 - τ / 2 < 1 - τ / 4))
    obtain ⟨n, n₁, n₂⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (b m v)).and
      (ENNReal.tendsto_nat_nhds_top.eventually_const_le (k.ne_top_of_isAway (hΨ m)).lt_top)).exists
    exact ⟨(m, n, γ), le.trans ((le_div_self p0.le (by linarith) (by linarith)).trans h₁.le), n₁, n₂,
      (le_div_iff₀' (by linarith)).1 h₂.le, (div_le_iff₀' (by linarith)).1 h₁.le⟩
  have large : r * (a / 2) ≤ γ := (nonempty_of_measureReal_ne_zero band.pos.ne').elim fun v hv => (sub hv).1
  have τγ := mul_pos τ0 (lt_of_lt_of_le (by positivity) large)
  have near : ∀ᶠ ρ in 𝓝 (0 : ℝ), ρ < r₁ ∧ (1 - τ) * γ < (1 - ρ) * ((1 - τ / 2) * γ - ρ * n) ∧
      (1 + 2 * ρ) * ((1 - τ / 4) * γ + ρ * n) < γ := (gt_mem_nhds pos).and
    ((ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith)).and
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith)))
  obtain ⟨ρ, ρ0, ρ1, lower, upper⟩ := near.exists_gt
  refine (P m).passes hS band far continuous compact ε0 δ0 ω0 ωR half small (Γ := x.freq * γ) hr ρ0 (by linarith)
    (fun φ hφ => by linarith [away φ hφ]) (by grw [← large]; linarith) n.cast_nonneg (fun v hv => by simpa using (sub hv).2.2.1)
    fun w hw v hv => ?_
  obtain ⟨-, hb, -, h₁, h₂⟩ := sub hv
  have close := abs_le.1 ((modulus m x w (by simpa) (hw.trans ρ1) v).trans
    (mul_le_mul_of_nonneg hw.le hb (g.dist_nonneg ..) n.cast_nonneg))
  have p0 : 0 ≤ potential T (P m).total w v := integral_nonneg fun φ => (div m).nonneg (φ * w)
  have : 0 ≤ 1 - ρ := by linarith
  dsimp only at h₁ h₂ close
  rw [green_eq]
  constructor
  · grw [← Gauge.le_frequency_of_dist_le hw.le, ← show (1 - τ / 2) * γ - ρ * n ≤ potential T (P m).total w v by linarith, ← hτ]
    linarith [mul_le_mul_of_nonneg_left lower.le x.frequency_pos₂.le]
  · grw [Gauge.frequency_le_of_dist_le₂ hw.le (by linarith), show potential T (P m).total w v ≤ (1 - τ / 4) * γ + ρ * n by linarith]
    linarith [mul_le_mul_of_nonneg_left upper.le x.frequency_pos₂.le]

end

theorem norm_le_of_isBounded {z : RealFiltration G.Sub} (h : z.IsBounded R) (hR : 0 ≤ R) : ‖z‖ ≤ R := by
  simpa only [CompleteMetricLattice.mass, val_top_eq_one, sqrt_one, mul_one] using h.norm_le hR

theorem one_point : ∃ C : ℕ, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ} {g : Gauge K}
    {𝒱 : Set T.Place} {ε M δ a : ℝ} {y : Pt K → RealFiltration G.Sub} {x : Pt K} {Φ : Set (Pt K)},
    MeasurableSet 𝒱 → 0 < volume.real 𝒱 → IsAnalytic T g ε M y → IsCompact Φ → (∀ φ ∈ Φ, 0 < g.len φ) →
    (∀ v ∈ 𝒱, .ofReal a ≤ T.kernel v Φ) → 0 < δ → δ ≤ (ε / M) ^ C * x.freq * a →
    ∀ᶠ l in atTop, ∀ (u : RealFiltration G.Sub) (I : ℝ), (∀ φ ∈ Φ, I ≤ ⟪u, y (.central l * (φ * x))⟫) →
      I - 320 * ε * ‖u‖ ≤ pairing ((exp l * δ) • T.depth 𝒱) u (y (.central l * x)) / size ((exp l * δ) • T.depth 𝒱) := by
  obtain ⟨k, sections⟩ := exists_sections
  refine ⟨k + 9, ?_⟩
  intro K _ _ Λ G T g 𝒱 ε M δ a y x Φ m pos h compact off mass δ0 deep
  have band : IsBand 𝒱 := ⟨m, pos⟩
  obtain ⟨small, S, hS, far, continuous⟩ := sections h
  obtain ⟨M0, q0, half, le, eq⟩ := h.ratio
  obtain ⟨_, u₀, height⟩ := h.isRegular.height
  generalize ε / M = q at *
  have ε0 := h.isRegular.pos
  have a0 : 0 < a := pos_of_mul_pos_right (δ0.trans_le deep) (by positivity)
  have quarter : q ^ 2 ≤ 1 / 4 := by nlinarith
  refine (far.passes hS band continuous compact (x := x) (N := ε + M) (by positivity) δ0 (by positivity) (by linarith [h.two_le])
    (by linarith) ?_ (by positivity) off mass (fun z => (eventually_ge_atTop (u₀ - z.u)).mono fun l late => ?_) ?_).mono
    fun l passes u I bound => ?_
  · rw [show 18 * (60 * M) * q ^ 2 = 1080 * (M * q) * q by ring, eq]; nlinarith
  · obtain ⟨w, d, b, -⟩ := height (.central l * z) (by simpa using late)
    exact (dist_triangle _ w 0).trans (add_le_add d (norm_le_of_isBounded b M0.le))
  · calc _ ≤ 240 * q ^ 8 * (M * q) * (q ^ k * x.freq * a) := by grw [deep]; apply le_of_eq; ring
      _ ≤ 1 * (q ^ k * x.freq * a) := by gcongr; grw [eq, h.le_one, half]; norm_num
      _ = _ := one_mul _
  rw [size_smul, band.size_depth, le_div_iff₀' (by positivity)]
  linarith [passes u I bound]

end FontaineMazurTheory.Local.Principle
