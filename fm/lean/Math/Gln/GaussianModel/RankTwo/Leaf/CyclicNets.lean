import Gln.GaussianModel.RankTwo.Lattices.AngleTorus

noncomputable section
namespace RankTwoForms.Angle
open MeasureTheory Filter Topology Finset
open scoped BigOperators

variable {d i j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def side (d : ℕ) : ℕ := ⌊(d : ℝ) ^ (fldDeg : ℝ)⁻¹⌋₊ + 1
def spiral (d : ℕ) : UnitAddCircle →+ Angle := .mk' (fun t => torus.symm fun i => side d ^ i.1 • t) fun _ _ => by simp [← map_add, Pi.add_def]

irreducible_def spot (d : ℕ) (s : ℝ) : Angle := spiral d (s / d : ℝ)

theorem spot_add (s t) : spot d (s + t) = spot d s + spot d t := by simp [spot_def, add_div]
theorem spot_sub (s t) : spot d (s - t) = spot d s - spot d t := by simp [spot_def, sub_div]
theorem spot_neg (s) : spot d (-s) = -spot d s := by simp [spot_def, neg_div]
@[simp] theorem spot_zero : spot d 0 = 0 := by simp [spot_def]
@[simp] theorem spot_self : spot d d = 0 := by by_cases h : d = 0 <;> simp [spot_def, h, AddCircle.coe_period]
theorem spot_natCast (i : ℕ) : spot d i = i • spot d 1 := by induction i <;> simp [spot_add, succ_nsmul, *]
@[simp] theorem nsmul_spot (i : ℕ) : d • spot d i = 0 := by rw [spot_natCast, smul_comm, ← spot_natCast]; simp
theorem spot_eq [NeZero d] (i : ℕ) : spot d i = spiral d (ZMod.toAddCircle (i : ZMod d)) := by rw [spot_def, ZMod.toAddCircle_natCast]
theorem spot_mod (i : ℕ) : spot d (i % d : ℕ) = spot d i := by obtain rfl | _ := eq_zero_or_neZero d; exacts [by simp, by simp [spot_eq]]
theorem spiral_injective : (spiral d : _ → _).Injective := fun _ _ e => by simpa [spiral] using congr(torus $e ⟨0, fldDeg_pos⟩)
theorem spot_inj (a : i < d) (b : j < d) : spot d i = spot d j ↔ i = j := by
  have := NeZero.of_gt a
  rw [spot_eq, spot_eq, spiral_injective.eq_iff, ZMod.toAddCircle_inj, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]

theorem side_pos (d) : (0 : ℝ) < side d := by unfold side; positivity
theorem le_side (d : ℕ) : d ≤ (side d : ℝ) ^ fldDeg := (Real.rpow_inv_natCast_pow d.cast_nonneg fldDeg_pos.ne').ge.trans <| by
  gcongr; simpa [side] using (Nat.lt_floor_add_one _).le
theorem side_le (p : 0 < d) : (side d : ℝ) ^ fldDeg ≤ 2 ^ fldDeg * d := by
  have := Real.one_le_rpow (x := d) (z := (fldDeg : ℝ)⁻¹) (mod_cast p) (by positivity)
  rw [← Real.rpow_inv_natCast_pow d.cast_nonneg fldDeg_pos.ne', ← mul_pow, side]; gcongr
  push_cast; linarith [Nat.floor_le (zero_le_one.trans this)]

theorem exists_root {k : ℕ} (p : (0 : ℝ) < k) (y t : UnitAddCircle) : ∃ s, k • s = t ∧ ‖y - s‖ ≤ 1 / k := by
  obtain ⟨r, m, e⟩ := AddCircle.eq_coe_Ico (k • y - t)
  refine ⟨y - (r / k : ℝ), by rw [smul_sub, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ p.ne', e, sub_sub_cancel], ?_⟩
  grw [sub_sub_cancel, QuotientAddGroup.norm_mk_le_norm, Real.norm_of_nonneg (div_nonneg m.1 p.le), m.2]

theorem exists_digits {k : ℕ} (p : (0 : ℝ) < k) : ∀ {n} (y : Fin n → UnitAddCircle), ∃ t, ∀ i, ‖y i - k ^ i.1 • t‖ ≤ 1 / k
  | 0, _ => by simp
  | n + 1, y => by
    obtain ⟨t, h⟩ := exists_digits p fun i => y i.succ
    obtain ⟨s, rfl, l⟩ := exists_root p (y 0) t
    exact ⟨s, Fin.cases (by simpa using l) (by simpa [pow_succ, mul_smul] using h)⟩

theorem norm_le_torus : ∃ C > 0, ∀ θ, ‖θ‖ ≤ C * ‖torus θ‖ := by
  obtain ⟨C, o, h⟩ := periods.equivFunL.symm.toContinuousLinearMap.bound
  refine ⟨C, o, fun θ => ?_⟩
  have (y : UnitAddCircle) : ∃ r : ℝ, r = y ∧ ‖r‖ = ‖y‖ := QuotientAddGroup.induction_on y fun x => ⟨x - round x, by simp, UnitAddCircle.norm_eq.symm⟩
  choose r e l using fun i => this (torus θ i)
  nth_rw 1 [show θ = ofArch (periods.equivFun.symm r) from torus.injective (funext fun i => by
    rw [torus_ofArch, ← periods.equivFun_apply, LinearEquiv.apply_symm_apply, e])]
  grw [ofArch_apply, norm_coe_le, Adele.norm_inf, show ‖periods.equivFun.symm r‖ ≤ _ from h r]
  gcongr; exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (l i).trans_le (norm_le_pi_norm ..)

theorem exists_near : ∃ C > 0, ∀ d > 0, ∀ θ, ∃ i : ℕ, ‖θ - spot d i‖ ≤ C / side d := by
  obtain ⟨C, c, h⟩ := norm_le_torus
  refine ⟨C * (1 + 2 ^ fldDeg), by positivity, fun d p θ => ?_⟩
  have k := side_pos d
  obtain ⟨t, near⟩ := exists_digits k (torus θ)
  obtain ⟨s, e, l⟩ := exists_root (k := d) (mod_cast p) t 0
  obtain ⟨i, -, rfl⟩ := (AddCircle.nsmul_eq_zero_iff p).1 e
  refine ⟨i, (h _).trans ?_⟩
  rw [mul_div_assoc]; gcongr
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have : (side d : ℝ) ^ (j.1 + 1) ≤ _ := (pow_le_pow_right₀ (by simp [side]) j.2).trans (side_le p)
  simp only [map_sub, spot_def, spiral, AddMonoidHom.mk'_apply, torus.apply_symm_apply, Pi.sub_apply, mul_one] at l ⊢
  grw [norm_sub_le_norm_sub_add_norm_sub _ (side d ^ j.1 • t), near, ← smul_sub, norm_nsmul_le, l]
  push_cast; field_simp; linear_combination this

theorem exists_domain {H : Type} [AddCommGroup H] [Finite H] (σ : H →+ Angle) (inj : (σ : _ → _).Injective) {r} (p : 0 < r) (h : ∀ θ, ∃ a, ‖θ - σ a‖ ≤ r) :
    ∃ f : Angle → H, (∀ a, MeasurableSet {θ | f θ = a}) ∧ (∀ᵐ θ, ∀ᶠ φ in 𝓝 θ, f φ = f θ) ∧ ∀ θ, ‖θ - σ (f θ)‖ ≤ 2 * r ∧ ∀ a, f (θ + σ a) = f θ + a := by
  classical
  obtain ⟨u, q, small⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 <| nhdsWithin_le_nhds <| (eventually_le_nhds p).and <|
    eventually_all.2 fun a : {a : H // a ≠ 0} => eventually_lt_nhds (half_pos (norm_pos_iff.2 ((map_ne_zero_iff σ inj).2 a.2)))
  obtain ⟨ε, null, m⟩ := ((Measure.countable_meas_level_set_pos (μ := (volume : Measure Angle)) measurable_norm).dense_compl ℝ).exists_between q
  have : Nonempty (Metric.closedBall (0 : Angle) r) := ⟨0, by simp [p.le]⟩
  obtain ⟨x, dense⟩ := TopologicalSpace.exists_dense_seq (Metric.closedBall (0 : Angle) r)
  have ex θ : ∃ j a, ‖θ - σ a - x j‖ < ε := have ⟨a, l⟩ := h θ
    (dense.exists_dist_lt ⟨θ - σ a, by simpa⟩ m.1).imp fun _ l => ⟨a, (dist_eq_norm ..).symm.trans_lt l⟩
  choose f mem using fun θ => Nat.find_spec (ex θ)
  have key θ a : f θ = a ↔ ∃ j, ‖θ - σ a - x j‖ < ε ∧ ∀ i < j, ∀ b, ε ≤ ‖θ - σ b - x i‖ := by
    refine ⟨fun e => ⟨_, e ▸ mem θ, fun i l => by simpa using Nat.find_min _ l⟩, fun ⟨j, l, h⟩ => by_contra fun n => ?_⟩
    obtain rfl := (Nat.find_eq_iff (ex θ)).2 ⟨⟨a, l⟩, by simpa⟩
    have := norm_sub_le (θ - σ a - x (Nat.find (ex θ))) (θ - σ (f θ) - x (Nat.find (ex θ)))
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left, ← map_sub] at this
    linarith [mem θ, (small m).2 ⟨_, sub_ne_zero.2 n⟩]
  refine ⟨f, fun a => by simp only [key]; measurability, ?_, fun θ => ⟨?_, fun a => ?_⟩⟩
  · have (y : Angle) : ∀ᵐ θ, ‖θ - y‖ ≠ ε := (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae (p := (‖·‖ ≠ ε)) (by simpa [ae_iff] using null)
    filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 fun a => this (σ a + x j)] with θ n
    obtain ⟨j, l, h⟩ := (key θ _).1 rfl
    have c a j : ContinuousAt (‖· - σ a - x j‖) θ := by fun_prop
    filter_upwards [(c _ _).eventually_lt_const l, (Set.finite_Iio j).eventually_all.2 fun i l => eventually_all.2 fun a =>
      (c a i).eventually_const_le ((h i l a).lt_of_ne' (by simpa only [sub_sub] using n i a))] with φ a b using (key ..).2 ⟨j, a, b⟩
  · linarith [mem θ, (small m).1, norm_sub_norm_le (θ - σ (f θ)) (x (Nat.find (ex θ))), mem_closedBall_zero_iff.1 (x (Nat.find (ex θ))).2]
  · obtain ⟨j, l, h⟩ := (key θ _).1 rfl
    exact (key ..).2 ⟨j, by simpa, fun i l b => by simpa [sub_sub_eq_add_sub] using h i l (b - a)⟩

theorem exists_index : ∃ C > 0, ∀ d, ∃ f : Angle → ℕ, Measurable f ∧ (∀ᵐ θ, ∀ᶠ φ in 𝓝 θ, f φ = f θ) ∧ f 0 = 0 ∧
    (0 < d → ∀ θ, f θ < d ∧ ‖θ - spot d (f θ)‖ ≤ C / side d ∧ ∀ i : ℕ, f (θ + spot d i) = (f θ + i) % d) := by
  obtain ⟨C, c, h⟩ := exists_near
  refine ⟨4 * C, by positivity, fun d => ?_⟩
  obtain rfl | _ := eq_zero_or_neZero d
  · exact ⟨fun _ => 0, by simp⟩
  obtain ⟨f, m, ae, h⟩ := exists_domain ((spiral d).comp (ZMod.toAddCircle (N := d))) (spiral_injective.comp (ZMod.toAddCircle_injective d))
    (div_pos c (side_pos d)) fun θ => have ⟨i, l⟩ := h d (NeZero.pos d) θ; ⟨i, by rwa [spot_eq] at l⟩
  refine ⟨fun θ => (f θ - f 0).val, (measurable_of_finite fun a => (a - f 0).val).comp (measurable_to_countable' m),
    ae.mono fun _ h => h.mono (by simp +contextual), by simp, fun _ θ => ⟨ZMod.val_lt _, ?_, fun i => ?_⟩⟩
  · have a := (h θ).1; have b := (h 0).1
    simp only [AddMonoidHom.comp_apply, zero_sub, norm_neg] at a b
    grw [spot_eq, ZMod.natCast_zmod_val, map_sub, map_sub, ← sub_add, norm_add_le]; linear_combination a + b
  · have := (h θ).2 i
    rw [AddMonoidHom.comp_apply, ← spot_eq] at this
    simp [this, add_sub_right_comm, ZMod.val_add]

irreducible_def mesh (d : ℕ) : ℝ := exists_index.choose / side d
theorem mesh_pos (d) : 0 < mesh d := mesh_def d ▸ div_pos exists_index.choose_spec.1 (side_pos d)
theorem tendsto_mesh : Tendsto mesh atTop (𝓝 0) := by
  have := fldDeg_pos
  exact (((tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)).comp <| tendsto_nat_floor_atTop.comp <|
    (tendsto_rpow_atTop (y := (fldDeg : ℝ)⁻¹) (by positivity)).comp tendsto_natCast_atTop_atTop).congr fun d => (mesh_def d).symm

irreducible_def index (d : ℕ) (θ : Angle) : ℕ := (exists_index.choose_spec.2 d).choose θ
def tile (d i : ℕ) : Set Angle := index d ⁻¹' {i}

theorem index_spec (d) : Measurable (index d) ∧ (∀ᵐ θ, ∀ᶠ φ in 𝓝 θ, index d φ = index d θ) ∧ index d 0 = 0 ∧
    (0 < d → ∀ θ, index d θ < d ∧ ‖θ - spot d (index d θ)‖ ≤ mesh d ∧ ∀ i : ℕ, index d (θ + spot d i) = (index d θ + i) % d) := by
  rw [funext (index_def d), mesh_def]; exact (exists_index.choose_spec.2 d).choose_spec

@[simp] theorem mem_tile {θ} : θ ∈ tile d i ↔ index d θ = i := .rfl
theorem index_lt (p : 0 < d) (θ) : index d θ < d := ((index_spec d).2.2.2 p θ).1
theorem norm_sub_spot (p : 0 < d) (θ) : ‖θ - spot d (index d θ)‖ ≤ mesh d := ((index_spec d).2.2.2 p θ).2.1
theorem index_add (p : 0 < d) (θ) (i : ℕ) : index d (θ + spot d i) = (index d θ + i) % d := ((index_spec d).2.2.2 p θ).2.2 i
@[simp] theorem index_zero : index d 0 = 0 := (index_spec d).2.2.1
theorem index_spot (l : i < d) : index d (spot d i) = i := by simpa [Nat.mod_eq_of_lt l] using index_add l.pos 0 i
theorem tile_eq (l : i < d) : tile d i = (· - spot d i) ⁻¹' tile d 0 := by
  ext θ
  have e := index_add l.pos (θ - spot d i) i
  have := Nat.add_modEq_right_iff (n := d) (a := index d (θ - spot d i)) (b := i)
  rwa [Nat.ModEq, ← e, sub_add_cancel, Nat.mod_eq_of_lt l, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt (index_lt l.pos _)] at this
theorem exists_spot (p : 0 < d) (θ) : ∃ i < d, ∃ φ, ‖φ‖ ≤ mesh d ∧ θ = spot d i + φ := ⟨_, index_lt p θ, _, norm_sub_spot p θ, by simp⟩
@[fun_prop] theorem measurable_index : Measurable (index d) := (index_spec d).1
@[measurability] theorem measurableSet_tile : MeasurableSet (tile d i) := measurable_index trivial
theorem ae_index : ∀ᵐ θ, ∀ᶠ φ in 𝓝 θ, index d φ = index d θ := (index_spec d).2.1
theorem volume_frontier_tile : volume (frontier (tile d i)) = 0 := measure_eq_zero_iff_ae_notMem.2 <| (ae_index (d := d)).mono fun _ h m =>
  have ⟨_, a, b⟩ := mem_closure_iff_nhds.1 m.1 _ h
  m.2 (mem_interior_iff_mem_nhds.2 (h.mono fun _ e => e.trans (a.symm.trans b)))

theorem volume_tile (l : i < d) : volume.real (tile d i) = 1 / d := by
  have e {i} (l : i < d) : volume.real (tile d i) = volume.real (tile d 0) := by simp [tile_eq l, Measure.real, sub_eq_add_neg]
  have := (sum_congr rfl fun _ m => (e (mem_range.1 m)).symm).trans (sum_measureReal_preimage_singleton (range d) fun _ _ => measurableSet_tile)
  exact (e l).trans (eq_one_div_of_mul_eq_one_right (by simpa [Set.preimage, index_lt l.pos] using this))

theorem index_eq_sum (p : 0 < d) (f : ℕ → E) (θ) : f (index d θ) = ∑ i ∈ range d, (tile d i).indicator (fun _ => f i) θ := by
  classical simp [Set.indicator_apply, index_lt p]
theorem integrable_index (p : 0 < d) (f : ℕ → E) : Integrable fun θ => f (index d θ) := by
  simp only [index_eq_sum p f]; exact integrable_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_tile
theorem integral_index (p : 0 < d) (f : ℕ → E) : ∫ θ, f (index d θ) = (d : ℝ)⁻¹ • ∑ i ∈ range d, f i := by
  simp only [index_eq_sum p f]
  rw [integral_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_tile, smul_sum]
  exact sum_congr rfl fun i m => by rw [integral_indicator_const _ measurableSet_tile, volume_tile (mem_range.1 m), one_div]

theorem card_le_volume {P : ℕ → Prop} [DecidablePred P] {S : Set Angle} (h : 0 < d → ∀ θ, P (index d θ) → θ ∈ S) : #{i ∈ range d | P i} ≤ d * volume.real S := by
  obtain rfl | p := d.eq_zero_or_pos; simp
  have := ((sum_congr rfl fun _ m => (volume_tile (mem_range.1 (mem_filter.1 m).1)).symm).trans
    (sum_measureReal_preimage_singleton {i ∈ range d | P i} fun _ _ => measurableSet_tile)).trans_le (measureReal_mono (s₂ := S) fun θ m => h p θ (by simp_all))
  rwa [sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀' (by positivity)] at this

theorem card_near (c : ℝ) : ∃ C : ℕ, ∀ d θ, #{i ∈ range d | ‖θ - spot d (i : ℕ)‖ ≤ c * mesh d} ≤ C := by
  obtain ⟨C, p, h⟩ := volume_closedBall_le
  refine ⟨⌈C * ((|c| + 1) * exists_index.choose) ^ fldDeg⌉₊, fun d θ => (Nat.cast_le (α := ℝ)).1 ?_⟩
  have := mesh_pos d; have := side_pos d; have := exists_index.choose_spec.1
  grw [card_le_volume (S := Metric.closedBall θ ((|c| + 1) * mesh d)) fun p φ l => (dist_triangle_right _ _ (spot d (index d φ))).trans (by
    grw [dist_eq_norm, dist_eq_norm, l, norm_sub_spot p, ← le_abs_self]; linarith), h _ _ (by positivity), ← Nat.le_ceil, le_side d, mesh_def, ← mul_div_assoc, div_pow]
  field_simp; rfl

open Classical in
theorem eventually_interior (m : ℕ) (c : ℝ) {η : ℝ} (p : 0 < η) : ∀ᶠ d in atTop, ∀ θ,
    #{j ∈ range d | ∃ φ, ‖φ‖ ≤ c * mesh d ∧ index m (θ + spot d (j : ℕ) + φ) ≠ index m (θ + spot d j)} ≤ d * η := by
  let S (r : ℝ) := ⋃ (y) (z) (_ : index m y ≠ index m z), Metric.ball y r ∩ Metric.ball z r
  have := tendsto_measure_biInter_gt (μ := volume) (s := S) (a := 0)
    (fun _ _ => (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball.inter Metric.isOpen_ball).nullMeasurableSet)
    (fun _ _ _ _ => by unfold S; gcongr) ⟨1, by simp⟩
  rw [measure_eq_zero_iff_ae_notMem (s := ⋂ r > 0, S r).2 <| (ae_index (d := m)).mono fun θ h k => by
    obtain ⟨r, q, h⟩ := Metric.eventually_nhds_iff.1 h
    obtain ⟨y, z, n, a, b⟩ := by simpa only [S, Set.mem_iUnion] using Set.mem_iInter₂.1 k r q
    exact n ((h (Metric.mem_ball'.1 a)).trans (h (Metric.mem_ball'.1 b)).symm)] at this
  obtain ⟨r, l, q⟩ := ((this.eventually_le_const (ENNReal.ofReal_pos.2 p)).and self_mem_nhdsWithin).exists
  filter_upwards [(tendsto_mesh.const_mul (c + 1)).eventually_lt_const (u := r) (by simpa), tendsto_mesh.eventually_lt_const q] with d a b θ
  grw [← ENNReal.toReal_le_of_le_ofReal p.le l, Function.comp, ← measure_preimage_add _ θ]
  refine card_le_volume fun p ψ ⟨φ, l, n⟩ => Set.mem_preimage.2 (Set.mem_iUnion₂.2 ⟨_, _, Set.mem_iUnion.2 ⟨n, ?_, ?_⟩⟩)
  · grw [mem_ball_iff_norm, ← sub_sub, add_sub_add_left_eq_sub, norm_sub_le, norm_sub_spot p]; linarith
  · simpa [dist_eq_norm] using (norm_sub_spot p ψ).trans_lt b

theorem norm_riemann_le (p : 0 < d) {f : Angle → E} {η : ℝ} (h : Integrable f) (l : ∀ θ φ, ‖θ - φ‖ ≤ mesh d → ‖f θ - f φ‖ ≤ η) :
    ‖(∫ θ, f θ) - (d : ℝ)⁻¹ • ∑ i ∈ range d, f (spot d i)‖ ≤ η := by
  rw [← integral_index p, ← integral_sub h (integrable_index p fun i => f (spot d i))]
  simpa using norm_integral_le_of_norm_le_const (μ := volume) (.of_forall fun θ => l _ _ (norm_sub_spot p θ))

theorem eventually_riemann {f : Angle → E} (c : Continuous f) {η : ℝ} (p : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ φ, ‖(∫ θ, f θ) - (d : ℝ)⁻¹ • ∑ i ∈ range d, f (spot d i + φ)‖ ≤ η := by
  obtain ⟨δ, q, near⟩ := Metric.uniformContinuous_iff_le.1 (CompactSpace.uniformContinuous_of_continuous c) η p
  simp only [dist_eq_norm] at near
  filter_upwards [eventually_gt_atTop 0, tendsto_mesh.eventually_le_const q] with d p l φ
  rw [← integral_add_right_eq_self f φ]
  exact norm_riemann_le (f := fun θ => f (θ + φ)) p (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
    fun _ _ h => near (by simpa using h.trans l)

theorem tendsto_riemann {f : Angle → E} (c : Continuous f) :
    Tendsto (fun d : ℕ => (d : ℝ)⁻¹ • ∑ i ∈ range d, f (spot d i)) atTop (𝓝 (∫ θ, f θ)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ p => (eventually_riemann c p).mono fun _ h => mem_closedBall_iff_norm'.2 (by simpa using h 0)

end RankTwoForms.Angle
