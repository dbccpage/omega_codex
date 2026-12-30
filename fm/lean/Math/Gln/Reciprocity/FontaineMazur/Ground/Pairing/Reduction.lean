import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Basic

noncomputable section

open Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory

open Bundle Pairing

variable {Λ : DepthSpace} {E : Bundle Λ} {x : RealFiltration E.Sub} {δ η : Λ} {R a b c ε : ℝ}

namespace Pairing

theorem slice_inf_const (x : RealFiltration E.Sub) (hb : b ≤ c) (ha : c ≤ a) :
    slice x b a ⊓ const (c - b) = slice x b c := by
  ext t
  simp only [step_inf, step_slice, step_const]
  split_ifs <;> first | (exfalso; linarith) | simp

theorem slice_sup_const (x : RealFiltration E.Sub) (hb : b ≤ c) (a : ℝ) :
    slice x b a ⊔ const (c - b) = (slice x c a).translate (c - b) := by
  ext t
  simp only [step_sup, step_translate, step_slice, step_const, show t - (c - b) + c = t + b by ring]
  split_ifs <;> first | (exfalso; linarith) | simp

theorem pairing_slice_halving (hδ : 0 ≤ δ) (y x : RealFiltration E.Sub) (hb : b ≤ c) (ha : c ≤ a) :
    pairing δ y (slice x b c) + pairing δ y (slice x c a) ≤ 2 * pairing ((2⁻¹ : ℝ) • δ) y (slice x b a) := by
  have := (withoutContact_inf_sup hδ (slice x b a) (c - b)).concave hδ (s := 2⁻¹) (t := 2⁻¹) (by norm_num) y
  rw [← EuclideanCone.smul_coneAdd, inf_coneAdd_sup, slice_inf_const x hb ha, slice_sup_const x hb,
    pairing_smul_right hδ, pairing_translate_right hδ, pairing_translate_right (smul_nonneg (NNReal.coe_nonneg _) hδ),
    size_smul] at this
  push_cast at this
  linarith

theorem pairing_slice_le_add (hδ : 0 ≤ δ) (S : E.Sub) (x : RealFiltration E.Sub) (hb : b ≤ c) (ha : c ≤ a) :
    pairing δ (indicator S) (slice x b a) ≤ pairing δ (indicator S) (slice x b c) + pairing δ (indicator S) (slice x c a) := by
  have hx := isBounded_slice x b a
  have := Lat.vol_add_vol_le (filtLat δ (slice x b a)) ((c - b) • δ +ᵥ E.o) S
  rw [← filtLat_inf_const hδ hx, ← filtLat_sup_const hδ hx, slice_inf_const x hb ha, slice_sup_const x hb,
    filtLat_translate hδ (isBounded_slice ..), Lat.vadd_vol, Lat.vadd_vol, Lat.o_vol] at this
  simp only [pairing_indicator_eq_vol hδ (isBounded_slice ..)]
  linarith

theorem pairing_indicator_reduce (h : 0 < δ) (S T : E.Sub) :
    pairing δ (indicator S) (indicator T) = size δ * val (E.reduce h S ⊓ E.reduce h T) := by
  rw [pairing_indicator_indicator h.le, val_reduce_inf_reduce, mul_add, mul_div_cancel₀ _ (size_pos h).ne']

theorem pairing_sub_inner_reduce (hδ : 0 ≤ δ) (h : 0 < η) (hx : x.IsBounded R) (y : RealFiltration E.Sub) :
    pairing δ y x - size δ * ⟪y.map (E.reduce h), x.map (E.reduce h)⟫ =
      ∫ a, (pairing δ (indicator (y.step a)) x - size δ * ⟪indicator (E.reduce h (y.step a)), x.map (E.reduce h)⟫) := by
  rw [pairing_eq_lovasz_vol hδ hx, inner_eq_lovasz, lovasz, lovasz, ← integral_const_mul,
    ← integral_sub (y.integrable_layerCakeIntegrand (Lat.exists_lipschitzWith_vol _).choose_spec)
      ((integrable_layerCakeIntegrand_inner_indicator _ _).const_mul _)]
  congr 1 with a
  by_cases ha : a ≤ 0 <;> simp [layerCakeIntegrand, ha, inner_indicator_top, inner_indicator_bot, val_filtLat hδ hx,
    pairing_indicator_eq_vol hδ hx, step_map, mean_map]
  ring

end Pairing

theorem inner_reduce_le_pairing (hδ : 0 ≤ δ) (h : 0 < R • δ) (ge : const b ≤ x) (le : x ≤ const (b + R))
    (y : RealFiltration E.Sub) : size δ * ⟪y.map (E.reduce h), x.map (E.reduce h)⟫ ≤ pairing δ y x := by
  have hR : 0 < R := pos_of_mul_pos_left (size_smul R δ ▸ size_pos h) (size_nonneg hδ)
  have hx : x.IsBounded (|b| + R) := ⟨(Pairing.const_mono (by linarith [neg_abs_le b])).trans ge,
    le.trans (Pairing.const_mono (by linarith [le_abs_self b]))⟩
  rw [← sub_nonneg, pairing_sub_inner_reduce hδ h hx]
  refine integral_nonneg fun a => sub_nonneg.2 ?_
  generalize y.step a = S
  have key := integral_le_of_halving (F := fun b a => (a - b) * pairing ((R / (a - b)) • δ) (indicator S) (slice x b a))
    (m := fun t => size (R • δ) * val (E.reduce h S ⊓ E.reduce h (x.step t)))
    (fun _ _ le => mul_le_mul_of_nonneg_left (val_mono (inf_le_inf_left _ (reduce_mono h (x.antitone_step le))))
      (size_pos h).le)
    (fun b a lt => by
      have gap := sub_pos.2 lt
      have := pairing_slice_halving (smul_nonneg (a := R / ((a - b) / 2)) (by positivity) hδ) (indicator S) x
        (b := b) (c := (a + b) / 2) (a := a) (by linarith) (by linarith)
      rw [smul_smul, show 2⁻¹ * (R / ((a - b) / 2)) = R / (a - b) by field_simp] at this
      rw [show (a + b) / 2 - b = (a - b) / 2 by ring, show a - (a + b) / 2 = (a - b) / 2 by ring]
      linarith [mul_le_mul_of_nonneg_left this gap.le])
    (fun b a lt => by
      have gap := sub_pos.2 lt
      obtain ⟨r, e⟩ : ∃ r : ℝ≥0, r = a - b := ⟨⟨_, gap.le⟩, rfl⟩
      have hη := smul_nonneg (div_pos hR gap).le hδ
      have := pairing_mono_right hη (indicator_mono (bot_le (a := S))) (slice_mem_Icc x e).1
      rw [pairing_smul_right hη, smul_smul, e, mul_div_cancel₀ _ gap.ne', pairing_indicator_reduce h] at this
      exact mul_le_mul_of_nonneg_left this gap.le)
    (lt_add_of_pos_right b hR)
  rw [add_sub_cancel_left, div_self hR.ne', one_smul, slice, inf_eq_left.2 le, sup_eq_left.2 ge,
    pairing_translate_right hδ, mean_indicator, intervalIntegral.integral_const_mul, size_smul, mul_assoc] at key
  rw [inner_indicator_eq_lovasz_val_inf, lovasz_eq_intervalIntegral (lipschitzWith_val_inf _) (x := x.map (E.reduce h))
    (le_add_of_nonneg_right hR.le (a := b)) (const_le_iff.2 fun t ht => by simp [step_map, const_le_iff.1 ge t ht])
    (le_const_iff.2 fun t ht => by simp [step_map, le_const_iff.1 le t ht])]
  simp only [inf_top_eq, inf_bot_eq, Red.val_bot, sub_zero, val_reduce, step_map]
  linarith [le_of_mul_le_mul_left key hR]

theorem pairing_le_inner_reduce (h : 0 < δ) {N : ℕ} (hx : x.HasIntegerJumps N) (y : RealFiltration E.Sub) :
    pairing δ y x ≤ size δ * ⟪y.map (E.reduce h), x.map (E.reduce h)⟫ := by
  rw [← sub_nonpos, pairing_sub_inner_reduce h.le h hx.isBounded]
  refine integral_nonpos fun a => sub_nonpos.2 ?_
  generalize y.step a = S
  have key (n : ℕ) : pairing δ (indicator S) (slice x (N - n) N) ≤
      size δ * ∑ j ∈ Finset.range n, val (E.reduce h S ⊓ E.reduce h (x.step (N - j))) := by
    induction n with
    | zero =>
      have : slice x N N = 0 := by ext t; rw [step_slice, step_zero]; grind
      simp [this, pairing_zero_right h.le]
    | succ n ih =>
      have e : slice x (N - (n + 1)) (N - n) = indicator (x.step (N - n)) := by
        ext t
        rw [step_slice, step_indicator, show (N : ℝ) - n - (N - (n + 1)) = 1 by ring]
        split_ifs <;> try rfl
        rw [← hx.step_ceil, (Int.ceil_eq_iff (z := N - n)).2 ⟨by push_cast; linarith, by push_cast; linarith⟩]
        simp
      have := pairing_slice_le_add h.le S x (b := N - (n + 1)) (c := N - n) (a := N) (by linarith) (by simp)
      rw [e, pairing_indicator_reduce h] at this
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith
  have := key (2 * N)
  rw [show (N : ℝ) - (2 * N : ℕ) = -N by push_cast; ring, slice, inf_eq_left.2 (show x ≤ const N from hx.isBounded.2),
    sup_eq_left.2 (show const (-N) ≤ x from hx.isBounded.1), pairing_translate_right h.le, mean_indicator] at this
  rw [inner_indicator_eq_lovasz_val_inf, (hx.map _).lovasz_eq_sum (by simp)]
  simp only [inf_top_eq, val_reduce, step_map]
  linarith

theorem pairing_le_inner_reduce_add (hδ : 0 ≤ δ) (h : 0 < ε • δ) (y x : RealFiltration E.Sub) :
    pairing δ y x ≤ size δ * (⟪y.map (E.reduce h), x.map (E.reduce h)⟫ + 2 * ε * √E.dim * ‖y‖) := by
  have hε : 0 < ε := pos_of_mul_pos_left (size_smul ε δ ▸ size_pos h) (size_nonneg hδ)
  have key {η : Λ} (h : 0 < η) (x : RealFiltration E.Sub) :
      pairing η y x ≤ size η * (⟪y.map (E.reduce h), x.map (E.reduce h)⟫ + 2 * √E.dim * ‖y‖) := by
    refine le_of_tendsto_of_tendsto' (Pairing.tendsto_pairing_truncate h.le y x) (((tendsto_const_nhds.coneInner
      (((lipschitzWith_map _).continuous.tendsto x).comp x.tendsto_truncate)).add_const _).const_mul _) fun R => ?_
    have hx : (x.truncate R).IsBounded (⌈(R : ℝ)⌉₊ : ℕ) := (x.isBounded_truncate R).mono (Nat.le_ceil _)
    obtain ⟨z, hz, near⟩ : ∃ z : RealFiltration E.Sub, z.HasIntegerJumps ⌈(R : ℝ)⌉₊ ∧ dist (x.truncate R) z ≤ √E.dim :=
      ⟨hx.roundDown, hx.hasIntegerJumps_roundAt _, hx.dist_roundAt_le _⟩
    have := EuclideanCone.norm_nonneg y
    have := (size_pos h).le
    have h₁ := (filtrationPairing E h.le).pair_sub_pair_le_mul_dist_right y (x.truncate R) z
    have h₂ := EuclideanCone.inner_sub_inner_le (y.map (E.reduce h)) (z.map (E.reduce h)) ((x.truncate R).map (E.reduce h))
    grw [filtrationPairing_pair, near] at h₁
    grw [RealFiltration.norm_map, dist_map_le, dist_comm, near] at h₂
    simp only [Function.comp]
    linarith [pairing_le_inner_reduce h hz y, mul_le_mul_of_nonneg_left h₂ this]
  obtain ⟨r, e⟩ : ∃ r : ℝ≥0, r = ε⁻¹ := ⟨⟨_, (inv_pos.2 hε).le⟩, rfl⟩
  have := key h (r • x)
  rw [pairing_smul_right h.le, RealFiltration.map_smul, EuclideanCone.inner_smul_right, e, inv_smul_smul₀ hε.ne',
    size_smul] at this
  exact this.trans_eq (by field_simp)

theorem dist_reduce_sq_le_defect (hδ : 0 ≤ δ) (h : 0 < ε • δ) (x x' : RealFiltration E.Sub) :
    size δ * dist (x.map (E.reduce h)) (x'.map (E.reduce h)) ^ 2 ≤
      2 * defect δ x x' + size δ * (4 * ε * √E.dim * ‖x‖) := by
  rw [EuclideanCone.dist_sq_eq, RealFiltration.norm_map, RealFiltration.norm_map, defect]
  linarith [pairing_le_inner_reduce_add hδ h x x']

theorem defect_le_dist_reduce_sq (hδ : 0 ≤ δ) (h : 0 < R • δ) (ge : const b ≤ x) (le : x ≤ const (b + R))
    (y : RealFiltration E.Sub) :
    2 * defect δ y x ≤ size δ * dist (y.map (E.reduce h)) (x.map (E.reduce h)) ^ 2 := by
  rw [EuclideanCone.dist_sq_eq, RealFiltration.norm_map, RealFiltration.norm_map, defect]
  linarith [inner_reduce_le_pairing hδ h ge le y]

theorem val_step_sub_sq_le_defect (hδ : 0 < δ) (x x' : RealFiltration E.Sub) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    size δ * ((val (x.step (t + s)) - val (x'.step t)) * s ^ 2) ≤ 2 * defect δ x x' ∧
      size δ * ((val (x'.step (t + s)) - val (x.step t)) * s ^ 2) ≤ 2 * defect δ x x' := by
  have lim : Tendsto (fun ε : ℝ => 2 * defect δ x x' + size δ * (4 * ε * √E.dim * ‖x‖)) (𝓝[>] 0) (𝓝 (2 * defect δ x x')) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have pos {ε : ℝ} (hε : 0 < ε) : 0 < ε • δ := Depth.pos_of_size_pos (smul_nonneg hε.le hδ.le) (by simp [hε, size_pos hδ])
  have key {η : Λ} (h : 0 < η) (x x' : RealFiltration E.Sub) :
      (val (x.step (t + s)) - val (x'.step t)) * s ^ 2 ≤ dist (x.map (E.reduce h)) (x'.map (E.reduce h)) ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)) (relVal_mul_sq_le _ _ t hs)
    rw [← val_reduce h, ← val_reduce h (x'.step t), val_sub_val]
    exact sub_le_self _ (relVal_nonneg ..)
  constructor <;> refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => le_trans
    (mul_le_mul_of_nonneg_left ?_ (size_pos hδ).le) (dist_reduce_sq_le_defect hδ.le (pos hε) x x'))
  · exact key ..
  · rw [dist_comm]; exact key ..

end FontaineMazurTheory
