import Gln.Reciprocity.FontaineMazur.Ground.Pairing.LatticeTwistFiltration

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal ENNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory

open Bundle Pairing

variable {Λ : DepthSpace} {E : Bundle Λ} {x x' y u : RealFiltration E.Sub} {δ δ' : Λ} {R R' : ℝ}

def pairing (δ : Λ) (y x : RealFiltration E.Sub) : ℝ :=
  limUnder atTop fun R : ℝ≥0 => y.lovasz (filtLat δ (x.truncate R)).vol

def defect (δ : Λ) (x x' : RealFiltration E.Sub) : ℝ :=
  size δ * ((‖x‖ ^ 2 + ‖x'‖ ^ 2) / 2) - pairing δ x x'

def CongruentMod (δ : Λ) (x x' : RealFiltration E.Sub) : Prop := ∀ y, pairing δ y x = pairing δ y x'

theorem pairing_eq_lovasz_vol (hδ : 0 ≤ δ) (hx : x.IsBounded R) (y : RealFiltration E.Sub) :
    pairing δ y x = y.lovasz (filtLat δ x).vol :=
  Tendsto.limUnder_eq <| tendsto_const_nhds.congr' <| (eventually_ge_atTop R.toNNReal).mono fun r hr => by
    simp only [Pairing.truncate_eq_self (hx.mono (Real.toNNReal_le_iff_le_coe.1 hr))]

@[simp] theorem pairing_zero_depth (y x : RealFiltration E.Sub) : pairing 0 y x = 0 :=
  Tendsto.limUnder_eq <| by simp [filtLat_zero_depth (x.isBounded_truncate _), lovasz, layerCakeIntegrand]

theorem Pairing.pairing_eq_tower (h : 0 < δ) (y x : RealFiltration E.Sub) :
    pairing δ y x = size δ * (tower E h).pair y x := by
  have cont : Continuous ((tower E h).pair y) := (LipschitzWith.of_dist_le' (K := ‖y‖) fun x x' => by
    simpa [Real.dist_eq] using (tower E h).abs_pair_sub_le y y x x').continuous
  exact ((((cont.tendsto x).comp x.tendsto_truncate).const_mul _).congr
    fun R => size_mul_tower h (x.isBounded_truncate R) y).limUnder_eq

variable (E) in
theorem exists_filtrationPairing (hδ : 0 ≤ δ) :
    ∃ B : FiltrationPairing E.Sub (size δ), B.pair = pairing δ := by
  rcases hδ.eq_or_lt with rfl | h
  · exact ⟨.sum (∅ : Finset Empty) (μ := 0) (fun i => i.elim) (by simp), by ext; rw [pairing_zero_depth]; rfl⟩
  · refine ⟨(tower E h).scale 1 (size_nonneg hδ) (by simp), ?_⟩
    ext y x
    change size δ * (tower E h).pair y ((1 : ℝ≥0) • x) = _
    rw [pairing_eq_tower h, RealFiltration.one_smul]

variable (E) in
def filtrationPairing (hδ : 0 ≤ δ) : FiltrationPairing E.Sub (size δ) where
  pair := pairing δ
  weight_nonneg := size_nonneg hδ
  inner_le := by obtain ⟨B, e⟩ := exists_filtrationPairing E hδ; rw [← e]; exact B.inner_le
  zero_right := by obtain ⟨B, e⟩ := exists_filtrationPairing E hδ; rw [← e]; exact B.zero_right
  smul_left := by obtain ⟨B, e⟩ := exists_filtrationPairing E hδ; rw [← e]; exact B.smul_left
  four_points := by obtain ⟨B, e⟩ := exists_filtrationPairing E hδ; rw [← e]; exact B.four_points
  eq_lovasz := by obtain ⟨B, e⟩ := exists_filtrationPairing E hδ; simp only [← e]; exact B.eq_lovasz
  monotone_sub := by obtain ⟨B, e⟩ := exists_filtrationPairing E hδ; simp only [← e]; exact B.monotone_sub

@[simp] theorem filtrationPairing_pair (hδ : 0 ≤ δ) : (filtrationPairing E hδ).pair = pairing δ := rfl

@[simp] theorem filtrationPairing_defect (hδ : 0 ≤ δ) : (filtrationPairing E hδ).defect = defect δ := rfl

theorem _root_.Filter.Tendsto.pairing {ι : Type*} {l : Filter ι} {v w : ι → RealFiltration E.Sub}
    (hv : Tendsto v l (𝓝 y)) (hw : Tendsto w l (𝓝 x)) (hδ : 0 ≤ δ) :
    Tendsto (fun i => pairing δ (v i) (w i)) l (𝓝 (pairing δ y x)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun i => (filtrationPairing E hδ).abs_pair_sub_le (v i) y (w i) x) <| by
      simpa [EuclideanCone.norm_def] using
        (((hw.dist (tendsto_const_nhds (x := 0))).const_mul (size δ)).mul (tendsto_iff_dist_tendsto_zero.1 hv)).add
          (((tendsto_iff_dist_tendsto_zero.1 hw).const_mul (size δ)).const_mul ‖y‖)

theorem Pairing.tendsto_defect {ι : Type*} {l : Filter ι} {v w : ι → RealFiltration E.Sub}
    (hv : Tendsto v l (𝓝 y)) (hw : Tendsto w l (𝓝 x)) (hδ : 0 ≤ δ) :
    Tendsto (fun i => defect δ (v i) (w i)) l (𝓝 (defect δ y x)) :=
  (((((hv.dist tendsto_const_nhds).pow 2).add ((hw.dist tendsto_const_nhds).pow 2)).div_const 2).const_mul _).sub
    (hv.pairing hw hδ)

theorem Pairing.tendsto_pairing_truncate (hδ : 0 ≤ δ) (y x : RealFiltration E.Sub) :
    Tendsto (fun R => pairing δ y (x.truncate R)) atTop (𝓝 (pairing δ y x)) :=
  tendsto_const_nhds.pairing x.tendsto_truncate hδ

theorem pairing_indicator_eq_vol (hδ : 0 ≤ δ) (hx : x.IsBounded R) (S : E.Sub) :
    pairing δ (indicator S) x = (filtLat δ x).vol S := by
  simp [pairing_eq_lovasz_vol hδ hx, lovasz_indicator]

theorem pairing_indicator_indicator (hδ : 0 ≤ δ) (S T : E.Sub) :
    pairing δ (indicator S) (indicator T) = size δ * val (S ⊓ T) + contact δ S T := by
  rw [pairing_indicator_eq_vol hδ (Pairing.isBounded_indicator T), filtLat_indicator hδ, Lat.vadd_vol, Sub.red_vol hδ,
    contact, relVal]
  ring

theorem pairing_mono_right (hδ : 0 ≤ δ) (hy : 0 ≤ y) (le : x ≤ x') : pairing δ y x ≤ pairing δ y x' := by
  have := (filtrationPairing E hδ).monotone_sub le hy
  simp only [EuclideanCone.BusemannPairing.zero_left, sub_self, sub_nonneg] at this
  exact this

theorem StepsWithoutContact.pairing_eq (zero : StepsWithoutContact δ y x) (hδ : 0 ≤ δ) :
    pairing δ y x = size δ * ⟪y, x⟫ := by
  rcases hδ.eq_or_lt with rfl | h
  · simp
  · rw [pairing_eq_tower h, tower_eq_inner h zero]

theorem StepsWithoutContact.concave (zero : StepsWithoutContact δ x x') (hδ : 0 ≤ δ) {s t : ℝ≥0} (sum : s + t = 1)
    (y : RealFiltration E.Sub) : s * pairing δ y x + t * pairing δ y x' ≤ pairing δ y (s • x ∔ t • x') := by
  rcases hδ.eq_or_lt with rfl | h
  · simp
  · simp only [pairing_eq_tower h]
    linarith [mul_le_mul_of_nonneg_left (tower_concave h zero sum y) (size_nonneg hδ)]

theorem StepsWithoutContact.symm (zero : StepsWithoutContact δ y x) (hδ : 0 ≤ δ) : StepsWithoutContact δ x y :=
  fun a b s hs => (contact_comm (smul_nonneg hs hδ) ..).trans (zero b a s hs)

theorem StepsWithoutContact.of_comparable (hδ : 0 ≤ δ) (h : ∀ a b, y.step a ≤ x.step b ∨ x.step b ≤ y.step a) :
    StepsWithoutContact δ y x := fun a b _ hs =>
  (h a b).elim (contact_of_le · _) fun le => (contact_comm (smul_nonneg hs hδ) ..).trans (contact_of_le le _)

theorem dist_filtLat_le_defect (hδ : 0 ≤ δ) (hx : x.IsBounded R) (hx' : x'.IsBounded R') :
    dist (filtLat δ x) (filtLat δ x') ≤ √(E.dim * size δ * (2 * defect δ x x')) := by
  rcases hδ.eq_or_lt with rfl | h
  · simp [filtLat_zero_depth hx, filtLat_zero_depth hx']
  have := dist_filtLat_sq_le h (R := |max R R'|) (hx.mono ((le_max_left ..).trans (le_abs_self _)))
    (hx'.mono ((le_max_right ..).trans (le_abs_self _))) (abs_nonneg _)
  rw [div_pow, div_le_iff₀ (pow_pos (size_pos h) 2)] at this
  refine Real.le_sqrt_of_sq_le (this.trans_eq ?_)
  rw [defect, pairing_eq_tower h]; ring

theorem Pairing.eventually_step_truncate (x : RealFiltration E.Sub) (t : ℝ) :
    ∀ᶠ R in atTop, (x.truncate R).step t = x.step t := by
  filter_upwards [(NNReal.tendsto_coe_atTop.2 tendsto_id).eventually_gt_atTop |t|] with R hR
  have := abs_lt.1 hR
  exact (step_truncate ..).trans ((if_neg this.1.not_ge).trans (if_pos this.2.le))

theorem lengthMod_step_add_le_defect (hδ : 0 ≤ δ) (x x' : RealFiltration E.Sub) (t t' : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    lengthMod (s • δ) (x.step t) (x'.step (t - s)) + lengthMod (s • δ) (x'.step t') (x.step (t' - s)) ≤
      √(E.dim * size δ * (2 * defect δ x x')) := by
  refine ge_of_tendsto (((Pairing.tendsto_defect x.tendsto_truncate x'.tendsto_truncate hδ).const_mul 2).const_mul _).sqrt ?_
  filter_upwards [Pairing.eventually_step_truncate x t, Pairing.eventually_step_truncate x' (t - s),
    Pairing.eventually_step_truncate x' t', Pairing.eventually_step_truncate x (t' - s)] with R e₁ e₂ e₃ e₄
  have hx := x.isBounded_truncate R
  have hx' := x'.isBounded_truncate R
  rw [← e₁, ← e₂, ← e₃, ← e₄]
  exact (add_le_add (lengthMod_step_le_relVal hδ hx hx' t hs) (lengthMod_step_le_relVal hδ hx' hx t' hs)).trans
    ((dist_eq_relVal_add_relVal ..).ge.trans (dist_filtLat_le_defect hδ hx hx'))

section

variable (hδ : 0 ≤ δ) (y y' x x' : RealFiltration E.Sub)
include hδ

theorem pairing_zero_left : pairing δ 0 x = 0 := (filtrationPairing E hδ).zero_left x

theorem pairing_zero_right : pairing δ y 0 = 0 := (filtrationPairing E hδ).zero_right y

theorem pairing_smul_left (t : ℝ≥0) : pairing δ (t • y) x = t * pairing δ y x :=
  (filtrationPairing E hδ).smul_left t y x

theorem pairing_smul_right (t : ℝ≥0) : pairing δ y (t • x) = pairing ((t : ℝ) • δ) y x := by
  have h := smul_nonneg t.coe_nonneg hδ
  refine tendsto_nhds_unique (tendsto_const_nhds.pairing (x.tendsto_truncate.const_smul t) hδ)
    ((Pairing.tendsto_pairing_truncate h y x).congr fun R => ?_)
  have hx := x.isBounded_truncate R
  rw [pairing_eq_lovasz_vol h hx, pairing_eq_lovasz_vol hδ (hx.smul t), filtLat_smul hδ hx]

theorem pairing_translate_left (c : ℝ) :
    pairing δ (y.translate c) x = pairing δ y x + c * (size δ * x.mean) := by
  simpa using (filtrationPairing E hδ).translate_left x y c

theorem pairing_translate_right (c : ℝ) :
    pairing δ y (x.translate c) = pairing δ y x + c * (size δ * y.mean) :=
  (filtrationPairing E hδ).translate_right x y c

theorem inner_le_pairing : size δ * ⟪y, x⟫ ≤ pairing δ y x := (filtrationPairing E hδ).inner_le y x

theorem abs_pairing_le : |pairing δ y x| ≤ size δ * ‖x‖ * ‖y‖ := (filtrationPairing E hδ).abs_pair_le y x

theorem pairing_self : pairing δ x x = size δ * ‖x‖ ^ 2 := Pairing.pair_self (filtrationPairing E hδ).1 x

theorem defect_nonneg : 0 ≤ defect δ x x' := (filtrationPairing E hδ).defect_nonneg x x'

theorem defect_le_dist_sq : 2 * defect δ x x' ≤ size δ * dist x x' ^ 2 :=
  (filtrationPairing E hδ).defect_le_dist_sq x x'

theorem pairing_four_points : |pairing δ y x - pairing δ y' x - pairing δ y x' + pairing δ y' x'| ≤
    dist y y' * √(size δ * (2 * defect δ x x')) := by
  have h := fun y y' => (filtrationPairing E hδ).sub_sub_le_sqrt y y' x x'
  simp only [filtrationPairing_pair, filtrationPairing_defect] at h
  exact abs_le.2 ⟨by rw [dist_comm]; linarith [h y' y], by linarith [h y y']⟩

theorem pairing_four_points_dist :
    |pairing δ y x - pairing δ y' x - pairing δ y x' + pairing δ y' x'| ≤
      dist y y' * (size δ * dist x x') := by
  have h := fun y y' => (filtrationPairing E hδ).sub_sub_le y y' x x'
  simp only [filtrationPairing_pair] at h
  exact abs_le.2 ⟨by rw [dist_comm]; linarith [h y' y], by linarith [h y y']⟩

theorem abs_pairing_sub_le : |pairing δ y x - pairing δ y' x'| ≤
    size δ * ‖x‖ * dist y y' + ‖y'‖ * (size δ * dist x x') :=
  (filtrationPairing E hδ).abs_pair_sub_le y y' x x'

theorem mul_pairing_le_pairing_smul {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    t * pairing δ y x ≤ pairing (t • δ) y x := by
  lift t to ℝ≥0 using h₀
  have : StepsWithoutContact δ x 0 := .of_comparable hδ fun a b => by rw [step_zero]; split_ifs <;> simp
  simpa [pairing_zero_right hδ, pairing_smul_right hδ] using
    this.concave hδ (add_tsub_cancel_of_le (show t ≤ 1 from h₁)) y

theorem antitoneOn_pairing_div : AntitoneOn (fun t : ℝ => pairing (t • δ) y x / t) (Ioi 0) := by
  intro s (hs : 0 < s) t (ht : 0 < t) le
  have := mul_pairing_le_pairing_smul (smul_nonneg ht.le hδ) y x (div_pos hs ht).le ((div_le_one ht).2 le)
  rw [smul_smul, div_mul_cancel₀ _ ht.ne'] at this
  exact (le_div_iff₀ hs).2 (le_of_eq_of_le (by ring) this)

theorem pairing_swap {t : ℝ} (ht : 0 ≤ t) :
    t * pairing δ x y - size δ * (t ^ 2 * ‖x‖ ^ 2 / 2) ≤ pairing (t • δ) y x := by
  lift t to ℝ≥0 using ht
  exact (Pairing.pair_swap (filtrationPairing E hδ).1 x y t).trans_eq (pairing_smul_right hδ y x t)

theorem lengthMod_step_le_defect (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    lengthMod (s • δ) (x.step t) (x'.step (t - s)) ≤ √(E.dim * size δ * (2 * defect δ x x')) :=
  (le_add_of_nonneg_right (lengthMod_nonneg ..)).trans (lengthMod_step_add_le_defect hδ x x' t t hs)

theorem lengthMod_step_le_defect' (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    lengthMod (s • δ) (x'.step t) (x.step (t - s)) ≤ √(E.dim * size δ * (2 * defect δ x x')) :=
  (le_add_of_nonneg_left (lengthMod_nonneg ..)).trans (lengthMod_step_add_le_defect hδ x x' t t hs)

end

theorem le_pairing_coneAdd (hδ : 0 ≤ δ) {ε : ℝ} (le : pairing δ u x ≤ size δ * ⟪u, x⟫ + ε)
    (y : RealFiltration E.Sub) :
    pairing δ y x + size δ * ⟪y, u⟫ - ‖y‖ * √(size δ * (2 * ε)) ≤ pairing δ y (x ∔ u) :=
  Pairing.le_pair_coneAdd (filtrationPairing E hδ).1 le y

theorem abs_lovasz_vol_sub_le (hy : y.IsBounded R) (hR : 0 ≤ R) (Y Z : E.Lat) :
    |y.lovasz Y.vol - y.lovasz Z.vol| ≤ R * dist Y Z := by
  suffices key : ∀ Y Z : E.Lat, y.lovasz Y.vol - y.lovasz Z.vol ≤ R * dist Y Z from
    abs_sub_le_iff.2 ⟨key Y Z, dist_comm Z Y ▸ key Z Y⟩
  intro Y Z
  have int (Y : E.Lat) := y.integrable_layerCakeIntegrand Y.exists_lipschitzWith_vol.choose_spec
  have box := Real.integrable_indicator_Ioc_const
  rw [lovasz, lovasz, ← integral_sub' (int Y) (int Z)]
  refine (integral_mono ((int Y).sub (int Z)) ((box 0 R (relVal Y Z)).add (box (-R) 0 (relVal Z Y))) fun a => ?_).trans_eq ?_
  · have := hy.top a; have := hy.bot a; have := Y.vol_sub_vol_le Z (y.step a); have := val_sub_val Y Z
    simp only [Pi.add_apply, Pi.sub_apply, layerCakeIntegrand, Set.indicator_apply, mem_Ioc]
    grind [Lat.vol_top, Lat.vol_bot]
  · rw [integral_add' (box ..) (box ..)]
    simp [hR, dist_eq_relVal_add_relVal, mul_add]

theorem defect_le_dist_filtLat (hδ : 0 ≤ δ) (hx : x.IsBounded R) (hx' : x'.IsBounded R) (hR : 0 ≤ R) :
    defect δ x x' + defect δ x' x ≤ 2 * R * dist (filtLat δ x) (filtLat δ x') := by
  have h := (abs_le.1 (abs_lovasz_vol_sub_le hx hR (filtLat δ x) (filtLat δ x'))).2
  have h' := (abs_le.1 (abs_lovasz_vol_sub_le hx' hR (filtLat δ x) (filtLat δ x'))).1
  rw [← pairing_eq_lovasz_vol hδ hx, ← pairing_eq_lovasz_vol hδ hx', pairing_self hδ] at h h'
  unfold defect
  linarith

namespace Pairing

theorem withoutContact_inf_sup (hδ : 0 ≤ δ) (x : RealFiltration E.Sub) (c : ℝ) :
    StepsWithoutContact δ (x ⊓ const c) (x ⊔ const c) := .of_comparable hδ fun a b => by
  have := (le_total b a).imp (x.antitone_step ·) (x.antitone_step ·)
  simp only [step_inf, step_sup, step_const]
  split_ifs <;> simp [this]

theorem inf_coneAdd_sup (x : RealFiltration E.Sub) (c : ℝ) : (x ⊓ const c) ∔ (x ⊔ const c) = x.translate c := by
  simpa [RealFiltration.translate_zero, coneAdd_const] using sort_shift_coneAdd (x := x) (y := const c) 0

theorem inner_inf_add_inner_sup (y x : RealFiltration E.Sub) (c : ℝ) :
    ⟪y, x ⊓ const c⟫ + ⟪y, x ⊔ const c⟫ = ⟪y, x⟫ + c * y.mean := by
  have int (x) := integrable_layerCakeIntegrand_inner_indicator x y
  have e (x : RealFiltration E.Sub) :
      ⟪y, x⟫ = ∫ a, layerCakeIntegrand (fun S : E.Sub => ⟪RealFiltration.indicator S, y⟫) x.step a :=
    (RealFiltration.inner_comm ..).trans (inner_eq_lovasz ..)
  rw [← inner_const_right, e, e, e, e, ← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  congr 1 with a
  by_cases h : a ≤ c <;> simp [layerCakeIntegrand, step_inf, step_sup, step_const, h, add_comm]

def slice (x : RealFiltration E.Sub) (b a : ℝ) : RealFiltration E.Sub := (x ⊓ const a ⊔ const b).translate (-b)

theorem step_slice (x : RealFiltration E.Sub) (b a t : ℝ) :
    (slice x b a).step t = if t ≤ 0 then ⊤ else if t ≤ a - b then x.step (t + b) else ⊥ := by
  simp only [slice, step_translate, step_inf, step_sup, step_const, sub_neg_eq_add, le_sub_iff_add_le,
    add_le_iff_nonpos_left]
  split_ifs <;> simp

theorem slice_mem_Icc (x : RealFiltration E.Sub) {b a : ℝ} {r : ℝ≥0} (e : r = a - b) :
    slice x b a ∈ Icc (r • indicator (x.step a)) (r • indicator (x.step b)) := by
  constructor <;> refine RealFiltration.le_def.2 fun t => ?_ <;> rw [step_slice, step_smul_indicator, e] <;>
    split_ifs <;> first | rfl | exact x.antitone_step (by linarith)

theorem isBounded_slice (x : RealFiltration E.Sub) (b a : ℝ) : (slice x b a).IsBounded |a - b| :=
  ⟨const_le_iff.2 fun t h => by rw [step_slice]; grind, le_const_iff.2 fun t h => by rw [step_slice]; grind⟩

end Pairing

theorem pairing_inf_const_sub_le (hδ : 0 ≤ δ) (y x : RealFiltration E.Sub) (c : ℝ) :
    pairing δ y (x ⊓ const c) - size δ * ⟪y, x ⊓ const c⟫ ≤ pairing δ y x - size δ * ⟪y, x⟫ := by
  have := le_pairing_coneAdd hδ (ε := 0) ((((withoutContact_inf_sup hδ x c).symm hδ).pairing_eq hδ).trans_le (by simp)) y
  simp only [inf_coneAdd_sup, pairing_translate_right hδ, mul_zero, Real.sqrt_zero] at this
  linear_combination this - size δ * inner_inf_add_inner_sup y x c

theorem pairing_sup_const_sub_le (hδ : 0 ≤ δ) (y x : RealFiltration E.Sub) (c : ℝ) :
    pairing δ y (x ⊔ const c) - size δ * ⟪y, x ⊔ const c⟫ ≤ pairing δ y x - size δ * ⟪y, x⟫ := by
  have := le_pairing_coneAdd hδ (ε := 0) (((withoutContact_inf_sup hδ x c).pairing_eq hδ).trans_le (by simp)) y
  rw [EuclideanCone.coneAdd_comm] at this
  simp only [inf_coneAdd_sup, pairing_translate_right hδ, mul_zero, Real.sqrt_zero] at this
  linear_combination this - size δ * inner_inf_add_inner_sup y x c

theorem Pairing.pairing_slice_sub_le (hδ : 0 ≤ δ) (y x : RealFiltration E.Sub) (b a : ℝ) :
    pairing δ y (slice x b a) - size δ * ⟪y, slice x b a⟫ ≤ pairing δ y x - size δ * ⟪y, x⟫ := by
  rw [slice, pairing_translate_right hδ, inner_translate]
  linarith [pairing_inf_const_sub_le hδ y x a, pairing_sup_const_sub_le hδ y (x ⊓ const a) b]

theorem Pairing.integral_excess (hδ : 0 ≤ δ) (hx : x.IsBounded R) (y : RealFiltration E.Sub) :
    Integrable (fun a => (filtLat δ x).vol (y.step a) - size δ * ⟪indicator (y.step a), x⟫) ∧
      ∫ a, ((filtLat δ x).vol (y.step a) - size δ * ⟪indicator (y.step a), x⟫) = pairing δ y x - size δ * ⟪y, x⟫ := by
  obtain ⟨C, hC⟩ := (filtLat δ x).exists_lipschitzWith_vol
  have i₁ := y.integrable_layerCakeIntegrand hC
  have i₂ := (integrable_layerCakeIntegrand_inner_indicator y x).const_mul (size δ)
  have e (a) : (filtLat δ x).vol (y.step a) - size δ * ⟪indicator (y.step a), x⟫ = layerCakeIntegrand (filtLat δ x).vol y.step a -
      size δ * layerCakeIntegrand (fun S : E.Sub => ⟪indicator S, x⟫) y.step a := by
    by_cases h : a ≤ 0 <;> simp [layerCakeIntegrand, h, inner_indicator_top, inner_indicator_bot, val_filtLat hδ hx]
    ring
  simp only [e]
  refine ⟨i₁.sub i₂, ?_⟩
  rw [integral_sub i₁ i₂, integral_const_mul, pairing_eq_lovasz_vol hδ hx, inner_eq_lovasz y x]
  rfl

theorem Pairing.contact_le_excess (hδ : 0 ≤ δ) (S : E.Sub) (x : RealFiltration E.Sub) {b a : ℝ} (le : b ≤ a) :
    contact ((a - b) • δ) S (x.step a) ≤ (filtLat δ (slice x b a)).vol S - size δ * ⟪indicator S, slice x b a⟫ +
      (a - b) * size δ * (val (S ⊓ x.step b) - val (S ⊓ x.step a)) := by
  obtain ⟨r, e⟩ : ∃ r : ℝ≥0, r = a - b := ⟨⟨_, sub_nonneg.2 le⟩, rfl⟩
  have nonneg : 0 ≤ indicator S := RealFiltration.indicator_mono bot_le
  have h₁ := pairing_mono_right hδ nonneg (slice_mem_Icc x e).1
  have h₂ := mul_le_mul_of_nonneg_left (EuclideanCone.monotone_inner_sub (slice_mem_Icc x e).2 nonneg) (size_nonneg hδ)
  rw [pairing_smul_right hδ, pairing_indicator_indicator (smul_nonneg r.coe_nonneg hδ),
    pairing_indicator_eq_vol hδ (isBounded_slice ..), size_smul, e] at h₁
  simp only [EuclideanCone.inner_zero_left, EuclideanCone.inner_smul_right, inner_indicator_indicator, e] at h₂
  linarith

theorem contact_step_eq_zero (hδ : 0 ≤ δ) (le : pairing δ y x ≤ size δ * ⟪y, x⟫) (a b : ℝ) {s : ℝ}
    (hs : 0 ≤ s) : contact (s • δ) (y.step a) (x.step b) = 0 := by
  rcases hs.eq_or_lt with rfl | pos
  · simp
  have exact (c : ℝ) :
      y.step a ∈ {S | (filtLat δ (slice x c b)).vol S - size δ * ⟪indicator S, slice x c b⟫ = 0} := by
    have hx := isBounded_slice x c b
    obtain ⟨int, e⟩ := integral_excess hδ hx y
    refine y.step_mem_of_ae (isClosed_eq (by fun_prop) continuous_const) ?_
    refine ((integral_eq_zero_iff_of_nonneg (fun t => ?_) int).1 ?_).mono fun _ h _ => h
    · exact sub_nonneg.2 ((inner_le_pairing hδ _ _).trans_eq (pairing_indicator_eq_vol hδ hx _))
    · linarith [pairing_slice_sub_le hδ y x c b, inner_le_pairing hδ y (slice x c b)]
  have lim := ((((lipschitzWith_val_inf (y.step a)).continuous.tendsto _).comp (x.tendsto_step_nhdsLT b)).sub_const
    (val (y.step a ⊓ x.step b))).const_mul (s * size δ)
  rw [sub_self, mul_zero] at lim
  refine (ge_of_tendsto lim ?_).antisymm (contact_nonneg (smul_nonneg hs hδ) ..)
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self b pos)] with c hc
  have gap := sub_pos.2 hc.2
  have h := contact_le_excess hδ (y.step a) x hc.2.le
  have h' := contact_smul_le (smul_nonneg gap.le hδ) ((one_le_div gap).2 (sub_lt_comm.1 hc.1).le) (y.step a) (x.step b)
  rw [(exact c).out, zero_add] at h
  rw [smul_smul, div_mul_cancel₀ _ gap.ne'] at h'
  refine (h'.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans_eq ?_
  simp only [Function.comp]
  field_simp

theorem stepsWithoutContact_iff (hδ : 0 ≤ δ) : StepsWithoutContact δ y x ↔ pairing δ y x ≤ size δ * ⟪y, x⟫ :=
  ⟨fun h => (h.pairing_eq hδ).le, fun h a b _ => contact_step_eq_zero hδ h a b⟩

theorem Pairing.vol_add_vol_le_of_disjoint {A B C D : E.Lat} (disjoint : δ ⊓ δ' = 0) (h₁ : A ≤ δ +ᵥ C)
    (h₂ : B ≤ δ +ᵥ D) (h₃ : A ≤ δ' +ᵥ D) (h₄ : B ≤ δ' +ᵥ C) (S : E.Sub) : A.vol S + B.vol S ≤ C.vol S + D.vol S := by
  obtain ⟨Δ, ⟨eA, eB⟩, eC, eD⟩ :=
    ((A.eventually_vol_eq.and B.eventually_vol_eq).and (C.eventually_vol_eq.and D.eventually_vol_eq)).exists
  rw [eA, eB, eC, eD]
  generalize S.window Δ = W
  have meet {X Y : E.Lat} {η : Λ} (hη : 0 ≤ η) (h : X ≤ η +ᵥ Y) : W ⊓ X ≤ η +ᵥ (W ⊓ Y) :=
    (inf_le_inf (Lat.le_vadd hη W) h).trans (Lat.vadd_inf ..).ge
  have l := Depth.nonneg_left disjoint
  have r := Depth.nonneg_right disjoint
  have sup : W ⊓ A ⊔ W ⊓ B ≤ W ⊓ C ⊔ W ⊓ D := Lat.le_of_disjoint disjoint
    ((sup_le_sup (meet l h₁) (meet l h₂)).trans (Lat.vadd_sup ..).ge)
    ((sup_comm ..).trans_le ((sup_le_sup (meet r h₄) (meet r h₃)).trans (Lat.vadd_sup ..).ge))
  have inf : W ⊓ A ⊓ (W ⊓ B) ≤ W ⊓ C ⊓ (W ⊓ D) := Lat.le_of_disjoint disjoint
    ((inf_le_inf (meet l h₁) (meet l h₂)).trans (Lat.vadd_inf ..).ge)
    ((inf_comm ..).trans_le ((inf_le_inf (meet r h₄) (meet r h₃)).trans (Lat.vadd_inf ..).ge))
  linarith [val_mono sup, val_mono inf, val_sup_add_val_inf (W ⊓ A) (W ⊓ B), val_sup_add_val_inf (W ⊓ C) (W ⊓ D)]

theorem vol_filtLat_add_depth (disjoint : δ ⊓ δ' = 0) (hx : x.IsBounded R) (S : E.Sub) :
    (filtLat (δ + δ') x).vol S = (filtLat δ x).vol S + (filtLat δ' x).vol S := by
  have l := Depth.nonneg_left disjoint
  have r := Depth.nonneg_right disjoint
  have near {α β γ : Λ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (e : |α - β| = γ) : filtLat α x ≤ |R| • γ +ᵥ filtLat β x :=
    e ▸ filtLat_le_vadd_filtLat hα hβ (hx.mono (le_abs_self R)) (abs_nonneg R)
  have d := Depth.smul_inf_smul_eq_zero disjoint (abs_nonneg R) (abs_nonneg R)
  have b := add_nonneg l r
  have al := abs_of_nonneg l
  have ar := abs_of_nonneg r
  have h₁ := vol_add_vol_le_of_disjoint d (near b r (by simpa)) (near le_rfl l (by simpa)) (near b l (by simpa))
    (near le_rfl r (by simpa)) S
  have h₂ := vol_add_vol_le_of_disjoint d (near r b (by simpa)) (near l le_rfl (by simpa)) (near r le_rfl (by simpa))
    (near l b (by simpa)) S
  rw [filtLat_zero_depth hx, Lat.o_vol] at h₁ h₂
  linarith

theorem pairing_add_depth (disjoint : δ ⊓ δ' = 0) (y x : RealFiltration E.Sub) :
    pairing (δ + δ') y x = pairing δ y x + pairing δ' y x := by
  have l := Depth.nonneg_left disjoint
  have r := Depth.nonneg_right disjoint
  refine tendsto_nhds_unique (Pairing.tendsto_pairing_truncate (add_nonneg l r) y x)
    (((Pairing.tendsto_pairing_truncate l y x).add (Pairing.tendsto_pairing_truncate r y x)).congr fun R => ?_)
  have hx := x.isBounded_truncate R
  have int (Y : E.Lat) := y.integrable_layerCakeIntegrand Y.exists_lipschitzWith_vol.choose_spec
  rw [pairing_eq_lovasz_vol l hx, pairing_eq_lovasz_vol r hx, pairing_eq_lovasz_vol (add_nonneg l r) hx, lovasz, lovasz,
    lovasz, ← integral_add (int _) (int _)]
  congr 1 with a
  simp only [layerCakeIntegrand, vol_filtLat_add_depth disjoint hx]; ring

theorem pairing_sum_depth {ι : Type*} {s : Finset ι} {δ : ι → Λ} (nonneg : ∀ i ∈ s, 0 ≤ δ i)
    (disjoint : (s : Set ι).Pairwise fun i j => δ i ⊓ δ j = 0) (y x : RealFiltration E.Sub) :
    pairing (∑ i ∈ s, δ i) y x = ∑ i ∈ s, pairing (δ i) y x :=
  Depth.Apart.map_sum (F := (pairing · y x)) ⟨nonneg, fun _ hi _ hj => disjoint hi hj⟩
    fun _ _ h => pairing_add_depth h y x

theorem congruentMod_iff_defect (hδ : 0 ≤ δ) : CongruentMod δ x x' ↔ defect δ x x' ≤ 0 := by
  refine ⟨fun h => ?_, fun h y => (filtrationPairing E hδ).pair_eq_of_defect_nonpos y h⟩
  have := defect_nonneg hδ x' x
  unfold defect at *
  linarith [h x, h x', pairing_self hδ x, pairing_self hδ x']

namespace CongruentMod

@[refl] theorem refl (δ : Λ) (x : RealFiltration E.Sub) : CongruentMod δ x x := fun _ => rfl

@[symm] theorem symm (h : CongruentMod δ x x') : CongruentMod δ x' x := fun y => (h y).symm

theorem trans (h : CongruentMod δ x x') (h' : CongruentMod δ x' u) : CongruentMod δ x u :=
  fun y => (h y).trans (h' y)

theorem norm_eq (h : CongruentMod δ x x') (hδ : 0 < δ) : ‖x‖ = ‖x'‖ := by
  have h₁ := defect_nonneg hδ.le x x'
  have h₂ := (congruentMod_iff_defect hδ.le).1 h
  rw [defect, ← h x, pairing_self hδ.le] at h₁ h₂
  exact (sq_eq_sq₀ (EuclideanCone.norm_nonneg x) (EuclideanCone.norm_nonneg x')).1
    (mul_left_cancel₀ (size_pos hδ).ne' (by linarith))

theorem smul_iff (hδ : 0 ≤ δ) (t : ℝ≥0) :
    CongruentMod δ (t • x) (t • x') ↔ CongruentMod ((t : ℝ) • δ) x x' := by
  simp only [CongruentMod, pairing_smul_right hδ]

theorem red_le (h : CongruentMod δ x x') (hδ : 0 ≤ δ) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (x.step t).red (s • δ) ≤ (x'.step (t - s)).red (s • δ) := by
  simpa [((congruentMod_iff_defect hδ).1 h).antisymm (defect_nonneg hδ x x'), lengthMod_nonpos_iff] using
    lengthMod_step_le_defect hδ x x' t hs

theorem of_red_le (hδ : 0 ≤ δ)
    (le : ∀ t, ∀ s > (0 : ℝ), (x.step t).red (s • δ) ≤ (x'.step (t - s)).red (s • δ))
    (ge : ∀ t, ∀ s > (0 : ℝ), (x'.step t).red (s • δ) ≤ (x.step (t - s)).red (s • δ)) :
    CongruentMod δ x x' := by
  have key {x x' : RealFiltration E.Sub} (R : ℝ≥0)
      (le : ∀ t, ∀ s > (0 : ℝ), (x.step t).red (s • δ) ≤ (x'.step (t - s)).red (s • δ)) :
      filtLat δ (x.truncate R) ≤ filtLat δ (x'.truncate R) := by
    refine filtLat_le_of_red hδ (x.isBounded_truncate R) (x'.isBounded_truncate R) fun t s hs => ?_
    simp only [step_truncate]
    split_ifs <;> first
      | exact le t s hs | exact Sub.red_mono le_top _ | exact Sub.red_mono bot_le _ | (exfalso; linarith)
  intro y
  simp only [pairing, fun R => (key R le).antisymm (key R ge)]

theorem mono (h : CongruentMod δ x x') (hδ' : 0 ≤ δ') (le : δ' ≤ δ) : CongruentMod δ' x x' :=
  of_red_le hδ'
    (fun t _ hs => Sub.red_le_of_depth_le (h.red_le (hδ'.trans le) t hs.le) (smul_le_smul_of_nonneg_left le hs.le))
    fun t _ hs => Sub.red_le_of_depth_le (h.symm.red_le (hδ'.trans le) t hs.le) (smul_le_smul_of_nonneg_left le hs.le)

theorem smul_depth (h : CongruentMod δ x x') (hδ : 0 ≤ δ) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    CongruentMod (t • δ) x x' := h.mono (smul_nonneg h₀ hδ) (smul_le_of_le_one_left hδ h₁)

end CongruentMod

end FontaineMazurTheory
