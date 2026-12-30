import Gln.Reciprocity.FontaineMazur.Ground.Pairing.FiltrationLattice
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Reduction

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {S : E.Sub} {x x' y : RealFiltration E.Sub} {δ : Λ}
  {R n s : ℝ} {Y Z : E.Lat}

def StepsWithoutContact (δ : Λ) (y x : RealFiltration E.Sub) : Prop :=
  ∀ a b s : ℝ, 0 ≤ s → contact (s • δ) (y.step a) (x.step b) = 0

namespace Pairing

section Rees

variable (hδ : 0 ≤ δ) (h : 0 < n • δ)
include hδ

theorem le_twist (hY : Y.BoundedBy (R • δ)) {a : ℝ} (le : a ≤ -s + -R) : a • δ +ᵥ E.o ≤ (-s) • δ +ᵥ Y :=
  (ray_mono hδ le).trans <| by rw [← ray_add, Lat.vadd_le_vadd_iff, neg_smul]; exact hY.ge

theorem twist_le (hY : Y.BoundedBy (R • δ)) {a : ℝ} (le : -s + R ≤ a) : (-s) • δ +ᵥ Y ≤ a • δ +ᵥ E.o :=
  le_trans (by rw [← ray_add, Lat.vadd_le_vadd_iff]; exact hY.le) (ray_mono hδ le)

theorem ofLat_twist_eq_top (hY : Y.BoundedBy (R • δ)) (le : s ≤ -R) : Red.ofLat h ((-s) • δ +ᵥ Y) = ⊤ :=
  top_le_iff.1 <| Red.le_def.2 <| le_sup_of_le_left <|
    le_inf (by simpa using le_twist hδ hY (s := s) (a := 0) (by linarith)) le_rfl

theorem ofLat_twist_eq_bot (hY : Y.BoundedBy (R • δ)) (le : n + R ≤ s) : Red.ofLat h ((-s) • δ +ᵥ Y) = ⊥ :=
  le_bot_iff.1 <| Red.le_def.2 <|
    sup_le (inf_le_of_left_le (by simpa using twist_le hδ hY (s := s) (a := -n) (by linarith))) le_rfl

def rees (hY : Y.BoundedBy (R • δ)) : RealFiltration (E.Red h) :=
  have anti : Antitone fun s : ℝ => Red.ofLat h ((-s) • δ +ᵥ Y) :=
    fun _ _ le => Red.ofLat_mono (ray_mono hδ (neg_le_neg le))
  { step s := Red.ofLat h ((-s) • δ +ᵥ Y)
    antitone_step := anti
    iInf_le_step a := (anti.eq_iInf_of_tendsto
      ((Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds)).ge
    integrable_mul := anti.integrable_mul_of_abs_le (integrable_zero _ _ _) <| eventually_sup.2 <| by
      constructor
      · filter_upwards [eventually_le_atBot (-R), eventually_le_atBot 0] with a ha h0
        rw [layerCakeIntegrand, ofLat_twist_eq_top hδ h hY ha]; simp [h0]
      · filter_upwards [eventually_ge_atTop (n + R), eventually_gt_atTop 0] with a ha h0
        rw [layerCakeIntegrand, ofLat_twist_eq_bot hδ h hY ha]; simp [h0.not_ge] }

theorem step_rees (hY : Y.BoundedBy (R • δ)) (s : ℝ) : (rees hδ h hY).step s = Red.ofLat h ((-s) • δ +ᵥ Y) := rfl

theorem lat_step_rees (hY : Y.BoundedBy (R • δ)) (ge : R ≤ s) (le : s ≤ n - R) :
    ((rees hδ h hY).step s).lat = (-s) • δ +ᵥ Y := by
  rw [step_rees, Red.ofLat_lat, inf_eq_left.2 (by simpa using twist_le hδ hY (s := s) (a := 0) (by linarith)),
    sup_eq_left]
  simpa using le_twist hδ hY (s := s) (a := -n) (by linarith)

theorem step_rees_eq (hY : Y.BoundedBy (R • δ)) (hZ : Z.BoundedBy (R • δ)) (out : s ≤ -R ∨ n + R ≤ s) :
    (rees hδ h hY).step s = (rees hδ h hZ).step s :=
  out.elim (fun le => (ofLat_twist_eq_top hδ h hY le).trans (ofLat_twist_eq_top hδ h hZ le).symm)
    fun le => (ofLat_twist_eq_bot hδ h hY le).trans (ofLat_twist_eq_bot hδ h hZ le).symm

theorem dist_step_rees_le (hY : Y.BoundedBy (R • δ)) (hZ : Z.BoundedBy (R • δ)) (pos : 0 < n) (s : ℝ) :
    n * dist ((rees hδ h hY).step s) ((rees hδ h hZ).step s) ≤ dist Y Z / size δ := by
  rw [← le_div_iff₀' pos, div_div, mul_comm, ← size_smul, ← Lat.dist_vadd ((-s) • δ) Y Z,
    dist_eq_relVal_add_relVal, dist_eq_relVal_add_relVal, add_div]
  exact add_le_add (Red.relVal_ofLat_le ..) (Red.relVal_ofLat_le ..)

variable (E) in
def base : RealFiltration (E.Red h) := rees hδ h (Y := E.o) (R := 0) (Lat.boundedBy_o (by simp))

theorem rees_filtLat (hx : x.IsBounded R) (hR : 0 ≤ R) :
    rees hδ h (boundedBy_filtLat hδ hx hR) = base E hδ h ∔ x.map (E.reduce h) := by
  have ho : E.o.BoundedBy ((0 : ℝ) • δ) := Lat.boundedBy_o (by simp)
  refine eq_coneAdd_of_step_mem_uIcc fun a b => ?_
  have meet := (meetLE_filtLat hδ hx b).vadd ((-(a + b)) • δ)
  have join := (joinGE_filtLat hδ hx b).vadd ((-(a + b)) • δ)
  rw [ray_add, show -(a + b) + b = -a by ring] at meet join
  rw [base, step_rees, step_rees, step_map]
  constructor
  · rcases le_total (n + 0) a with le | le
    · rw [ofLat_twist_eq_bot hδ h ho le]; simp
    have low : -(n • δ) +ᵥ E.o ≤ (-a) • δ +ᵥ E.o := by rw [← neg_smul]; exact ray_mono hδ (by linarith)
    rw [Red.le_def, Red.lat_inf, lat_reduce, Red.ofLat_lat, Red.ofLat_lat]
    refine (inf_le_inf_right _ (sup_le inf_le_left low)).trans ?_
    rw [inf_comm, Sub.red, Sub.cut_inf _ _ low]
    exact ((meet.mono le_rfl inf_le_right le_rfl).cut_le _).trans (sup_le_sup_right (inf_le_inf_left _ inf_le_left) _)
  · rcases le_total a (-0) with le | le
    · rw [ofLat_twist_eq_top hδ h ho le]; simp
    have high : (-a) • δ +ᵥ E.o ≤ E.o := by simpa using ray_mono (Y := E.o) hδ (neg_le.1 le)
    rw [Red.le_def, Red.lat_sup, lat_reduce, Red.ofLat_lat, Red.ofLat_lat, inf_eq_left.2 high,
      sup_comm _ (Sub.red _ _), Sub.red, Sub.cut_sup]
    exact sup_le ((le_sup_left.trans (join.le_cut high)).trans
      (Sub.cut_mono le_rfl le_rfl (le_sup_of_le_right le_sup_left))) (le_sup_left.trans (Sub.le_cut ..))

variable (E) in
theorem exists_inner_base : ∃ c, ∀ z : RealFiltration E.Sub, ⟪base E hδ h, z.map (E.reduce h)⟫ = c * z.mean := by
  refine ⟨∫ s : ℝ, (1 + max (min (-s) 0) (-n) * size δ / size (n • δ) - if s ≤ 0 then 1 else 0), fun z => ?_⟩
  rw [RealFiltration.inner_comm, inner_eq_lovasz_lovasz, lovasz_map, mean, ← lovasz_const_mul]
  congr 1 with S
  rw [lovasz, ← integral_mul_const]
  congr 1 with s
  have : ((base E hδ h).step s).lat = max (min (-s) 0) (-n) • δ +ᵥ E.o := by
    simp [base, step_rees, Depth.max_smul hδ, Depth.min_smul hδ, Lat.sup_vadd, Lat.inf_vadd]
  rw [layerCakeIntegrand, val_reduce_inf, this]
  split_ifs <;> simp <;> ring

theorem inner_base_coneAdd (le : ⟪y.map (E.reduce h), x.map (E.reduce h)⟫ ≤ ⟪y, x⟫) :
    ⟪base E hδ h, y.map (E.reduce h) ∔ x.map (E.reduce h)⟫ =
      ⟪base E hδ h, y.map (E.reduce h)⟫ + ⟪base E hδ h, x.map (E.reduce h)⟫ := by
  obtain ⟨c, hc⟩ := exists_inner_base E hδ h
  rw [← (isNormPreservingContraction_map _).map_coneAdd_of_inner_le le, hc, hc, hc, mean_coneAdd, mul_add]

end Rees

theorem inner_map_reduce (h : 0 < δ) (zero : ∀ a b, contact δ (y.step a) (x.step b) = 0) :
    ⟪y.map (E.reduce h), x.map (E.reduce h)⟫ = ⟪y, x⟫ := by
  have : levelGap (y.map (E.reduce h)) (x.map (E.reduce h)) = levelGap y x := by
    ext q
    rw [levelGap, levelGap, step_map, step_map, relVal_reduce, relVal_reduce, lengthMod_eq, lengthMod_eq, zero,
      contact_comm h.le, zero]
    simp [(size_pos h).ne']
  rw [EuclideanCone.inner_def, EuclideanCone.inner_def y, RealFiltration.norm_map, RealFiltration.norm_map,
    dist_sq_eq_integral, dist_sq_eq_integral, this]

variable (h : 0 < δ)

include h in
theorem pnat_smul_pos (n : ℕ+) : 0 < (n : ℝ) • δ :=
  Depth.pos_of_size_pos (smul_nonneg (by positivity) h.le) (by simp [size_pos h])

variable (E) in
def tower : FiltrationPairing E.Sub 1 :=
  .ofTower (fun n => E.reduce (pnat_smul_pos h n)) fun n => base E h.le (pnat_smul_pos h n)

theorem tendsto_tower (y x : RealFiltration E.Sub) : Tendsto (fun n =>
    ⟪y.map (E.reduce (pnat_smul_pos h n)), base E h.le (pnat_smul_pos h n) ∔ x.map (E.reduce (pnat_smul_pos h n))⟫ -
      ⟪y.map (E.reduce (pnat_smul_pos h n)), base E h.le (pnat_smul_pos h n)⟫) (hyperfilter ℕ+)
    (𝓝 ((tower E h).pair y x)) := FiltrationPairing.tendsto_ofTower ..

theorem tower_indicator (hx : x.IsBounded R) (hR : 0 ≤ R) (S : E.Sub) :
    (tower E h).pair (indicator S) x = (filtLat δ x).vol S / size δ := by
  have hY := boundedBy_filtLat h.le hx hR
  have ho : E.o.BoundedBy (R • δ) := Lat.boundedBy_o hY.nonneg
  have p := pnat_smul_pos h
  refine tendsto_nhds_unique (tendsto_tower h _ x) <| (tendsto_integral_window (C := dist (filtLat δ x) E.o / size δ)
    (fun n => integrable_sub_step (rees h.le (p n) hY) (rees h.le (p n) ho) (lipschitzWith_val_inf (E.reduce (p n) S)))
    hR (fun n s => ?_) (fun n s ge le => ?_) fun n s out => ?_).congr fun n => ?_
  · refine le_trans ?_ (dist_step_rees_le h.le (p n) hY ho (by simp) s)
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (((lipschitzWith_val_inf _).dist_le_mul _ _).trans_eq (by simp)) (by positivity)
  · rw [val_reduce_inf, val_reduce_inf, lat_step_rees _ _ _ ge le, lat_step_rees _ _ _ ge le]
    have := (size_pos h).ne'
    have : (n : ℝ) ≠ 0 := by simp
    simp only [Lat.vadd_vol, Lat.o_vol, size_smul]
    field_simp; ring
  · rw [step_rees_eq _ _ hY ho out, sub_self]
  · rw [← rees_filtLat _ _ hx hR, RealFiltration.map_indicator, inner_indicator_eq_lovasz_val_inf,
      inner_indicator_eq_lovasz_val_inf, lovasz_sub_lovasz _ _ (lipschitzWith_val_inf _)]
    rfl

theorem size_mul_tower (hx : x.IsBounded R) (y : RealFiltration E.Sub) :
    size δ * (tower E h).pair y x = y.lovasz (filtLat δ x).vol := by
  obtain ⟨C, hC⟩ := (filtLat δ x).exists_lipschitzWith_vol
  refine congrFun (Continuous.ext_on (f := fun y => size δ * (tower E h).pair y x) dense_isFinite (by fun_prop)
    (Pairing.continuous_lovasz hC) fun y fin => ?_) y
  dsimp only
  rw [(tower E h).eq_lovasz fin, ← lovasz_const_mul]
  simp only [tower_indicator h (hx.mono (le_abs_self R)) (abs_nonneg R), mul_div_cancel₀ _ (size_pos h).ne']

theorem tower_eq_inner (zero : StepsWithoutContact δ y x) : (tower E h).pair y x = ⟪y, x⟫ := by
  refine tendsto_nhds_unique (tendsto_tower h y x) (tendsto_const_nhds.congr fun n => ?_)
  have e := inner_map_reduce (pnat_smul_pos h n) fun a b => zero a b _ (by positivity)
  rw [EuclideanCone.coneAdd_comm, EuclideanCone.inner_coneAdd_rotate (inner_base_coneAdd h.le _ e.le), e]
  ring

theorem tower_concave (zero : StepsWithoutContact δ x x') {s t : ℝ≥0} (sum : s + t = 1) (y : RealFiltration E.Sub) :
    s * (tower E h).pair y x + t * (tower E h).pair y x' ≤ (tower E h).pair y (s • x ∔ t • x') := by
  refine le_of_tendsto_of_tendsto' (((tendsto_tower h y x).const_mul _).add ((tendsto_tower h y x').const_mul _))
    (tendsto_tower h y _) fun n => ?_
  have p := pnat_smul_pos h n
  have le : ⟪(s • x).map (E.reduce p), (t • x').map (E.reduce p)⟫ ≤ ⟪s • x, t • x'⟫ := by
    rw [RealFiltration.map_smul, RealFiltration.map_smul, EuclideanCone.inner_smul_smul, EuclideanCone.inner_smul_smul,
      inner_map_reduce p fun a b => zero a b _ (by positivity)]
  have e := EuclideanCone.coneAdd_smul_coneAdd_coneAdd_smul (inner_base_coneAdd h.le p le).le s t
  rw [sum, RealFiltration.one_smul, ← (isNormPreservingContraction_map _).map_coneAdd_of_inner_le le,
    RealFiltration.map_smul, RealFiltration.map_smul, ← EuclideanCone.smul_coneAdd, ← EuclideanCone.smul_coneAdd] at e
  simp only [EuclideanCone.coneAdd_comm (base E _ _)]
  grw [← e, ← EuclideanCone.inner_add_inner_le _ (s • _), EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_right]
  have : (s : ℝ) + t = 1 := by exact_mod_cast sum
  linear_combination -⟪y.map (E.reduce p), base E h.le p⟫ * this

theorem dist_filtLat_sq_le (hx : x.IsBounded R) (hx' : x'.IsBounded R) (hR : 0 ≤ R) :
    (dist (filtLat δ x) (filtLat δ x') / size δ) ^ 2 ≤ E.dim * (‖x'‖ ^ 2 + ‖x‖ ^ 2 - 2 * (tower E h).pair x x') := by
  have hY := boundedBy_filtLat h.le hx hR
  have hZ := boundedBy_filtLat h.le hx' hR
  have p := pnat_smul_pos h
  refine le_of_tendsto_of_tendsto' ((tendsto_integral_window (C := dist (filtLat δ x) (filtLat δ x') / size δ)
    (fun n => integrable_dist_step (rees h.le (p n) hY) (rees h.le (p n) hZ)) hR (fun n s => ?_)
    (fun n s ge le => ?_) fun n s out => ?_).pow 2) ((((tendsto_tower h x x').const_mul 2).const_sub _).const_mul _)
    fun n => ?_
  · rw [abs_of_nonneg (by positivity)]
    exact dist_step_rees_le h.le (p n) hY hZ (by simp) s
  · rw [Red.dist_eq, lat_step_rees _ _ _ ge le, lat_step_rees _ _ _ ge le, Lat.dist_vadd, size_smul]
    have : (n : ℝ) ≠ 0 := by simp
    field_simp
  · rw [step_rees_eq _ _ hY hZ out, dist_self]
  · refine (pow_le_pow_left₀ (integral_nonneg fun _ => dist_nonneg)
      ((integral_dist_step _ _).trans_le (relVal_add_relVal_le_dist _ _)) 2).trans ?_
    rw [mul_pow, Red.mass_eq, Real.sq_sqrt E.dim_nonneg, rees_filtLat _ _ hx hR, rees_filtLat _ _ hx' hR, dist_comm]
    refine mul_le_mul_of_nonneg_left ((EuclideanCone.dist_coneAdd_sq_le ..).trans_eq ?_) E.dim_nonneg
    rw [dist_comm, EuclideanCone.dist_self_coneAdd, RealFiltration.norm_map, RealFiltration.norm_map]

end Pairing

end FontaineMazurTheory
