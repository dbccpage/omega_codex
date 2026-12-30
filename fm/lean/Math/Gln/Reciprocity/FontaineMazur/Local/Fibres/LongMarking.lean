import Gln.Reciprocity.FontaineMazur.Local.Fibres.Cells
import Gln.Reciprocity.FontaineMazur.Local.Fibres.MarkingBarycentre
import Gln.Reciprocity.FontaineMazur.Local.Fibres.RegularFamily
import Gln.Reciprocity.FontaineMazur.Local.Fibres.DefectGrowth

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {ε M V a b ϱ ω A : ℝ}

namespace Long

theorem dist_barycentre_le {ι : Type} {s : Finset ι} {δ : ι → Λ} (apart : Depth.Apart s δ) (hε : 0 < ε) {t : ℝ≥0}
    (ht : ∑ i ∈ s, size (δ i) = t) {y w : ι → RealFiltration G.Sub} {y₀ w₀ : RealFiltration G.Sub}
    (near : ∀ i, dist (y i) (w i) ≤ ε) (near₀ : dist y₀ w₀ ≤ ε) (height : HtLE w₀ (t * ε ^ 2 / 2)) :
    dist (t • w₀) (barycentre s δ w) ≤ 4 * t * ε + (∑ i ∈ s, defect (δ i) y₀ (y i)) / (2 * ε) := by
  have pos i (hi : i ∈ s) : 0 ≤ size (δ i) := size_nonneg (apart.nonneg i hi)
  have move {y w : ι → RealFiltration G.Sub} (h : ∀ i, dist (y i) (w i) ≤ ε) :
      dist (barycentre s δ y) (barycentre s δ w) ≤ t * ε := by
    rw [← ht, Finset.sum_mul]
    exact (FontaineMazurTheory.dist_barycentre_le apart _ _).trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i) (pos i hi))
  have h₁ : dist (t • w₀) (barycentre s δ fun _ => w₀) ≤ t * ε := by
    refine le_of_sq_le_sq (((isBarycentre_barycentre apart _).dist_sq_le (height.smul t)).trans ?_) (by positivity)
    have n := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (norm_barycentre_le apart fun _ => w₀) 2
    have p := Finset.sum_le_sum fun i hi => inner_le_pairing (apart.nonneg i hi) (t • w₀) w₀
    rw [← Finset.sum_mul, ht] at n p
    rw [CatZeroCone.inner_smul_left, EuclideanCone.inner_self] at p
    rw [EuclideanCone.norm_smul]
    linarith
  have h₂ : dist (barycentre s δ fun _ => y₀) (barycentre s δ y) ≤ t * ε + (∑ i ∈ s, defect (δ i) y₀ (y i)) / (2 * ε) := by
    rw [← ht, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
    refine (dist_barycentre_le_defect apart _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have := pos i hi
    have := defect_nonneg (apart.nonneg i hi) y₀ (y i)
    exact sqrt_le_iff.2 ⟨by positivity, le_trans (le_of_eq (by field_simp; ring)) (four_mul_le_sq_add _ _)⟩
  linarith [move near, move (y := fun _ => w₀) (w := fun _ => y₀) fun _ => dist_comm y₀ w₀ ▸ near₀,
    dist_triangle (t • w₀) (barycentre s δ y) (barycentre s δ w),
    dist_triangle4 (t • w₀) (barycentre s δ fun _ => w₀) (barycentre s δ fun _ => y₀) (barycentre s δ y)]

theorem mass_eq : CompleteMetricLattice.mass G.Sub = 1 := G.dim_eq

theorem dist_smul_le {w : RealFiltration G.Sub} (h : w.IsBounded M) (hM : 0 ≤ M) (q : ℝ≥0) :
    dist (q • w) w ≤ |(q : ℝ) - 1| * M := by
  have n : ‖w‖ ≤ M := by simpa only [mass_eq, sqrt_one, mul_one] using h.norm_le hM
  have := EuclideanCone.norm_nonneg w
  grw [← n]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanCone.dist_sq_eq, CatZeroCone.inner_smul_left, EuclideanCone.inner_self, EuclideanCone.norm_smul, mul_pow |_|, sq_abs]
  linarith

theorem const_le_affine {w : RealFiltration G.Sub} {t : ℝ≥0} {c : ℝ} (pos : 0 < t) (h : const a ≤ w) (le : c ≤ t * a + b) :
    const c ≤ (t • w).translate b := const_le_iff.2 fun x hx => by
  rw [step_translate, step_smul pos.ne']
  exact const_le_iff.1 h _ ((div_le_iff₀ (by positivity)).2 (by linarith))

theorem affine_le_const {w : RealFiltration G.Sub} {t : ℝ≥0} {c : ℝ} (pos : 0 < t) (h : w ≤ const a) (le : t * a + b ≤ c) :
    (t • w).translate b ≤ const c := le_const_iff.2 fun x hx => by
  rw [step_translate, step_smul pos.ne']
  exact le_const_iff.1 h _ ((lt_div_iff₀ (by positivity)).2 (by linarith))

variable (c : g.Cells a b ϱ ω A) (T : Sites K Λ) (X : Pt K)

theorem sum_integral_le (le : a ≤ b) : ∑ i, ∫ x, c.divisor i x ≤ b - a := by
  have int i (_ : i ∈ Finset.univ) := (c.isDivisor i).integrable
  rw [← integral_finsetSum _ int, ← volume_real_strip (K := K) le, ← integral_indicator_one measurableSet_strip]
  exact integral_mono (integrable_finsetSum _ int) (integrable_strip ..) fun x =>
    sum_le_of_disjoint (c.disjoint · x) (indicator_nonneg (fun _ _ => zero_le_one) x) fun i =>
      le_indicator_apply (fun _ => c.le_one i x) fun out => (not_imp_comm.1 c.mem out).le

def places (i : c.Cell) : Set T.Place := T.taking (Function.support (c.divisor i)) X

theorem measurableSet_places (i : c.Cell) : MeasurableSet (places c T X i) :=
  T.measurableSet_taking (c.isDivisor i).continuous.isOpen_support.measurableSet X

theorem volume_places (i : c.Cell) : volume (places c T X i) ≠ ⊤ := T.volume_taking_ne_top (fun _ => c.mem) X

theorem integrable_places (i : c.Cell) (t : ℝ) : Integrable ((places c T X i).indicator fun _ => t) :=
  (integrableOn_const (volume_places c T X i)).integrable_indicator (measurableSet_places c T X i)

theorem markDepth_le (small : ϱ ≤ 1) (i : c.Cell) :
    T.markDepth (c.divisor i) X ≤ (3 * (c.centre i).freq) • T.depth (places c T X i) := by
  rw [T.markDepth_eq_chart X (c.isDivisor i).isWeight, Sites.depth,
    ← T.chart.indicator_const (measurableSet_places c T X i) (volume_places c T X i)]
  refine T.chart.mono ((T.integrable_weight (c.isDivisor i) X).const_mul _) (integrable_places ..)
    (T.frequency_mul_weight_le (B := Function.support (c.divisor i)) (fun _ => id) (fun x hx => ?_) X)
  grw [c.le_one, Gauge.frequency_le_of_dist_le₂ ((c.near hx).trans small) le_rfl]
  linarith

theorem sum_volume_le (small : ϱ ≤ 1 / 4) (le : a ≤ b) :
    ∑ i, volume.real (places c T X i) * (c.centre i).freq ≤ 3 / 2 * (X.freq * (10 * (b - a + 1))) := by
  have int i (_ : i ∈ Finset.univ) := integrable_places c T X i (c.centre i).freq
  grw [← T.integral_weight_strip_le X le, ← integral_const_mul, ← integral_const_mul]
  simp only [← smul_eq_mul (volume.real _), ← integral_indicator_const _ (measurableSet_places c T X _)]
  rw [← integral_finsetSum _ int]
  refine integral_mono (integrable_finsetSum _ int) (((T.integrable_weight_strip ..).const_mul _).const_mul _) fun v => ?_
  have : 0 ≤ T.weight ((strip a b).indicator 1) X v := T.weight_nonneg X (indicator_nonneg fun _ _ => zero_le_one) v
  refine sum_le_of_disjoint (fun ne => (c.disjoint ne ((T.frob v)⁻¹ * X)).imp (fun e => indicator_of_notMem (·.2 e) _)
    fun e => indicator_of_notMem (·.2 e) _) (by positivity) fun i => indicator_apply_le' (fun m => ?_) fun _ => by positivity
  simp only [Sites.weight, indicator_of_mem (c.mem m.2), Pi.one_apply, mul_one_div, ← T.frequency_frob_inv_mul X m.1.ne_zero]
  linarith [Gauge.le_frequency_of_dist_le ((c.near m.2).trans small), (c.centre i).frequency_pos₂]

end Long

theorem Sites.IsRegular.eventually_exists_marking {T : Sites K Λ} {y : Pt K → RealFiltration G.Sub} (h : T.IsRegular g ε M y)
    (𝒞 : T.Curves G g) (doubling : g.Doubling V) (ε_le : ε ≤ 1) : ∀ᶠ n : ℝ in atTop, ∃ z : Marking G g,
    z.HasOrder 1 (1088 * V ^ 2 * M ^ 2 / ε) ∧ z.room = 1 ∧ z.high - z.low = n ∧ (∀ i, ∃ H, HtLE (z.value i) H) ∧
    ∀ᶠ X in comap Pt.u atTop, dist (((3 * M / n).toNNReal • z.eta T X).translate (2 * M)) (y X) ≤ 40 * ε := by
  obtain ⟨hε, hM, ⟨H, u₀, height⟩, -, u₁, congruent⟩ := h
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop (12 * M * H / ε ^ 2)] with n hn long
  have small : (4 * M)⁻¹ ≤ 1 / 4 := by grw [← hM]; norm_num
  have le : max u₀ u₁ ≤ max u₀ u₁ + n := by linarith
  obtain ⟨c⟩ := doubling.nonempty_cells le (ϱ := (4 * M)⁻¹) (ω := ε / M / 8) ⟨by positivity, by linarith⟩ (by positivity)
  choose w near bounded htLE using fun i => height (c.centre i) (le_of_max_le_left (c.centre_mem i).1)
  have ratio : ε / M ≤ 1 := div_le_one_of_le₀ (ε_le.trans hM) (by positivity)
  have ratio₀ : 0 < ε / M := by positivity
  have lower := c.le_sum
  have upper := Long.sum_integral_le c le
  simp only [add_sub_cancel_left] at lower upper
  obtain ⟨k, k_pos, hk⟩ : ∃ k : ℝ≥0, 0 < k ∧ (k : ℝ) = (3 * M)⁻¹ :=
    ⟨_, toNNReal_pos.2 (by positivity), coe_toNNReal (3 * M)⁻¹ (by positivity)⟩
  have kM : k * M = 1 / 3 := by rw [hk]; field_simp
  let z : Marking G g :=
    { Cell := c.Cell, divisor := c.divisor, value i := (k • w i).translate (-(2 / 3)), isDivisor := c.isDivisor
      disjoint := c.disjoint, low := _, high := _, low_le := le, mem_range := c.mem
      const_le i := Long.const_le_affine k_pos (bounded i).1 (by linarith)
      le_const i := Long.affine_le_const k_pos (bounded i).2 (by linarith)
      room := 1, room_pos := one_pos
      admissible i := by simpa using c.admissible (d := 1) (by positivity) zero_le_one (by linarith) i
      room_le := by nlinarith only [lower, ratio, hn] }
  refine ⟨z, ⟨zero_le_one, by positivity, c.le_one, fun i => (c.lipschitz i).mono (le_of_eq (by field_simp; ring))⟩, rfl,
    add_sub_cancel_left .., fun i => ⟨_, ((htLE i).smul k).translate _⟩, ?_⟩
  obtain ⟨η, η_pos, η_le⟩ := exists_pos_mul_lt (a := ε ^ 2 * k * n) (by positivity) (Fintype.card c.Cell)
  choose u₂ congruent using fun i => congruent (c.centre i) (le_of_max_le_right (c.centre_mem i).1) η η_pos
  have lim := tendsto_finsetSum Finset.univ fun i _ => 𝒞.tendsto_weight (c.isDivisor i)
  filter_upwards [tendsto_comap.eventually_ge_atTop u₀, eventually_all.2 fun i => tendsto_comap.eventually_ge_atTop (u₂ i),
    (lim.sub_const n).abs.eventually_le_const (u := ε / M / 2 * n)
      (abs_lt.2 ⟨by nlinarith only [lower, ratio₀, hn], by nlinarith only [upper, ratio₀, hn]⟩)] with X far far' total
  obtain ⟨w₀, near₀, bounded₀, htLE₀⟩ := height X far
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0, ∑ i, ∫ v, T.weight (c.divisor i) X v = q * n :=
    ⟨⟨_, div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg (T.weight_nonneg X (c.isDivisor i).nonneg))
      (by positivity : 0 ≤ n)⟩, (div_mul_cancel₀ _ (by positivity)).symm⟩
  rw [hq, ← sub_one_mul, abs_mul, abs_of_pos (a := n) (by positivity), mul_le_mul_iff_left₀ (by positivity)] at total
  obtain ⟨q₁, q₂⟩ := abs_le.1 total
  obtain ⟨κ, κ_pos, hκ⟩ : ∃ κ : ℝ≥0, 0 < κ ∧ (κ : ℝ) = k * n * X.freq :=
    ⟨_, toNNReal_pos.2 (by positivity), coe_toNNReal (k * n * X.freq) (by positivity)⟩
  have apart : Depth.Apart Finset.univ fun i => T.markDepth (c.divisor i) X := z.apart T X
  have apart' : Depth.Apart Finset.univ fun i => (k : ℝ) • T.markDepth (c.divisor i) X := apart.smul fun _ _ => k.2
  have sum : ∑ i, size (T.markDepth (c.divisor i) X) = X.freq * (q * n) := by
    simp only [T.size_markDepth X (c.isDivisor _).isWeight, ← Finset.mul_sum, hq]
  have defects : ∑ i, defect ((k : ℝ) • T.markDepth (c.divisor i) X) (y X) (y (c.centre i)) ≤ 61 * κ * ε ^ 2 := by
    have each i : defect ((k : ℝ) • T.markDepth (c.divisor i) X) (y X) (y (c.centre i)) ≤
        3 * k * ε ^ 2 * (volume.real (Long.places c T X i) * (c.centre i).freq) + η * X.freq := by
      refine (Deeper.defect_mono (apart'.nonneg i (by simp)) ?_ _ _).trans <| (congruent i X (far' i) _
        (Long.measurableSet_places c T X i) (Long.volume_places c T X i) fun v m => ⟨m.1, ?_⟩).trans_eq (by rw [hk]; ring)
      · refine (smul_le_smul_of_nonneg_left (Long.markDepth_le c T X (by linarith) i) k.coe_nonneg).trans_eq ?_
        rw [hk]; module
      · rw [← g.dist_mul_left _ _ (T.frob v)⁻¹, inv_mul_cancel_left]
        exact (c.near m.2).trans (by gcongr; linarith)
    grw [Finset.sum_le_sum fun i _ => each i, Finset.sum_add_distrib, ← Finset.mul_sum, Long.sum_volume_le c T X small le,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hκ]
    linear_combination X.freq * η_le.le + 15 * k * ε ^ 2 * X.freq * (by linarith : 3 ≤ n)
  have key := Long.dist_barycentre_le apart' hε (t := κ * q) (by simp [← Finset.mul_sum, sum, hκ]; ring) near near₀ <|
    htLE₀.mono <| by
      grw [NNReal.coe_mul, ← (by linarith : 1 / 2 ≤ (q : ℝ)), hκ, hk, ← long]
      field_simp; linarith
  have eta : ((3 * M / n).toNNReal • z.eta T X).translate (2 * M) =
      (κ⁻¹ • barycentre Finset.univ (fun i => (k : ℝ) • T.markDepth (c.divisor i) X) w).translate (2 * M * (1 - q)) := by
    have e : (3 * M / n).toNNReal * X.freq⁻¹.toNNReal = κ⁻¹ := by
      ext; rw [NNReal.coe_mul, coe_toNNReal _ (by positivity), coe_toNNReal _ (by positivity), NNReal.coe_inv, hκ, hk]
      field_simp
    rw [Marking.eta, smul_smul, e, show (z.lat T X).hn = _ from
      (harderNarasimhan_dataLat_eq_barycentre apart fun i _ => z.isBounded_value i).trans (barycentre_translate apart (k • w ·) fun _ => -(2 / 3)),
      barycentre_smul apart.nonneg, smul_translate, RealFiltration.translate_translate,
      ← Finset.sum_mul, sum, NNReal.coe_inv, hκ, hk]
    congr 1
    have := X.frequency_pos₂
    field_simp; ring
  rw [eta]
  generalize barycentre Finset.univ (fun i => (k : ℝ) • T.markDepth (c.divisor i) X) w = β at key
  have h₁ : dist (κ⁻¹ • β) (q • w₀) ≤ 37 * ε := by
    grw [← inv_smul_smul₀ κ_pos.ne' (q • w₀), EuclideanCone.dist_smul_smul, smul_smul, dist_comm, key, defects]
    push_cast; field_simp; linarith
  have h₂ : |(q : ℝ) - 1| * M ≤ ε / 2 := by grw [total]; field_simp; rfl
  have h₃ := (κ⁻¹ • β).dist_translate (2 * M * (1 - q))
  rw [Long.mass_eq, sqrt_one, abs_mul, abs_of_pos (by positivity), abs_sub_comm] at h₃
  linarith [dist_triangle_left ((κ⁻¹ • β).translate (2 * M * (1 - q))) (y X) (κ⁻¹ • β), dist_comm (y X) w₀,
    dist_triangle4 (κ⁻¹ • β) (q • w₀) w₀ (y X), Long.dist_smul_le bounded₀ (by positivity) q]

end FontaineMazurTheory.Local
