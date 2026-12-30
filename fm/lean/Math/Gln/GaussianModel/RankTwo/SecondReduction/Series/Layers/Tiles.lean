import Gln.GaussianModel.RankTwo.Square.Margins.SmoothProfiles
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

noncomputable section
namespace RankTwoForms.Integers
open Filter Topology MeasureTheory Set Square
open scoped ENNReal

def tileProfile : Posn → ℝ := plateau (-8⁻¹) 8⁻¹ 8⁻¹

theorem gentle_tileProfile : Gentle 1 64 tileProfile := (gentle_plateau (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num)

theorem bump_le_one (u) : tileProfile u ≤ 1 := plateau_le_one u

theorem bump_eq_one₂ {u : Posn} (h : |u.1| ≤ 8⁻¹) : tileProfile u = 1 := plateau_eq_one (by norm_num) (abs_le.1 h)

theorem bump_eq_zero₂ {u : Posn} (h : 4⁻¹ ≤ |u.1|) : tileProfile u = 0 := by
  by_contra n
  have ⟨a, b⟩ := mem_of_plateau (by norm_num) n
  exact h.not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)

def gentleProfilesBelowTileProfile : Set (Posn → ℝ) := {χ | Gentle 1 64 χ ∧ χ ≤ tileProfile}

theorem zero_mem_gentleProfilesBelowTileProfile : 0 ∈ gentleProfilesBelowTileProfile := ⟨.zero (by norm_num), gentle_tileProfile.nonneg⟩

theorem bump_mem_profilesBelowBump : tileProfile ∈ gentleProfilesBelowTileProfile := ⟨gentle_tileProfile, le_rfl⟩

structure Tile where
  (lo hi : Posn → ℝ)
  lo_mem : lo ∈ gentleProfilesBelowTileProfile
  hi_mem : hi ∈ gentleProfilesBelowTileProfile
  le : lo ≤ hi

namespace Tile
variable (T : Tile) {d : ℝ} {z : Posn × ℝ}

def region : Set (Posn × ℝ) := {z | z.2 ∈ Ico (T.lo z.1) (T.hi z.1)}

def area : ℝ := mass T.hi - mass T.lo

theorem area_eq : T.area = ∫ u, T.hi u - T.lo u := (integral_sub T.hi_mem.1.profile.integrable T.lo_mem.1.profile.integrable).symm

theorem integrable : Integrable fun u => T.hi u - T.lo u := T.hi_mem.1.profile.integrable.sub T.lo_mem.1.profile.integrable

theorem area_pos (m : z ∈ T.region) : 0 < T.area := T.area_eq ▸ integral_pos_of_integrable_nonneg_nonzero
  (T.hi_mem.1.continuous.sub T.lo_mem.1.continuous) T.integrable (fun u => sub_nonneg.2 (T.le u)) (sub_pos.2 (m.1.trans_lt m.2)).ne'

theorem measurableSet : MeasurableSet T.region := by
  simpa [region] using measurableSet_region_between_co T.lo_mem.1.continuous.measurable T.hi_mem.1.continuous.measurable .univ

theorem volume_region : volume T.region = .ofReal T.area := by
  rw [Measure.volume_eq_prod, Measure.prod_apply T.measurableSet, area_eq,
    ofReal_integral_eq_lintegral_ofReal T.integrable (.of_forall fun u => sub_nonneg.2 (T.le u))]
  exact lintegral_congr fun u => Real.volume_Ico (a := T.lo u) (b := T.hi u)

def Small (d : ℝ) : Prop := ∃ c, T.region ⊆ Metric.closedBall c (2 * d)

theorem exists_chain {n : ℕ} (p : 0 < n) : Relation.ReflTransGen (fun χ χ' => ∃ T : Tile, T.lo = χ ∧ T.hi = χ' ∧ T.Small (n : ℝ)⁻¹) 0 tileProfile := by
  set d := (n : ℝ)⁻¹
  have d0 : 0 < d := by positivity
  set k := d ^ 2 / (datum.d + 1)
  have k0 : 0 < k := by positivity
  have k1 : k ≤ d := (div_le_self (sq_nonneg d) (by simp)).trans (pow_le_of_le_one d0.le (Nat.cast_inv_le_one n) two_ne_zero)
  let χ (a : ℝ) (U) := tileProfile ⊓ ((fun _ => a) + k • rampOn d U)
  have e (a U u) : χ a U u = min (tileProfile u) (a + k * rampOn d U u) := rfl
  have r (U u) : 0 ≤ k * rampOn d U u := mul_nonneg k0.le (rampOn_nonneg u)
  have g {a} (h : 0 ≤ a) (U) : χ a U ∈ gentleProfilesBelowTileProfile := ⟨gentle_tileProfile.inf (fun u => add_nonneg h (r U u))
    (((Semiconcave.const a le_rfl).add ((semiconcave_rampOn d U).smul k0.le)).mono (by simp only [k, zero_add]; field_simp; norm_num)), inf_le_left⟩
  set R := fun χ χ' => ∃ T : Tile, T.lo = χ ∧ T.hi = χ' ∧ T.Small d
  have step {a} (h : 0 ≤ a) (U x) : R (χ a U) (χ a (Metric.ball x d ∪ U)) := by
    refine ⟨⟨_, _, g h U, g h (Metric.ball x d ∪ U), fun u => ?_⟩, rfl, rfl, (x, a), ?_⟩
    · rw [e, e]; gcongr; exact rampOn_mono d0 subset_union_right u
    rintro ⟨u, y⟩ ⟨l, l'⟩
    simp only [e, lt_min_iff, min_le_iff] at l l'
    replace l := l.resolve_left l'.1.not_ge
    obtain ⟨v, m, c⟩ := mem_of_rampOn_ne (σ := u) d0 (subset_union_right (s := Metric.ball x d) (t := U)) fun h => (h ▸ l).not_gt l'.2
    have m : dist v x < d := m.1.resolve_right m.2
    have := mul_le_of_le_one_right k0.le (rampOn_le_one (d := d) (U := Metric.ball x d ∪ U) u)
    refine show max (dist u x) |y - a| ≤ 2 * d from max_le ?_ (abs_le.2 ⟨?_, ?_⟩) <;> linarith [dist_triangle u v x, r U u, l'.2]
  have row {a} (h : 0 ≤ a) (s : Finset Posn) : Relation.ReflTransGen R (χ a ∅) (χ a (⋃ x ∈ s, Metric.ball x d)) := by
    classical
    induction s using Finset.induction with
    | empty => simpa using .refl
    | insert x s _ ih => exact s.set_biUnion_insert x (Metric.ball · d) ▸ ih.tail (step h _ x)
  obtain ⟨s, -, cover⟩ := (isCompact_closedBall (0 : Posn) (d + 1)).elim_nhds_subcover _ fun x _ => Metric.ball_mem_nhds x d0
  have first (a u) : χ a ∅ u = min (tileProfile u) a := by simp [e, rampOn_eq_zero]
  have last {a} (h : 0 ≤ a) : χ a (⋃ x ∈ s, Metric.ball x d) = χ (a + k) ∅ := funext fun u => by
    rw [first, e]; rcases le_or_gt 4⁻¹ |u.1| with l | l
    · simp [bump_eq_zero₂ l, add_nonneg h (r _ u), add_nonneg h k0.le]
    · rw [rampOn_eq_one d0 (Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall' ?_).trans cover)), mul_one]
      grw [dist_zero_right, u.norm_le, l]; norm_num
  have all (j : ℕ) : Relation.ReflTransGen R 0 (χ (j * k) ∅) := by
    induction j with
    | zero => convert Relation.ReflTransGen.refl; ext u; simp [first, gentle_tileProfile.nonneg]
    | succ j ih =>
      have h : 0 ≤ j * k := by positivity
      exact ih.trans (by simpa only [last h, Nat.cast_succ, add_one_mul] using row h s)
  obtain ⟨j, l⟩ := exists_nat_ge (1 / k)
  convert all j; ext u; simp [first, (bump_le_one u).trans ((div_le_iff₀ k0).1 l)]

variable {E : Type*} {H : E → (Posn → ℝ) → ℝ}

theorem exists_density (m : ∀ e, MonotoneOn (H e) gentleProfilesBelowTileProfile) {χ} (h : Relation.ReflTransGen (fun χ χ' => ∃ T : Tile, T.lo = χ ∧ T.hi = χ' ∧ T.Small d) 0 χ) :
    ∃ f : E → Posn × ℝ → ℝ≥0∞, (∀ e, Measurable (f e) ∧ ∫⁻ z, f e z ≤ .ofReal (H e χ - H e 0)) ∧
      ∀ z : Posn × ℝ, z.2 ∈ Ico 0 (χ z.1) → ∃ T : Tile, z ∈ T.region ∧ T.Small d ∧ ∀ e, .ofReal ((H e T.hi - H e T.lo) / T.area) ≤ f e z := by
  induction h with
  | refl => exact ⟨0, fun _ => ⟨measurable_const, by simp⟩, by simp⟩
  | tail _ h ih =>
    obtain ⟨T, rfl, rfl, s⟩ := h
    obtain ⟨f, a, b⟩ := ih
    refine ⟨fun e z => f e z + T.region.indicator (fun _ => .ofReal ((H e T.hi - H e T.lo) / T.area)) z,
      fun e => ⟨(a e).1.add (measurable_const.indicator T.measurableSet), ?_⟩, fun z k => ?_⟩
    · have n := sub_nonneg.2 (m e T.lo_mem T.hi_mem T.le)
      have p : 0 ≤ T.area := T.area_eq ▸ integral_nonneg fun u => sub_nonneg.2 (T.le u)
      grw [lintegral_add_left (a e).1, (a e).2, lintegral_indicator_const T.measurableSet, volume_region, ← ENNReal.ofReal_mul' p,
        ← ENNReal.ofReal_add (sub_nonneg.2 (m e zero_mem_gentleProfilesBelowTileProfile T.lo_mem T.lo_mem.1.nonneg)) (by positivity)]
      gcongr; rcases p.eq_or_lt with p | p
      · simpa [← p] using n
      · simp [p.ne']
    · rcases lt_or_ge z.2 (T.lo z.1) with l | l
      · exact (b z ⟨k.1, l⟩).imp fun _ h => ⟨h.1, h.2.1, fun e => le_add_right (h.2.2 e)⟩
      · exact ⟨T, ⟨l, k.2⟩, s, fun e => le_add_left (indicator_of_mem (s := T.region) ⟨l, k.2⟩ (fun _ => _)).ge⟩

theorem ae_exists_seq [Countable E] (m : ∀ e, MonotoneOn (H e) gentleProfilesBelowTileProfile) : ∀ᵐ z : Posn × ℝ, z.2 ∈ Ico 0 (tileProfile z.1) → ∃ T : ℕ → Tile,
    (∀ k, 0 < (T k).area) ∧ Tendsto (fun k => (T k).region) atTop (𝓝 z).smallSets ∧ ∀ e, ∃ C, ∀ k, H e (T k).hi - H e (T k).lo ≤ C * (T k).area := by
  choose f a b using fun n : ℕ => exists_density m (exists_chain n.succ_pos)
  obtain ⟨c, p, s⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero (fun e => .ofReal (H e tileProfile - H e 0)) (by simp)
  have k (n) : Measurable fun z => ∑' e, f n e z * c e := .tsum fun e => (a n e).1.mul_const _
  have i (n) : ∫⁻ z, ∑' e, f n e z * c e ≤ 1 := by
    grw [lintegral_tsum fun e => ((a n e).1.mul_const _).aemeasurable, ← s]
    exact ENNReal.tsum_le_tsum fun e => by grw [lintegral_mul_const _ (a n e).1, (a n e).2]
  filter_upwards [ae_lt_top (.liminf k) (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((lintegral_liminf_le k).trans (liminf_le_of_frequently_le' (.of_forall i))))] with z h w
  obtain ⟨C, h, -⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨n, o, h⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := h))
  choose T r s l using fun k => b (n k) z w
  refine ⟨T, fun k => area_pos _ (r k), Metric.nhds_basis_closedBall.smallSets.tendsto_right_iff.2 fun ε e => ?_, fun e => ⟨(C / c e : NNReal), fun k => ?_⟩⟩
  · filter_upwards [(((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ((tendsto_add_atTop_nat 1).comp o.tendsto_atTop)).const_mul 2).eventually_le_const
      (u := ε / 2) (by simpa)] with k l y m
    obtain ⟨x, s⟩ := s k
    exact (dist_triangle_right y z x).trans ((add_le_add ((s m).out.trans l) ((s (r k)).out.trans l)).trans (add_halves ε).le)
  · rw [← div_le_iff₀ (area_pos _ (r k)), ← ENNReal.ofReal_le_coe, ENNReal.coe_div (p e).ne', ENNReal.le_div_iff_mul_le (by simp [(p e).ne']) (by simp)]
    grw [l, ← h k]; exact ENNReal.le_tsum (f := fun e => f (n k) e z * c e) e

theorem ae_exists_seq_ultra [Countable E] {I : Type*} (𝒰 : Ultrafilter I) {H : E → I → (Posn → ℝ) → ℝ}
    (h : ∀ e, ∃ C, ∀ᶠ i in 𝒰, MonotoneOn (H e i) gentleProfilesBelowTileProfile ∧ H e i tileProfile - H e i 0 ≤ C) : ∀ᵐ z : Posn × ℝ, z.2 ∈ Ico 0 (tileProfile z.1) → ∃ T : ℕ → Tile,
    (∀ k, 0 < (T k).area) ∧ Tendsto (fun k => (T k).region) atTop (𝓝 z).smallSets ∧
      ∀ e, ∃ C, ∀ k, ∀ᶠ i in 𝒰, H e i (T k).hi - H e i (T k).lo ≤ C * (T k).area := by
  have (e χ) (m : χ ∈ gentleProfilesBelowTileProfile) : ∃ x, Tendsto (fun i => H e i χ - H e i 0) 𝒰 (𝓝 x) := by
    obtain ⟨C, h⟩ := h e
    refine ((isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds' (𝒰.map _) (h.mono fun i h => ?_)).imp fun _ => And.right
    exact ⟨sub_nonneg.2 (h.1 zero_mem_gentleProfilesBelowTileProfile m m.1.nonneg), (sub_le_sub_right (h.1 m bump_mem_profilesBelowBump m.2) _).trans h.2⟩
  choose! G t using this
  filter_upwards [ae_exists_seq (H := G) fun e χ m χ' m' l => le_of_tendsto_of_tendsto (t e χ m) (t e χ' m')
    ((h e).choose_spec.mono fun i h => sub_le_sub_right (h.1 m m' l) _)] with z h w
  obtain ⟨T, p, s, h⟩ := h w
  refine ⟨T, p, s, fun e => (h e).elim fun C h => ⟨C + 1, fun k => ?_⟩⟩
  simpa using ((t e _ (T k).hi_mem).sub (t e _ (T k).lo_mem)).eventually_le_const (u := (C + 1) * (T k).area) (by linarith [h k, p k])

end Tile
end RankTwoForms.Integers
