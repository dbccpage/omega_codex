import Gln.GaussianModel.SteinbergRankThree.Frames.HaarMeasure
import Gln.GaussianModel.SteinbergRankThree.Surface.Profile.Area
import Mathlib.MeasureTheory.Function.Floor

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Filter Topology MeasureTheory Function Set
open scoped NNReal

variable [Datum] {ψ φ : Gt → ℝ} {ε : ℝ} {A : Set Gt}

structure IsSimple (ψ : Gt → ℝ) : Prop where
  nonneg (u) : 0 ≤ ψ u
  measurable : Measurable ψ
  finite : (range ψ).Finite
  compact : HasCompactSupport ψ

namespace IsSimple

theorem zero : IsSimple 0 := ⟨fun _ => le_rfl, measurable_const, finite_range_const, .zero⟩

theorem map₂ (a : IsSimple ψ) (b : IsSimple φ) (f : ℝ → ℝ → ℝ) (n : ∀ s ≥ 0, ∀ t ≥ 0, 0 ≤ f s t := by intros; positivity)
    (z : f 0 0 = 0 := by simp) : IsSimple fun u => f (ψ u) (φ u) :=
  let s := (SimpleFunc.pair ⟨ψ, fun _ => a.measurable (.singleton _), a.finite⟩ ⟨φ, fun _ => b.measurable (.singleton _), b.finite⟩).map (uncurry f)
  ⟨fun u => n _ (a.nonneg u) _ (b.nonneg u), s.measurable, s.finite_range, a.compact.comp₂_left b.compact z⟩

theorem add (a : IsSimple ψ) (b : IsSimple φ) : IsSimple (ψ + φ) := a.map₂ b fun s t => s + t
theorem sup (a : IsSimple ψ) (b : IsSimple φ) : IsSimple (ψ ⊔ φ) := a.map₂ b max
theorem inf (a : IsSimple ψ) (b : IsSimple φ) : IsSimple (ψ ⊓ φ) := a.map₂ b min
theorem smul (a : IsSimple ψ) (p : 0 ≤ ε) : IsSimple (ε • ψ) := a.map₂ a fun s _ => ε * s

theorem indicator (a : IsSimple ψ) (m : MeasurableSet A) : IsSimple (A.indicator ψ) :=
  ⟨indicator_nonneg fun u _ => a.nonneg u, a.measurable.indicator m,
    (a.finite.insert 0).subset (range_subset_iff.2 fun u => by by_cases h : u ∈ A <;> simp [h]), a.compact.mono (by simp)⟩

theorem const (p : 0 ≤ ε) (m : MeasurableSet A) (c : IsCompact (closure A)) : IsSimple (A.indicator fun _ => ε) :=
  ⟨indicator_nonneg fun _ _ => p, measurable_const.indicator m,
    (toFinite {0, ε}).subset (range_subset_iff.2 fun u => by by_cases h : u ∈ A <;> simp [h]),
    .of_support_subset_isCompact c (support_indicator_subset.trans subset_closure)⟩

theorem comp (a : IsSimple ψ) (e : Gt ≃ₜ Gt) : IsSimple (ψ ∘ e) :=
  ⟨fun _ => a.nonneg _, a.measurable.comp e.measurable, a.finite.subset (range_comp_subset_range ..), a.compact.comp_homeomorph e⟩

theorem mul_left (a : IsSimple ψ) (g : Gt) : IsSimple fun u => ψ (g * u) := a.comp (.mulLeft g)
theorem mul_right (a : IsSimple ψ) (g : Gt) : IsSimple fun u => ψ (u * g) := a.comp (.mulRight g)
theorem inv (a : IsSimple ψ) : IsSimple fun u => ψ u⁻¹ := a.comp (.inv Gt)

theorem integrable (a : IsSimple ψ) : Integrable ψ := by
  obtain ⟨c, h⟩ := a.finite.bddAbove
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport ψ)).1 <| .of_bound a.compact.measure_lt_top
    a.measurable.aestronglyMeasurable c (.of_forall fun u => (Real.norm_of_nonneg (a.nonneg u)).trans_le (h ⟨u, rfl⟩))

theorem integrable_sq (a : IsSimple ψ) : Integrable fun u => ψ u ^ 2 := (a.map₂ a fun s _ => s ^ 2).integrable

end IsSimple

def below (ε : ℝ) (ψ : Gt → ℝ) (u : Gt) : ℝ := ε * ⌊ψ u / ε⌋₊

def above (ε : ℝ) (ψ : Gt → ℝ) (u : Gt) : ℝ := ε * ⌈ψ u / ε⌉₊

theorem support_below : support (below ε ψ) ⊆ support ψ := fun _ => mt fun h => by simp [below, h]
theorem support_above : support (above ε ψ) ⊆ support ψ := fun _ => mt fun h => by simp [above, h]

section

variable (p : 0 < ε) (ψ : Profile 𝔾) (u : Gt)
include p

theorem below_le : below ε ψ u ≤ ψ u := (le_div_iff₀' p).1 (Nat.floor_le (div_nonneg (ψ.nonneg u) p.le))
theorem le_above : ψ u ≤ above ε ψ u := (div_le_iff₀' p).1 (Nat.le_ceil _)
theorem lt_below_add : ψ u < below ε ψ u + ε := ((div_lt_iff₀' p).1 (Nat.lt_floor_add_one _)).trans_eq (mul_add_one ..)

theorem above_lt_add : above ε ψ u < ψ u + ε :=
  (mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (div_nonneg (ψ.nonneg u) p.le)) p).trans_eq (by field_simp)

theorem isSimple_round {f : ℝ → ℕ} (m : Monotone f) (z : f 0 = 0) : IsSimple fun u : Gt => ε * f (ψ u / ε) :=
  ⟨fun _ => by positivity, ((Nat.mono_cast.comp m).measurable.comp (ψ.continuous.measurable.div_const ε)).const_mul ε,
    ((finite_Iic (f (ψ.peak / ε))).image fun n : ℕ => ε * n).subset (range_subset_iff.2 fun u => ⟨_, m (by grw [ψ.le_peak u]), rfl⟩),
    ψ.hasCompactSupport.comp_left (g := fun t => ε * f (t / ε)) (by simp [z])⟩

theorem isSimple_below : IsSimple (below ε ψ) := isSimple_round p ψ Nat.floor_mono Nat.floor_zero
theorem isSimple_above : IsSimple (above ε ψ) := isSimple_round p ψ Nat.ceil_mono Nat.ceil_zero

end

theorem tendsto_integral_sq (ψ : Profile 𝔾) {φ : ℝ → Gt → ℝ} (s : ∀ ε > 0, IsSimple (φ ε)) (l : ∀ ε, support (φ ε) ⊆ support ψ)
    (h : ∀ ε > 0, ∀ u, |φ ε u - ψ u| ≤ ε) : Tendsto (fun ε => ∫ u, φ ε u ^ 2) (𝓝[>] 0) (𝓝 ψ.area) := by
  refine tendsto_integral_filter_of_dominated_convergence _ (eventually_mem_nhdsWithin.mono fun ε p => (s ε p).integrable_sq.1) ?_
    (IsSimple.const (A := tsupport ψ) (add_nonneg ψ.peak_nonneg zero_le_one) isClosed_closure.measurableSet ψ.hasCompactSupport.closure).integrable_sq
    (.of_forall fun u => .pow (tendsto_sub_nhds_zero_iff.1 <|
      squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun ε p => h ε p u) nhdsWithin_le_nhds) 2)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε m
  refine .of_forall fun u => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ ((s ε m.1).nonneg u) (le_indicator_apply (fun _ => ?_) fun n => ?_) 2
  · linarith [le_of_abs_le (h ε m.1 u), ψ.le_peak u, m.2]
  · exact (notMem_support.1 fun k => n (subset_closure (l ε k))).le

theorem tendsto_below (ψ : Profile 𝔾) : Tendsto (fun ε => ∫ u, below ε ψ u ^ 2) (𝓝[>] 0) (𝓝 ψ.area) :=
  tendsto_integral_sq ψ (fun _ p => isSimple_below p ψ) (fun _ => support_below) fun ε p u =>
    abs_le.2 ⟨by linarith [lt_below_add p ψ u], by linarith [below_le p ψ u]⟩

theorem tendsto_above (ψ : Profile 𝔾) : Tendsto (fun ε => ∫ u, above ε ψ u ^ 2) (𝓝[>] 0) (𝓝 ψ.area) :=
  tendsto_integral_sq ψ (fun _ p => isSimple_above p ψ) (fun _ => support_above) fun ε p u =>
    abs_le.2 ⟨by linarith [le_above p ψ u], by linarith [above_lt_add p ψ u]⟩

instance : (volume.comap G.toGt).IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) volume G.isOpenEmbedding_toGt

def haarRatio : ℝ := (volume : Measure G).haarScalarFactor (volume.comap G.toGt)

theorem haarRatio_pos : 0 < haarRatio := Measure.haarScalarFactor_pos_of_isHaarMeasure ..

theorem volume_image (Z : Set G) : volume.real Z = haarRatio * volume.real (G.toGt '' Z) := by
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul volume (volume.comap G.toGt)]
  simp [haarRatio, Measure.real, G.isOpenEmbedding_toGt.measurableEmbedding.comap_apply]

def onLeaf (u : Gt) (g : G) : Gt := (G.toGt g)⁻¹ * u

theorem isOpenEmbedding_onLeaf (u : Gt) : IsOpenEmbedding (onLeaf u) :=
  ((Homeomorph.inv Gt).trans (.mulRight u)).isOpenEmbedding.comp G.isOpenEmbedding_toGt

@[fun_prop] theorem continuous_onLeaf (u : Gt) : Continuous (onLeaf u) := (isOpenEmbedding_onLeaf u).continuous
@[fun_prop] theorem measurable_onLeaf (u : Gt) : Measurable (onLeaf u) := (continuous_onLeaf u).measurable

theorem volume_onLeaf (u : Gt) (Z : Set G) : volume.real Z = haarRatio * volume.real (onLeaf u '' Z) := by
  have : onLeaf u '' Z = (· * u) '' (G.toGt '' Z⁻¹) := by simp only [← image_inv_eq_inv, image_image]; rfl
  rw [this, image_mul_right, Measure.real, Measure.real, measure_preimage_mul_right, ← Measure.measure_inv]; exact volume_image _

end SteinbergRankThree.Lam
