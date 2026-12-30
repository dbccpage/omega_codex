import Gln.GaussianModel.RankTwo.Leaf.Statements
import Gln.GaussianModel.RankTwo.Leaf.Heights.Basic

noncomputable section
namespace RankTwoForms.Leaf
open Filter Topology Finset

variable {α : Type*} {f g : Pt → ℝ} {P : Ultrafilter Pt} {c η : ℝ}

@[fun_prop] structure Regular (f : Pt → ℝ) : Prop where
  bdd : ∃ C, ∀ᶠ z in generic, |f z| ≤ C
  continuous : ∀ η > 0, ∃ δ > 0, ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ δ → |f (z + (θ, 0)) - f z| ≤ η

namespace Regular

@[fun_prop] theorem const (c : ℝ) : Regular fun _ => c := ⟨⟨|c|, by simp⟩, fun _ h => ⟨1, by simp [h.le]⟩⟩

theorem affine (h : Regular f) {k : FldInt} (n : k ≠ 0) (w : Pt) : Regular fun z => f (dilate k z + w) := by
  have t := tendsto_affine w n
  have p : 0 < ‖(k : Adele)‖ := by simpa
  refine ⟨h.bdd.imp fun _ => t.eventually, fun η e => ?_⟩
  obtain ⟨δ, d, h⟩ := h.continuous η e
  refine ⟨δ / ‖(k : Adele)‖, by positivity, (t.eventually h).mono fun z h θ l => ?_⟩
  simp only [_root_.map_add]
  simpa [add_right_comm _ w] using h (k • θ) ((Angle.norm_smul_le ..).trans ((le_div_iff₀' p).1 l))

theorem translate (h : Regular f) (w : Pt) : Regular fun z => f (z + w) := by simpa using h.affine one_ne_zero w

theorem map₂ {φ : ℝ × ℝ → ℝ} (c : Continuous φ) (h : Regular f) (k : Regular g) : Regular fun z => φ (f z, g z) := by
  obtain ⟨⟨C, a⟩, D, b⟩ := And.intro h.bdd k.bdd
  have o := (isCompact_Icc (a := -C) (b := C)).prod (isCompact_Icc (a := -D) (b := D))
  have m : ∀ᶠ z in generic, (f z, g z) ∈ Set.Icc (-C) C ×ˢ Set.Icc (-D) D := (a.and b).mono fun _ h => ⟨abs_le.1 h.1, abs_le.1 h.2⟩
  refine ⟨(o.exists_bound_of_continuousOn c.continuousOn).imp fun _ h => m.mono fun _ => h _, fun η e => ?_⟩
  obtain ⟨ε, e, u⟩ := Metric.uniformContinuousOn_iff_le.1 (o.uniformContinuousOn_of_continuous c.continuousOn) η e
  obtain ⟨⟨δ, d, a⟩, δ', d', b⟩ := And.intro (h.continuous ε e) (k.continuous ε e)
  refine ⟨min δ δ', by positivity, ?_⟩
  filter_upwards [a, b, (eventually_comap.1 m).comap Prod.snd] with z a b m θ l
  exact u _ (m _ (by simp)) _ (m _ rfl) (max_le (a θ (le_min_iff.1 l).1) (b θ (le_min_iff.1 l).2))

theorem map {φ : ℝ → ℝ} (c : Continuous φ) (h : Regular f) : Regular fun z => φ (f z) := map₂ c.fst' h h
@[fun_prop] theorem add (h : Regular f) (k : Regular g) : Regular fun z => f z + g z := map₂ continuous_add h k
@[fun_prop] theorem sub (h : Regular f) (k : Regular g) : Regular fun z => f z - g z := map₂ continuous_sub h k
@[fun_prop] theorem mul (h : Regular f) (k : Regular g) : Regular fun z => f z * g z := map₂ continuous_mul h k
@[fun_prop] protected theorem max (h : Regular f) (k : Regular g) : Regular fun z => max (f z) (g z) := map₂ continuous_max h k
@[fun_prop] protected theorem min (h : Regular f) (k : Regular g) : Regular fun z => min (f z) (g z) := map₂ continuous_min h k
@[fun_prop] theorem neg (h : Regular f) : Regular fun z => -f z := h.map continuous_neg
@[fun_prop] protected theorem abs (h : Regular f) : Regular fun z => |f z| := h.map continuous_abs
@[fun_prop] theorem div_const (h : Regular f) (c : ℝ) : Regular fun z => f z / c := h.mul (const _)

@[fun_prop] theorem sum (s : Finset α) {f : α → Pt → ℝ} (h : ∀ a ∈ s, Regular (f a)) : Regular fun z => ∑ a ∈ s, f a z :=
  sum_fn s f ▸ sum_induction f Regular (fun _ _ => add) (const 0) h

theorem of_near (h : ∀ η > 0, ∃ g, Regular g ∧ ∀ᶠ z in generic, |g z - f z| ≤ η) : Regular f where
  bdd := have ⟨g, ⟨⟨C, b⟩, _⟩, h⟩ := h 1 one_pos; ⟨C + 1, (b.and h).mono (by grind)⟩
  continuous η e := by
    obtain ⟨g, r, h⟩ := h (η / 3) (by positivity)
    refine (r.continuous (η / 3) (by positivity)).imp fun δ ⟨d, c⟩ => ⟨d, ?_⟩
    filter_upwards [c, (eventually_comap.1 h).comap Prod.snd] with z c h θ l
    have := c θ l; have := h z rfl; have := h (z + (θ, 0)) (by simp); grind

theorem congr (h : Regular f) (e : ∀ᶠ z in generic, f z = g z) : Regular g := of_near fun _ p => ⟨f, h, e.mono fun _ e => by simp [e, p.le]⟩

end Regular

def value (P : Ultrafilter Pt) (f : Pt → ℝ) (θ : Angle) : ℝ := ultrafilterLimitMean P fun z => f (z + (θ, 0))

section
variable (P f g c) (θ : Angle)
@[simp] theorem value_const : value P (fun _ => c) θ = c := by simp [value]
@[simp] theorem value_add : value P (fun z => f z + g z) θ = value P f θ + value P g θ := Weight.map_add ..
@[simp] theorem value_sub : value P (fun z => f z - g z) θ = value P f θ - value P g θ := Weight.map_sub ..
@[simp] theorem value_neg : value P (fun z => -f z) θ = -value P f θ := Weight.map_neg ..
@[simp] theorem value_const_mul : value P (fun z => c * f z) θ = c * value P f θ := Weight.const_mul ..
@[simp] theorem value_mul_const : value P (fun z => f z * c) θ = value P f θ * c := Weight.mul_const ..
@[simp] theorem value_div_const : value P (fun z => f z / c) θ = value P f θ / c := Weight.div_const ..
@[simp] theorem value_sum (s : Finset α) (f : α → Pt → ℝ) : value P (fun z => ∑ a ∈ s, f a z) θ = ∑ a ∈ s, value P (f a) θ := Weight.map_sum ..
theorem value_rotate (φ) : value P (fun z => f (z + (φ, 0))) θ = value P f (θ + φ) := by simp [value, add_assoc]
end

theorem value_congr {θ} (h : ∀ᶠ z in P, f (z + (θ, 0)) = g (z + (θ, 0))) : value P f θ = value P g θ := ultrafilterLimitMean_congr h

namespace Regular
variable (h : Regular f) (k : Regular g) (p : (P : Filter Pt) ≤ generic) (θ : Angle)
include h p

theorem tendsto_value : Tendsto (fun z => f (z + (θ, 0))) P (𝓝 (value P f θ)) :=
  h.bdd.elim fun _ b => tendsto_ultrafilterLimitMean_of_le (p ((tendsto_add _).eventually b))

theorem value_map (e : Pt → Pt) (l : (P.map e : Filter Pt) ≤ generic) {φ} (a : ∀ z, e (z + (θ, 0)) = e z + (φ, 0)) :
    value P (fun z => f (e z)) θ = value (P.map e) f φ := have := p; ultrafilterLimitMean_eq ((tendsto_map'_iff.1 (h.tendsto_value l φ)).congr (by simp [a]))

theorem value_affine {k : FldInt} (n : k ≠ 0) (w : Pt) (θ) : value P (fun z => f (dilate k z + w)) θ = value (P.map (dilate k · + w)) f (k • θ) :=
  h.value_map p θ (dilate k · + w) ((tendsto_affine w n).mono_left p) fun z => by rw [_root_.map_add, add_right_comm]; simp

theorem value_translate (w : Pt) (θ) : value P (fun z => f (z + w)) θ = value (P.map (· + w)) f θ := by simpa using h.value_affine p one_ne_zero w θ

theorem value_map_rotate (φ θ) : value (P.map (· + (φ, 0))) f θ = value P f (θ + φ) := by rw [← h.value_translate p, value_rotate]

theorem continuous_value : Continuous (value P f) := Metric.continuous_iff.2 fun θ η e => (h.continuous _ (half_pos e)).imp fun δ ⟨d, c⟩ =>
  ⟨d, fun φ l => (half_lt_self e).trans_le' <| le_of_tendsto ((h.tendsto_value p φ).dist (h.tendsto_value p θ)) <|
    p (((tendsto_add (θ, 0)).eventually c).mono fun z c => by simpa [add_assoc, Real.dist_eq] using c (φ - θ) (dist_eq_norm φ θ ▸ l.le))⟩

theorem integrable_value : MeasureTheory.Integrable (value P f) := (h.continuous_value p).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem value_comp {φ : ℝ → ℝ} (c : Continuous φ) : value P (fun z => φ (f z)) θ = φ (value P f θ) := ultrafilterLimitMean_eq ((c.tendsto _).comp (h.tendsto_value p θ))

theorem eventually_near (e : 0 < η) : ∀ᶠ z in P, ∀ θ, |f (z + (θ, 0)) - value P f θ| ≤ η := by
  have e : 0 < η / 3 := by positivity
  obtain ⟨δ, d, c⟩ := h.continuous _ e
  suffices ∀ᶠ q : Pt × Angle in (P : Filter Pt) ×ˢ 𝓝ˢ .univ, |f (q.1 + (q.2, 0)) - value P f q.2| ≤ η by simpa using this.curry
  refine isCompact_univ.mem_prod_nhdsSet_of_forall fun θ _ => ?_
  filter_upwards [((Metric.tendsto_nhds.1 (h.tendsto_value p θ) _ e).and (p ((tendsto_add (θ, 0)).eventually c))).prod_mk
    ((Metric.tendsto_nhds.1 ((h.continuous_value p).tendsto θ) _ e).and (eventually_norm_sub_lt θ d))] with q ⟨⟨a, b⟩, c, d⟩
  have := b _ d.le
  simp only [add_assoc, Prod.mk_add_mk, add_sub_cancel, add_zero, Real.dist_eq] at this a c; grind

include k

theorem value_min : value P (fun z => min (f z) (g z)) θ = min (value P f θ) (value P g θ) := ultrafilterLimitMean_eq ((h.tendsto_value p θ).min (k.tendsto_value p θ))
theorem value_max : value P (fun z => max (f z) (g z)) θ = max (value P f θ) (value P g θ) := ultrafilterLimitMean_eq ((h.tendsto_value p θ).max (k.tendsto_value p θ))
theorem value_mul : value P (fun z => f z * g z) θ = value P f θ * value P g θ := ultrafilterLimitMean_eq ((h.tendsto_value p θ).mul (k.tendsto_value p θ))

theorem value_mono (l : ∀ᶠ z in P, f (z + (θ, 0)) ≤ g (z + (θ, 0))) : value P f θ ≤ value P g θ :=
  le_of_tendsto_of_tendsto (h.tendsto_value p θ) (k.tendsto_value p θ) l

theorem value_le_value (l : ∀ᶠ z in generic, f z ≤ g z) : value P f θ ≤ value P g θ := h.value_mono k p θ (p ((tendsto_add _).eventually l))

theorem abs_value_sub_le (l : ∀ᶠ z in generic, |f z - g z| ≤ η) : |value P f θ - value P g θ| ≤ η :=
  le_of_tendsto ((h.tendsto_value p θ).sub (k.tendsto_value p θ)).abs (p ((tendsto_add _).eventually l))

end Regular
end RankTwoForms.Leaf
