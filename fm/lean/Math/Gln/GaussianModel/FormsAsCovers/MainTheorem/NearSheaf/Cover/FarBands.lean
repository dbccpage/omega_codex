import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.BandOrder

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Space NumberField Fibres Filter Finset
open Real (exp)
open FormsAsCovers.Near.Copy (whole)
open Grand (HasField Fld fdeg)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Pair graph step IsGauss base)
open FormsAsCovers.Infinity.True (IsFamily)
open GaussianFoundations.Ideles (Place DegOne pnorm)
open FormsAsCovers.Summit.Cover (Early)
open scoped ContDiff

variable {P : Type} [Divisors P] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {pr : P → Pair n} {η L w r ℓ : ℝ} {V W B : P → ℝ}
  {s : Finset (Place (Fld n))} {Y : GaussianFoundations.Flow} {Fr : DegOne (Fld n) → Y} (G : Summit.Cover.Graphs (n := base n) Fr fun p => (pr p).det) {θ : Y → ℝ} {ψ : ℝ → ℝ}

set_option linter.unusedSectionVars false

variable (n) in
theorem exists_steps_le : ∃ M, ∀ᶠ L in atTop, ∀ s : Finset (Place (Fld n)), (∀ 𝔭 ∈ s, ∃ j : ℕ, |j * step 𝔭 - L| ≤ 1) → exp (-L) * ∑ 𝔭 ∈ s, step 𝔭 ≤ M := by
  classical
  obtain ⟨M, first⟩ := exists_weights_le (Fld n)
  refine ⟨exp 1 * M + 1, ?_⟩
  filter_upwards [first, eventually_higher (Fld n) one_pos] with L first higher s near
  choose! j near using near
  rw [mul_sum, ← sum_filter_add_sum_filter_not s fun 𝔭 => j 𝔭 = 1 ∧ (pnorm 𝔭).Prime]
  refine add_le_add ?_ (higher _ j fun 𝔭 m => ⟨near 𝔭 (mem_filter.1 m).1, mt And.symm (mem_filter.1 m).2⟩)
  have close (v : DegOne (Fld n)) (m : v ∈ (s.filter (j · = 1)).subtype _) : |Real.log (pnorm v.1) - L| ≤ 1 := by
    rw [mem_subtype, mem_filter] at m; simpa [m.2, step] using near _ m.1
  grw [← filter_filter, ← sum_subtype_eq_sum_filter, ← first _ close, mul_sum]
  refine sum_le_sum fun v m => ?_
  rw [Close.weight, ← mul_div_assoc, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
  rw [← Real.exp_log (Nat.cast_pos.2 v.2.pos), ← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith [le_of_abs_le (close v m)])

def IsBefore (pr : P → Pair n) (s : Finset (Place (Fld n))) (L : ℝ) (V : P → ℝ) : Prop :=
  ∀ 𝔭 ∈ s, ∀ p, 0 < V p → 0 < leg pr 𝔭 p → exp (-L) * leg pr 𝔭 p < leg' pr 𝔭 p

theorem OnBand.exists_before (band : OnBand pr η W) : ∃ C > 0, ∀ L > 3, ∀ s V, V ≤ W - (C * exp (-L)) • ∑ 𝔭 ∈ s, leg pr 𝔭 → IsBefore pr s L V := by
  obtain ⟨c, hc, le⟩ := band.le
  refine ⟨c * exp 3, by positivity, fun L large s V sub 𝔭 m p v q => ?_⟩
  replace v := v.trans_le (sub p)
  rw [Pi.sub_apply, sub_pos, Pi.smul_apply, Finset.sum_apply, sum_legs_eq m q, smul_eq_mul, mul_assoc c, ← Real.exp_add, mul_assoc] at v
  obtain ⟨t, near, le⟩ := le p (sharp_of_leg q) (v.trans' (by positivity))
  replace v := lt_of_mul_lt_mul_left (v.trans_le le) hc.le
  have := lt_min v (mul_lt_of_lt_one_left q (Real.exp_lt_one_iff.2 (by linarith)))
  rw [min_graph 𝔭 (v.trans' (by positivity)).ne'] at this
  refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ (lt_min_iff.1 this).2) (Real.exp_pos _).le
  rw [← mul_assoc, ← Real.exp_add]
  gcongr exp ?_ * _; linarith [neg_le_of_abs_le near, band.small]

theorem early_bounded (h : Early r θ) : ∃ M > 0, ∀ y, |θ y| ≤ M :=
  (Summit.Cover.exists_mild h.mem).imp fun _ k => ⟨k.1, fun y => (k.2 y).trans (mul_le_of_le_one_right k.1.le (Real.exp_le_one_iff.2 (by grind)))⟩

variable (Y) in
theorem early_plain (c : Continuous ψ) (zero : ∀ t, 1 ≤ |t| → ψ t = 0) : Early (-1) (ψ ∘ Y.pos) :=
  ⟨by fun_prop, Summit.Cover.mild_of_compact (by fun_prop) (Close.SupportedInSlab.compact (R := 1) fun _ l => zero _ l.le), fun l => zero _ (le_abs'.2 (.inl l))⟩

theorem early_add {θ'} (h : Early r θ) (k : Early r θ') (C : ℝ) : Early r (θ + C • θ') :=
  ⟨h.1.add (k.1.const_smul C), add_mem h.2 (Submodule.smul_mem _ C k.2), fun l => by simp [h.3 l, k.3 l]⟩

theorem IsBefore.special_pos (h : IsBefore pr s L V) {𝔭 p} (m : 𝔭 ∈ s) (v : 0 < V p) (q : 0 < leg pr 𝔭 p) : 0 < special pr 𝔭 p :=
  lt_min q ((h 𝔭 m p v q).trans' (by positivity))

theorem legs_pos {𝔭 p} (q : 0 < special pr 𝔭 p) : 0 < (pr p).det.zFin 𝔭 ∧ 0 < (pr p).det.fieldMirror.zFin 𝔭 :=
  (lt_min_iff.1 q).imp (pos_of_mul_pos_left · Graph.GraphBandOrders.step_pos.le) (pos_of_mul_pos_left · Graph.GraphBandOrders.step_pos.le)

theorem exists_order_le (h : Early (1 - ℓ) θ) : ∃ M ≥ 0, ∀ ⦃s L V⦄, IsBefore pr s (L - ℓ) V → ∀ 𝔭 ∈ s, ∀ p, 0 < V p → 0 < leg pr 𝔭 p →
    |G.order p (Y.shift (Y.real L) θ)| ≤ M * exp (-(L - ℓ)) * leg pr 𝔭 p := by
  obtain ⟨M, pos, le⟩ := early_bounded h
  have := Summit.Cover.apart_pos (n := base n)
  refine ⟨Summit.Cover.apart (base n) * M, by positivity, fun _ L _ before 𝔭 m p v q => ?_⟩
  have e : Early (L - ℓ + 1) (Y.shift (Y.real L) θ) := (h.shift L).mono (by linarith)
  rw [mul_assoc _ M, mul_assoc]
  have lies : Summit.Cover.Lies (fun p => (pr p).det) G.order := ⟨fun p => (pr p).det_fixed, G.nonneg, G.plain⟩
  have := Summit.Cover.Lies.early_le (n := base n) (𝔭 := 𝔭) (p := p) (M := M) lies e fun y => le (y * (Y.real L)⁻¹)
  exact this (before 𝔭 m p v q)

theorem order_plain (c : Continuous ψ) (zero : ∀ t, 1 ≤ |t| → ψ t = 0) (L) :
    HasCompactSupport (fun t => fdeg n * exp t * ψ (-t - L)) ∧
      ∀ p, G.order p (Y.shift (Y.real L) (ψ ∘ Y.pos)) = Graph.band (pr p).det fun t => fdeg n * exp t * ψ (-t - L) := by
  have e : Y.shift (Y.real L) (ψ ∘ Y.pos) = (fun t => ψ (t - L)) ∘ Y.pos := funext fun y => by simp [GaussianFoundations.Flow.shift, sub_eq_add_neg]
  exact ⟨.intro (isCompact_Icc (a := -L - 1) (b := -L + 1)) fun t n => mul_eq_zero_of_right _ (zero _ (by grind)),
    fun p => e ▸ G.plain p (by fun_prop) (e ▸ ((early_plain Y c zero).shift L).mem)⟩

theorem isFarBandMeetingOverPrimes_plain (h : IsFamily pr) (smooth : ContDiff ℝ ∞ ψ) (zero : ∀ t, 1 ≤ |t| → ψ t = 0) (div : B ∈ (whole P).Div) (pos : 0 ≤ B)
    (le : ∃ c ≥ 0, ∀ p, 0 < V p → B p ≤ c * ∑ 𝔭 ∈ s, leg pr 𝔭 p) (all : ∀ 𝔭 (j : ℕ), |j * step 𝔭 - L| ≤ w → 𝔭 ∈ s)
    (eq : ∀ 𝔭 ∈ s, ∀ p, 0 < V p → 0 < leg pr 𝔭 p → B p = Graph.band (pr p).det fun t => fdeg n * exp t * ψ (-t - L)) : IsFarBandMeetingOverPrimes G s (ψ ∘ Y.pos) L w V B := by
  obtain ⟨compact, order⟩ := order_plain G smooth.continuous zero L
  obtain ⟨H, K, a, b, flat⟩ := h.dets.flatOn_finite_band (by fun_prop) compact
  replace flat {𝔭 p} (q : 0 < special pr 𝔭 p) := flat p ((legs_pos q).imp Graph.GraphBandOrders.sharp_of_pos Graph.GraphBandOrders.sharp_of_pos |>.imp_right (by simpa using ·))
  refine ⟨div, pos, le, fun {𝔭 j} l => ?_⟩
  have m := all 𝔭 j l
  have same {p} (q : 0 < V p ∧ 0 < special pr 𝔭 p) := eq 𝔭 m p q.1 (lt_min_iff.1 q.2).1
  exact ⟨m, ⟨⟨H, a, fun p q => (same q).trans (flat q.2).1⟩, K, b, fun p q => neg_eq_iff_eq_neg.2 ((same q).trans (flat q.2).2)⟩,
    fun p v q => (eq 𝔭 m p v q).trans (order p).symm⟩

theorem isFarBand_truncated_theta (early : Early (1 - ℓ) θ) (two : 2 ≤ ℓ) : ∀ᶠ C : ℝ in atTop, ∀ ⦃s L V W B η w ψ u⦄, OnBand pr η W → V ≤ W → IsBefore pr s (L - ℓ) V → Continuous ψ → 0 ≤ ψ →
    (∀ t, 1 ≤ |t| → ψ t = 0) → (∀ t, |t| ≤ η + w → 1 ≤ ψ t) → IsFarBandMeetingOverPrimes G s (ψ ∘ Y.pos) L w V B → u ∈ units P →
    (∀ p, Graph.IsFinite (pr p).det → G.order p (Y.shift (Y.real L) θ) = u p) → IsFarBandMeetingOverPrimes G s (θ + C • ψ ∘ Y.pos) L w V ((u + C • B) ⊓ (2 * C) • B ⊔ 0) := by
  obtain ⟨M, hM, le⟩ := exists_order_le G early
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (M * exp (ℓ + 1))] with C hC big s L V W B η w ψ u band sub before cont pos zero one far unit order
  obtain ⟨compact, plain⟩ := order_plain G cont zero L
  obtain ⟨c, hc, below⟩ := far.le
  replace order {𝔭 p} (q : 0 < special pr 𝔭 p) := order p ((legs_pos q).imp Graph.GraphBandOrders.sharp_of_pos Graph.GraphBandOrders.sharp_of_pos |>.imp_right (by simpa using ·))
  refine ⟨by have := far.div; have := Space.mem_div (unit_convex unit); divisor, le_sup_right, ⟨2 * C * c, by positivity, fun p v => ?_⟩, fun {𝔭 j} l => ?_⟩
  · grw [mul_assoc _ c, ← below p v]; exact max_le (min_le_right ..) (mul_nonneg (by positivity) (far.nonneg p))
  obtain ⟨m, ⟨⟨H, a, x⟩, K, b, y⟩, same⟩ := far.node l
  have idle p (v : 0 < V p) (q : 0 < leg pr 𝔭 p) : ((u + C • B) ⊓ (2 * C) • B ⊔ 0) p = u p + C * B p := by
    suffices |u p| ≤ C * B p by change max (min (u p + C * B p) (2 * C * B p)) 0 = _; clear * - this; grind
    have z := before.special_pos m v q
    obtain ⟨k, hk, near⟩ := band.le
    obtain ⟨t, near, on⟩ := near p (sharp_of_leg q) (v.trans_le (sub p))
    have prog : Graph.IsProgression _ (step 𝔭) (leg pr 𝔭 p) (leg' pr 𝔭 p) := Graph.isProgression (pr p).det_fixed (legs_pos z).1 (legs_pos z).2
    obtain ⟨o, support⟩ := prog.support
    obtain ⟨i, e⟩ := (support t).1 (pos_of_mul_pos_right (v.trans_le ((sub p).trans on)) hk.le).ne'
    rw [abs_le] at near l
    replace one := one (-(t - j * step 𝔭) - L) (abs_le.2 (by constructor <;> linarith))
    have close := abs_lt.1 (not_le.1 (mt (zero _) (one_pos.trans_le one).ne'))
    have mass : leg pr 𝔭 p ≤ graph (pr p).det (t - j * step 𝔭) := le_trans (le_min le_rfl (by
      grw [← before 𝔭 m p v q, ← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left q.le (Real.one_le_exp (by linarith)))) (prog.le ((support _).2 ⟨i - j, by push_cast; linarith⟩))
    obtain ⟨A, bound⟩ := (compact.mul_right (f' := fun x => (exp (x / 2))⁻¹)).exists_bound_of_continuous (by simp only [← Real.exp_neg]; fun_prop)
    have sum : Summable fun x => graph (pr p).det x * (fdeg n * exp x * ψ (-x - L)) := Graph.summable_graph (C := A) (pr p).det_fixed fun x =>
      (mul_inv_le_iff₀ (Real.exp_pos _)).1 (by simpa using bound x)
    have deg : (1 : ℝ) ≤ fdeg n := Nat.one_le_cast.2 Module.finrank_pos
    have := Graph.graph_nonneg (pr p).det (t - j * step 𝔭)
    grw [← order z, le before 𝔭 m p v q, same p v q, plain, Graph.band, ← sum.le_tsum (t - j * step 𝔭)
      fun x _ => mul_nonneg (Graph.graph_nonneg ..) (mul_nonneg (by positivity) (pos _)), ← one, ← deg, ← mass, ← big, show -(L - ℓ) ≤ ℓ + 1 + (t - j * step 𝔭) by linarith, Real.exp_add (ℓ + 1)]
    exact le_of_eq (by ring)
  refine ⟨m, ⟨⟨_, add_mem (unit_convex unit) ((whole P).Convex.smul_mem hC a), fun p q => ?_⟩, _,
    add_mem (unit_convex (neg_mem unit)) ((whole P).Convex.smul_mem hC b), fun p q => ?_⟩, fun p v q => ?_⟩
  · rw [idle p q.1 (lt_min_iff.1 q.2).1, x q]; rfl
  · rw [Pi.neg_apply, idle p q.1 (lt_min_iff.1 q.2).1]; simp [← y q, add_comm]
  · rw [idle p v q, GaussianFoundations.Flow.shift_add, GaussianFoundations.Flow.shift_smul, map_add, map_smul, order (before.special_pos m v q), same p v q]; rfl

end FormsAsCovers.Summit.Near
