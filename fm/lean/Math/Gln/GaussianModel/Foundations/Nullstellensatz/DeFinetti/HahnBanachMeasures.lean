import Mathlib

noncomputable section
namespace GaussianFoundations.Nullstellensatz.DeFinettiTheory
open Filter Topology Set MeasureTheory
open scoped CompactlySupported

theorem exists_regular {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [MeasurableSpace T] [BorelSpace T] {𝒞 : Set C(T, ℝ)}
    (conv : Convex ℝ 𝒞) (zero : 0 ∈ 𝒞) (h : ∀ f ∈ 𝒞, ∃ t, 0 ≤ f t) :
    ∃ μ : Measure T, IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ f ∈ 𝒞, 0 ≤ ∫ t, f t ∂μ := by
  obtain ⟨L, u, neg, pos⟩ := geometric_hahn_banach_open (s := {g : C(T, ℝ) | MapsTo g univ (Iio 0)})
    (fun f hf g hg a b ha hb e t m => convex_Iio (0 : ℝ) (hf m) (hg m) ha hb e) (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Iio) conv
    (disjoint_right.2 fun f m k => let ⟨t, l⟩ := h f m; l.not_gt (k (mem_univ t)))
  have u0 : u ≤ 0 := by simpa using pos 0 zero
  have key (g : C(T, ℝ)) (l : ∀ t, 0 ≤ g t) (ε : ℝ) (e : 0 < ε) : -L g - ε * L 1 < u := by
    simpa using neg (-g - ε • 1) fun t _ => by have := l t; simp; linarith
  have one : 0 < L 1 := by have := key 0 (by simp) 1 one_pos; simp at this; linarith
  have le (g : C(T, ℝ)) (l : ∀ t, 0 ≤ g t) : -L g ≤ u := le_of_forall_pos_lt_add fun ε e => by
    have := key g l (ε / L 1) (by positivity); rw [div_mul_cancel₀ _ one.ne'] at this; linarith
  let Λ : C_c(T, ℝ) →ₚ[ℝ] ℝ := .mk₀ ⟨⟨fun f => L f.toContinuousMap / L 1, fun f g => by rw [← add_div, ← map_add]; rfl⟩,
    fun c f => by change L (c • f.toContinuousMap) / _ = _; simp [mul_div_assoc]⟩ fun f l => div_nonneg (by linarith [le f.toContinuousMap l]) one.le
  have e (f : C(T, ℝ)) : ∫ t, f t ∂(RealRMK.rieszMeasure Λ) = L f / L 1 := RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩
  refine ⟨RealRMK.rieszMeasure Λ, isProbabilityMeasure_iff_real.2 (by simpa [one.ne'] using e 1), inferInstance, fun f m => ?_⟩
  rw [e]; exact div_nonneg (le_trans (by simpa using le 0 (by simp)) (pos f m)) one.le

structure Law (X : Type*) [TopologicalSpace X] where
  T : Type
  [topology : TopologicalSpace T]
  [compact : CompactSpace T]
  [t2 : T2Space T]
  [measurable : MeasurableSpace T]
  [borel : BorelSpace T]
  μ : Measure T
  [prob : IsProbabilityMeasure μ]
  [full : μ.IsOpenPosMeasure]
  p : T → X
  continuous : Continuous p

attribute [instance] Law.topology Law.compact Law.t2 Law.measurable Law.borel Law.prob Law.full

variable {X : Type*} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y] [T2Space Y] {τ : X → Y} {Z : Set X} {f g : X → ℝ}

namespace Law
variable (ν : Law X)

def mean (f : X → ℝ) : ℝ := ∫ t, f (ν.p t) ∂ν.μ

theorem integrable (c : Continuous f) : Integrable (fun t => f (ν.p t)) ν.μ :=
  (c.comp ν.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

@[simp] theorem mean_const (c : ℝ) : ν.mean (fun _ => c) = c := by simp [mean]

theorem eq_of_le (c : Continuous f) {a : ℝ} (l : ∀ t, f (ν.p t) ≤ a) (m : a ≤ ν.mean f) (t) : f (ν.p t) = a := by
  refine congrFun (((c.comp ν.continuous).ae_eq_iff_eq ν.μ continuous_const).1
    ((integral_eq_iff_of_ae_le (ν.integrable c) (integrable_const a) (.of_forall l)).1 ?_)) t
  exact (integral_mono (ν.integrable c) (integrable_const a) l).antisymm (by simpa [mean] using m)

end Law

theorem exists_law (i : IsInducing τ) (c : IsCompact Z) {𝒞 : Set (X → ℝ)} (conv : Convex ℝ 𝒞) (zero : 0 ∈ 𝒞)
    (h : ∀ f ∈ 𝒞, Continuous f ∧ ∃ x ∈ Z, 0 ≤ f x) : ∃ ν : Law X, (∀ t, ν.p t ∈ Z) ∧ ∀ f ∈ 𝒞, 0 ≤ ν.mean f := by
  borelize Y
  have : CompactSpace (τ '' Z) := isCompact_iff_compactSpace.1 (c.image i.continuous)
  choose p m e using fun y : τ '' Z => y.2
  have cp : Continuous p := i.continuous_iff.2 (by simpa [Function.comp_def, e] using continuous_subtype_val)
  obtain ⟨μ, _, _, k⟩ := exists_regular (𝒞 := {g : C(τ '' Z, ℝ) | ∃ f ∈ 𝒞, ∀ t, g t = f (p t)})
    (fun _ ⟨f, hf, e⟩ _ ⟨g, hg, e'⟩ a b ha hb s => ⟨_, conv hf hg ha hb s, fun t => by simp [e, e']⟩) ⟨0, zero, fun _ => rfl⟩ fun g ⟨f, hf, q⟩ => by
      obtain ⟨c, x, z, l⟩ := h f hf
      exact ⟨⟨_, x, z, rfl⟩, by rwa [q, ((i.inseparable_iff.1 (.of_eq (e ⟨_, x, z, rfl⟩))).map c).eq]⟩
  have ms := μ.isClosed_support.measurableSet
  have null : μ μ.supportᶜ = 0 := Measure.measure_compl_support_of_regular
  have q (U : Set (τ '' Z)) : μ.comap ((↑) : μ.support → _) ((↑) ⁻¹' U) = μ U := by
    rw [comap_subtype_coe_apply ms, Subtype.image_preimage_coe, inter_comm, measure_inter_conull null]
  have : CompactSpace μ.support := isCompact_iff_compactSpace.1 μ.isClosed_support.isCompact
  have : IsProbabilityMeasure (μ.comap ((↑) : μ.support → _)) := ⟨by simpa using q univ⟩
  have : (μ.comap ((↑) : μ.support → _)).IsOpenPosMeasure := ⟨by
    rintro _ ⟨U, o, rfl⟩ ⟨x, hx⟩
    rw [q]; exact ((Measure.mem_support_iff_forall _).1 x.2 U (o.mem_nhds hx)).ne'⟩
  refine ⟨⟨μ.support, μ.comap (↑), fun t => p t, by fun_prop⟩, fun _ => m _, fun f hf => ?_⟩
  refine (k ⟨_, (h f hf).1.comp cp⟩ ⟨f, hf, fun _ => rfl⟩).trans_eq ?_
  exact ((integral_subtype_comap ms fun t => f (p t)).trans (by rw [Measure.restrict_eq_self_of_ae_mem (s := μ.support) null]; rfl)).symm

variable [CompactSpace X]

theorem exists_limit (i : IsInducing τ) {I : Type*} (𝒰 : Ultrafilter I) (E : I → (X → ℝ) →ₗ[ℝ] ℝ) (mono : ∀ i, Monotone (E i))
    (one : Tendsto (E · 1) 𝒰 (𝓝 1)) : ∃ ν : Law X, ∀ f, Continuous f → Tendsto (E · f) 𝒰 (𝓝 (ν.mean f)) := by
  have : Nonempty X := not_isEmpty_iff.1 fun _ => by simp [Subsingleton.elim (1 : X → ℝ) 0] at one
  have bound {f : X → ℝ} (c : Continuous f) : ∃ x, ∀ a > f x, ∀ᶠ i in 𝒰, E i f ≤ a := by
    obtain ⟨x, -, m⟩ := isCompact_univ.exists_isMaxOn univ_nonempty c.continuousOn
    refine ⟨x, fun a l => ((one.const_mul (f x)).eventually_le_const (by simpa using l)).mono fun i => le_trans ?_⟩
    simpa using mono i (show f ≤ f x • 1 from fun y => by simpa using m (mem_univ y))
  obtain ⟨ν, -, h⟩ := exists_law i isCompact_univ (𝒞 := {f | Continuous f ∧ Tendsto (E · f) 𝒰 (𝓝 0)})
    (fun f hf g hg a b _ _ _ => ⟨(hf.1.const_smul a).add (hg.1.const_smul b), by simpa using (hf.2.const_mul a).add (hg.2.const_mul b)⟩)
    ⟨continuous_const, by simp⟩ fun f h => ⟨h.1, (bound h.1).imp fun x k => ⟨trivial, le_of_forall_gt_imp_ge_of_dense fun a l => le_of_tendsto h.2 (k a l)⟩⟩
  refine ⟨ν, fun f c => ?_⟩
  obtain ⟨x, hx⟩ := bound c; obtain ⟨y, hy⟩ := bound (f := -f) c.neg
  obtain ⟨a, -, t⟩ := (isCompact_Icc (a := f y - 1) (b := f x + 1)).ultrafilter_le_nhds' (𝒰.map (E · f))
    (((hx _ (lt_add_one _)).and (hy _ (lt_add_one _))).mono fun i h => ⟨by have := h.2; simp at this; dsimp only; linarith, h.1⟩)
  replace t : Tendsto (E · f) 𝒰 (𝓝 a) := t
  have k (s : ℝ) : 0 ≤ s * (ν.mean f - a) := by
    simpa [Law.mean, integral_const_mul, integral_sub (ν.integrable c)] using
      h (s • (f - a • 1)) ⟨(c.sub (continuous_one.const_smul a)).const_smul s, by simpa using (t.sub (one.const_mul a)).const_mul s⟩
  rwa [show ν.mean f = a by linarith [k 1, k (-1)]]

variable (cut : X → X → X → ℝ → Prop)

structure Rises (f : X → ℝ) : Prop where
  continuous : Continuous f
  le {x y z s} : cut x y z s → f x ≤ s * f y + (1 - s) * f z

structure IsFace (Z : Set X) : Prop where
  closed : IsClosed Z
  mem {x y z s} : cut x y z s → x ∈ Z → y ∈ Z ∧ z ∈ Z

variable {cut}

theorem IsFace.exists_minimal (w : ∀ {x y z s}, cut x y z s → 0 < s ∧ s < 1) (h : IsFace cut Z) (r : Rises cut f) {x} (m : x ∈ Z) :
    ∃ Z' ⊆ Z, (∃ y ∈ Z', f x ≤ f y) ∧ IsFace cut Z' ∧ ∀ g, Rises (fun x y z s => x ∈ Z' ∧ cut x y z s) g → ∀ y ∈ Z', ∀ z ∈ Z', g y = g z := by
  have top {Z g} (h : IsFace cut Z) (n : Z.Nonempty) (r : Rises (fun x y z s => x ∈ Z ∧ cut x y z s) g) :
      ∃ a ∈ Z, IsMaxOn g Z a ∧ IsFace cut (Z ∩ {y | g y = g a}) := by
    obtain ⟨a, m, k⟩ := h.closed.isCompact.exists_isMaxOn n r.continuous.continuousOn
    refine ⟨a, m, k, h.closed.inter (isClosed_eq r.continuous continuous_const), fun {x y z s} c ⟨mx, (e : g x = g a)⟩ => ?_⟩
    obtain ⟨my, mz⟩ := h.mem c mx; obtain ⟨s0, s1⟩ := w c
    have := r.le ⟨mx, c⟩; have : g y ≤ g a := k my; have : g z ≤ g a := k mz
    exact ⟨⟨my, show _ = _ by nlinarith⟩, mz, show _ = _ by nlinarith⟩
  obtain ⟨a, ma, max, fa⟩ := top h ⟨x, m⟩ ⟨r.continuous, fun c => r.le c.2⟩
  obtain ⟨Z', l, min⟩ := zorn_superset_nonempty {Z | Z.Nonempty ∧ IsFace cut Z} (fun c hc ch n => by
    have := n.to_subtype
    exact ⟨⋂₀ c, ⟨IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed (IsChain.directedOn ch.symm) (fun _ m => (hc m).1)
      (fun _ m => (hc m).2.closed.isCompact) fun _ m => (hc m).2.closed, isClosed_sInter fun _ m => (hc m).2.closed,
      fun k x => ⟨fun U m => ((hc m).2.mem k (x U m)).1, fun U m => ((hc m).2.mem k (x U m)).2⟩⟩, fun _ => sInter_subset_of_mem⟩)
    (Z ∩ {y | f y = f a}) ⟨⟨a, ma, rfl⟩, fa⟩
  refine ⟨Z', l.trans inter_subset_left, min.1.1.imp fun y k => ⟨k, (l k).2 ▸ max m⟩, min.1.2, fun g r y my z mz => ?_⟩
  obtain ⟨b, mb, -, fb⟩ := top min.1.2 min.1.1 r
  have := min.2 (y := Z' ∩ {y | g y = g b}) ⟨⟨b, mb, rfl⟩, fb⟩ inter_subset_left
  exact (this my).2.trans (this mz).2.symm

end GaussianFoundations.Nullstellensatz.DeFinettiTheory
