import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.RankAgreement

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Set
open Transport hiding along
open Robustness.Hodge (Under HasDeepSizeBound thinOf)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {E F : (Y.all.axes H).Mod R}
  {b g h h' k : Deg H} {a c m r K : ℝ} {ω : ℝ → ℝ} [NeZero d] {η ε w : ℝ} {U : P → ℝ} {𝒯 : Deg H → Set (Test H)}
open FormsAsCovers.Summit.Generic (Casts NearCommonModule window reach)
open Robustness.Hodge (gaugeOf thin_le_thinOf)
open scoped NNReal

structure Reads (h : Deg H) (V : GrMod (Y.all.deg H) (ModuleCat.{0} R)) (Q : (Y.all.axes H).Mod R) (η : ℝ) : Prop where
  near : ∃ M, Casts V ((Frame.rowModuleFunctor _ _).obj M) (bare Y H) h (reach d) η ∧ NearCommonModule (bare Y H) h (reach d) M (Language.Thick.coh 0 Q) η
  regular : ∀ n ∈ Finset.Icc 1 (reach d), Frame.irreg Q (n • h) ≤ η

def SameRanks {S : Type} [Ring S] [BigLength S] (h : Deg H) (V : GrMod (Y.all.deg H) (ModuleCat.{0} R)) (W : GrMod (Y.all.deg H) (ModuleCat.{0} S)) : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → window (bare Y H) h (reach d)) (b : β → window (bare Y H) h (reach d)) (s : α → β → _), (∀ i j, s i j ∈ Y.all.deg H (b j - a i)) →
    Grand.ParametrisedFamilies.gauge R (Generic.matrix V (a ·) (b ·) s).range ⊥ = Grand.ParametrisedFamilies.gauge S (Generic.matrix W (a ·) (b ·) s).range ⊥

omit [NeZero d] in
theorem mild_of_deep (deep : ∀ θ ∈ Ioc 0 1, gaugeOf h θ E ≤ ω θ * w) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (ng : g ∈ (Y.all.rich H).nef) (rest : h - g ∈ (Y.all.rich H).nef) :
    Thick E h ∧ size h E ≤ ω 1 * w ∧ ∀ n ≥ (2 : ℕ), ∀ z ∈ injective Y H, z ∈ Y.all.deg H ((n : ℝ)⁻¹ • (h - g)) →
      thin (injective Y H) h ((n : ℝ)⁻¹ • g) E + loss h ((n : ℝ)⁻¹ • (h - g)) z E ≤ 2 * (1 + cost d 1) * ω (n : ℝ)⁻¹ * w := by
  have thin {θ} (m : θ ∈ Ioc (0 : ℝ) 1) : thinOf h θ E ≤ _ := (le_add_of_nonneg_right (mul_nonneg m.1.le (size_nonneg ..))).trans (deep θ m)
  refine ⟨thick_iff.2 (squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (Eventually.mono (Ioc_mem_nhdsGT one_pos) @thin) (by simpa using lim.mul_const w)),
    (le_add_of_nonneg_of_le (thin_nonneg ..) (one_mul _).ge).trans (deep 1 (by simp)), fun n two z inj mem => ?_⟩
  have nef := sub_add_cancel h g ▸ add_mem rest ng; have := cost_twist_constant_pos d 1
  have n0 : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have half : (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr; exact mod_cast two
  grw [loss_le_thin inj mem, thin_le_thinOf nef ((Dom.of_nef ng rest).smul n0.le) half, thin_le_thinOf nef ((Dom.of_nef rest (by rwa [sub_sub_cancel]) : Dom _ h _).smul n0.le) half,
    thin ⟨n0, n.cast_inv_le_one⟩]
  linarith only

variable (Y H) in
structure Side where
  R : Type
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [big : BigLength R]
  Q : (Y.all.axes H).Mod R
  V : GrMod (Y.all.deg H) (ModuleCat.{0} R)

attribute [instance] Side.ring Side.algebra Side.big

variable (norm : HasNorm X 𝒯 U ∅ b a) (a0 : 0 < a) (nb : IsConvex b.1) (r0 : 0 < r) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (η0 : 0 ≤ η) (ε0 : 0 < ε)

omit [NeZero d] in
include nb r0 in
theorem nef_round {N : ℝ} (p : 0 ≤ N) : r • (polar H + N • b) ∈ (Y.all.rich H).nef :=
  (Y.all.rich H).nef.smul_mem r0.le (add_mem (by exact H.2) ((Y.all.rich H).nef.smul_mem (x := b) p nb))

include norm a0 nb r0 lim η0 ε0

set_option maxHeartbeats 800000 in
theorem HasNorm.pair {ν : ℝ → ℝ} (slow : Tendsto ν (𝓝[>] 0) (𝓝 0)) (μ : ℝ) (n₀ : ℕ) : ∀ᶠ N : ℝ in atTop, ∀ {Y : X.Over} {l : Deg H} {Q : Y.Cx H} {w}, letI g := r • (polar H + N • b)
    0 < w → l ≠ 0 → IsConvex (l.1 - U) → l - g ∈ (Y.all.rich H).nef → Thick Q l → size l Q ≤ μ * w → (∀ n ≥ n₀, ∃ z ∈ injective Y H, z ∈ Y.all.deg H ((n : ℝ)⁻¹ • (l - g)) ∧
      thin (injective Y H) l ((n : ℝ)⁻¹ • g) Q + loss l ((n : ℝ)⁻¹ • (l - g)) z Q ≤ (ν (n : ℝ)⁻¹ + μ * N⁻¹) * w) →
    ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} {V W}, (∀ θ ∈ Ioc 0 1, gaugeOf l θ E ≤ ω θ * w) → Reads l V E (η * w) → Reads l W Q (η * w) →
      SameRanks l V W → ∀ τ ∈ 𝒯 l, |τ E.obj.chi - τ Q.obj.chi| ≤ (a * Generic.Scale.slack d * η + ε) * w := by
  obtain ⟨D, D0, D1, D2⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (ω 1)).and (eventually_ge_atTop μ))).exists
  filter_upwards [eventually_gt_atTop 0, norm.agree (ω := fun θ => max (ν θ) (2 * (1 + cost d 1) * ω θ) / D) a0 nb r0
    (by simpa using (slow.max (lim.const_mul (2 * (1 + cost d 1)))).div_const D) (div_nonneg η0 D0.le) (max 2 n₀) (div_pos ε0 D0)]
    with N N0 agree Y l Q w w0 ne has rest thick sz mild R _ _ _ E V W deep x y same τ admits
  obtain ⟨thick', sz', mild'⟩ := mild_of_deep deep lim (nef_round nb r0 N0.le) rest
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, m = D * w := ⟨.mk _ (by positivity), rfl⟩
  have m0 : 0 < m := NNReal.coe_pos.1 (by rw [hm]; positivity)
  rw [show η * w = η / D * m by rw [hm]; field_simp] at x y
  have fin {S : Type} [Ring S] [BigLength S] {V Q η} (k : Reads (Y := Y) (R := S) l V Q η) {a} (i : a ∈ window (bare Y H) l (reach d)) := k.1.choose_spec.1.1 i
  have small {x : ENNReal} (f : x ≠ ⊤) : ∃ c : ℝ≥0, ∀ᶠ _ in (pure () : Ultrafilter Unit).1, (m⁻¹ : ℝ≥0) * x ≤ c := ⟨m⁻¹ * x.toNNReal, .of_forall fun _ => by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal f]⟩
  let s (j : Bool) : Side Y H := cond j ⟨R, E, V⟩ ⟨Y.Cᵐᵒᵖ, Q, W⟩
  refine le_of_le_of_eq (b := (a * Generic.Scale.slack d * (η / D) + ε / D) * m) (agree ⟨Y, l, (s · |>.R), (s · |>.Q), (s · |>.V), m, m0, ne, has, rest, ?_, fun n big => ?_, ?_,
    Bool.forall_bool.2 ⟨y.1, x.1⟩, Bool.forall_bool.2 ⟨y.2, x.2⟩⟩ τ admits) (by rw [hm]; field_simp)
  · exact Bool.forall_bool.2 ⟨⟨thick, sz.trans (by grw [hm, D2])⟩, thick', sz'.trans (by grw [hm, D1])⟩
  · obtain ⟨z, inj, mem, le⟩ := mild n (le_of_max_le_right big)
    rw [show ∀ x, (x / D + N⁻¹) * m = (x + D * N⁻¹) * w from fun x => by rw [hm]; field_simp]
    exact ⟨z, inj, mem, Bool.forall_bool.2 ⟨le.trans (by grw [D2, ← le_max_left]), (mild' n (le_of_max_le_left big) z inj mem).trans
      (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg (le_max_right ..) (by positivity)) w0.le)⟩⟩
  refine ⟨Bool.forall_bool.2 ⟨fun _ i => small (fin y i), fun _ i => small (fin x i)⟩, fun a b t mem => ⟨(m⁻¹ : ℝ≥0) * Grand.ParametrisedFamilies.gauge _ (Generic.matrix W (a ·) (b ·) t).range ⊥, ?_,
    Bool.forall_bool.2 ⟨tendsto_const_nhds, same a b t mem ▸ tendsto_const_nhds⟩⟩⟩
  refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ?_ ((Generic.erank_gauge (ModuleCat.ofHom (Generic.matrix W (a ·) (b ·) t))).ge.trans (imageLength_le_tgt _)))
  refine ne_top_of_le_ne_top ?_ (objectLength_le_of_mono (ModuleCat.biproductIsoPi (W.obj <| b ·)).inv)
  rw [objectLength_biproduct]
  exact ENNReal.sum_ne_top.2 fun j _ => fin y (b j).2

theorem HasNorm.same : ∀ᶠ N : ℝ in atTop, ∀ {Y : X.Over} {l : Deg H} {Q : Y.Cx H} {w} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} {V W}, 0 < w → l ≠ 0 →
    IsConvex (l.1 - U) → IsConvex (l - r • (polar H + N • b)).1 → (∀ θ ∈ Ioc 0 1, gaugeOf l θ Q ≤ ω θ * w) → (∀ θ ∈ Ioc 0 1, gaugeOf l θ E ≤ ω θ * w) →
      Reads l V E (η * w) → Reads l W Q (η * w) → SameRanks l V W → ∀ τ ∈ 𝒯 l, |τ E.obj.chi - τ Q.obj.chi| ≤ (a * Generic.Scale.slack d * η + ε) * w := by
  filter_upwards [eventually_ge_atTop 0, norm.pair a0 nb r0 lim η0 ε0 (ν := (2 * (1 + cost d 1) * ω ·)) (by simpa using lim.const_mul (2 * (1 + cost d 1))) |ω 1| 2]
    with N N0 pair Y l Q w R _ _ _ E V W w0 ne has rest deep
  obtain ⟨thick, sz, mild⟩ := mild_of_deep deep lim (nef_round nb r0 N0) rest
  refine pair w0 ne has rest thick (sz.trans (mul_le_mul_of_nonneg_right (le_abs_self _) w0.le)) fun n two => ?_
  obtain ⟨z, inj, mem⟩ := exists_injective Y ((Y.all.rich H).nef.smul_mem (x := l - r • (polar H + N • b)) (show 0 ≤ (n : ℝ)⁻¹ by positivity) rest)
  exact ⟨z, inj, mem, (mild n two z inj mem).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) w0.le)⟩

end FormsAsCovers.Summit.Strong
