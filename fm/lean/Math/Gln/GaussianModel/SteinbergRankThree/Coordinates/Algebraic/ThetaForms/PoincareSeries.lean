import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.IsolatingFunction
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Convergence
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Defs

namespace SteinbergRankThree.Coordinates.Theta.Forms
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {θ f g : σ → Hs → Cl} {z : Hs} {V Z Z₀ : Set G} {k w η : ℝ}

noncomputable abbrev jets (J : Jets K Hs) (z : Hs) (η : ℝ) : J.End := J.app fun i => taylorPoly (expo η i) z

section
variable {J : Jets K Hs}

theorem jets_mul_congr (a : IsMult f) (b : IsMult g) (e : ∀ᶠ i in σ.𝒰, taylorPoly (expo η i) z (f i) = taylorPoly (expo η i) z (g i)) (s) :
    jets J z η (J.mul f s) = jets J z η (J.mul g s) := by
  have o := isOper_taylorPoly (.expo (σ := σ) η) z
  simp only [← Module.End.mul_apply, Jets.mul, ← Jets.app_comp o a.isOper, ← Jets.app_comp o b.isOper]
  rw [Jets.app_congr (o.comp a.isOper) (o.comp b.isOper)]
  obtain ⟨𝕜, a, b⟩ := (a.eventually_isFn.and b.eventually_isFn).exists
  filter_upwards [a, b, e] with i a b e h c
  simp only [mul_comm _ h]
  rw [← taylorPoly_mul (c.mono bot_le) a, e, taylorPoly_mul (c.mono bot_le) b]

theorem jets_mul_eq_zero {s} (a : IsMult f) (e : jets J z η s = 0) : jets J z η (J.mul f s) = 0 := by
  have o := isOper_taylorPoly (.expo (σ := σ) η) z
  suffices jets J z η * J.mul f = jets J z η * J.mul f * jets J z η by simpa [e] using congr($this s)
  rw [Jets.mul, ← Jets.app_comp o a.isOper, ← Jets.app_comp (o.comp a.isOper) o]
  obtain ⟨𝕜, b⟩ := a.isFn
  exact Jets.app_congr (o.comp a.isOper) ((o.comp a.isOper).comp o) (b.mono fun i b h c => (taylorPoly_mul b (c.mono bot_le) ..).symm)

end

variable {L : Lam.Label K Hs Γ G} {j : Cocycle σ Hs Γ} {s φ : L.Fun}

theorem left_act {y : Bop K} (h : y.On (L.sites ∪ L.chart.sites)ᶜ) (γ s) : L.left y (L.act j γ s) = L.act j γ (L.left y s) := by
  have o : L.Off y := .of_on h (disjoint_compl_left.mono_right Set.subset_union_right)
  simp only [Label.act_eq]
  refine congr($((o.commute_app (j.isMult γ).isOper).eq) _).trans (congrArg (L.mul (j γ)) (Jets.Fun.ext fun z => ?_))
  simp only [o.left_apply, Label.push_apply, (h.commute (L.on_move ..) disjoint_compl_left).left_comm]

theorem left_series {y : Bop K} (h : y.On (L.sites ∪ L.chart.sites)ᶜ) (m : IsMult θ) (d : L.Decays j (L.mul θ s)) :
    L.series j (L.mul θ (L.left y s)) = L.left y (L.series j (L.mul θ s)) := by
  have o : L.Off y := .of_on h (disjoint_compl_left.mono_right Set.subset_union_right)
  have e : L.left y (L.mul θ s) = L.mul θ (L.left y s) := congr($((o.commute_app m.isOper).eq) s)
  exact HasSum.tsum_eq (by simpa [Function.comp_def, left_act h, e] using d.hasSum.map _ o.continuous_left)

theorem hasSum_jetsOn (d : L.Decays j φ) (Z z η) : HasSum (fun γ => L.only Z (jets _ z η (L.act j γ φ))) (L.jetsOn Z z η (L.series j φ)) :=
  d.hasSum.map (L.jetsOn Z z η) ((continuous_only Z).comp (Jets.continuous_app (by ordinary)))

theorem jets_act_eq_zero (m : MeasurableSet Z) (m₀ : MeasurableSet Z₀) (a : IsMult θ) (e : L.only Z₀ s = s) {γ : Γ}
    (h : ∀ g ∈ Z₀, γ • g ∈ Z → jets _ z η (L.act j γ (L.mul θ s)) = 0) : L.only Z (jets _ z η (L.act j γ (L.mul θ s))) = 0 := by
  obtain n | ⟨_, x, g, y, rfl⟩ := (Z ∩ γ • Z₀).eq_empty_or_nonempty
  · rw [← e, ← only_mul _ a, Label.act_only _ m₀, ← only_app _ (by ordinary), only_only m (L.measurable_smul m₀ γ), n]; simp
  · rw [h g y x, map_zero]

theorem jetsOn_series (m : MeasurableSet Z) (m₀ : MeasurableSet Z₀) (a : IsMult θ) (e : L.only Z₀ s = s) (d : L.Decays j (L.mul θ s))
    (h : ∀ γ : Γ, ∀ g ∈ Z₀, γ • g ∈ Z → jets _ (γ⁻¹ • z) η s = 0) : L.jetsOn Z z η (L.series j (L.mul θ s)) = 0 := by
  refine (hasSum_jetsOn d Z z η).unique (hasSum_zero.congr_fun fun γ => jets_act_eq_zero m m₀ a e fun g x y => ?_)
  have o (z : Hs) := isOper_taylorPoly (.expo (σ := σ) η) z
  have := Label.app_act_app (j := j) γ (o z) (IsOper.id.sub (o (γ⁻¹ • z))) ?_ (L.mul θ s)
  · erw [Jets.app_sub .id (o _)] at this; simpa [jets_mul_eq_zero a (h γ g x y)] using this
  filter_upwards [Coef.eventually_has (γ⁻¹ • z)] with 𝕜 k
  refine .of_forall fun i f g a b => ?_
  have l := isLinear_taylorPoly k (expo η i)
  have c : IsFn 𝕜 (f - taylorPoly (expo η i) (γ⁻¹ • z) f) := a.sub (l.isFn a)
  have s := isFn_gamma_smul (𝕜 := 𝕜) isFn_id γ⁻¹
  refine (taylorPoly_mul b (c.comp s) ..).symm.trans ?_
  erw [← taylorPoly_comp c s, l.sub a (l.isFn a)]
  simp [taylorPoly_eq_zero.2]

namespace Isolates
variable (h : Isolates θ z V k w)
include h

theorem decays_mul (g : s ∈ growing L.toJets k) (m : MeasurableSet Z₀) (e : L.only Z₀ s = s) : L.Decays (canonical w) (L.mul θ s) := by
  obtain ⟨b, g⟩ := g
  obtain ⟨t, d⟩ := h.decays
  have p := h.pos
  have l : L.Le s (stair fun R => b + k * (R + 1 : ℕ)) := ⟨by rw [← e, only_only .univ m, Set.univ_inter], ⊥, leOver_stair fun R => g _⟩
  refine Label.decays_of_le (l.mul (isMetric_stair _).toIsWeight h.isMult) ((keeps_metric w).decays (t := t + (b + 2 * k)) (isMetric_metric w).1
    (h.isMult.isWeight.mul (isMetric_stair _).toIsWeight) p (d.mono fun i d _ y => ?_))
  have a : (ℓ : ℝ≥0) ^ ((Lam.level y : ℝ) - 1) ≤ height y := by
    rcases e : Lam.level y with _ | n
    · simpa [NNReal.rpow_neg_one] using (Nat.cast_inv_le_one _).trans (one_le_height y)
    · simpa using (not_le.1 (mt (Lam.level_le.2 ∘ mem_region_iff_height.2) (by omega : ¬Lam.level y ≤ n))).le
  have c : Lam.size (b + k * (Lam.level y + 1 : ℕ)) i ≤ Lam.size (b + 2 * k) i * height y ^ (k * σ.N i) := by
    grw [← a, ← NNReal.rpow_mul, Lam.size, Lam.size, ← NNReal.rpow_add ell_pos.ne']; apply le_of_eq; congr 1; push_cast; ring
  have := height_pos y
  grw [d, stair, c, Lam.size_add t, metric, two_mul k, add_mul, NNReal.rpow_add (by positivity), NNReal.inv_rpow]
  apply le_of_eq; field_simp

theorem jets_eq_zero (m : MeasurableSet Z₀) (v : Z₀ / Z₀ ⊆ V) (l : η ≤ k) (e : L.only Z₀ s = s) (d : L.Decays j (L.mul θ s))
    (o : L.jetsOn Z₀ z η (L.series j (L.mul θ s)) = 0) : jets _ z η s = 0 := by
  have a := h.isMult
  rw [(hasSum_jetsOn d Z₀ z η).unique (hasSum_single 1 fun γ n => jets_act_eq_zero m m a e fun g x y => ?_), Label.act_one,
    only_app _ (by ordinary), only_only m .univ, Set.inter_univ, only_mul _ a, e] at o
  · obtain ⟨g, b, u⟩ := h.unit η
    have := jets_mul_eq_zero b o
    rwa [← Module.End.mul_apply (L.mul g), ← Jets.mul_mul b a, jets_mul_congr (f := fun i => g i * θ i) (g := fun _ => 1) (b.mul a) (.const 1) u,
      Jets.mul_one'] at this
  have b := a.comp (isFn_gamma_smul (𝕜 := ⊥) isFn_id γ⁻¹)
  have c := (isOper_taylorPoly (.expo η) z).isMult b
  refine jets_mul_eq_zero (j.isMult γ) ?_
  rw [Label.push_mul _ a, jets_mul_congr b c (by simp), Jets.mul_eq_of_null (g := fun _ => 0) c (.const 0)]
  · simp
  simpa using h.null (inv_ne_one.2 n) (v ⟨_, x, _, y, by simp [Γ.smul_G, div_eq_mul_inv]⟩) l

end Isolates
end SteinbergRankThree.Coordinates.Theta.Forms
