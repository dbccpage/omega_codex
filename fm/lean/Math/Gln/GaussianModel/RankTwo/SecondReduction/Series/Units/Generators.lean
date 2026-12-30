import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.Nakayama
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Dilation
import Gln.GaussianModel.RankTwo.Planes.Basic

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology ValuedField Square Planes Cells Taylor
open Maass.Reduction.ValuationRanks.Valuations (pol poles HasValue pol_eq pol_add pol_comp pol_neutral)
open Gauss (each)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  {Φ : HugePrime Q W} {p : RayPrime} {ι κ : Type} [Finite ι] [Finite κ] {S T : Set Site} {u : Posn}

def NoPole (v : L.Place) (g : L.Map ι κ) : Prop := ∀ s > 0, Nat.card ι ≤ Remote.rkAt v s .fst g.graph

theorem NoPole.of_pol {v} {g : L.Map ι κ} (h : pol (val v) g ≤ 0) : NoPole v g := fun _ _ => (sub_nonpos.1 ((pol_eq _ g).ge.trans h)).trans (Remote.rk_val_le_rkAt ..)

theorem NoPole.of_neutral {g : L.Map ι κ} (h : Neutral g.graph) (v) : NoPole v g := .of_pol (pol_neutral h).le

theorem NoPole.le_testAt {v V θ} {g : L.Map ι κ} (h : NoPole v g) (o : 0 < Reduction.ValuationRanks.Valuations.ord V v) (t : 0 < θ) :
    Nat.card ι ≤ testAt V v θ .fst g.graph := (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one intervalIntegrable_const
  (intervalIntegrable_rkAt ..) fun _ m => h _ (mul_pos m.1 (mul_pos o t))).trans_eq' (by simp)

theorem NoPole.pol_le {x : Local Φ p} {θ} {g : L.Map ι κ} (h : NoPole x.v g) (t : 0 < θ) : pol (x.red θ).toSpec g ≤ 0 := by
  rw [pol_eq, sub_nonpos, x.rk_map_red t]
  exact h.le_testAt x.ord_pos (mul_pos t (div_pos (div_pos x.unit_pos Φ.unit_pos) x.ord_pos))

theorem Near.mono {D R} {Z : _ → L.Sub ι} (l : S ⊆ T) : Φ.Near S u D R Z → Φ.Near T u D R Z := fun ⟨A, ψ, C, r, e, p, c, d, h⟩ =>
  ⟨A, ψ, C, r.mono l, e, p, c, d, eventually_cells.2 ((eventually_cells.1 h).mono fun _ h => h.filter_mono (wide_anti l))⟩

theorem Germ.mono {D Z} {V : (Φ.Star.Red D).Sub ι} (l : S ⊆ T) : Φ.Germ S V Z → Φ.Germ T V Z := fun ⟨A, e, h⟩ => ⟨A, e, fun n u => (h n u).mono l⟩

theorem IntegralOn.mono {a : Φ.Star.Map ι κ} (h : Φ.IntegralOn S p a) (l : S ⊆ T) : Φ.IntegralOn T p a := ⟨h.act, fun d =>
  have ⟨Z, Y, z, y, k⟩ := h.keeps d
  ⟨Z, Y, z.mono l, y.mono l, fun θ t => Tendsto.mono_left (k θ t) fun _ m => eventually_gauge.2 ((eventually_gauge.1 m).mono fun _ h u =>
    eventually_cells.2 ((eventually_cells.1 (h u)).mono fun _ h => h.filter_mono (wide_anti l)))⟩⟩

variable (Φ) in
def baseUltrapowerEmb : SitedFieldEmbedding L Φ.Star := Φ.diag.comp Φ.baseSubspaceEmb

theorem baseUltrapowerEmb_apply (X : L.Sub ι) : Φ.baseUltrapowerEmb X = Φ.diag (Φ.old X) := rfl

theorem act_baseSubspaceEmb (g : L.Map ι κ) : (Φ.baseSubspaceEmb.onMap g).act (ball 0) ≤ ball 0 := by
  rw [← pol_le_iff, pol_eq, ← Hom.map_graph, baseSubspaceEmb_apply, ← red_eq_red_const_map]; simp

theorem act_diag {g : Φ.K.Map ι κ} (h : g.act (ball 0) ≤ ball 0) : (Φ.diag.onMap g).act (ball 0) ≤ ball 0 := by
  rw [← pol_le_iff, pol_eq] at h ⊢; rwa [← Hom.map_graph, (Φ.pow.isScalingEmbedding₂ one_pos).rk_map_red]

theorem act_baseUltrapowerEmb (g : L.Map ι κ) : (Φ.baseUltrapowerEmb.onMap g).act (ball 0) ≤ ball 0 := by
  rw [show Φ.baseUltrapowerEmb.onMap g = Φ.diag.onMap (Φ.baseSubspaceEmb.onMap g) from Lin.Map.graph_injective (by simp only [← Hom.map_graph]; rfl)]
  exact act_diag (act_baseSubspaceEmb g)

theorem IntegralOn.each {a : Φ.Star.Map Unit Unit} (h : Φ.IntegralOn S p a) : Φ.IntegralOn S p (each κ a) :=
  .of_coords fun k => (h.comp (.ofMat (.pull fun _ => k))).congr (by simp [Gauss.each_apply])

namespace Divisor

theorem of_inverse {G : Φ.Star.Map ι κ} {H : Φ.Star.Map κ ι} (g : Φ.IntegralOn S p G) (h : Φ.IntegralOn S p H) (e : H.comp G = 1) : Φ.Divisor S p G :=
  .of_comp (e ▸ .one) h g

theorem pow {G : Φ.Star.Map ι ι} (h : Φ.Divisor S p G) : ∀ n : ℕ, Φ.Divisor S p (G ^ n)
  | 0 => .one
  | n + 1 => (h.pow n).comp h

protected theorem each {G : Φ.Star.Map Unit Unit} (h : Φ.Divisor S p G) : Φ.Divisor S p (each κ G) :=
  ⟨h.1.each, fun i a => .of_coords fun k => h.divide (by simpa using map_le_ball _ i) ((a.mat_comp (.pull fun _ => k)).congr (by simp [Gauss.each_apply]))⟩

theorem dilation {τ : Scale} {M M' : Width τ} {R} [RingClosed R] {𝒥 : Acts (M.mul M') R Φ.Star} {ϖ} (h : Φ.Divisor S p ϖ) (r : M'.Ratio M 0)
    (c : ∀ j, Commute (each κ ϖ) (Gauss.carry κ 𝒥 j)) (carry : ∀ j, Φ.IntegralOn S p (Gauss.carry κ 𝒥 j)) (shear : Φ.IntegralOn S p (Gauss.shear κ 𝒥))
    (unshear : Φ.IntegralOn S p (Gauss.inverseShear κ 𝒥)) : Φ.Divisor S p (Gauss.dilation κ 𝒥 ϖ) :=
  .of_comp (H := Gauss.codilation κ 𝒥 ϖ) (by rw [← Lin.Map.mul_eq_comp, Gauss.codilation_mul_dilation r c]; exact h.each.pow _)
    (.comp (.sum fun j _ => (carry j).comp (h.each.pow _).1) unshear) (shear.comp (.sum fun j _ => (carry j).comp (h.each.pow _).1))

end Divisor

variable [Q.Saturated] [Q.Interpolation] [HasCopies L] (c : S.Countable)
include c

theorem integralOn_baseUltrapowerEmb {g : L.Map ι κ} (o : On S g.graph) (h : ∀ x : Local Φ p, NoPole x.v g) : Φ.IntegralOn S p (Φ.baseUltrapowerEmb.onMap g) := by
  let m : L.Map (ι ⊕ κ) κ := g.comp (.ofMat .fst) + Lin.Map.ofMat (-.snd)
  have e : m.ker = g.graph := by ext; simp [m, Lin.Map.mem_graph, funext_iff, add_neg_eq_zero]
  refine Terms.integralOn ⟨fun _ => κ, fun _ => m, fun _ => ⊥, 0, c, fun _ => Θ.field.bot, fun _ => Class.HasMap.add (.comp o (.ofMat _)) (.ofMat _),
    fun _ => (On S).bot, ?_, fun _ x _ t => ?_⟩ (act_baseUltrapowerEmb g) fun θ _ ε z => .of_forall fun _ x m' v => ?_
  · simp only [PHom.map_bot, far_const, ← baseSubspaceEmb_apply, ← Hom.map_preimage, ← Hom.map_graph, ← e]; rfl
  · grw [pol_add, pol_comp]; simpa using (h x).pol_le t
  dsimp only at *
  rw [corank_comap_preimage, (v.comp (.ofMat .inr)).unique ((HasValue.ofMat (-1)).congr (b' := .ofMat (-1)) (by simp [m])),
    (Lin.Map.surjective_iff _).1 fun y => ⟨-y, by simp⟩]
  simpa using z.le

theorem integralOn_far {a : Φ.Star.Map ι κ} {J : ℕ → L.Sub (ι ⊕ κ)} (i : a.act (ball 0) ≤ ball 0) (j : ∀ n, Θ.field (J n)) (o : ∀ n, On S (J n))
    (e : a.graph = Φ.pow.lim fun n => Φ.far (fun t => Θ.tr t (J n)) u)
    (h : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∀ x : Local Φ p, ∃ g : L.Map ι κ, (∀ θ > 0, pol (x.red θ).toSpec g ≤ 0) ∧ exc (Θ.tr u (J n)) g.graph ≤ ε) :
    Φ.IntegralOn S p a := by
  refine Terms.integralOn ⟨fun _ => ι ⊕ κ, fun _ => 1, J, u, c, j, fun _ => Class.HasMap.one, o, by simpa using e, by simp⟩ i
    fun θ t ε z => (h ε z).mono fun n h x m v => ?_
  obtain ⟨g, i, near⟩ := h x
  obtain rfl := v.unique .one
  have k := rk_le_rk_add_excess ((x.red θ (Θ.tr u (J n))).comap .inr) ((x.red θ g.graph).comap .inr)
  grw [excess_comap_le₄, (x.red θ).excess_spec_le, near, show rk ((x.red θ g.graph).comap .inr) ≤ 0 from i θ t] at k
  simp only [excess_of_ge₂ le_top, rk_top, Lin.Map.preimage_one, add_zero]; linarith

theorem Generator.divisor {C : ℝ → L.Sub Unit} {ρ d} (β : Φ.Generator C ρ T) (l : T ⊆ S) (o : ∀ t, On S (C t)) (bot : ∀ t < 0, C t = ⊥) (top : C d = ⊤) (h : |u.1| ≤ ρ)
    (large : β.least ≤ Real.log (p : ℕ)) :
    Φ.Divisor S p (β.map u) := by
  have away (x : Local Φ p) y (n : 0 ≤ y) : Away (y • W.infty) x.v := .of_ord (W.infty_inf_of_le_prime (Planes.power_nonneg zero_le_one) (Planes.power_le zero_le_one)) x.ord_pos n
  have a n (x : Local Φ p) : GraphIso (val x.v (β.a n).graph) ⊥ (val x.v ⊤) ⊥ (val x.v (β.a n).range) := by
    obtain ⟨y, z, k⟩ := β.pole
    exact Envelope.graphIso_val (C := ⊤) ⟨⟨by simp, (relPreimage_bot _).symm.trans ((β.a n).injective_iff.1 (β.injective n).1),
      (relImage_top _).symm, by simp⟩, (k n).1, by simpa using (k n).2.1, (k n).2.2⟩ (away x y z) (smul_div_nonneg z W.infty_nonneg)
  let X : Φ.Terms S p (β.map u).graph := ⟨fun n => Fin (β.k n), fun n => (β.a n).copair (-β.c n), β.J, u, c, β.J_mem,
    fun n => On.mono (Class.HasMap.copair (β.on_terms n).1 (.neg (β.on_terms n).2.1)) l, fun n => On.mono (β.on_terms n).2.2 l,
    (β.graph_eq u).trans (congrArg _ (funext fun n => Φ.far_preimage_baseSubspaceEmb (IsFn.tr (β.J_mem n) le_top))), fun n x _ t => (x.pol_le t _).trans <| by
      rw [show (β.a n).copair (-β.c n) = (β.a n).comp (.ofMat .fst) + (β.c n).comp (.ofMat (-.snd)) from Lin.Map.ext fun x => by simp [← map_neg, Pi.neg_def]]
      grw [pol_add, pol_comp, pol_comp]; simp [show pol (val x.v) (β.a n) = 0 from rk_eq_zero.2 (a n x).slack, pol_neutral (β.neutral n)]⟩
  have test {t θ r} (g : Mat Unit (Unit ⊕ Unit)) (pos : 0 < θ) (f : ∀ n, L.Map Unit (Fin (β.k n))) (e : ∀ n, (X.m n).comp (.ofMat g) = f n)
      (i : ∀ n (x : Local Φ p), 1 ≤ rk ((val x.v (f n).graph).map .snd))
      (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Local Φ p, r - ε ≤ Q.reductionRankModulo (p, x.v) (θ / Φ.unit) (f n).range (Θ.tr (u + t) (β.J n))) : X.AtLeast t θ g r := by
    refine fun ε z => ((h ε z).filter_mono Nat.hyperfilter_le_atTop).mono fun n h x m v => (h x).trans ?_
    replace v := e n ▸ v.comp (.ofMat g)
    rw [corank_comap_preimage, ← x.excess_red_eq_reductionRankModulo pos, (x.red θ).eq_of_ge (by simpa only [Lax.map_top] using (x.red θ).image_le v ⊤)]
    grw [Lin.Map.rk_image_le, rk_le_one, i n x, Lin.Map.image, relImage_top, ← show _ = _ from v, x.rk_map_red pos, rk_val_le_testAt]
  have act : (β.map u).act (ball 0) ≤ ball 0 := le_ball_iff_lead.2 fun s n =>
    le_ball_iff_lead.1 (by simpa [bot (s / 2) (by linarith)] using (β.staircase (s / 2) h).2) s (show s < s / 2 by linarith)
  have pos := Φ.unit_pos
  refine X.divisor (X.integralOn act fun θ t => test _ t (-β.c ·) (fun n => Lin.Map.ext (by simp [X])) (fun n x => ?_) fun ε z => ?_) o
    ((ball_le_ball (le_max_left d 1)).trans (by simpa [top] using (β.staircase d h).1)) (by simp) (β.staircase · h) fun θ t =>
      test _ t β.a (fun n => Lin.Map.ext (by simp [X])) (fun n x => ?_) fun ε z => ?_
  · rw [← val_map _ _ (Class.HasMap.neg (β.neutral n)), Spec.rk_eq, ← relImage_top, ← Lin.Map.image, Lin.Map.rk_image_eq _ _ (neg_injective.comp (β.injective n).2)]; simp
  · filter_upwards [β.general z] with n h x
    have := x.unit_pos
    rw [reductionRankModulo, le_div_iff₀ (by positivity), show (-β.c n).range = (β.c n).range by
      ext; simp only [Lin.Map.mem_image]; exact neg_surjective.exists.trans (by simp)]
    simpa using h u x.v (θ / Φ.unit * Q.unit (p, x.v)) (by positivity)
  · rw [(a n x).target, Spec.rk_eq, Lin.Map.rk_image_eq _ _ (β.injective n).1]; simp
  obtain ⟨δ, z, small⟩ := exists_small (fun δ => δ + δ / θ) (c := ε) (by simpa)
  filter_upwards [β.colength z] with n k x
  have := x.unit_pos
  grw [reductionRankModulo, ← k (p, x.v) u _ this (away x) h (by positivity) large, ← small]
  apply le_of_eq; field_simp; ring

end RankTwoForms.Integers.HugePrime
