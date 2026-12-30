import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.Descent
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.FromTupleRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ChartRelation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.Charts

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model Summit.Model.Over Submodule
open Grand.Limit (Divisors IsConvex)
open Weak (ample terms)
open Values (grow grow_img)
open Summit.Prime.StrongRankDescent (Stiff Termwise)
open scoped ENNReal
variable {P K α β γ : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {n : Deg H → ℕ} {a b c : Deg H} {ε : ℝ}
local notation "I" => ℕ × ℕ × ℕ
local notation "𝐡" => FormsAsCovers.Tests.Space.polar H
variable {S : Submonoid Y.Fn} {R : Weak.Rows K (ample H) n Y.all.sec} {W : Weak.Rows (Power K) (ample H) n Y.wideSec} {U U' : Submodule Kᵐᵒᵖ (Fin (n a) → K)}
  {V V' : Submodule Kᵐᵒᵖ (Fin (n b) → K)} {g x : Y.flat.Fn}

theorem grow_sup : grow diag (U ⊔ U') = grow diag U ⊔ grow diag U' := (Values.gc_grow (α := Fin (n a)) (diag (K := K))).l_sup

theorem image_image (gb : ample H b) (m : g ∈ Y.wideSec ↑(b - a)) (k : x ∈ Y.wideSec ↑(c - b)) : (image W U b g).map (Mx.lin (W.act b c x)) = image W U c (x * g) := by
  rw [image, image, ← W.mul gb m k, ← map_comp]; congr 1
  exact LinearMap.ext fun v => by rw [LinearMap.comp_apply, Mx.lin_apply, Mx.lin_apply, Mx.lin_apply, Matrix.mulVec_mulVec]

theorem leak_tendsto_rank_map_act (tw : Termwise (.id _) R W) (p : U.FG) (q : V.FG) {σ τ} (m : σ ∈ terms Y ↑(c - a)) (k : τ ∈ terms Y ↑(c - b)) :
    Tendsto (fun q => Rk (U.map (Mx.lin (R.act a c (σ q)))) (V.map (Mx.lin (R.act b c (τ q))))) tripleUltrafilter (𝓝 (Rk (image W U c (Y.seq σ)) (image W V c (Y.seq τ)))) := by
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (exists_img p) (exists_img q)
  have := tendsto_Rk (fun q => R.act a c (σ q) * u) fun q => R.act b c (τ q) * v
  simpa only [image, grow_img, map_img, act_seq tw m, act_seq tw k, limitMatrix_mul₂] using! this

namespace Carries
variable (h : Carries S W U V) (cv : IsConvex (b - a).1)
include h cv

theorem same (mem : g ∈ limits S ↑(b - a)) (inj : W.dim a ≤ Mx.rk (W.act a b g)) : Bridge.Same Rk (image W U b g) (grow diag V) := by
  have size := Rk_map inj (mem_wide cv mem) h.le bot_le
  rw [Submodule.map_bot, size_grow h.fg.1] at size
  exact ⟨h.takes g mem, bot_unique <| (ENNReal.add_le_add_iff_right (finite (U := image W U b g) (V := ⊥))).1 <| by
    grw [Rk.swap bot_le bot_le, size_grow h.fg.2, h.size, h.takes g mem, size]; rfl⟩

variable (has : HasInjective S W a b)
include has

theorem Rk_eq (k : Carries S W U' V') : Rk V V' = Rk U U' := by
  obtain ⟨g, mem, -, inj⟩ := has ∅ Set.countable_empty
  rw [← Rk_grow h.fg.2 k.fg.2, ← (h.same cv mem inj).eq (k.same cv mem inj), Rk_map inj (mem_wide cv mem) h.le k.le, Rk_grow h.fg.1 k.fg.1]

theorem size_eq : Rk V ⊥ = Rk U ⊥ := h.Rk_eq cv has ⟨⟨fg_bot, fg_bot⟩, (Values.gc_grow _).l_bot.trans_le bot_le, by simp, by simp [image, (Values.gc_grow _).l_bot]⟩

theorem sup (k : Carries S W U' V') : Carries S W (U ⊔ U') (V ⊔ V') := by
  refine ⟨⟨h.fg.1.sup k.fg.1, h.fg.2.sup k.fg.2⟩, grow_sup.trans_le (sup_le h.le k.le), ?_, fun x m => ?_⟩
  · grw [Rk.sup_left, Rk.sup_left, sup_bot_eq, sup_bot_eq, h.size, k.Rk_eq cv has h]
  simp only [image, grow_sup, Submodule.map_sup]
  exact bot_unique ((Rk.sup_sup ..).trans (add_eq_zero.2 ⟨h.takes x m, k.takes x m⟩).le)

theorem inf (k : Carries S W U' V') : Carries S W (U ⊓ U') (V ⊓ V') := by
  have fg := QuaternionForms.fg_inf h.fg.2 k.fg.2
  have mono {a} := (Values.gc_grow (α := Fin (n a)) (diag (K := K))).monotone_l
  refine ⟨⟨QuaternionForms.fg_inf h.fg.1 k.fg.1, fg⟩, (mono inf_le_left).trans h.le, (ENNReal.add_le_add_iff_left (finite (U := V ⊔ V') (V := ⊥))).1 ?_, fun x m => ?_⟩
  · grw [Rk.sup_add_inf bot_le, (h.sup cv has k).size_eq cv has, Rk.sup_add_inf bot_le, h.size, k.size]
  have := Rk.add_of_le (inf_le_left (a := grow diag V) (b := grow diag V')) (mono.map_inf_le V V')
  rw [Rk.self_inf, Rk_grow h.fg.2 fg, Rk.self_inf, Rk_grow h.fg.2 k.fg.2] at this
  exact bot_unique ((Rk.triangle ..).trans (add_eq_zero.2 ⟨bot_unique ((Rk.inf_le_add ..).trans ((add_le_add (Rk.mono_left (map_mono (mono inf_le_left)))
    (Rk.mono_left (map_mono (mono inf_le_right)))).trans (add_eq_zero.2 ⟨h.takes x m, k.takes x m⟩).le)), (ENNReal.add_right_inj finite).1 (this.trans (add_zero _).symm)⟩).le)

theorem transported_relation (k : Carries S W U' V') {N N' η} (l : ∀ j, Carries (b := b) S W (N j) (N' j)) (t : Compare.IsNearIsoToQuotients U U' N η) : Compare.IsNearIsoToQuotients V V' N' η := by
  simp only [Compare.IsNearIsoToQuotients, Prime.gauge_eq] at t ⊢
  exact fun j => ⟨(h.Rk_eq cv has ((k.inf cv has h).sup cv has (l j))).trans_le (t j).1, fun i => ((k.inf cv has (l j)).Rk_eq cv has (l i)).trans_le ((t j).2 i)⟩

theorem between {Z} (k : Carries (b := c) S W U Z) (gb : ample H b) (step : IsConvex (c - b).1) (le : grow diag V ≤ Mx.img (W.act b b 1)) : Carries S W V Z := by
  obtain ⟨g, mem, -, inj⟩ := has ∅ Set.countable_empty
  refine ⟨⟨h.fg.2, k.fg.2⟩, le, k.size.trans (h.size_eq cv has).ge, fun x m => ?_⟩
  rw [← ((h.same cv mem inj).map _).eq (.of_eq rfl), image_image gb (mem_wide cv mem) (mem_wide step m)]
  obtain ⟨⟨g, p, rfl⟩, x, q, rfl⟩ := And.intro mem m
  exact k.takes _ ⟨x * g, ⟨sub_add_sub_cancel c b a ▸ nearby_mul step cv q.1 p.1, fun i => mul_mem (q.2 i) (p.2 i)⟩, map_mul ..⟩

theorem fractionDefectLeak_transport (tw : Termwise (.id _) R W) {a' b' c' : Deg H} {A B} (k : Carries (a := a') (b := b') S W A B) (e : b' - a' = b - a) (e' : c' - c = b - a)
    (am : ample H b ∧ ample H b' ∧ ample H c) (step : IsConvex (c - a).1 ∧ IsConvex (c - a').1) {σ τ} (m : σ ∈ Y.all.sec ↑(c - a)) (l : τ ∈ Y.all.sec ↑(c - a')) :
    Rk (V.map (Mx.lin (R.act b c' σ))) (B.map (Mx.lin (R.act b' c' τ))) ≤ Rk (U.map (Mx.lin (R.act a c σ))) (A.map (Mx.lin (R.act a' c τ))) := by
  obtain ⟨T, count, lies⟩ := exists_lies_all (Set.toFinite {Y.seq fun _ => σ, Y.seq fun _ => τ}).countable
  obtain ⟨g, mem, off, inj⟩ := has T count
  have wide := mem_wide cv mem
  have swap {a₁ b₁ : Deg H} (x : b₁ - a₁ = b - a) : c' - b₁ = c - a₁ := sub_eq_sub_iff_sub_eq_sub.1 (e'.trans x.symm)
  have comm {a₁ b₁ : Deg H} {s} (Z) (x : b₁ - a₁ = b - a) (gb : ample H b₁) (cv : IsConvex (c - a₁).1) (m : s ∈ Y.all.sec ↑(c - a₁)) (on : Lies T (Y.seq fun _ => s)) :
      (image W (a := a₁) Z b₁ g).map (Mx.lin (W.act b₁ c' (Y.seq fun _ => s))) = (image W Z c (Y.seq fun _ => s)).map (Mx.lin (W.act c c' g)) := by
    replace m := Summit.Free.seq_mem (fun _ => m) cv
    rw [image_image gb (x ▸ wide) (swap x ▸ m), image_image am.2.2 m (e' ▸ wide), (Diagonal.commute_of_lies on off).eq]
  rw [tendsto_nhds_unique tendsto_const_nhds (leak_tendsto_rank_map_act tw h.fg.2 k.fg.2 (σ := fun _ => σ) (τ := fun _ => τ) (fun _ => swap rfl ▸ m) fun _ => swap e ▸ l),
    tendsto_nhds_unique tendsto_const_nhds (leak_tendsto_rank_map_act tw h.fg.1 k.fg.1 (fun _ => m) fun _ => l), ← ((h.same cv mem inj).map _).eq (.of_eq rfl)]
  refine (Rk.triangle ..).trans ((add_le_add ?_ ((Rk.map_le ..).trans (k.takes g (e ▸ mem)).le)).trans (add_zero _).le)
  rw [comm U rfl am.1 step.1 m (lies _ (by simp)), comm A e am.2.1 step.2 l (lies _ (by simp))]
  exact Rk.map_le ..

omit has in
theorem leak_eventually_rank_map_act_le (big : X.IsBig H) (tw : Termwise (.id _) R W) (gb : ample H b) {θ : ℝ} {δ} (θ0 : 0 < θ) (e : c = b + θ • 𝐡) (pos : 0 < ε) (δ0 : 0 < δ) :
    ∀ᶠ f in Y.nearby ↑(b - a), f ∈ S → ∃ τ ∈ Y.all.sec ↑(c - b), ∃ σ ∈ Y.all.sec ↑(c - a), (1 - ε ≤ ‖Y.fn τ‖ ∧ ‖Y.fn τ * f - Y.fn σ‖ ≤ ε) ∧
      Rk (U.map (Mx.lin (R.act a c σ))) (V.map (Mx.lin (R.act b c τ))) ≤ δ := by
  by_contra bad
  obtain ⟨f, lim, bad⟩ := exists_seq fun _ => (not_eventually.1 bad).mono fun _ => Classical.not_imp.1
  have mem : mk₃ f ∈ limits S ↑(b - a) := ⟨f, ⟨lim, (bad · |>.1)⟩, rfl⟩
  obtain ⟨τ, mτ, σ, mσ, unit, eq⟩ := Weak.Rows.exists_left big (mem_wide cv mem) θ0 e
  have leak := leak_tendsto_rank_map_act tw h.fg.1 h.fg.2 mσ mτ
  rw [← eq, ← image_image gb (mem_wide cv mem) (Summit.Free.seq_mem mτ (by rw [e, add_sub_cancel_left]; exact (big.smul θ0).convex))] at leak
  have near := tendsto_mk₃ ((Y.fn <| τ ·) * f - (Y.fn <| σ ·))
  rw [map_sub, _root_.map_mul, show mk₃ (Y.fn <| τ ·) * mk₃ f = mk₃ (Y.fn <| σ ·) from eq, sub_self, norm_zero] at near
  obtain ⟨q, k⟩ := ((((tendsto_mk₃ (Y.fn <| τ ·)).eventually_const_le ((sub_lt_self 1 pos).trans_eq (isUnit_iff_rank.1 unit).symm)).and (near.eventually_le_const pos)).and
    (leak.eventually_le_const (((Rk.map_le ..).trans (h.takes _ mem).le).trans_lt δ0))).exists
  exact (bad q).2 ⟨_, mτ q, _, mσ q, k⟩

omit has cv in
theorem keeps (tw : Termwise (.id _) R W) {s} (m : s ∈ Y.all.sec ↑(b - a)) (base : Y.fn s ∈ S) : Rk (U.map (Mx.lin (R.act a b s))) V = 0 := by
  have := h.takes (Y.seq fun _ => s) ⟨_, ⟨nearby_sec (.of_forall fun _ => m), fun _ => base⟩, rfl⟩
  obtain ⟨u, rfl⟩ := exists_img h.fg.1
  rw [image, act_seq tw fun _ => m, grow_img, map_img] at this
  rwa [map_img, ← Rk_grow (fg_img _) h.fg.2, grow_img, Matrix.map_mul]
end Carries

end FormsAsCovers.Summit.Robustness.Along
