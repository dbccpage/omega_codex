import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.SubspacesOfCover

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Matrix Values
open Summit.Near (EvenSiteBaseChange)
open Weak (ample)
open Transport (fixed ground)
open RamanujanBound (GrMod)
open Link (lifts)
open Covers (Cvx)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b e p t u : Deg H} {θ η r : ℝ}

theorem widen_ratio {f σ q} (h : Covers.IsRatio (Y := Y) p θ u e f σ q) : ∃ σ q, Covers.IsRatio (Y := Y) p θ u (θ • p) f σ q := by
  obtain ⟨z, m, unit⟩ := Y.exists_central h.narrow
  refine ⟨σ * z, q * z, show Cvx _ from ((Cvx.of h.convex).add (.of h.narrow)).congr, show Cvx _ from Cvx.zero.congr, by simpa using Y.all.mul h.den m, by simpa using Y.all.mul h.num m, ?_, ?_⟩
  · rw [_root_.map_mul, rank_mul_unit (unit.map _)]; exact h.rank
  rw [_root_.map_mul, _root_.map_mul, ← _root_.mul_assoc, ← _root_.sub_mul]; exact (OpField.rank_mul_le_left ..).trans h.near

theorem eventually_ratio (big : X.IsBig H) (cp : Cvx p) (eff : ∃ δ > (0 : ℝ), δ • H.1 ≤ p.1) (z : 0 < θ) (large : ∃ c > (0 : ℝ), c • X.first ≤ H.1) :
    ∀ᶠ f in Y.nearby u, ∃ σ q, Covers.IsRatio p θ u (θ • p) f σ q := by
  obtain ⟨⟨δ, δ0, l⟩, c, c0, k⟩ := And.intro eff large
  obtain ⟨ε, pos, x, y⟩ : ∃ ε > 0, ε ≤ θ ∧ ε ≤ θ * (δ * c) := ⟨_, by positivity, inf_le_left, inf_le_right⟩
  have le : ε • X.first ≤ θ • p.1 := by grw [← l, ← k, smul_smul, smul_smul, _root_.mul_assoc]; exact smul_le_smul_of_nonneg_right y X.isBig_first.nonneg
  exact (Y.hasBasis_nearby _).eventually_iff.2 ⟨ε, pos, fun f ⟨σ, m, q, n, r, s⟩ =>
    ⟨σ, q, cp.smul z.le, show Cvx _ from Cvx.zero.congr, Y.sec_le le m, Y.sec_le (add_le_add le_rfl le) n, by linarith, s.trans x⟩⟩

variable [Fact (X.IsBig H)] {𝕋 : EvenSiteBaseChange Y} {pos : 0 < r} {A : Space H 𝕋} {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {Z : Rel M A.R} {ρ : A.Roof pos}
  {I : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)} {V : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj b)} {f : X.F}

omit [Fact (X.IsBig H)] in
theorem spread_fixed : Weak.spread (extend 𝕋) (fixed Y f) = fixed 𝕋.base.flat f := funext fun _ => (UltraPower.map_mk ..).trans (congrArg (UltraPower.diag late) (extend_eq f))

theorem rows_fixed (e : ev f = f) (m : fixed Y f ∈ Y.all.sec ↑(b - a)) : A.rows.act a b (fixed _ f) = (A.R.act a b (fixed Y f)).map (mixed 𝕋) := by
  rw [← spread_fixed, act_spread A m, map_mixed, ← wide_seq A fun _ => m]
  refine congrArg (A.wide.act a b) (.trans (congrArg ev (?_ : _ = ground Y.flat f)) ((map_move TestsBoundedBy.even (ground Y.flat) 
    (fun g => _root_.map_smul ((UltraPower.diag late).comp ((UltraPower.diag late).comp Y.flat.change.hom)) g) f).symm.trans (congrArg _ e)))
  exact congrArg Y.flat.fn (funext fun _ => UltraPower.map_mk ..)

theorem rk_lifts (fits : ρ.Fits t η b) (W : Submodule _ (Free.rows 𝕋.base pos ↑(b + t))) : Rk ⊤ (W ⊔ lifts t Z ρ V) ≤
    Rk (Mx.img (A.rows.act b b 1)) (fwd (ρ.row b) (W.map (Submodule.subtype _)) ⊔ raised (mixed 𝕋) (fwd (Z.row b) V)) := by
  refine le_trans (Link.gauge_le Rk (Submodule.subtype _) fun x _ => ?_) (rk_fwd (Z := (ρ.row b).comap (LinearEquiv.prodComm ..).1))
  obtain ⟨w, -, k⟩ := mem_relationPreimage_iff.1 (fits.total x.2)
  refine ⟨mem_fwd.2 ⟨w, ⟨w, ρ.one k⟩, k⟩, fun m => ?_⟩
  obtain ⟨_, m, k⟩ := mem_fwd.1 m
  obtain ⟨u, i, v, j, rfl⟩ := Submodule.mem_sup.1 m
  obtain ⟨_, ⟨y, n, rfl⟩, l⟩ := mem_fwd.1 i
  exact Submodule.mem_sup.2 ⟨y, n, x - y, ⟨(x - y).2, mem_relationPreimage_iff.2 ⟨v, j, by simpa using (ρ.row b).sub_mem k l⟩⟩, add_sub_cancel ..⟩

theorem raised_top (map : Z.IsMap) (g : ample H a) : raised (mixed 𝕋) (fwd (Z.row a) ⊤) = Mx.img (A.rows.act a a 1) := by
  have all : Rk.closure (fwd (Z.row a) ⊤) = A.whole a := le_antisymm (saturated_iff_fg.2 (Mx.fg_img _) (by rw [Rk.closure_left]; exact Rk.eq_zero (Rel.le_whole (Z := Z) (S := ⊤))))
    (Rk.le_closure_iff.2 (map g).1)
  rw [raised_mixed ⟨_, A.toAction.odd_one (A.R.one a), all.symm⟩, raised, all, Space.grow_whole]

theorem length_lifts {V} (map : Z.IsMap) (g : ample H a) (fits : ρ.Fits t η a) (onto : I ≤ bwd (Z.row a) ⊤) :
    Rk ⊤ (lifts (a := a) t Z ρ V) ≤ Rk ⊤ V ∧ Rk I V ≤ .ofReal η + Rk ⊤ (lifts (a := a) t Z ρ V) := by
  refine ⟨(Rk.anti_right (bot_sup_eq _).le).trans ((rk_lifts fits ⊥).trans ((Rk.anti_right le_sup_right).trans (by rw [← raised_top map g, rk_raised]; exact rk_fwd))), ?_⟩
  have : Rk I V ≤ Rk (fwd (Z.row a) ⊤) (fwd (Z.row a) V) := by
    refine (Rk.triangle _ (V ⊔ bwd (Z.row a) ⊥) _).trans (add_le_of_le_of_nonpos ?_ ((Rk.sup_le_add ..).trans (add_nonpos (Rk.self _).le ((Rk.anti_right bot_le).trans (map g).2.le))))
    exact le_trans (Rk.mono (fun v m => let ⟨w, _, r⟩ := mem_relationPreimage_iff.1 (onto m); mem_fwd.2 ⟨w, mem_fwd.2 ⟨v, Submodule.mem_top, r⟩, r⟩) fun v m => let ⟨w, m, r⟩ := mem_fwd.1 m; mem_of_fwd (by exact r) m)
      (rk_fwd (Z := (Z.row a).comap (LinearEquiv.prodComm ..).1))
  rw [← rk_raised (mixed 𝕋), raised_top map g] at this
  refine this.trans ((Rk.triangle ..).trans (add_le_add ((Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal fits.onto)) ?_))
  refine le_trans (Rk.mono (fwd_mono (Submodule.map_subtype_top _).ge) fun w m => ?_) (rk_fwd.trans (Rk.map_le (Free.rows 𝕋.base pos ↑(a + t)).subtype ..))
  obtain ⟨_, ⟨x, n, rfl⟩, k⟩ := mem_fwd.1 m
  obtain ⟨v, j, l⟩ := mem_relationPreimage_iff.1 n.2
  rwa [sub_eq_zero.1 (fits.single.le (mem_fwd.2 ⟨_, sub_self x.1, (ρ.row a).sub_mem k l⟩) : w - v = 0)]

theorem coker_lifts (map : Z.IsMap) (ga : ample H a) (gb : ample H b) (low : ρ.Fits t η a) (fits : ρ.Fits t η b) (onto : I ≤ bwd (Z.row a) ⊤) (e : ev f = f) (m : fixed Y f ∈ Y.all.sec ↑(b - a)) :
    Rk ⊤ ((Summit.Model.Over.mul (Free.module 𝕋.base pos H) (a + t) (b + t) (fixed _ f)).hom.range ⊔ lifts t Z ρ V) ≤
      Rk ⊤ (I.map (M.act a b (Y.all.of (b - a) (fixed Y f))).hom ⊔ V) + .ofReal η := by
  have new := spread_fixed (𝕋 := 𝕋) ▸ Weak.spread_mem (extend 𝕋) extend_eq m
  refine (rk_lifts fits _).trans ((Rk.triangle _ ((Mx.img (A.rows.act a a 1)).map (Mx.lin (A.rows.act a b (fixed _ f))) ⊔ raised (mixed 𝕋) (fwd (Z.row b) V)) _).trans (add_le_add ?_ ?_))
  · rw [← Mx.img_mul, A.rows.mul_one new, rows_fixed e m, ← grow_img, ← (gc_grow _).l_sup, ← raised_top map gb]
    refine le_trans (Rk.anti_right ((gc_grow _).monotone_l (saturated_iff_fg.2 ((Mx.fg_img _).sup fg_closure) ?_))) ((rk_raised (mixed 𝕋)).trans_le (rk_fwd (Z := Z.row b)))
    rw [Rk.closure_left]
    refine Rk.eq_zero fun w k => ?_
    obtain ⟨_, k, r⟩ := mem_fwd.1 k
    obtain ⟨_, ⟨x, i, rfl⟩, y, j, rfl⟩ := Submodule.mem_sup.1 k
    obtain ⟨u, -, l⟩ := mem_relationPreimage_iff.1 (onto i)
    exact Submodule.mem_sup.2 ⟨_, ⟨u, rfl⟩, _, Rk.le_closure _ (mem_fwd.2 ⟨y, j, by simpa using (Z.row b).sub_mem r (Z.mem ga gb m l)⟩),
      add_sub_cancel (A.R.act a b (fixed Y f) *ᵥ u) w⟩
  refine (Rk.sup_sup ..).trans (add_le_of_le_of_nonpos (le_trans (Rk.anti_right ?_) ((Rk.map_le ..).trans ((Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal low.onto)))) (Rk.self _).le)
  rintro _ ⟨w, k, rfl⟩
  obtain ⟨x, i, r⟩ := mem_fwd.1 k
  exact mem_fwd.2 ⟨_, ⟨_, ⟨⟨x, i⟩, rfl⟩, Free.mul_module (by rwa [add_sub_add_right_eq_sub]) _⟩, ρ.mem gb new r⟩

end FormsAsCovers.Summit.Robustness.Compare
