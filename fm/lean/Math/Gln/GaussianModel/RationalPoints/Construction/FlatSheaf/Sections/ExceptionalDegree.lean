import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.RiemannRoch
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.PieceSections
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Points
import Gln.GaussianModel.RationalPoints.Construction.Peeling.GridPoints

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Finset Function
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] {a δ K : ℝ} {V : Vars c} {X Y T : L.Sub ι} {s : Finset ℕ}

theorem h0_sup_le {v} (q : V.IsFiniteDegreeSubquotient v Y T) (x : V.Fin v X) (l : X ≤ T) (k : -a ≤ K) : V.h0 v Y (Y ⊔ X) a ≤ (a + K) * exc X Y + V.h0 v Y T (-K) := by
  have f := Class.sup _ q.left x
  have h := h0_sub_le_add (evaluated ⟨q.left, f, le_sup_left, (sup_le q.le l).trans q.le_ambient_pow⟩) (evaluated ⟨f, q.right, sup_le q.le l, q.le_ambient_pow⟩)
    (w := a + V.ν (V.lift v)) (a := -(-K + V.ν (V.lift v))) (by linarith)
  rw [neg_neg, PartialRankEmbedding.rk_eq _ f.2.1, PartialRankEmbedding.rk_eq _ q.left.2.1] at h
  rw [exc, sup_comm X, Vars.h0, Vars.h0]; linarith

theorem h1_inf_le {v} (x : V.Fin v X) (y : V.Fin v Y) (l : X ≤ V.amb.pow ι) (k : a ≤ K) : V.h1 v (X ⊓ Y) X a ≤ (K - a) * exc X Y + V.h1 v ⊥ X K := by
  have f := Class.inf _ x y
  have q := evaluated ⟨f, x, inf_le_left, l⟩
  have d := h0_sub_h1 (V.ev (V.lift v) (X ⊓ Y)) (V.ev (V.lift v) X)
  rw [PartialRankEmbedding.rk_eq _ f.2.1, PartialRankEmbedding.rk_eq _ x.2.1] at d
  rw [excess_eq_rank_sub_rank_inf₂, Vars.h1, Vars.h1]
  linarith [h1_quot_le (evaluated ⟨Class.bot _, f, bot_le, inf_le_left.trans l⟩) q (K + V.ν (V.lift v)), d (a + V.ν (V.lift v)), d (K + V.ν (V.lift v)),
    h0_mono q (add_le_add k (le_refl (V.ν (V.lift v))))]

theorem tendsto_h0_neg {v} (q : V.IsFiniteDegreeSubquotient v X Y) : Tendsto (fun K => V.h0 v X Y (-K)) atTop (𝓝 0) :=
  (tendsto_h0 (evaluated q)).comp (tendsto_atBot_add_const_right _ _ tendsto_neg_atTop_atBot)

variable [c.spectrum.Growth]

namespace Spot
variable (σ : Spot c U) (ι)

theorem subquotient_top_ambient (v) : σ.P.vars.IsFiniteDegreeSubquotient (σ.P.probe v) σ.P.top (σ.P.vars.amb.pow ι) := ⟨σ.P.fin_top.fin v, Class.pow _ Vars.finite_ambient, σ.P.top_le_ambient_pow, le_rfl⟩

theorem h0_outer (r : s.card * σ.grid.ε < σ.w) (v t) (l : a ≤ 0) : σ.vars.h0 (update (σ.P.probe v) σ.F t) (σ.Φ s σ.P.top) (σ.vars.amb.pow ι) a ≤
    s.card * σ.grid.ε / σ.F.width * (σ.P.vars.h0 (σ.P.probe v) (σ.P.bot : L.Sub ι) σ.P.top a + σ.P.vars.h0 (σ.P.probe v) σ.P.top (σ.P.vars.amb.pow ι) a) := by
  have b := σ.has_bot (ι := ι)
  have h := σ.has_top (ι := ι)
  have q := σ.P.isSubbundlePair_bot_top ι v
  have o := σ.subquotient_top_ambient ι v
  have k := (splits_onGrid (n := σ.new) σ.good (h.off_val ·) (fun _ => on_compl_sites_ambient_pow σ.new) σ.lt_w r
    (fun k => ⟨h.fin_val k (σ.P.subq v).left q.right, Class.pow _ Vars.finite_ambient, h.val_le k, le_rfl⟩) t).h0_eq a
  rw [onGrid, ← values_eq fun _ => h, onGrid, inf_eq_left.2 (Finset.le_inf fun _ _ => le_sup_of_le_right ((newVars_ambient_pow σ.new).trans_le inf_le_left))] at k
  rw [k, mul_div_assoc, mul_comm (s.card : ℝ), mul_assoc, ← nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ fun k _ => ?_) (div_pos σ.good.pos σ.F.width_pos).le
  have e := (σ.fits_list k).agree (ι := ι) σ.good.general (σ.P.probe v)
  have z := Peel.h0_translate_ambient_nonpos (ι := ι) (σ.fits_list k) σ.good.general (σ.P.probe v)
  rw [σ.wide_list] at e z
  rw [← PHom.map_pow _ (Vars.moving_of_subsheaf (Vars.subsheaf_ambient _))] at z
  have u : σ.wide.IsFiniteDegreeSubquotient (σ.P.probe v) (σ.tr k σ.P.top) (σ.tr k (σ.P.vars.amb.pow ι)) := ⟨h.fin_tr k q.right, z.1.left, PHom.mono _ h.moves o.right.2.1 o.le, z.1.le⟩
  have p := splits_quot (σ.coef_residue k) ⟨b.fin_tr k q.left, h.fin_tr k q.right, h.le_tr k, h.tr_le k⟩ σ.subset (on_residue σ.pole_off k) (b.on_tr k) (h.on_tr k)
  have k₁ : σ.wide.h0 (σ.P.probe v) (σ.val k σ.P.top) (σ.wide.amb.pow ι) a ≤ σ.wide.h0 _ _ _ a + (σ.wide.h0 _ _ _ a + σ.wide.h0 _ _ _ 0) :=
    (h0_subadd (evaluated p.subq) (evaluated ⟨u.left, z.1.right, u.le.trans z.1.le, le_rfl⟩) _).trans <| add_le_add le_rfl <|
      (h0_subadd (evaluated u) (evaluated z.1) _).trans (add_le_add le_rfl (h0_mono (evaluated z.1) (add_le_add l le_rfl)))
  rw [p.h0_eq, sum_singleton, σ.rk_residue, e.h0 ⟨b.sh, b.le_ambient_pow⟩ ⟨h.sh, h.le_ambient_pow⟩ q, e.h0 ⟨h.sh, h.le_ambient_pow⟩ ⟨o.right.1, le_rfl⟩ o] at k₁
  linarith [z.2, show 0 ≤ σ.P.vars.h0 _ _ _ a from h0_nonneg (evaluated q) _]

def key : Piece c U × U × Axis c × Pole c × ℝ := (σ.P, σ.x, σ.F, σ.pole, σ.w)

variable {σ ι} in
theorem Has.excess_sections_Phi_le (h : σ.Has X) (e : ∀ k, exc (σ.F.Γ (σ.movingSubsheaf X)) ((σ.grid.J k σ.F).pow ι ⊔ σ.val k X) ≤ δ * σ.grid.ε) (s) :
    exc (σ.sec X) (σ.Φ s X) ≤ s.card * σ.grid.ε * δ := by
  rw [Φ, values_eq fun _ => h]
  refine (excess_mono₃ (le_inf h.sec_le (Finset.le_inf fun _ _ => inf_le_left)) le_rfl).trans ((excess_finsetInf_le₅ ..).trans ((sum_le_card_nsmul _ _ _ fun k _ => e k).trans ?_))
  rw [nsmul_eq_mul]; linarith

theorem eventually_close (data) (v t a) (A : ℝ) (p : 0 < δ) : ∀ᶠ g in Grid.thin c, ∀ σ : Spot c U, σ.key = data → σ.grid = g → σ.P.Moderate →
    ∀ s : Finset ℕ, s.card * σ.grid.ε ≤ A → s.card * σ.grid.ε < σ.w →
      σ.vars.h0 (update (σ.P.probe v) σ.F t) (σ.Φ s (σ.P.top : L.Sub ι)) (σ.Φ s σ.P.top ⊔ σ.sec σ.P.top) a ≤ δ ∧
      σ.vars.h1 (update (σ.P.probe v) σ.F t) (σ.sec σ.P.bot ⊓ σ.Φ s (σ.P.bot : L.Sub ι)) (σ.sec σ.P.bot) a ≤ δ := by
  by_cases n : ∃ τ : Spot c U, τ.key = data ∧ τ.P.Moderate
  swap; exact .of_forall fun _ σ e _ m => (n ⟨σ, e, m⟩).elim
  obtain ⟨τ, rfl, m⟩ := n
  have q := τ.subquotient_sections_bot_top ι v t m
  have t₀ := (((tendsto_h0_neg (τ.P.isSubbundlePair_bot_top ι v)).add (tendsto_h0_neg (τ.subquotient_top_ambient ι v))).const_mul (A / τ.F.width)).eventually_le_const (u := δ / 2) (by simpa)
  have t₁ : Tendsto (fun K => τ.vars.h1 (update (τ.P.probe v) τ.F t) ⊥ (τ.sec (τ.P.bot : L.Sub ι)) K) atTop (𝓝 0) :=
    (tendsto_h1 (evaluated ⟨Class.bot _, q.left, bot_le, q.le.trans q.le_ambient_pow⟩)).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  obtain ⟨K, k₀, k₁, l₀, l₁⟩ := (t₀.and ((t₁.eventually_le_const (half_pos p)).and ((eventually_ge_atTop (-a)).and (eventually_ge_atTop a)))).exists
  obtain ⟨η, η₀, small⟩ := exists_pos_mul_lt (half_pos p) (2 * K * A)
  have b := τ.has_bot (ι := ι)
  have h := τ.has_top (ι := ι)
  filter_upwards [b.val_movingSubsheaf_eq_translate, h.val_movingSubsheaf_eq_translate, Grid.exc_sections_grid_le b.off_movingSubsheaf η₀, Grid.exc_sections_grid_le h.off_movingSubsheaf η₀] with g v₀ v₁ e₀ e₁ σ key grid m s l r
  simp only [v₀, v₁] at e₀ e₁
  have q := σ.subquotient_sections_bot_top ι v t m
  have f {X : L.Sub ι} (h : σ.Has X) (k : σ.P.Fin X) := fin_values (s := s) (fun _ => h) (fun _ => k.fin v) t
  have x₀ := fun e => ((σ.has_bot (ι := ι)).excess_sections_Phi_le e s).trans (mul_le_mul_of_nonneg_right l η₀.le)
  have x₁ := fun e => ((σ.has_top (ι := ι)).excess_sections_Phi_le e s).trans (mul_le_mul_of_nonneg_right l η₀.le)
  have y := (σ.h0_outer ι r v t (by linarith : -K ≤ 0)).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right l σ.F.width_pos.le)
    (add_nonneg (h0_nonneg (evaluated (σ.P.isSubbundlePair_bot_top ι v)) _) (h0_nonneg (evaluated (σ.subquotient_top_ambient ι v)) _)))
  have z {u e : ℝ} (l : u ≤ 2 * K) (n : 0 ≤ e) (k : e ≤ A * η) : u * e ≤ δ / 2 := by linarith [mul_le_mul l k n (by linarith)]
  rw [← add_halves δ]
  refine ⟨(h0_sup_le ⟨f σ.has_top σ.P.fin_top, Class.pow _ Vars.finite_ambient, values_le_ambient_pow, le_rfl⟩ q.right q.le_ambient_pow l₀).trans
    (add_le_add (z (by linarith) (exc_nonneg ..) (x₁ ?_)) (y.trans ?_)), (h1_inf_le q.left (f σ.has_bot σ.P.fin_bot) (q.le.trans q.le_ambient_pow) l₁).trans
    (add_le_add (z (by linarith) (exc_nonneg ..) (x₀ ?_)) ?_)⟩
  all_goals clear q f x₀ x₁ y m l r; subst grid; cases σ; cases key
  exacts [e₁, k₀, e₀, k₁]

end Spot
end GaussianFoundations.Points.Construction.Flat
