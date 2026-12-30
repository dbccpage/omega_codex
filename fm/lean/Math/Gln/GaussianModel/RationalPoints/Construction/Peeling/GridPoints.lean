import Gln.GaussianModel.RationalPoints.Construction.Peeling.NeutralFactorDescent

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {α : Type} [Lattice α] [OrderBot α] [RankLattice α]
  [c.Spectral] [c.spectrum.Growth] {𝔣 : Fibres ι c α} {s : Finset (Axis c)} {V W : Vars c} {S : Set Site} {p : Spectator c} {T X Y Y' : α} {t h h' K M ε ε' : ℝ}
  {F : Axis c} {y : c.Point} {x : Axis c → Z → ℝ} {g : Grid c}
open Peel.Fibres Rules

structure Deg.Near (D : Deg α) (Y Y' : α) (s h K : ℝ) : Prop where
  left : D.C Y
  right : D.C Y'
  big : |s| ≤ K
  le (X : α) : D.C X → D.d X - D.d Y + s * (rk X - rk Y) ≤ h + K * (exc Y X + exc X Y')

theorem Point.near {D Q : Deg α} {φ} (p : Point D Q ε φ) (n : D.Near Y Y' t h K) (m : Q.C T) (l : φ ⊥ ≤ T) :
    Q.d T - Q.d (φ Y) + t * (rk T - rk (φ Y)) ≤ ε * h + K * (exc (φ Y) T + exc T (φ Y')) := by
  simpa using p.window (w := []) (by simp) n.left n.right n.big (by simpa using n.le) m l

theorem Point.comp {D D' Q : Deg α} {φ ψ} (p : Point D D' 1 φ) (q : Point D' Q ε ψ) (z : φ ⊥ = ⊥) : Point D Q ε fun Y => ψ (φ Y) where
  pos := q.pos
  mem y := q.mem (p.mem y)
  map_inf y y' := by rw [p.map_inf y y', q.map_inf (p.mem y) (p.mem y')]
  rk_eq y := by simp [q.rk_eq (p.mem y), p.rk_eq y, z, rk_bot]
  d_eq y := by simp [q.d_eq (p.mem y), p.d_eq y, z, Deg.d_bot]
  descent {w s M T} n i k t l := by
    simpa [z, Weights.sum, Function.comp_def] using q.descent (w := w.map (Prod.map id φ)) (M := M) n (List.forall_mem_map.2 fun _ m => p.mem (i _ m))
      (fun S m => by simpa [z, Weights.sum, Function.comp_def, rk_bot, Deg.d_bot] using p.descent n i k m) t (z ▸ l)

theorem excess_inf_add_excess_sup_le (X Y B : α) : exc (X ⊓ B) (Y ⊓ B) + exc (X ⊔ B) (Y ⊔ B) ≤ exc X Y := by
  simp only [exc, ← sup_sup_distrib_right]
  linarith [rk_sup_add_inf Y B, rk_sup_add_inf (X ⊔ Y) B, rk_mono (show X ⊓ B ⊔ Y ⊓ B ≤ (X ⊔ Y) ⊓ B by order)]

theorem h0_translate_ambient_nonpos (f : V.Fits x) (g : y.General) (v) :
    f.wide.IsFiniteDegreeSubquotient v ((V.tr y x V.amb).pow ι) (f.wide.amb.pow ι) ∧ f.wide.h0 v ((V.tr y x V.amb).pow ι) (f.wide.amb.pow ι) 0 ≤ 0 := by
  have a := ((f.agree (ι := Unit) g v).fin ⟨V.subsheaf_ambient, by simp⟩).2 Vars.finite_ambient
  have q : f.wide.IsFiniteDegreeSubquotient v ((V.tr y x V.amb).pow ι) (f.wide.amb.pow ι) := ⟨Class.pow _ a, Class.pow _ Vars.finite_ambient, by grw [f.translate_ambient_le_wide g], le_rfl⟩
  have d := f.wide.lifts v
  generalize f.wide.lift v = D at d
  refine ⟨q, ?_⟩
  let hi (F : Axis c) := F.K (D F) ⊓ F.T (f.wide.w F + mass (D F))
  let lo (F : Axis c) := F.value y (x F) ⊓ hi F
  have e : f.wide.ev D (V.tr y x V.amb) = V.axes.inf lo := by
    rw [Vars.amb, (V.tr y x).map_finsetInf fun _ m => V.moving_of_subsheaf (V.sh_T m), (f.wide.ev D).map_finsetInf fun _ m => Vars.moving_of_subsheaf (f.sh_tr g (V.sh_T m))]
    exact Finset.inf_congr rfl fun F m => by rw [f.tr_T g m, ← f.wide_w m, d.fits.ev_value g m (f.smooth m)]
  have H (s) (l : s ⊆ V.axes) : IsSubbundlePair (s.inf lo) (s.inf hi) ∧ SlopesLe 0 ⊥ (s.inf hi) (-∑ F ∈ s, comass (D F)) ∧
      SlopesLe 0 (s.inf lo) (s.inf hi) (-∑ F ∈ s, comass (D F)) := by
    induction s using Finset.induction with
    | empty => simpa using ⟨isSubbundlePair_top (Class.top _), slopesLe_bot _, slopesLe_neutral (Class.top _) _⟩
    | insert F s n h =>
      obtain ⟨m, l⟩ := Finset.insert_subset_iff.1 l
      obtain ⟨q, a, b⟩ := h l
      obtain ⟨r, e⟩ := h0_value F g (f.smooth m) (d.fits.smooth m) (by linarith [f.wide_w m, V.pos m]) (d.lt m)
      have a' : SlopesLe 0 ⊥ (hi F) (-comass (D F)) := slopesLe_zero.2 fun X b _ l => by
        simpa [rk_bot] using F.comass_mul_le (d.fits.smooth m).isOpen b (by simpa using l.trans inf_le_left)
      have b' := (slopesLe_iff (a := -comass (D F)) r).2 (le_of_eq (by simpa [F.width_pos.ne'] using e 0))
      have o (G) (k : G ∈ s) := V.disjoint m (l k) (ne_of_mem_of_not_mem k n).symm
      have : On F.sitesᶜ (s.inf lo) := Class.finsetInf _ fun G k => by have := o G k; simp only [lo, hi]; in_class
      have : On F.sitesᶜ (s.inf hi) := Class.finsetInf _ fun G k => by have := o G k; simp only [hi]; in_class
      have A := adds_inf r (isSubbundlePair_bot q.right) (On.indep_compl (S := F.sites) (by in_class) (by in_class))
      have B := adds_inf (isSubbundlePair_bot r.left) q (On.indep_compl (S := F.sites) (by in_class) (by in_class))
      simp only [inf_bot_eq, bot_inf_eq, sup_bot_eq, bot_sup_eq] at A B
      simp only [Finset.inf_insert, Finset.sum_insert n, neg_add]
      exact ⟨B.isSubbundlePair_tensor.trans A.isSubbundlePair_tensor, (adds_sub_sub r.right q.right (On.indep_compl (by in_class) this)).le a' a,
        (B.le (a'.sub r.le) b).trans (A.le b' a) B.isSubbundlePair_tensor A.isSubbundlePair_tensor⟩
  obtain ⟨r, -, b⟩ := H _ le_rfl
  rw [d.h0_eq q, (f.wide.ev D).map_pow (Vars.moving_of_subsheaf (Vars.sh_of_fin a)), (f.wide.ev D).map_pow (Vars.moving_of_subsheaf f.wide.subsheaf_ambient), e, d.fits.eval_ambient]
  exact (((alike_pow ι r).le b).h0_eq (alike_pow ι r).target (by simp [Vars.ν])).le

namespace Spectator

@[simps] def ofConst {A B : L.Sub Unit} (n : S.Countable) (l : A < B) (a : c.C A) (b : c.C B) (o : On S A) (o' : On S B) : Spectator c :=
  have e : (∅ : Vars c).sites = ∅ := Set.eq_empty_of_subset_empty (Set.iUnion₂_subset fun _ m => (Finset.notMem_empty _ m).elim)
  ⟨∅, S, A, B, n, by simp [e], l, o, o', Vars.sh_of_coef ⟨a, by simp [e]⟩, Vars.sh_of_coef ⟨b, by simp [e]⟩, le_top⟩

theorem flat_of_empty (e : p.vars.axes = ∅) : p.Flat := fun φ => by
  have C {A : L.Sub Unit} (h : p.vars.SubsheafClass A) : p.vars.Coef A := ⟨Vars.const_of_sh h, by simp [Vars.sites, e]⟩
  have a := c.C.neutral (Vars.const_of_sh p.sh_lo); have b := c.C.neutral (Vars.const_of_sh p.sh_hi)
  refine ⟨⟨Vars.fin_of_coef (C p.sh_lo), Vars.fin_of_coef (C p.sh_hi), p.lt.le, by simpa using p.le_ambient_pow⟩, ?_⟩
  simp [Vars.h0, Vars.deg, Vars.ν, e, Vars.ev_rat (Vars.rat_of_coef (C p.sh_lo)), Vars.ev_rat (Vars.rat_of_coef (C p.sh_hi)), h0_neutral a b p.lt.le, a.2, b.2]

theorem union_of_empty (e : p.vars.axes = ∅) (l : V.sites ⊆ p.sitesᶜ) : V.IsUnion p.vars V p.sitesᶜ :=
  ⟨le_rfl, fun _ m => by simp [e] at m, by simp [e], l, by simpa using p.sub⟩

variable {w : ℝ} (n : V.New F w) (good : g.Good) (l : g.ε < w) (k : ℕ)
include n good l

theorem rk_point : rk (F.T w) - rk (g.J k F ⊓ F.T w) = g.ε / F.width := by
  have h := (F.ideal_value good.general.fine (good.smooth_point k).profile).rk_eq (A := (⊤ : L.Sub Unit)) (Class.top _) .zero n.lt.le
  have e := F.rk_T n.lt.le
  simp [l.le, n.pos.le] at h e
  rw [eq_div_iff F.width_pos.ne', Grid.J]; linarith

@[simps] def point : Spectator c :=
  have m : (∅ : Vars c).New F w := ⟨Set.disjoint_iUnion₂_left.2 fun _ m => (Finset.notMem_empty _ m).elim, Finset.notMem_empty _, n.pos, n.lt⟩
  ⟨m.vars, F.sites, g.J k F ⊓ F.T w, F.T w, F.countable, Set.iUnion₂_subset fun G h => Finset.mem_singleton.1 h ▸ le_rfl,
    inf_le_right.lt_of_ne fun e => (div_pos good.pos F.width_pos).ne (by rw [← rk_point n good l k, e, sub_self]), by unfold Grid.J; in_class, by in_class,
    by simpa [Grid.J] using m.vars.sh_value good.general (F := F) (by simp) (good.smooth_point k).profile,
    by simpa using m.vars.sh_T (F := F) (by simp), m.newVars_ambient ▸ le_inf le_rfl le_top⟩

theorem union_point : V.IsUnion (point n good l k).vars n.vars F.sitesᶜ :=
  ⟨n.le, fun G m => by cases Finset.mem_singleton.1 m; simp, (Finset.union_singleton ..).symm, n.disjoint.subset_compl_right,
    (compl_compl F.sites).symm ▸ (point n good l k).sub⟩

theorem flat_point : (point n good l k).Flat := fun φ => by
  set p := point n good l k
  have d := p.vars.lifts fun _ => φ
  generalize p.vars.lift _ = D at d
  have m : F ∈ p.vars.axes := by simp [p]
  have W : p.vars.w F = w := by simp [p]
  obtain ⟨r, e⟩ := h0_value F good.general (good.smooth_point k) (d.fits.smooth m) (by simpa [W]) (d.lt m)
  rw [← d.fits.ev_value good.general m (good.smooth_point k), ← d.fits.ev_T m, W] at r e
  have le : p.hi ≤ p.vars.amb.pow Unit := by simpa using p.le_ambient_pow
  have q : p.vars.IsFiniteDegreeSubquotient (fun _ => φ) p.lo p.hi := ⟨(d.fin_iff p.sh_lo (p.lt.le.trans le)).2 r.left, (d.fin_iff p.sh_hi le).2 r.right, p.lt.le, le⟩
  have H (a) : p.vars.h0 (fun _ => φ) p.lo p.hi a = (rk p.hi - rk p.lo) * max a 0 := by
    rw [d.h0_eq q, show rk p.hi - rk p.lo = _ from rk_point n good l k, div_mul_eq_mul_div, ← g.mass_point k, ← e, mul_div_cancel_left₀ _ F.width_pos.ne',
      show p.vars.ν D = _ from Finset.sum_singleton _ F]; rfl
  refine ⟨q, by simp [H], (sub_eq_zero.1 (tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    ((tendsto_h1 (d.isFiniteDegreeSubquotient_eval q)).comp (tendsto_atTop_add_const_right _ (p.vars.ν D) tendsto_id)) ((eventually_ge_atTop 0).mono fun a z => ?_))).symm⟩
  have := p.vars.h0_sub_h1 (x := fun _ => φ) p.sh_lo p.sh_hi a
  rw [H, max_eq_left z, d.h1_eq q] at this; dsimp only [Function.comp, id]; linarith

end Spectator

namespace Fibres

theorem tr_bot : 𝔣.tr V y x ⊥ = ⊥ := (𝔣.is_bot.tr (.of_forall fun _ => Class.bot _) y x).eq 𝔣.is_bot (by simp)

theorem rk_tr (h : 𝔣.IsAmbientSubsheaf V X) : rk (𝔣.tr V y x X) = rk X := 𝔣.general <| by
  filter_upwards [(is_tr h y x).rk, (𝔣.is X).rk, h] with _ a b h; rw [a, b, PartialRankEmbedding.rk_eq _ (V.moving_of_subsheaf h.1)]

theorem tr_inf (h : 𝔣.IsAmbientSubsheaf V X) (k : 𝔣.IsAmbientSubsheaf V Y) : 𝔣.tr V y x (X ⊓ Y) = 𝔣.tr V y x X ⊓ 𝔣.tr V y x Y :=
  (((𝔣.is X).inf (𝔣.is Y)).tr ((h.and k).mono fun _ h => Class.inf _ h.1.1 h.2.1) y x).eq ((is_tr h y x).inf (is_tr k y x))
    ((h.and k).mono fun _ h => (V.tr y x).map_inf (V.moving_of_subsheaf h.1.1) (V.moving_of_subsheaf h.2.1))

theorem le_of_tr (h : 𝔣.IsAmbientSubsheaf V X) (k : 𝔣.IsAmbientSubsheaf V Y) (l : 𝔣.tr V y x X ≤ 𝔣.tr V y x Y) : X ≤ Y := (𝔣.is X).le (𝔣.is Y) <| by
  filter_upwards [(is_tr h y x).of_le (is_tr k y x) l, h, k] with _ l h k using ((V.tr y x).le_iff (V.moving_of_subsheaf h.1) (V.moving_of_subsheaf k.1)).1 l

theorem tr_le_const (h : 𝔣.IsAmbientSubsheaf V X) : 𝔣.tr V y x X ≤ 𝔣.const ((V.tr y x V.amb).pow ι) := (is_tr h y x).le (𝔣.is_const _) <| h.mono fun _ h =>
  ((V.tr y x).mono (V.moving_of_subsheaf h.1) (Class.pow _ (V.moving_of_subsheaf V.subsheaf_ambient)) h.2).trans ((V.tr y x).map_pow (V.moving_of_subsheaf V.subsheaf_ambient)).le

theorem exists_tr_eq (f : V.Fits x) (g : y.General) (h : 𝔣.IsAmbientSubsheaf f.wide T) (l : T ≤ 𝔣.const ((V.tr y x V.amb).pow ι)) : ∃ X, 𝔣.IsAmbientSubsheaf V X ∧ 𝔣.tr V y x X = T := by
  obtain ⟨A, a⟩ := ((h.and (le_const.1 l)).mono fun _ h => f.exists_tr_eq g h.1.1 h.2).choice
  obtain ⟨X, e⟩ := 𝔣.exists_back (a.mono fun _ a => ⟨V.moving_of_subsheaf a.1, a.2.2.symm⟩)
  exact ⟨X, HasGeneralFibres.all ⟨e⟩ (a.mono fun _ a => ⟨a.1, a.2.1⟩), (HasGeneralFibres.tr ⟨e⟩ (a.mono fun _ a => a.1) y x).eq (𝔣.is T) (a.mono fun _ a => a.2.2)⟩

variable (𝔣) in
def atPoint (V : Vars c) (F : Axis c) (w : ℝ) (g : Grid c) (k : ℕ) (X : α) : α := X ⊓ 𝔣.const ((F.T w).pow ι) ⊔ 𝔣.const (V.amb.pow ι ⊓ (g.J k F ⊓ F.T w).pow ι)

end Fibres

namespace Direction
variable (R : Direction 𝔣 s)

@[simps!] def within (V : Vars c) (S : Set Site) : Deg α := (R.D V).restrict (𝔣.LiesOnSites₂ S) on_bot on_sup on_inf (isClosed_all (On.closed S ι))

namespace Base
variable [CompleteSpace α] (B : Base 𝔣 s V S [])
include B

theorem wide (f : V.Fits x) : Base 𝔣 s f.wide S [] := ⟨B.axes, B.countable, B.sites, by simp⟩

variable {R} in
theorem bound_of_bound_within_sites {w : Weights α} (i : w.WeightsInClass (R.within V S).C)
    (H : ∀ X, (R.within V S).C X → (R.within V S).d X + t * rk X + w.sum (fun F => rk (X ⊓ F)) ≤ M) (X) (x : (R.D V).C X) :
    (R.D V).d X + t * rk X + w.sum (fun F => rk (X ⊓ F)) ≤ M := by
  obtain ⟨Y, y, k⟩ := ((R.D V).weigh w).exists_greatest 𝔣.rk_le_card t
  obtain ⟨A, n, o⟩ := 𝔣.exists_on Y
  obtain ⟨g, fix, d⟩ := exists_copy B.countable (n.mono Set.sdiff_subset) n Set.disjoint_sdiff_right
  obtain ⟨a, b⟩ := R.copy (Vars.copy_self fun s m => fix s (B.sites m)) (fun _ _ => .inl rfl) y
  have l := (k _ a).2 <| by
    simp only [Deg.weigh, b, rk_copy, i.sum_eq (f := fun F => rk (𝔣.copy g Y ⊓ F)) (g := fun F => rk (Y ⊓ F)) fun F m => by
      rw [← rk_copy (𝔣 := 𝔣) (X := Y ⊓ F) g, copy_inf, copy_fixed m.2 fix], le_rfl]
  have := H Y ⟨y, by
    filter_upwards [o, ((𝔣.is Y).copy g).of_le (𝔣.is Y) l] with _ o l
    exact On.of_copy (On.mono o (by simp)) fix (d.mono_left Set.sdiff_subset) (eq_of_le_of_rk_le l (by simp))⟩
  have := (k X x).1
  simp only [Deg.weigh, within_d] at *; linarith

theorem point_times (f : p.Flat) (d : Disjoint S p.sites) (u : V.IsUnion p.vars W p.sitesᶜ) {Q : Deg α} (e : Q.d = (R.D W).d)
    (C : ∀ T, Q.C T ↔ (R.D W).C T ∧ T ≤ 𝔣.const (V.amb.pow ι ⊓ p.hi.pow ι)) : Point (R.within V S) Q p.ε (𝔣.times p (V.amb.pow ι)) := by
  have a := On.compl B.on_ambient_pow d.symm
  have o {Y} (y : (R.within V S).C Y) := on_mono y.2 d.subset_compl_right
  have l {Y} (y : (R.within V S).C Y) := le_ambient_pow (R.sh y.1)
  have H {Y} (y : (R.within V S).C Y) := R.times B.axes f u a (o y) (R.amb V) y.1 (l y)
  refine ⟨p.pos, fun y => (C _).2 ⟨(H y).1, (times_mono (l y)).trans times_self.le⟩, fun x y => times_inf (o x) (o y) (l x) (l y),
    fun y => by simp [rk_times a (o y) (l y), rk_times a on_bot bot_le, rk_bot], fun y => e ▸ (H y).2, fun {w t M T} _ i k m lo => ?_⟩
  obtain ⟨A, n, o⟩ := 𝔣.exists_on T
  have B' : Base 𝔣 s V (S ∪ A \ p.sites) w := ⟨B.axes, B.countable.union (n.mono Set.sdiff_subset), B.sites.trans Set.subset_union_left,
    i.mono fun _ y => ⟨on_mono y.2 Set.subset_union_left, l y⟩⟩
  have := B'.value_le (B.bound_of_bound_within_sites i k) ⟨f, d.union_left Set.disjoint_sdiff_left, u, ((C T).1 m).1, on_mono o (by grind), lo, ((C T).1 m).2⟩
  simp only [value, size, div_eq_inv_mul, Weights.sum_mul] at this
  rw [← inv_mul_le_iff₀ p.pos, e]; linarith

theorem point_tr (f : V.Fits x) (g : y.General) : Point (R.within V S) (R.within f.wide S) 1 (𝔣.tr V y x) where
  pos := one_pos
  mem h := ⟨(R.tr f g (R.sh h.1)).1.2 h.1, (is_tr (R.sh h.1) y x).all (((R.sh h.1).and h.2).mono fun _ h => f.on_tr g (V.moving_of_subsheaf h.1.1) B.sites h.2)⟩
  map_inf h k := tr_inf (R.sh h.1) (R.sh k.1)
  rk_eq h := by simp [rk_tr (R.sh h.1), tr_bot, rk_bot]
  d_eq h := by simp [(R.tr f g (R.sh h.1)).2 h.1, tr_bot, Deg.d_bot]
  descent {w t M T} n i k m _ := by
    have q := h0_translate_ambient_nonpos (ι := ι) f g
    have C := Deg.inf _ m.1 (R.const (fun v => (q v).1.left) (q 0).1.le)
    obtain ⟨X, sh, e⟩ := exists_tr_eq f g (R.sh C) inf_le_right
    have x := (R.tr f g sh).1.1 (e ▸ C)
    have a := R.inf_const q m.1
    rw [← e, (R.tr f g sh).2 x] at a
    simp only [tr_bot, rk_bot, Deg.d_bot, sub_zero]
    rw [i.sum_eq (g := fun F => rk (X ⊓ F)) fun F h => by
      rw [← rk_tr (R.sh (Deg.inf _ x h.1)), tr_inf sh (R.sh h.1), e, inf_assoc, inf_of_le_right (tr_le_const (R.sh h.1))], within_d]
    linarith [B.bound_of_bound_within_sites i k X x, mul_le_mul_of_nonpos_left ((rk_tr sh).ge.trans (rk_mono (e.le.trans inf_le_left))) n]

theorem point_list (f : V.Fits x) (good : g.Good) (k : ℕ) : Point (R.within V S) (R.within f.wide S) 1 (𝔣.tr V g.y (Grid.list k x)) :=
  f.wide_shift (Grid.offset Z k) ▸ B.point_tr R (f.shift _) good.general

theorem point_at {w} (n : V.New F w) (d : Disjoint S F.sites) (good : g.Good) (l : g.ε < w) (k : ℕ) :
    Point (R.within V S) (R.D n.vars) (g.ε / F.width) (𝔣.atPoint V F w g k) :=
  Spectator.rk_point n good l k ▸ B.point_times R (Spectator.flat_point n good l k) d (Spectator.union_point n good l k) rfl fun T =>
    iff_self_and.2 fun m => by simpa only [n.newVars_ambient, pow_inf, inf_comm, Spectator.point_hi] using le_ambient_pow (R.sh m)

variable {R} in
theorem near_pole {A : L.Sub Unit} (a : c.C A) (o : On Sᶜ A) (r : rk A = 2⁻¹) (l : Y ≤ Y') (n : (R.within V S).Near Y Y' t h K)
    (n' : (R.within V S).Near Y Y t h' K) : (R.D V).Near Y (Y ⊔ Y' ⊓ 𝔣.const (A.pow ι)) t ((h + h') / 2) K := by
  obtain ⟨U, sub, m, o⟩ := On.exists_countable o
  have d := Set.subset_compl_iff_disjoint_left.1 sub
  have P (p : Spectator c) (e : p.vars.axes = ∅) (d : Disjoint S p.sites) := B.point_times R (Spectator.flat_of_empty e) d
    (Spectator.union_of_empty e (B.sites.trans d.subset_compl_right))
    (Q := (R.D V).restrict (· ≤ 𝔣.const (V.amb.pow ι ⊓ p.hi.pow ι)) bot_le sup_le (fun h _ => inf_le_left.trans h) isClosed_Iic) rfl fun _ => .rfl
  let p : Spectator c := .ofConst m (bot_lt_iff_ne_bot.2 fun e => by norm_num [e, rk_bot] at r) (Class.bot _) a (Class.bot _) o
  let q : Spectator c := .ofConst m (lt_top_iff_ne_top.2 fun e => by norm_num [e] at r) a (Class.top _) o (Class.top _)
  let b := 𝔣.const (V.amb.pow ι ⊓ A.pow ι)
  have E {Y} (y : (R.D V).C Y) : 𝔣.times p (V.amb.pow ι) Y = Y ⊓ b ∧ Y ⊓ 𝔣.const (A.pow ι) = Y ⊓ b :=
    ⟨((𝔣.is Y).times ..).eq ((𝔣.is Y).inf (𝔣.is_const _)) ((R.sh y).mono fun _ h => by simp [Spectator.times, p, ← inf_assoc, h.2]),
      ((𝔣.is Y).inf (𝔣.is_const _)).eq ((𝔣.is Y).inf (𝔣.is_const _)) ((R.sh y).mono fun _ h => by simp [← inf_assoc, h.2])⟩
  have E' (Y) : 𝔣.times q (V.amb.pow ι) Y = Y ⊔ b := ((𝔣.is Y).times ..).eq ((𝔣.is Y).sup (𝔣.is_const _)) (by simp [Spectator.times, q])
  have ε : p.ε = 2⁻¹ ∧ q.ε = 2⁻¹ := by norm_num [Spectator.ε, p, q, r, rk_bot]
  have C : (R.D V).C b := by simpa [E'] using ((P q rfl d).mem (Deg.bot _)).1
  rw [(E n.right.1).2]
  refine ⟨n.left.1, Deg.sup _ n.left.1 (Deg.inf _ n.right.1 C), n.big, fun X x => ?_⟩
  have i := (P p rfl d).near n (T := X ⊓ b) ⟨Deg.inf _ x C, inf_le_right⟩ (by simp [(E (Deg.bot _)).1])
  have j := (P q rfl d).near n' (T := X ⊔ b) ⟨Deg.sup _ x C, by simpa [q] using le_ambient_pow (R.sh (Deg.sup _ x C))⟩ (by simp [E'])
  have i' := (P p rfl d).d_eq n.left; have j' := (P q rfl d).d_eq n.left
  simp only [(E n.left.1).1, (E n.right.1).1, (E (Deg.bot _)).1, E', ε, bot_inf_eq, bot_sup_eq, within_d, Deg.d_bot] at i j i' j'
  dsimp only [Deg.restrict] at i j i' j'
  have k := (add_le_add (excess_mono₃ le_rfl (show _ ≤ Y' ⊓ b by order)) (excess_mono₃ le_rfl (show _ ≤ Y ⊔ b by order))).trans (excess_inf_add_excess_sup_le X (Y ⊔ Y' ⊓ b) b)
  have := (abs_nonneg t).trans n.big
  linear_combination i + j + i' + j' + (R.D V).super x C + K * (k + excess_inf_add_excess_sup_le Y X b) + t * (rk_sup_add_inf Y b - rk_sup_add_inf X b)

end Base
end Direction
end GaussianFoundations.Points.Construction.Peel
