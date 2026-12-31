import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset Lin.Sub Filter Topology
variable {L : Lin} [World L] {ι κ σ : Type} [Finite ι] [Finite κ] [Fintype σ] {Y Y' : L.Sub ι} {X X' : L.Sub κ} {A G Q : L.Sub Unit}
  {R : L.Sub (ι ⊕ κ)} {S : Set Site}

namespace Regular

def Matches (R : L.Sub (ι ⊕ κ)) (Y : L.Sub ι) (X : L.Sub κ) : Prop := ∀ ⦃y x⦄, R.Rel y x → (y ∈ Y ↔ x ∈ X)

namespace Matches

theorem relImage_eq (m : Matches R Y X) (l : X ≤ R.map .snd) : R.relImage Y = X := by
  ext x; rw [mem_relImage]
  exact ⟨fun ⟨_, h, r⟩ => (m r).1 h, fun h => (mem_map_snd.1 (l h)).imp fun _ r => ⟨(m r).2 h, r⟩⟩

theorem inf (m : Matches R Y X) (m' : Matches R Y' X') : Matches R (Y ⊓ Y') (X ⊓ X') := fun _ _ r => and_congr (m r) (m' r)

variable (m : Matches R ⊥ ⊥)
include m

theorem eq_iff {y x y' x'} (r : R.Rel y x) (r' : R.Rel y' x') : y = y' ↔ x = x' := by simpa [sub_eq_zero] using m (r.sub r')

theorem relImage (Y) : Matches R Y (R.relImage Y) := fun _ _ r =>
  ⟨fun h => mem_relImage.2 ⟨_, h, r⟩, fun h => let ⟨_, h, r'⟩ := mem_relImage.1 h; (m.eq_iff r' r).2 rfl ▸ h⟩

theorem pow (i : Indep R Q) : Matches R (Q.pow ι) (Q.pow κ) := fun y x r => by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x', r', q⟩ := mem_map_fst.1 ((map_inf_pow i .fst).ge ⟨mem_map_fst.2 ⟨_, r⟩, h⟩)
    exact (m.eq_iff r' r).1 rfl ▸ mem_pow.2 fun k => mem_pow.1 q (.inr k)
  · obtain ⟨y', r', q⟩ := mem_map_snd.1 ((map_inf_pow i .snd).ge ⟨mem_map_snd.2 ⟨_, r⟩, h⟩)
    exact (m.eq_iff r' r).2 rfl ▸ mem_pow.2 fun k => mem_pow.1 q (.inl k)

theorem alike (n : Neutral R) (h : IsSubbundlePair Y' Y) (l : Y ≤ R.map .fst) : Alike Y' Y (R.relImage Y') (R.relImage Y) 1 :=
  alike_relImage n h (le_trans (fun y h => (m (y := y) (x := 0) (by simpa [Lin.Sub.Rel] using h)).2 (zero_mem _)) bot_le) l

theorem alike_bot (n : Neutral R) (h : Bdl Y) (l : Y ≤ R.map .fst) : Alike ⊥ Y ⊥ (R.relImage Y) 1 := by
  simpa only [m.relImage_eq bot_le] using m.alike n (isSubbundlePair_bot h) l

end Matches

theorem relImage_le : R.relImage Y ≤ R.map .snd := map_mono _ inf_le_right

theorem mem_relImage_class {P : Class L} (r : P R) (y : P Y) : P (R.relImage Y) := P.map (P.inf (P.comap y) r)

namespace Tame

theorem pi {Y : σ → L.Sub ι} (h : ∀ a, Tame A (Y a)) (b : Bdl A) (l : ∀ a, Y a ≤ A.pow ι) : Tame A (.pi Y) := by
  have m := Class.pi _ fun a => (h a).bdl
  refine ⟨m, ?_, ?_⟩
  · choose K k using fun a => (h a).ge
    obtain ⟨M, e⟩ := (Set.finite_range K).bddBelow
    refine ⟨M, (slopesGe_iff (isSubbundlePair_bot m)).2 ?_⟩
    have p := h0_pi (fun a => isSubbundlePair_bot (h a).bdl) (-M)
    simp only [pi_bot, fun a => (k a).h0_eq (w := -M) (isSubbundlePair_bot (h a).bdl) (by linarith [e ⟨a, rfl⟩])] at p
    have := h0_sub_h1 ⊥ (.pi Y) (-M)
    simp [ht_pi fun a => (h a).bdl, sum_add_distrib, ← mul_sum] at p this
    linarith
  · choose K k using fun a => (h a).le
    obtain ⟨M, e⟩ := (Set.finite_range K).bddAbove
    exact ⟨M, pow_right (Q := A) (ι := σ) (κ := ι) ▸ SlopesLe.pi (fun a => (k a).mono (e ⟨a, rfl⟩)) fun a => ⟨(h a).bdl, Class.pow _ b, l a⟩⟩

theorem tens (h : Tame A Y) (b : Bdl A) (l : Y ≤ A.pow ι) (n : Neutral X) (i : Indep Y X) : Tame A (Y.tens X) := by
  refine ⟨Class.tens _ h.bdl n.1, h.ge.imp fun K k => ?_, h.le.elim fun K k => ⟨max K 0, ?_⟩⟩
  · simpa using (alike_tens (isSubbundlePair_bot h.bdl) n).ge k
  have a := alike_left κ ⟨h.bdl, Class.pow _ b, l⟩
  have r : Neutral (X.right ι) := Class.right _ n
  simpa [Lin.Sub.tens] using ((a.le k).mono (le_max_left K 0)).inf ((slopesLe_neutral r ⊤).mono (le_max_right K 0)) a.target (isSubbundlePair_top r.1)

theorem relImage (h : Tame A Y) (b : Bdl A) (l : Y ≤ A.pow ι) (n : Neutral R) (m : Matches R ⊥ ⊥) (i : Indep R A) (s : Y ≤ R.map .fst) :
    Tame A (R.relImage Y) := by
  have t : Neutral (R.map .snd) := Class.map _ n
  have a := m.alike n ⟨h.bdl, Class.inf _ (Class.map _ n.1) (Class.pow _ b), le_inf s l⟩ inf_le_left
  have e : Matches R (R.map .fst) (R.map .snd) := fun _ _ r => iff_of_true (mem_map_fst.2 ⟨_, r⟩) (mem_map_snd.2 ⟨_, r⟩)
  rw [(e.inf (m.pow i)).relImage_eq inf_le_left] at a
  refine ⟨a.target.1, h.ge.imp fun _ => (m.alike_bot n h.bdl s).ge, h.le.elim fun K k => ⟨max K 0, ?_⟩⟩
  exact ((a.le (k.sub inf_le_right)).mono (le_max_left ..)).trans
    (((slopesLe_neutral t ⊤).of_inf (isSubbundlePair_top t.1) (Class.pow _ b) le_top (inf_comm ..)).mono (le_max_right ..)) a.target
    ⟨a.target.2, Class.pow _ b, inf_le_right⟩

end Tame

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {F : Axis c} {w : ℝ}

theorem eventually_disjoint (h : S.Countable) : ∀ᶠ F in fresh c, Disjoint S F.sites :=
  (tendsto_comap.eventually (eventually_smallSets_subset.2 (show Sᶜ ∈ cocountable by simpa [mem_cocountable]))).mono fun _ =>
    Set.subset_compl_iff_disjoint_left.1

instance : (fresh c).NeBot := ((hasBasis_smallSets _).comap _).neBot_iff.2 fun m =>
  let ⟨F, _, d⟩ := Axis.exists_wide c (mem_cocountable.1 m) 0; ⟨F, Set.disjoint_compl_left_iff_subset.1 d⟩

theorem exists_fresh {P : Axis c → Prop} (h : ∀ᶠ F in fresh c, P F) (V : Vars c) (p : 0 < w) : ∃ F, V.New F w ∧ P F := by
  obtain ⟨S, m, k⟩ := ((hasBasis_smallSets _).comap _).eventually_iff.1 h
  obtain ⟨F, d, l, n⟩ := V.exists_new (mem_cocountable.1 m) w
  exact ⟨F, n w p l, k (Set.disjoint_compl_left_iff_subset.1 d)⟩

theorem eventually_off (Y : L.Sub ι) : ∀ᶠ F in fresh c, On F.sitesᶜ Y :=
  let ⟨_, n, o⟩ := exists_on Y; (eventually_disjoint n).mono fun _ d => On.compl o d.symm

theorem indep_of_on {T : Set Site} (i : Indep Y X) (o : On Tᶜ X) {μ : Type} [Finite μ] {B : L.Sub μ} (h : ∀ S, T ⊆ S → On S Y → On S B) : Indep B X :=
  let ⟨S, a, b⟩ := i; ⟨T ∪ S, h _ Set.subset_union_left (On.inr a), Set.compl_union .. ▸ On.inter o b⟩

theorem sections_relImage (r : c.C R) (o : On F.sitesᶜ R) (m : Matches R ⊥ ⊥) :
    F.Γ (R.relImage Y) ⊓ (F.T w).pow κ = R.relImage (F.Γ Y ⊓ (F.T w).pow ι) := by
  refine (Matches.relImage_eq (.inf (fun y x h => ?_) (m.pow (On.indep_compl (F.on_T le_rfl) o).symm)) ?_).symm
  · have e : Y.comap .fst ⊓ R = (R.relImage Y).comap .snd ⊓ R := rel_ext fun _ _ => by
      simp only [rel_inf, rel_comap_fst, rel_comap_snd]; exact and_congr_left (m.relImage Y ·)
    simpa only [Axis.Γ_inf, Axis.Γ_comap, F.Γ_const r o, rel_inf, rel_comap_fst, rel_comap_snd, h, and_true, eq_iff_iff] using congr((F.Γ $e).Rel y x)
  · exact inf_le_left.trans ((F.Γ.mono relImage_le).trans (F.Γ_const (Class.map _ r) (Class.map _ o)).le)

theorem tens_inf_pow : Y.tens X ⊓ Q.pow _ = (Y ⊓ Q.pow ι).tens X := by rw [Lin.Sub.tens, Lin.Sub.tens, left_inf, pow_left, inf_right_comm]

end Regular

open Regular
namespace Vars
variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {V : Vars c} {F : Axis c} {D : Axis c → Z → ℝ} {w : ℝ}

theorem on_ambient (V : Vars c) : On V.sites V.amb := Class.finsetInf _ fun F m => F.on_T (V.sites_subset m)
theorem ambient_le (m : F ∈ V.axes) : V.amb ≤ F.T (V.w F) := inf_le (f := fun F => F.T (V.w F)) m

theorem ev_relImage (r : V.Coef R) (h : V.SubsheafClass Y) : V.ev D (R.relImage Y) = R.relImage (V.ev D Y) := by
  have a := moving_of_subsheaf h
  have b := moving_of_subsheaf (sh_of_coef r)
  simp (disch := in_class) [relImage, ev_rat (rat_of_coef r)]

theorem ev_tens_coef (r : V.Coef X) (h : V.SubsheafClass Y) : V.ev D (Y.tens X) = (V.ev D Y).tens X := by
  simp [moving_of_subsheaf h, moving_of_subsheaf (sh_of_coef r), ev_rat (rat_of_coef r)]

theorem eval_ambient_pow : V.ev D (V.amb.pow ι) = (V.ev D V.amb).pow ι := by simp [moving_of_subsheaf V.subsheaf_ambient]

variable [c.Spectral] [c.spectrum.Growth] {x v : Axis c → c.spectrum.N} {χ χ' : (Axis c → c.spectrum.N) → (Axis c → c.spectrum.N) → ℝ}

theorem Fits.indep_ev_coef (f : V.Fits D) (r : V.Coef X) (h : V.SubsheafClass Y) (i : Indep Y X) : Indep (V.ev D Y) X :=
  indep_of_on i r.2 fun _ => f.on_ev (moving_of_subsheaf h)

theorem deg_relImage (r : V.Coef R) (m : Matches R ⊥ ⊥) (h : V.Fin x Y) (l : Y ≤ R.map .fst) : V.deg x (R.relImage Y) = V.deg x Y := by
  have s := rat_of_coef (Class.map (f := .fst) _ r)
  have a := (m.alike_bot (c.C.neutral r.1) h.2.2 (((V.ev _).mono h.2.1 (moving_of_rational s) l).trans (ev_rat s).le))
  have e := a.ht_eq
  have k := a.rank_eq
  rw [← ev_relImage r h.1] at e k
  simp [h.2.1, mem_relImage_class (moving_of_subsheaf (sh_of_coef r)) h.2.1] at e k
  simp [Vars.deg, e, k]

theorem deg_tens_coef (r : V.Coef X) (h : V.Fin x Y) (i : Indep Y X) : V.deg x (Y.tens X) = rk X * V.deg x Y := by
  have n := c.C.neutral r.1
  rw [Vars.deg, ev_tens_coef r h.1, ht_tens h.2.2 n.1 ((V.lifts x).fits.indep_ev_coef r h.1 i), rk_tens i, n.2, Vars.deg]; ring

namespace Exact
section
variable (h : V.Exact Y χ)
include h

theorem fin (x) : V.Fin x Y := ⟨h.sh, moving_of_subsheaf h.sh, (h.tame x).bdl⟩

theorem ev_le : V.ev D Y ≤ (V.ev D V.amb).pow ι :=
  ((V.ev D).mono (moving_of_subsheaf h.sh) (Class.pow _ (moving_of_subsheaf V.subsheaf_ambient)) h.le).trans eval_ambient_pow.le

theorem unique (h' : V.Exact Y χ') {x' v'} (a : ∀ F ∈ V.axes, x F = x' F) (b : ∀ F ∈ V.axes, v F = v' F) : χ x v = χ' x' v' := by
  have d := V.lifts x
  have d' : V.Lifts x' _ := ⟨d.1, fun m => (d.2 m).trans (a _ m), d.3⟩
  obtain ⟨w, p, k, k'⟩ := ((eventually_gt_atTop 0).and ((h.sections d).and (h'.sections d'))).exists
  obtain ⟨F, n, k, k'⟩ := exists_fresh (k.and k') d.fits.wide p
  have e : n.vars.lift (Function.update v F 0) = n.vars.lift (Function.update v' F 0) := lift_congr fun G m => by by_cases G = F <;> simp_all
  have k := (k n v).2
  have k' := (k' n v').2
  simp only [New.q, Vars.deg, e, lift_congr b] at k k'
  linarith

theorem congr {x' v'} (a : ∀ F ∈ V.axes, x F = x' F) (b : ∀ F ∈ V.axes, v F = v' F) : χ x v = χ x' v' := h.unique h a b
theorem self : V.Exact Y (V.euler Y) := Classical.epsilon_spec ⟨_, h⟩
theorem euler_eq : V.euler Y = χ := funext₂ fun _ _ => h.self.unique h (fun _ _ => rfl) fun _ _ => rfl

theorem bounded (x) : ∀ᶠ K in atTop, V.h1 x ⊥ Y K = 0 ∧ V.h0 x Y (V.amb.pow ι) (-K) = 0 := by
  obtain ⟨b, ⟨K, k⟩, M, m⟩ := h.tame x
  filter_upwards [eventually_ge_atTop (-K - V.ν (V.lift x)), eventually_ge_atTop (M + V.ν (V.lift x))] with t p q
  rw [Vars.h1, Vars.h0, eval_ambient_pow, PHom.map_bot]
  exact ⟨k.h1_eq (isSubbundlePair_bot b) (by linarith), m.h0_eq ⟨b, Class.pow _ finite_ambient.2.2, h.ev_le⟩ (by linarith)⟩

theorem tens (r : V.Coef X) (i : Indep Y X) : V.Exact (Y.tens X) (rk X • χ) where
  sh := Class.tens _ h.sh (sh_of_coef r)
  le := inf_eq_left.1 (by rw [tens_inf_pow, inf_eq_left.2 h.le])
  tame x := by rw [ev_tens_coef r h.sh]; exact (h.tame x).tens finite_ambient.2.2 h.ev_le (c.C.neutral r.1) ((V.lifts x).fits.indep_ev_coef r h.sh i)
  sections {x D} d := (h.sections d).mono fun w k => by
    filter_upwards [k, eventually_off X] with F k o n v
    have r' : n.vars.Coef X := ⟨r.1, by rw [n.vars_sites, Set.compl_union]; exact On.inter o r.2⟩
    have e : F.Γ (V.ev D (Y.tens X)) = (F.Γ (V.ev D Y)).tens X := by rw [ev_tens_coef r h.sh]; simp [Lin.Sub.tens, F.Γ_const r.1 o]
    obtain ⟨f, q⟩ := k n v
    have j : Indep (F.Γ (V.ev D Y) ⊓ (F.T w).pow ι) X :=
      indep_of_on (d.fits.indep_ev_coef r h.sh i) o fun S l o => (On S).inf (F.on_Γ l o) ((On S).pow (F.on_T l))
    simp only [New.q, e, tens_inf_pow, deg_tens_coef r (h.fin v) i, deg_tens_coef r' f j] at q ⊢
    exact ⟨Class.tens _ f (fin_of_coef r'), by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination rk X * q⟩

theorem relImage (r : V.Coef R) (m : Matches R ⊥ ⊥) (l : Y ≤ R.map .fst) : V.Exact (R.relImage Y) χ := by
  have s := Class.map (f := .fst) _ r
  have l' D : V.ev D Y ≤ R.map .fst := ((V.ev _).mono (moving_of_subsheaf h.sh) (moving_of_subsheaf (sh_of_coef s)) l).trans (ev_rat (rat_of_coef s)).le
  have i : Indep V.amb R := ⟨_, V.on_ambient, r.2⟩
  refine ⟨mem_relImage_class (sh_of_coef r) h.sh, fun _ k => ?_, fun x => ?_, fun {x D} d => (h.sections d).mono fun w k => ?_⟩
  · obtain ⟨_, a, b⟩ := mem_relImage.1 k
    exact (m.pow i.symm b).1 (h.le a)
  · rw [ev_relImage r h.sh]
    exact (h.tame x).relImage finite_ambient.2.2 h.ev_le (c.C.neutral r.1) m ((V.lifts x).fits.indep_ev_coef r V.subsheaf_ambient i).symm (l' _)
  filter_upwards [k, eventually_off R] with F k o n v
  have r' : n.vars.Coef R := ⟨r.1, by rw [n.vars_sites, Set.compl_union]; exact On.inter o r.2⟩
  rw [New.q, ev_relImage r h.sh, sections_relImage r.1 o m, deg_relImage r m (h.fin v) l,
    deg_relImage r' m (k n v).1 (inf_le_left.trans ((F.Γ.mono (l' D)).trans (F.Γ_const s.1 (Class.map _ o)).le))]
  exact ⟨mem_relImage_class (fin_of_coef r') (k n v).1, (k n v).2⟩

theorem map (f : Mat ι κ) (r : V.Coef Y') (l : Y ≤ Y') (inj : ∀ y ∈ Y', f.app y = 0 → y = 0) : V.Exact (Y.map f) χ := by
  convert h.relImage (R := Y'.comap .fst ⊓ relOfMat f) (by unfold relOfMat; in_class) (fun y x k => ?_) fun y m => mem_map_fst.2 (by simpa using l m)
  · ext; simp; grind [SetLike.le_def]
  · simp at k ⊢; grind

protected theorem reindex (e : ι ≃ κ) : V.Exact (Y.reindex e) χ :=
  reindex_eq_map e Y ▸ h.map _ (Class.top _) le_top fun y _ k => funext fun i => by simpa using congrFun k (e i)

theorem inf_const (q : V.Coef Q) (i : Indep Y Q) : V.Exact (Y ⊓ Q.pow ι) (rk Q • χ) := by
  convert (h.tens q i).reindex (.prodPUnit ι); ext; simp

protected theorem pack {Φ} (p : IsPacking Φ) (q : V.Coef Φ) (i : Indep Y Φ) : V.Exact (pack Φ Y) ((Nat.card ι : ℝ)⁻¹ • χ) := by
  have k := p.packs
  convert (h.inf_const (Class.packBase _ q) (Indep.symm (Class.packBase (Apart Y) i.symm))).relImage q (fun _ _ r => by simpa using k.zero_iff r)
    fun y m => mem_map_fst.2 ((k.source y).2 m.2)
  · ext x; rw [mem_pack, mem_relImage]
    exact exists_congr fun y => and_congr_left fun r => (and_iff_left ((k.source y).1 ⟨x, r⟩)).symm
  · simp [p.rk_base]

end

theorem const_inf (h : V.Exact G χ) (q : V.Coef Y) (i : Indep G Y) : V.Exact (Y ⊓ G.pow ι) (rk Y • χ) := by
  convert (h.tens q i).reindex (.punitProd ι); ext; simp [and_comm]

protected theorem pow (h : V.Exact G χ) : V.Exact (G.pow ι) ((Nat.card ι : ℝ) • χ) := by simpa using h.const_inf (Y := (⊤ : L.Sub ι)) (Class.top _) .top_right

protected theorem pi {Y : σ → L.Sub ι} {χ : σ → _} (h : ∀ a, V.Exact (Y a) (χ a)) : V.Exact (.pi Y) (∑ a, χ a) := by
  have e D := (V.ev D).map_pi fun a => moving_of_subsheaf (h a).sh
  refine ⟨Class.pi _ fun a => (h a).sh, (pi_mono fun a => (h a).le).trans (pow_right ..).le,
    fun x => e _ ▸ .pi (fun a => (h a).tame x) finite_ambient.2.2 fun a => (h a).ev_le, fun {x D} d => ?_⟩
  filter_upwards [eventually_all.2 fun a => (h a).sections d] with w k
  filter_upwards [eventually_all.2 k] with F k n v
  rw [New.q, e, Lax.map_pi, ← pow_right, right, ← pi_inf, deg_pi fun a => (k a n v).1, deg_pi fun a => (h a).fin v]
  refine ⟨Class.pi _ fun a => (k a n v).1, ?_⟩
  simp only [mul_sum, Finset.sum_apply, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => (k a n v).2

end Exact
end Vars
end GaussianFoundations.Points.Construction
