import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.AlternatingSums
import Gln.GaussianModel.SteinbergForms.Cycles.RelationLimits.ExactToApproximate

noncomputable section
namespace SteinbergForms.Cycle.Joint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] {G : DimGroup} {P P' P'' n : Type} [MulAction G P]
  [MulAction G P'] [MulAction G P''] [Finite n] {S : Variety Ω G P} {S' : Variety Ω' G P'} {S'' : Variety Ω'' G P''} {F : S.Ground} {U V R : Set Site}
  {v δ δ' c c' : ℝ} {Y Z : Term Ω G P Unit Unit} {Y' Z' : Term Ω' G P' Unit Unit} {B B' : Sheaf Ω G P Unit} {N : Tuple Ω G P Unit} {𝒰 : Ultrafilter ℕ}
set_option linter.unusedSectionVars false

structure Raises (e : S.Ext S') (Y : Term Ω G P Unit Unit) (Y' : Term Ω' G P' Unit Unit) : Prop where
  mem : Y.frame () ∈ S.frames
  frame : Y'.frame () = e.frame (Y.frame ())
  cell : Y'.cell = Y.cell
  top : Y'.top = e.emb Y.top
  rel : Y'.rel = e.emb Y.rel

theorem Raises.comp {e : S.Ext S'} {e' : S'.Ext S''} {Y''} (h : Raises e Y Y') (k : Raises e' Y' Y'') : Raises (e'.comp e) Y Y'' :=
  ⟨h.mem, k.frame.trans (congrArg _ h.frame), k.cell.trans h.cell, k.top.trans (congrArg _ h.top), k.rel.trans (congrArg _ h.rel)⟩

theorem Raises.dot {e : S.Ext S'} (y : Raises e Y Y') (z : Raises e Z Z') {N' : Tuple Ω' G P' Unit} (m : N.frame () ∈ S.frames) (n : N'.frame () = e.frame (N.frame ()))
    (a : Disjoint N.sites Y.sites) (b : Disjoint N.sites Z.sites) (g) : dot Y' Z' N' g = dot Y Z N g := by
  rw [sites_eq, sites_eq] at a b
  simp only [Joint.dot, Term.pairing, Term.null, diagonalSum_eq_translate, y.frame, z.frame, y.cell, z.cell, y.top, z.top, y.rel, z.rel, unit_eq, space_eq, n, e.space_eq m, e.unit_eq m,
    ← e.frame_translate m, e.D_eq (S.translate_mem m _) y.mem a, e.D_eq (S.translate_mem m _) z.mem b, pow_unit]
  rw [← e.emb.excess_hom_eq]; simp [-Emb.excess_hom_eq]

theorem frame_eq (X : F.Power 𝒰) {T : Tuple Ω G P Unit} {T'} (h : Tuple.IsLim (fun _ => F) (fun _ => T) T') (s : T'.sites = T.sites) :
    T'.frame () = X.ext.frame (T.frame ()) := by
  have k := X.frame (h.mem 0 ())
  exact Frame.ext ((h.frame _).space.trans k.space.symm) (funext₂ fun _ _ => ((h.frame _).K ..).trans (k.K ..).symm)
    (by rw [← h.width 0, X.ext.width_eq (F.subset (h.mem 0 _))]) (tendsto_nhds_unique (h.frame _).tendsto_unit k.tendsto_unit)
    (by rw [X.ext.sites_eq (F.subset (h.mem 0 _)), ← sites_eq, s, sites_eq])

theorem exists_raises (X : F.Power 𝒰) {p l u} (y : Y.Valid F U) (s : Y.IsSlim F u) (a : IsPath F u U p) (b : IsPath F v (U ∪ sitesOf p) l) (le : u ≤ v) :
    ∃ Y' p' l', Term.IsLim (fun _ => F) (fun _ => Y) Y' ∧ LimPath (fun _ => F) (fun _ => p) p' ∧ LimPath (fun _ => F) (fun _ => l) l' ∧ Y'.Valid X.ground U ∧
      Y'.IsSlim X.ground u ∧ IsPath X.ground u U p' ∧ IsPath X.ground v (U ∪ sitesOf p') l' ∧ sitesOf p' = sitesOf p ∧ sitesOf l' = sitesOf l ∧
        ∀ k c, Raises X.ext (Y.part (p ++ l) k c) (Y'.part (p' ++ l') k c) := by
  obtain ⟨T, t, e, w⟩ := X.exists_stop s; obtain ⟨p', hp, a', ep, lp⟩ := X.exists_path a; obtain ⟨l', hl, b', el, ll⟩ := X.exists_path b
  replace ep : sitesOf p' = sitesOf p := ep 0
  rw [← ep] at b'
  have h : Term.IsLim (fun _ => F) (fun _ => Y) ⟨T, udiag 𝒰 Ω Y.source, udiag 𝒰 Ω Y.rel⟩ := ⟨t, ⟨inferInstance, ulim_const_eq_ultrapowerDiagonal ..⟩, inferInstance, ulim_const_eq_ultrapowerDiagonal ..⟩
  have z := h.valid X.isLim (fun _ => y) w fun _ => e.symm
  refine ⟨_, p', l', h, hp, hl, z, w, a', b', ep, el 0, fun k c => ?_⟩
  have q := h.after X.isLim (hp.append hl) (w.mono le) ((isPath_append.2 ⟨a'.mono le, b'⟩).anti z.sites) c
  replace q : Term.IsLim (fun _ => F) (fun _ => Y.part (p ++ l) k c) (Term.part ⟨T, udiag 𝒰 Ω Y.source, udiag 𝒰 Ω Y.rel⟩ (p' ++ l') k c) := by
    unfold Term.part; split; exacts [q.1, q.2]
  refine ⟨F.subset (q.stop.tuple.mem 0 _), frame_eq X q.stop.tuple ?_, (q.stop.cell 0).symm, by simp [X.emb_eq, ← q.top.eq], by simp [X.emb_eq, ← q.rel.eq]⟩
  simp only [Term.part_toStop, Term.along_append, Term.along_toStop]; exact ((lp _ _ t e).elim (ll _ _)).2

structure Approx (Y : Term Ω G P Unit Unit) (B : Sheaf Ω G P Unit) (F : S.Ground) (U : Set Site) (c δ : ℝ) : Prop where
  stop : B.term.toStop = Y.toStop
  isOver : B.IsOver F
  liesOn : B.LiesOn U
  valid : Y.Valid F U
  le {E A ξ} : On Uᶜ E → On Uᶜ A → On (Uᶜ ∪ Y.sites) ξ → Y.space ⊓ A ≤ ξ → ξ ≤ E →
    |exc (Y.top ⊓ E.pow _) (Y.ends E ξ) - c * exc (B.term.top ⊓ E.pow _) (B.term.ends E ξ)| ≤ δ * exc E A

theorem approx_of_represents (r : B.Represents Y F U) (p : 0 ≤ δ) : Approx Y B F U 1 δ :=
  ⟨r.stop, r.isOver, r.liesOn, r.valid, fun e _ x _ l => by rw [r.exc_eq e x l]; simpa using mul_nonneg p (exc_nonneg ..)⟩

theorem excess_ends_sub_le_dist_mul {Y Z : Term Ω G P Unit n} (s : Z.toStop = Y.toStop) (y : On U Y.top ∧ On U Y.rel) (z : On U Z.top ∧ On U Z.rel) (r : Y.rel ≤ Y.top) (q : Z.rel ≤ Z.top)
    {E A ξ : Ω.Sub Unit} (e : On Uᶜ E) (a : On Uᶜ A) (l : Y.space ⊓ A ≤ ξ) (k : ξ ≤ E) :
    exc (Y.top ⊓ E.pow n) (Y.ends E ξ) - exc (Z.top ⊓ E.pow n) (Z.ends E ξ) ≤ (dist Y.top Z.top + dist Y.rel Z.rel) * exc E A := by
  let O := (Y.top ⊔ Z.top) ⊓ (E ⊓ A).pow n
  have i {X : Ω.Sub n} (o : On U X) := On.indep_compl o (Class.inf _ e a)
  have small {X X' : Ω.Sub n} (x : On U X) (x' : On U X') (l : X ≤ Y.top ⊔ Z.top) : exc (X ⊓ E.pow n) (X ⊓ X' ⊓ E.pow n ⊔ X ⊓ (E ⊓ A).pow n) = exc X X' * exc E A := by
    have h := rk_sup_add_inf (X ⊓ X' ⊓ E.pow n) (X ⊓ (E ⊓ A).pow n)
    have le : (E ⊓ A).pow n ≤ E.pow n := pow_mono' inf_le_left
    rw [show X ⊓ X' ⊓ E.pow n ⊓ (X ⊓ (E ⊓ A).pow n) = X ⊓ X' ⊓ (E ⊓ A).pow n by rw [pow_inf']; ac_rfl, rk_inf_pow (i x), rk_inf_pow (i (Class.inf _ x x')),
      rk_inf_pow (On.indep_compl (Class.inf _ x x') e)] at h
    rw [excess_of_ge₂ (show _ ≤ X ⊓ E.pow n from sup_le (inf_le_inf_right (E.pow n) (inf_le_left (b := X'))) (inf_le_inf_left X le)), rk_inf_pow (On.indep_compl x e), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith
  have low {W : Term Ω G P Unit n} (s : W.toStop = Y.toStop) : W.top ⊓ (E ⊓ A).pow n ≤ ξ.pow n :=
    le_trans (by rw [pow_inf' Y.space, ← s]; exact inf_le_inf inf_le_right (pow_mono' inf_le_right)) (pow_mono' l)
  have h₁ : exc (Y.top ⊓ E.pow n) (Y.ends E ξ) = exc (Y.top ⊓ E.pow n) (Y.ends E ξ ⊔ O) := by
    have a : Y.ends E ξ ≤ Y.top ⊓ E.pow n := sup_le (inf_le_inf_right _ r) (inf_le_inf_left _ (pow_mono' k))
    have b : O ⊓ (Y.top ⊓ E.pow n) ≤ Y.ends E ξ := le_sup_of_le_right fun x m => ⟨m.2.1, low rfl ⟨m.2.1, m.1.2⟩⟩
    rw [excess_of_ge₂ a, excess_eq_rank_sub_rank_inf₂, inf_comm _ (_ ⊔ O), sup_inf_assoc_of_le _ a, sup_eq_left.2 b]
  have h₂ : exc (Y.top ⊓ E.pow n) (Z.top ⊓ E.pow n ⊔ O) ≤ exc Y.top Z.top * exc E A :=
    (excess_mono₃ le_rfl (sup_le_sup (inf_le_inf_right _ inf_le_right) (inf_le_inf_right _ le_sup_left))).trans (small y.1 z.1 le_sup_left).le
  have h₃ : exc (Z.rel ⊓ E.pow n) (Y.ends E ξ ⊔ O) ≤ exc Z.rel Y.rel * exc E A :=
    (excess_mono₃ le_rfl (sup_le_sup (le_sup_of_le_left (inf_le_inf_right _ inf_le_right)) (inf_le_inf_right _ (le_sup_of_le_right q)))).trans (small z.2 y.2 (le_sup_of_le_right q)).le
  have h₄ : exc (Z.top ⊓ ξ.pow n) (Y.ends E ξ ⊔ O) ≤ exc Z.top Y.top * exc E A := by
    rw [← small z.1 y.1 le_sup_right]
    refine le_trans (excess_mono₃ (le_inf (inf_le_inf_left Z.top (pow_mono' k)) inf_le_right) ?_) (excess_inf_right_le (Z.top ⊓ E.pow n) _ (ξ.pow n))
    rw [sup_comm, sup_inf_assoc_of_le _ (low s), sup_comm]
    exact sup_le_sup (le_sup_of_le_right fun x m => ⟨m.1.1.2, m.2⟩) (inf_le_inf_right _ le_sup_right)
  have h₅ := (excess_triangle₄ (Z.top ⊓ E.pow n) (Z.ends E ξ) (Y.ends E ξ ⊔ O)).trans (add_le_add le_rfl (excess_sup_le₂ ..))
  have h₆ := (excess_triangle₄ (Y.top ⊓ E.pow n) (Z.top ⊓ E.pow n ⊔ O) (Y.ends E ξ ⊔ O)).trans (add_le_add le_rfl (excess_sup_le₂ ..))
  rw [excess_eq_zero₂.2 (le_sup_right (b := O))] at h₆
  rw [dist_eq_excess_add_excess, dist_eq_excess_add_excess]; linarith [mul_nonneg (exc_nonneg Y.rel Z.rel) (exc_nonneg E A)]

theorem approx_of_near {Z : Term Ω G P Unit (Unit ⊕ Unit)} (r : B.Represents Z F V) (y : Y.Valid F U) (s : Z.toStop = Y.toStop)
    (l : dist Z.top (Y.top.prod ⊥) + dist Z.rel (Y.rel.prod ⊥) ≤ δ) : Approx Y B F (U ∪ V) 2 δ := by
  refine ⟨r.stop.trans s, r.isOver, r.liesOn.mono Set.subset_union_right, y.mono Set.subset_union_left, fun {E A ξ} e a x i j => ?_⟩
  let W : Term Ω G P Unit (Unit ⊕ Unit) := ⟨Y.toStop, Y.source.prod ⊥, Y.rel.prod ⊥⟩
  have t : W.top = Y.top.prod ⊥ := by simp only [W, Term.top, prod_inf_pow, bot_inf_eq]
  have w : On (U ∪ V) W.top ∧ On (U ∪ V) W.rel := ⟨t ▸ Class.prod _ (On.inl y.on_top) (Class.bot _), Class.prod _ (On.inl y.on_rel) (Class.bot _)⟩
  have z : On (U ∪ V) Z.top ∧ On (U ∪ V) Z.rel := ⟨On.inr r.valid.on_top, On.inr r.valid.on_rel⟩
  have k : W.rel ≤ W.top := t ▸ prod_le_prod.2 ⟨y.rel_le, le_rfl⟩
  have h₁ := excess_ends_sub_le_dist_mul (Y := W) s w z k r.valid.rel_le e a i j; have h₂ := excess_ends_sub_le_dist_mul (Z := W) s.symm z w r.valid.rel_le k e a (s ▸ i) j
  rw [dist_comm, dist_comm W.rel] at h₁
  refine le_trans (le_of_eq ?_) ((abs_sub_le_iff.2 ⟨h₁, h₂⟩).trans (mul_le_mul_of_nonneg_right (t ▸ l) (exc_nonneg ..)))
  rw [r.exc_eq (by sites) (by rw [s]; sites) j]; congr 2
  · simp only [Term.ends, t, W, prod_inf_pow, prod_sup_prod']; simp
  · simp

namespace Approx
variable (h : Approx Y B F V c δ)
include h

theorem exists_off (y : Y.Valid F U) (u : U.Countable) (w : V.Countable) (r : R.Countable) (d : Disjoint U R) :
    ∃ (g : _) (A : Set Site), A.Countable ∧ Disjoint A R ∧ Approx Y (B.move g) F A c δ := by
  obtain ⟨g, fix, k⟩ := exists_perm_disjoint u w r d.symm
  have f : (Y.frame ()).move g = Y.frame () := Frame.move_eq_self _ fun a m => fix a (y.sites (Y.subset_sites _ m))
  have t : (B.move g).term.toStop = Y.toStop :=
    Stop.ext (funext fun _ => (congrArg (·.move g) congr(($h.stop).frame ())).trans f) congr(($h.stop).cell)
  refine ⟨g, U ∪ g '' V, u.union (w.image g), d.union_left k.symm, t, ⟨fun i => F.move_mem (h.isOver.mem i) g, fun i => (h.isOver.fits i).move g,
    F.const.perm_mem g h.isOver.const⟩, (h.liesOn.move g).mono Set.subset_union_right, y.mono Set.subset_union_left, fun {E A ξ} e a x i j => ?_⟩
  have back {Q : Ω.Sub Unit} {T} (l : T ⊆ U) (o : On ((U ∪ g '' V)ᶜ ∪ T) Q) : ∃ Q', On (Vᶜ ∪ T) Q' ∧ perm g Q' = Q :=
    ⟨perm g⁻¹ Q, On.mono (On.image o g⁻¹) (Set.image_subset_iff.2 fun s m => m.imp (fun m k => m (.inr ⟨_, k, by simp⟩))
      fun m => by rwa [Equiv.Perm.inv_eq_iff_eq.2 (fix s (l m)).symm]), by simp⟩
  obtain ⟨E, e', rfl⟩ := back U.empty_subset (On.inl e); obtain ⟨A, a', rfl⟩ := back U.empty_subset (On.inl a); obtain ⟨ξ, x', rfl⟩ := back y.sites x
  rw [← On.fixed (On.mono Y.on_space y.sites) fix, ← Hom.map_inf] at i
  have := h.le (E := E) (A := A) (by simpa using e') (by simpa using a') x' (by simpa [-Hom.map_inf] using i) (by simpa using j)
  rw [← (perm g : Emb Ω Ω).excess_hom_eq (Y.top ⊓ _), ← (perm g : Emb Ω Ω).excess_hom_eq (B.term.top ⊓ _), ← (perm g : Emb Ω Ω).excess_hom_eq E] at this
  simpa [-Emb.excess_hom_eq, Term.ends, On.fixed y.on_top fix, On.fixed y.on_rel fix, show ∀ B : Sheaf Ω G P Unit, B.term.rel = B.space ⊓ B.rel from fun _ => rfl] using this

theorem size : |c * exc B.term.top B.term.rel| ≤ exc Y.top Y.rel + δ ∧ 0 ≤ δ := by
  have : |exc Y.top Y.rel - c * exc B.term.top B.term.rel| ≤ δ := by simpa [Term.ends] using h.le (Class.top _) (Class.bot _) (Class.bot _) inf_le_right le_top
  exact ⟨abs_le.2 (by constructor <;> linarith [abs_le.1 this, exc_nonneg Y.top Y.rel]), (abs_nonneg _).trans this⟩

theorem left (z : Z.Valid F U) (d : Disjoint V U) (m : Disjoint (V ∪ U) N.sites) (g : G × G) :
    |dot Y Z N g - c * dot B.term Z N g| ≤ δ * exc Z.top Z.rel * (rk N.space / N.unit) := by
  rw [dot, dot, Term.pairing_eq_ends h.valid z d m, Term.pairing_eq_ends (h.isOver.valid h.liesOn) z d m, h.stop, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, abs_div,
    abs_of_pos N.unit_pos]
  refine div_le_div_of_nonneg_right ((h.le (E := N.space ⊓ Z.top) (A := Z.rel ⊓ N.space)
    (ξ := (Y.edgeDiagonal N id fun _ => g.1) ⊓ Z.top ⊔ Y.space ⊓ Z.null N id fun _ => g.2) (by sites [N.on_space, z.on_top]) (by sites [N.on_space, z.on_rel])
    (by have := Y.on_path_relations N id fun _ => g.1; sites [z.on_top, z.on_null N id fun _ => g.2, Y.on_space]) (le_sup_of_le_right (inf_le_inf_left _ (le_sup_of_le_left (by simp))))
    (sup_le (inf_le_inf_right _ ((Y.diagonalSum_le_inf ..).trans inf_le_right)) (inf_le_of_right_le ((Term.null_le z.rel_le).trans (by simp))))).trans_eq ?_) N.unit_pos.le
  rw [mul_assoc, ← Cycle.excess_inf_eq_mul_rank z.on_top z.on_rel (by sites [N.on_space]), inf_comm]
  simpa using congr(δ * $(excess_sup_inf (A := Z.top ⊓ N.space) (X := Z.rel) inf_le_right bot_le))

theorem both (k : Approx Z B' F U c' δ') (d : Disjoint V U) (m : Disjoint (V ∪ U) N.sites) (g : G × G) :
    |dot Y Z N g - c * c' * dot B.term B'.term N g| ≤ (δ * exc Z.top Z.rel + δ' * (exc Y.top Y.rel + δ)) * (rk N.space / N.unit) := by
  have a := k.left (h.isOver.valid h.liesOn) d.symm (Set.union_comm V U ▸ m) g.swap
  rw [dot, dot, Term.pairing_comm, Term.pairing_comm (Y := B'.term)] at a
  have := k.size.2; have := div_nonneg (rk_nonneg N.space) N.unit_pos.le
  grw [abs_sub_le _ (c * dot B.term Z N g), h.left k.valid d m, mul_assoc c, ← mul_sub, abs_mul, show |dot B.term Z N g - c' * dot B.term B'.term N g| ≤ _ from a, ← h.size.1]
  rw [abs_mul, abs_of_nonneg (exc_nonneg B.term.top _)]; exact le_of_eq (by ring)

end Approx
end SteinbergForms.Cycle.Joint
