import Gln.GaussianModel.SteinbergForms.Descent.Words.BundleOnTwoStars
import Gln.GaussianModel.SteinbergForms.Descent.Words.Rounding

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset _root_.SteinbergForms.Cycle
open Minors.Modules (on_D)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P K D J : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {k F : S.Ground}
  [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D] [Fintype J] {U V : Set Site} {v w ε : ℝ} {M M' : Stop Ω G P Unit} {p p' : List (Stop Ω G P Unit)}
set_option linter.unusedSectionVars false

theorem isSlim_mono (h : M.IsSlim k v) (l : k.frames ⊆ F.frames) : M.IsSlim F v := ⟨(l <| h.mem ·), h.2, h.3, h.4⟩
theorem path_mono (l : k.frames ⊆ F.frames) : ∀ {U} {p : List (Stop Ω G P Unit)}, IsPath k v U p → IsPath F v U p
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨isSlim_mono h.1 l, h.2.1, path_mono l h.2.2⟩

def Family.stop (B : Star J k) (M : Stop Ω G P Unit) : Stop Ω G P Unit := ⟨⟨fun _ => B.frame none, fun _ _ n => (n rfl).elim⟩, M.cell⟩

theorem Family.stop_eq (B : Star J k) (M) : (B.stop M).space = (B.frame none).space ∧ (B.stop M).sites = (B.frame none).sites ∧ (B.stop M).unit = (B.frame none).unit :=
  space_eq _

namespace StarPairWithBundles
variable (W W' : StarPairWithBundles K D k F w) {t t' : Finset (K ⊕ D)}

variable (U v M p t) in
structure Leads : Prop where
  width : (M.frame ()).width = W.B.width t
  slim : M.IsSlim k v ∧ (W.B.stop M).IsSlim k v
  off : Disjoint (W.U ∪ W.V ∪ W.Z) M.sites
  subset : W.U ∪ W.V ∪ W.Z ∪ W.B.sites ∪ M.sites ⊆ U
  countable : U.Countable
  path : p ≠ [] ∧ IsPath k v U p
  turn : (M.cell ()).star.supp ⊆ S.nhd

def tip (M : Stop Ω G P Unit) : Term Ω G P Unit Unit := (W.Y.through (W.M 0) W.E).hang M

theorem mergedStar_target_eq (d : Disjoint (W.U ∪ W.V ∪ W.Z) M.sites) : letI T := W.Y.space ⊓ W.E.space ⊓ (W.M 0).space
    W.tip M = ⟨M, T, T ⊓ chain W.Y W.E (W.M 0) (M.frame ()) ⊓ M.space⟩ ∧ RelationsCompatible M.space (T ⊓ chain W.Y W.E (W.M 0) (M.frame ())) := by
  have ⟨d₁, d₂, d₃, d₄⟩ := W.far; have sM := (W.frame 0).2.1; have oY := W.liesY.space; have oE := W.liesE.space; have o := (W.M 0).on_space
  have top : (W.Y.through (W.M 0) W.E).top = W.Y.space ⊓ W.E.space ⊓ (W.M 0).space := by
    rw [top_eq]; simp only [Sheaf.through, Tuple.space, univ_unique, inf_singleton, Fintype.univ_bool, inf_insert]; ac_rfl
  obtain ⟨T, y, e, m, -, r, k⟩ := exists_factors (M := W.M 0) W.liesY W.liesE (by sites) (by sites)
  have oD := on_D (ψ := W.E.cell false) (sM.trans Set.subset_union_left) ((W.liesE.frame false).trans Set.subset_union_right)
  have rel : (W.Y.through (W.M 0) W.E).rel = W.Y.space ⊓ W.E.space ⊓ (W.M 0).space ⊓
      (stalk W.Y (W.M 0) ⊔ ((W.M 0).D (W.E.frame false) (W.E.cell false) ⊔ W.E.space ⊓ W.E.rel)) := by
    have i := inf_sup_pow (X := W.Y.space) (X' := W.Y.rel) (Q := (W.M 0).D (W.E.frame false) (W.E.cell false) ⊔ W.E.rel) (by sites [W.liesE.rel])
      (by sites [W.liesE.rel, W.liesY.rel])
    have l : (W.M 0).D (W.Y.frame ()) (W.Y.cell ()) ≤ W.Y.space := le_sup_right.trans stalk_le
    rw [pow_unit] at i; dsimp only [Sheaf.through]; rw [inf_eq_right.2 W.rel_le, sup_assoc, stalk, inf_right_comm W.Y.space]
    simp only [inf_right_comm _ _ (_ ⊔ _)]; congr 2
    rw [sup_right_comm, sup_right_comm (_ ⊓ _), ← inf_sup_assoc_of_le _ l, ← inf_sup_assoc_of_le _ l, i, ← inf_assoc, inf_sup_self]
  have far : On (W.U ∪ W.V ∪ W.Z) (W.Y.through (W.M 0) W.E).rel := by
    dsimp only [Sheaf.through]; sites [W.liesY.rel, W.liesE.rel, on_D (ψ := W.Y.cell ()) (sM.trans Set.subset_union_left) ((W.liesY.frame ()).trans Set.subset_union_right)]
  have split := ((y.inf e).inf m ((k (.inl rfl)).1.sup (((k (.inl rfl)).2 false).sup r))).2 ((k (N := M.frame ()) (.inr (by sites [M.subset_sites ()]))).2 true)
  rw [← rel, show stalk W.Y (W.M 0) ⊔ _ ⊔ _ = chain W.Y W.E (W.M 0) (M.frame ()) by unfold chain; ac_rfl] at split
  have le {X Z ψ} : X ⊓ (M.frame ()).D Z ψ ≤ M.space := inf_le_right.trans ((Frame.D_le_left ..).trans (space_eq _).1.ge)
  refine ⟨Term.ext rfl rfl top ?_, by rw [split, sup_comm]; exact (RelationsCompatible.of_le le).sup (by sites [M.on_space])⟩
  rw [tip, Term.hang_rel, Term.null, edgeDiagonal_eq, pow_unit, pow_unit, top]; dsimp only
  rw [split, sup_comm _ (_ ⊓ Frame.D ..), sup_comm _ (_ ⊓ Frame.D ..), sup_inf_assoc_of_le _ le]; simp [Sheaf.through]

variable {W W'}

theorem Leads.valid (h : W.Leads U v M p t) : (W.tip M).Valid S.ground U := by
  have s := h.subset; have d := h.off; have sM := (W.frame 0).2.1; have oY := W.liesY.space; have oE := W.liesE.space; have o := (W.M 0).on_space
  have := on_chain (Q := U) (M := W.M 0) (N := M.frame ()) (W.liesY.mono (by sites)) (W.liesE.mono (by sites)) (by sites) (by sites [M.subset_sites ()])
  rw [(W.mergedStar_target_eq d).1]; exact ⟨(k.subset <| h.slim.1.mem ·), h.slim.1.fits h.slim.1, ⟨trivial, trivial⟩, by dsimp only; sites, by dsimp only; sites,
    by dsimp only; sites [M.on_space], by rw [top_eq]; exact inf_le_inf_right _ inf_le_left⟩

set_option maxHeartbeats 800000 in
theorem Leads.thin (h : W.Leads U v M p t) (e : 0 < ε) : ∀ᶠ α in G.thin, ∃ Y, Represents S.ground Y (merged W.Y W.E (W.M 0) W.B α t) (W.B.stop M) (W.B.co none) 1 U ∧
    exc Y.top Y.rel ≤ (1 + 1) * G.vol (W.B.width t) * W.B.unit α t ∧ ∀ {Y' : Term Ω G P Unit Unit} {V} {N : Tuple Ω G P Unit} g g', Y'.Valid S.ground V →
      Disjoint (U ∪ sitesOf p) V → Disjoint (U ∪ sitesOf p ∪ V) N.sites → |(Y.along p).pairing Y' N id (fun _ => g) id g' / W.B.unit α t -
        ((W.tip M).along p).pairing Y' N id (fun _ => g) id g' / M.unit| ≤ ε * exc Y'.top Y'.rel / N.unit := by
  have valid := h.valid; obtain ⟨width, slim, off, sub, count, ⟨ne, path⟩, turn⟩ := h; obtain ⟨T, p, rfl⟩ := List.exists_cons_of_ne_nil ne
  have ⟨d₁, d₂, d₃, d₄⟩ := W.far; have sM := (W.frame 0).2.1; have sT := T.subset_sites (); have dT := path.2.1; have sB := W.B.zone_subset none; have rB := W.B.subset none
  have oT : On (W.U ∪ W.V ∪ W.Z) (W.Y.space ⊓ W.E.space ⊓ (W.M 0).space) := by sites [W.liesY.space, W.liesE.space, (W.M 0).on_space]
  have fE := W.liesE.frame true; have sM' := M.subset_sites (); have st : sitesOf (T :: p) = T.sites ∪ sitesOf p := rfl
  filter_upwards [W.B.corank_le t one_pos, W.B.merge t (v := fun _ => none) (Z := (cond · (W.E.frame true) (T.frame ()))) (ψ := (cond · (W.E.cell true) (M.cell ()).star))
    (Bool.rec ⟨by simp, by simp only [cond]; sites, ⟨k.subset (path.1.mem _), turn, by simpa using (slim.1.fits path.1 ()).wide⟩,
        by simpa using! (slim.2.fits slim.2 ()).wide⟩
      ⟨by simp, by simp only [cond]; sites, (W.splits.2.fits _).1, (W.splits.2.fits _).2.trans fun a => le_sup_right.trans (W.root a).2⟩) e] with α size h
  have oB := W.B.on_rel' α t; have oC := W.B.on_co none
  have ch := on_chain (Q := U) (M := W.M 0) (N := W.B.frame none) (W.liesY.mono (by sites)) (W.liesE.mono (by sites)) (by sites) (by sites)
  obtain ⟨Y, y⟩ := exists_term (X := merged W.Y W.E (W.M 0) W.B α t) (c := ⊤) (F := S.ground) (Q := U) (isSlim_mono slim.2 k.subset) ((W.B.stop_eq M).1 ▸ W.B.isCompl none)
    ⟨⟨trivial, trivial⟩, trivial, trivial⟩ ⟨(W.B.stop_eq M).2.1.trans_le rB, by sites, .rfl⟩
    ⟨oC, by dsimp only [merged, Obj.of]; sites, by dsimp only [merged, Obj.of]; sites, Class.top _⟩
  rw [show rk (⊤ : Ω.Sub Unit) = 1 by simp] at y
  have raw {X Z ξ} (x : On Uᶜ X) (z : On Uᶜ Z) (l : ξ ≤ (W.B.frame none).space) (o : On ((W.B.frame none).sites ∪ T.sites) ξ) : exc (Y.top ⊓ X) (Y.rel ⊔ (Z ⊔ ξ)) =
      exc (W.Y.space ⊓ W.E.space ⊓ (W.M 0).space ⊓ X) (chain W.Y W.E (W.M 0) (W.B.frame none) ⊔ W.B.rel α t ⊔ ξ ⊔ Z) := by
    rw [y.exc_eq x z ((W.B.stop_eq M).1 ▸ l) (by rw [(W.B.stop_eq M).2.1]; sites), mul_one]
    refine ((excess_mono₃ le_rfl (sup_le_sup_right inf_le_right _)).antisymm' (quotRank_le_of_inf_le ((inf_le_inf_right _ inf_le_left).trans
      ((inf_chain W.liesY W.liesE (by sites) (by sites) (by sites) (by sites) (by sites)).trans_le (sup_le_sup_left inf_le_right _))))).trans (congrArg _ ?_)
    have := (W.B.rel_le_iff (α := α) (s := t) |>.1 le_rfl).1; clear * - this; order
  refine ⟨Y, y, ?_, fun {Y' V N} g g' y' a b => ?_⟩
  · have := raw (Class.top _) (Class.bot _) bot_le (Class.bot _); simp only [inf_top_eq, sup_bot_eq] at this; exact this.trans_le ((excess_mono₃ le_top le_sup_right).trans size)
  have dp := path.disjoint; have dp' := path.2.2.disjoint
  obtain ⟨R, X, le, o₁, o₂, o₃, small, eq⟩ := exists_root (N := N) y' ((path_mono (F := S.ground) k.subset path).off (by sites)) (by sites) g g'
  rw [eq y.valid (y.stop ▸ isSlim_mono slim.2 k.subset) (by sites), eq valid (isSlim_mono slim.1 k.subset) (by sites), div_right_comm, div_right_comm _ N.unit, ← sub_div, abs_div,
    abs_of_pos N.unit_pos]; refine div_le_div_of_nonneg_right ?_ N.unit_pos.le
  rw [st] at a b dp o₃; clear eq
  obtain ⟨ζ, ξ, l, oζ, oξ, size, eq⟩ := exists_corank (U := U) (R := R) (count.union T.countable) Set.subset_union_left (by sites) (by sites) (by sites) le
  have oS := T.on_space; have oD (Z : Frame Ω G P) := on_D (ψ := (M.cell ()).star) (Set.subset_union_left (s := Z.sites)) (sT.trans Set.subset_union_right)
  replace h := h (M.frame ()) (k.subset (slim.1.mem _)) width (Bool.rec (by simp only [cond]; sites) (by simp only [cond]; sites)) (W.Y.space ⊓ W.E.space ⊓ (W.M 0).space ⊓ T.space)
    (stalk W.Y (W.M 0) ⊔ W.E.space ⊓ W.E.rel ⊔ (W.M 0).D (W.E.frame false) (W.E.cell false) ⊔ ζ) ξ (by sites) (by
      unfold stalk; sites [W.liesY.space, W.liesY.rel, W.liesE.space, W.liesE.rel, on_D (ψ := W.Y.cell ()) (sM.trans Set.subset_union_left)
        ((W.liesY.frame ()).trans Set.subset_union_right), on_D (ψ := W.E.cell false) (sM.trans Set.subset_union_left) ((W.liesE.frame false).trans Set.subset_union_right)])
    (by simp only [Bool.apply_cond Frame.sites, ← Set.union_eq_iUnion]; sites) (le_sup_of_le_right l)
  have ch' := on_chain (Q := U) (M := W.M 0) (N := M.frame ()) (W.liesY.mono (by sites)) (W.liesE.mono (by sites)) (by sites) (by sites)
  have tip : exc ((W.tip M).top ⊓ (T.space ⊓ R.top)) ((W.tip M).rel ⊔ (R.rel ⊔ (M.frame ()).D (T.frame ()) (M.cell ()).star)) = exc
      (W.Y.space ⊓ W.E.space ⊓ (W.M 0).space ⊓ M.space ⊓ (T.space ⊓ R.top)) (chain W.Y W.E (W.M 0) (M.frame ()) ⊔ (R.rel ⊔ (M.frame ()).D (T.frame ()) (M.cell ()).star)) := by
    have c := inf_chain (M := W.M 0) (N := M.frame ()) (Z' := R.rel ⊔ (M.frame ()).D (T.frame ()) (M.cell ()).star) W.liesY W.liesE (by sites) (by sites) (by sites) (Class.bot _)
      (by sites [oD (M.frame ())])
    have lD (Z ψ) : (M.frame ()).D Z ψ ≤ M.space := (Frame.D_le_left ..).trans (space_eq _).1.ge
    rw [(W.mergedStar_target_eq off).1, top_eq]; rw [sup_bot_eq] at c
    refine (excess_mono₃ le_rfl (sup_le_sup_right (inf_le_left.trans inf_le_right) _)).antisymm' (quotRank_le_of_inf_le ((inf_le_inf_right _ inf_le_left).trans ?_))
    dsimp only; rw [inf_right_comm, c, inf_comm _ M.space]; refine (inf_le_inf_left _ (sup_le_sup_left inf_le_right _)).trans ?_
    rw [← sup_assoc, ← sup_assoc, ← inf_sup_assoc_of_le _ (lD ..), inf_comm _ M.space]; exact sup_le_sup_right ((W.mergedStar_target_eq off).2 (by sites [M.on_space])) _
  refine le_of_eq_of_le ?_ (h.trans (mul_le_mul_of_nonneg_left (size.trans_le small) e.le))
  rw [y.stop, edgeDiagonal_eq, edgeDiagonal_eq]; simp only [Pi.one_apply, Cell.about_one, show ∀ Z ψ, (T.frame ()).D Z ψ = Z.D (T.frame ()) ψ.star by simp]
  erw [tip, raw (by sites) (by sites) (Frame.D_le_left ..) (oD _)]
  rw [← inf_assoc _ T.space, ← inf_assoc _ T.space, sup_comm R.rel, ← sup_assoc _ _ R.rel, eq (by sites) (by sites [oD (W.B.frame none)]),
    eq (by sites [M.on_space]) (by sites [oD (M.frame ())]), (space_eq M.toTuple).2.2, (space_eq M.toTuple).1]
  simp only [chain, Fintype.univ_bool, sup_insert, sup_singleton, Bool.cond_true, Bool.cond_false]; congr 3 <;> refine congrArg₂ _ ?_ ?_ <;> ac_rfl

theorem Leads.thin_limit (h : W.Leads U v M p t) (h' : W'.Leads V v M' p' t') {N : Tuple Ω G P Unit} (d : Disjoint (U ∪ sitesOf p) (V ∪ sitesOf p'))
    (n : Disjoint (U ∪ sitesOf p ∪ (V ∪ sitesOf p')) N.sites) (e : 0 < ε) : ∀ᶠ α in G.thin, ∀ g,
      letI ξ := meets (spaces (W.B.stop M :: p) ⊓ N.space ⊓ spaces (W'.B.stop M' :: p')) (links (W.B.stop M) p N 1 ++ links (W'.B.stop M') p' N g)
      |(merged W.Y W.E (W.M 0) W.B α t * (mid (spaces p ⊓ N.space ⊓ spaces p') (W.B.co none ⊔ W'.B.co none) ξ * merged W'.Y W'.E (W'.M 0) W'.B α t')).dim / N.unit /
        W.B.unit α t / W'.B.unit α t' - ((W.tip M).along p).pairing ((W'.tip M').along p') N id 1 id (fun _ => g) / M.unit / M'.unit| ≤ ε := by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt e (((1 + 1) * G.vol (W'.B.width t') + 1 / M.unit) / N.unit)
  filter_upwards [h.thin δ0, h'.thin δ0, Cell.thin_ne_zero] with α ⟨Y, y, _, one⟩ ⟨Y', y', size, two⟩ ne g
  have a := path_mono (F := S.ground) k.subset h.path.2; have b := path_mono (F := S.ground) k.subset h'.path.2
  have s : Y'.IsSlim S.ground v := y'.stop ▸ isSlim_mono h'.slim.2 k.subset
  have eq := pairing_along y.valid y'.valid (y.stop ▸ isSlim_mono h.slim.2 k.subset) s a b d n g
  rw [y.stop, y'.stop, y.two y' (by sites) (by sites [a.disjoint, b.disjoint]) (meets_mem (List.Subset.refl _)), mul_one, mul_one] at eq
  replace one := one 1 (fun _ => g) ((Joint.lists y'.valid).along s b).valid d n
  replace two := two (N := N) g 1 ((Joint.lists h.valid).along (isSlim_mono h.slim.1 k.subset) a).valid d.symm (by rwa [Set.union_comm])
  have along (Y : Term Ω G P Unit Unit) : exc (Y.along p').top (Y.along p').rel ≤ exc Y.top Y.rel := by
    clear * -; induction p' generalizing Y with
    | nil => rfl
    | cons T p i => exact (i _).trans ((quotRank_le_of_inf_le (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))).trans (excess_mono₃ inf_le_left le_rfl))
  have u : 0 < W'.B.unit α t' := have ⟨c, p, e⟩ := W'.B.exists_unit t'; e α ▸ mul_pos p (pow_pos (Cell.area_pos.2 ne) _)
  have n0 := N.unit_pos; have m0 := M.unit_pos
  simp only [← Pi.one_def] at one two
  grw [along, size] at one; grw [excess_le_rk₂, rk_le_one, Term.pairing_comm, Term.pairing_comm (Y := (W'.tip M').along p')] at two
  grw [← eq, abs_sub_le _ (((W.tip M).along p).pairing (Y'.along p') N id 1 id (fun _ => g) / M.unit / W'.B.unit α t'), ← sub_div, abs_div, one,
    div_right_comm _ M.unit, div_right_comm _ M.unit, ← sub_div, abs_div, two, abs_of_pos u, abs_of_pos m0, ← small]
  apply le_of_eq; field_simp

end StarPairWithBundles
end SteinbergForms.ModuleWords
