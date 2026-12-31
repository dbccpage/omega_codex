import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.Defs
import Gln.GaussianModel.SteinbergForms.Cycles.PathPairs

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergForms.Cycle
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι ι' κ n : Type} [MulAction G P] [Fintype ι] [Fintype ι'] [Fintype κ] [Finite n]
  {S : Variety Ω G P} {F : S.Ground} {U V R : Set Site} {v w : ℝ} {M : Tuple Ω G P κ} {π : ι → κ} {g : ι → G} {π' : ι' → κ} {g' : ι' → G}
  {B : Sheaf Ω G P ι} {B' : Sheaf Ω G P ι'}
set_option linter.unusedSectionVars false

theorem Cycle.Term.Valid.on_null {Y : Term Ω G P ι n} (y : Y.Valid F U) (M : Tuple Ω G P κ) (π g) : On (U ∪ M.sites) (Y.null M π g) := by
  rw [Term.null]; sites [y.on_rel, y.on_top, M.on_space, Y.on_path_relations M π g, y.sites]

theorem Cycle.Term.null_le {Y : Term Ω G P ι n} (l : Y.rel ≤ Y.top) : Y.null M π g ≤ Y.top ⊓ M.space.pow n :=
  sup_le (inf_le_inf_right _ l) (inf_le_inf_left _ (pow_mono' ((Y.diagonalSum_le_inf ..).trans inf_le_right)))

theorem Cycle.Term.pairing_eq_ends {Y : Term Ω G P ι Unit} {Y' : Term Ω G P ι' Unit} (y : Y.Valid F U) (y' : Y'.Valid F V) (d : Disjoint U V)
    (m : Disjoint (U ∪ V) M.sites) : Y.pairing Y' M π g π' g' =
      exc (Y.top ⊓ (M.space ⊓ Y'.top).pow _) (Y.ends (M.space ⊓ Y'.top) (Y.edgeDiagonal M π g ⊓ Y'.top ⊔ Y.space ⊓ Y'.null M π' g')) / M.unit := by
  have := y.on_rel; have := y.on_top; have := y.on_source; have := y.sites; have := y'.on_top; have := M.on_space; have := Y.on_path_relations M π g
  have l := (Y.diagonalSum_le_inf M π g).trans inf_le_left
  have e : Y.top ⊓ (Y.edgeDiagonal M π g ⊓ Y'.top ⊔ Y.space ⊓ Y'.null M π' g') = Y.top ⊓ Y.edgeDiagonal M π g ⊓ Y'.top ⊔ Y'.null M π' g' ⊓ Y.top := by
    rw [Term.top, pow_unit, inf_assoc, inf_eq_right.2 (sup_le (inf_le_of_left_le l) inf_le_left), Indep.inf_sup (by sites)
      (by sites [Y.on_space, y'.on_null M π' g']), inf_assoc _ Y.space, inf_eq_right.2 l]; congr 1 <;> ac_rfl
  simp only [pairing, ends, pow_unit, e]; rw [null, pow_unit, pow_unit, Indep.sup_inf (by sites) (by sites), sup_assoc, inf_assoc Y.rel, inf_assoc _ M.space]

namespace Sheaf

@[simp] theorem term_top : B.term.top = B.space := by simp [Term.top, Sheaf.term]

theorem IsOver.valid (h : B.IsOver F) (o : B.LiesOn U) : B.term.Valid F U :=
  ⟨h.mem, h.fits, ⟨F.const.top, F.const.inf (B.const_space h.mem) h.const⟩, o.sites, Class.top _, Class.inf _ o.space o.rel, inf_le_left.trans term_top.ge⟩

theorem term_null : B.term.null M π g = B.null M π g := by
  rw [Term.null, term_top, pow_unit, pow_unit, inf_eq_right.2 (show _ ≤ B.space from (B.term.diagonalSum_le_inf M π g).trans inf_le_left), null, inf_right_comm]; rfl

theorem term_number : B.term.number M π g = B.unit * B.number M π g := by
  rw [Term.number, term_null, term_top, pow_unit, number, ← mul_div_assoc, mul_div_mul_left _ _ B.unit_pos.ne']

theorem term_pairing (h : B.LiesOn U) (h' : B'.LiesOn Uᶜ) (o : B.LiesOn M.sitesᶜ) (o' : B'.LiesOn M.sitesᶜ) :
    B.term.pairing B'.term M π g π' g' = B.unit * B'.unit * (B.mul B' h h').number M (Sum.elim π π') (Sum.elim g g') := by
  have k {ι} [Fintype ι] {Y : Sheaf Ω G P ι} {U X} (h : Y.LiesOn U) (b : On Uᶜ X) (c : On M.sitesᶜ X) (π g) : Y.null M π g ⊓ X = Y.space ⊓ M.space ⊓ Y.rel ⊓ X ⊔
      Finset.univ.sup fun i => Y.space ⊓ M.space ⊓ ((M.frame (π i)).translate (g i)⁻¹).D (Y.frame i) (Y.cell i) ⊓ X := by
    have b : On (U ∪ M.sites)ᶜ X := by sites
    have a : On (U ∪ M.sites) _ := Class.inf _ (On.inl h.space) (On.inr M.on_space)
    have d (i) := Class.inf _ a (On.mono (((M.frame (π i)).translate (g i)⁻¹).on_D (Y.frame i) (Y.cell i))
      (Set.union_subset ((M.subset_sites _).trans Set.subset_union_right) ((h.frame i).trans Set.subset_union_left)))
    rw [null, Indep.sup_inf (On.indep_compl (Class.inf _ a (On.inl h.rel)) b) (On.indep_compl (Class.finsetSup _ fun i _ => d i) b),
      finsetSup_inf fun i => On.indep_compl (d i) b]
  have e : (B.mul B' h h').null M (Sum.elim π π') (Sum.elim g g') = B.null M π g ⊓ B'.space ⊔ B'.null M π' g' ⊓ B.space := by
    rw [k h h'.space o'.space, k h' (by simpa using h.space) o.space, sup_sup_sup_comm, null]; congr 1
    · rw [mul_toTuple, Tuple.sum_space, inf_right_comm, inf_eq_right.2 (show (B.mul B' h h').rel ≤ _ from
        sup_le (inf_le_inf_right _ inf_le_left) (inf_le_inf_left _ inf_le_left)), mul_rel, Indep.sup_inf]
      · congr 1 <;> ac_rfl
      all_goals sites [o.rel, o.space, o'.rel, o'.space, M.on_space]
    · rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]; congr 1 <;> refine Finset.sup_congr rfl fun i _ => ?_ <;> simp <;> ac_rfl
  rw [Term.pairing, number, e, term_null, term_null, term_top, term_top, mul_toTuple, Tuple.sum_space, Tuple.sum_unit, inf_right_comm B.space, ← mul_div_assoc,
    mul_div_mul_left _ _ (mul_pos B.unit_pos B'.unit_pos).ne']

theorem exists_move_mul (h : B.LiesOn U) (h' : B'.LiesOn Uᶜ) : ∃ s, (B.mul B' h h').move s = B.box B' := by
  have key {V s} (k : B.LiesOn V) (k' : (B'.move s).LiesOn Vᶜ) : ∃ t, (B.mul B' h h').move t = B.mul _ k k' := by
    obtain ⟨A, a, o⟩ := B.exists_liesOn; obtain ⟨A', a', o'⟩ := B'.exists_liesOn
    have j : B'.LiesOn (s ⁻¹' Vᶜ) := by
      convert k'.move s⁻¹; exacts [Sheaf.ext (by ext1; simp) rfl (by simp [← perm_mul, perm_one]), (s.image_symm_eq_preimage _).symm]
    obtain ⟨t, e, e'⟩ := Site.exists_glue₂ (S := A ∩ (U ∩ V)) (T := A' ∩ (Uᶜ ∩ s ⁻¹' Vᶜ)) (a.mono Set.inter_subset_left) (a'.mono Set.inter_subset_left) 1 s
      (Set.disjoint_left.2 fun _ a b => b.2.1 a.2.1) (Set.disjoint_left.2 (by rintro _ ⟨_, a, rfl⟩ ⟨_, b, e⟩; exact b.2.2 (e ▸ a.2.2)))
    have x := (o.inter (h.inter k)).move_eq e
    have o' := o'.inter (h'.inter j)
    have y : B'.move t = B'.move s := Sheaf.ext (funext fun i => Frame.move_congr _ fun a m => e' a (o'.frame i m)) rfl (On.congr o'.rel e')
    refine ⟨t, Sheaf.ext (funext (Sum.forall.2 ⟨fun i => congr(($x).frame i), fun i => congr(($y).frame i)⟩)) rfl ?_⟩
    rw [mul_rel, ← y]; conv_rhs => rw [← x]
    simp
  exact key _ _

structure Represents (B : Sheaf Ω G P ι) (Y : Term Ω G P ι n) (F : S.Ground) (U : Set Site) : Prop where
  stop : B.term.toStop = Y.toStop
  isOver : B.IsOver F
  liesOn : B.LiesOn U
  valid : Y.Valid F U
  exc_eq {E ξ} : On Uᶜ E → On (Uᶜ ∪ Y.sites) ξ → ξ ≤ E → exc (Y.top ⊓ E.pow _) (Y.ends E ξ) = Nat.card n * exc (B.term.top ⊓ E.pow _) (B.term.ends E ξ)

theorem IsOver.represents (h : B.IsOver F) (o : B.LiesOn U) : B.Represents B.term F U := ⟨rfl, h, o, h.valid o, by simp⟩

namespace Represents

theorem number {Y : Term Ω G P ι n} (r : B.Represents Y F U) (d : Disjoint U M.sites) : Y.number M π g = Nat.card n * B.unit * B.number M π g := by
  rw [mul_assoc, ← term_number, Term.number, Term.number, ← mul_div_assoc, Term.null, Term.null, r.stop]
  exact congrArg (· / _) (r.exc_eq (by sites [M.on_space]) (by sites [Y.on_path_relations M π g]) ((Y.diagonalSum_le_inf ..).trans inf_le_right))

variable {Y : Term Ω G P ι Unit} {Y' : Term Ω G P ι' Unit}

theorem pairing_left (r : B.Represents Y F U) (y : Y'.Valid F V) (d : Disjoint U V) (m : Disjoint (U ∪ V) M.sites) :
    Y.pairing Y' M π g π' g' = B.term.pairing Y' M π g π' g' := by
  rw [Term.pairing_eq_ends r.valid y d m, Term.pairing_eq_ends (r.isOver.valid r.liesOn) y d m, r.stop, r.exc_eq (by sites [M.on_space, y.on_top])
    (by sites [Y.on_path_relations M π g, y.on_top, y.on_null M π' g', Y.on_space]) (sup_le (inf_le_inf_right _ ((Y.diagonalSum_le_inf ..).trans inf_le_right))
      (inf_le_of_right_le ((Term.null_le y.rel_le).trans (by simp))))]; simp

theorem pairing (r : B.Represents Y F U) (r' : B'.Represents Y' F V) (d : Disjoint U V) (m : Disjoint (U ∪ V) M.sites) {p}
    (h : (B.box B').HasPoly S (Sum.elim π π') (Sum.elim g g') w p) (f : ∀ k, M.frame k ∈ S.frames) (l : ∀ k a, w ≤ (M.frame k).width a) :
    Y.pairing Y' M π g π' g' = B.unit * B'.unit * p.eval fun k => (M.frame k.1).width k.2 := by
  have o := r.liesOn.mono (V := M.sitesᶜ) (by sites); have o' := r'.liesOn.mono (V := M.sitesᶜ) (by sites)
  obtain ⟨s, e⟩ := exists_move_mul r.liesOn (r'.liesOn.mono d.subset_compl_left)
  rw [← e] at h
  rw [r.pairing_left r'.valid d m, Term.pairing_comm, r'.pairing_left (r.isOver.valid r.liesOn) d.symm (by sites), Term.pairing_comm,
    term_pairing r.liesOn (r'.liesOn.mono d.subset_compl_left) o o', h.of_move M f l (LiesOn.mul r.liesOn (r'.liesOn.mono d.subset_compl_left) o o')]

end Represents
end Sheaf

namespace Cycle.Term
variable [IsRich Ω] [S.Smooth] {Y : Term Ω G P ι n}

theorem IsGood.exists_bundle [Nonempty n] (h : Y.IsGood F v) (y : Y.Valid F U) (u : U.Countable) (r : R.Countable) (d : Disjoint U R) :
    ∃ (B : Sheaf Ω G P ι) (V : Set Site), B.IsBundle F (reach G ι (max v S.bound)) ∧ V.Countable ∧ Disjoint V R ∧ B.Represents Y F V := by
  obtain ⟨X, f, b, -, o, s, e⟩ := h.exists_sheaf y
  obtain ⟨A, a, c, o⟩ : ∃ A ⊆ Y.sitesᶜ, A.Countable ∧ On A f.graph := have ⟨A, a, c, h⟩ := o; ⟨A, a, c, A, le_rfl, c, h⟩
  obtain ⟨t, fix, k⟩ := exists_perm_disjoint u c r d.symm
  have os := On.mono Y.on_space y.sites
  replace s := congr(perm t $s); replace e := congr(perm t $e); replace o := On.image o t
  have top : perm t (⊤ : Ω.Sub n) = ⊤ := by simp
  have pow (Q : Ω.Sub Unit) : perm t (Q.pow n) = (perm t Q).pow n := by simp
  simp only [Lin.Map.range, Hom.map_image, top, pow, Hom.map_inf, Hom.map_preimage, On.fixed os fix, On.fixed y.on_rel fix,
    On.fixed (On.mono y.on_source Set.sdiff_subset) fix, Hom.map_graph] at s e o
  generalize (perm t : Emb Ω Ω).onMap f = f at s e o
  have j : Disjoint (t '' A) Y.sites := Set.disjoint_left.2 (by rintro _ ⟨x, m, rfl⟩ k; exact a m (t.injective (fix _ (y.sites k)) ▸ k))
  have b : (Sheaf.mk Y.toTuple Y.cell (perm t X)).IsBundle F (reach G ι (max v S.bound)) := by
    convert b.move t using 1; exact Sheaf.ext (funext fun i => (Frame.move_eq_self (Y.frame i) fun a m => fix a (y.sites (Y.subset_sites i m))).symm) rfl rfl
  have ox : On (U ∪ t '' A) (perm t X) := by
    have : On (U ∪ t '' A) ((perm t X).pow n) := e ▸ Class.inf _ (Class.pow _ (On.inl os)) (Class.HasMap.preimage (On.inr o) (On.inl y.on_rel))
    convert Class.comap _ (f := .pull fun _ => ()) this; ext; simp
  refine ⟨_, U ∪ t '' A, b, u.union (c.image t), d.union_left k.symm, rfl, b.isOver,
    ⟨fun i => (Y.subset_sites i).trans (y.sites.trans Set.subset_union_left), ox⟩, y.mono Set.subset_union_left, fun {E ξ} oe oξ l => ?_⟩
  generalize perm t X = X at *; generalize t '' A = A at *
  have := Y.on_space; have := y.sites
  have i {Q} (q : On ((U ∪ A)ᶜ ∪ Y.sites) Q) : f.image ((Y.space ⊓ Q).pow n) = Y.top ⊓ Q.pow n := by
    rw [← top_inf_eq (Lin.Sub.pow ..), image_inf_pow (by sites) .top_left, s, pow_inf', Term.top, inf_assoc]
  have x : (Y.space ⊓ X).pow n = Y.space.pow n ⊓ f.preimage Y.rel := by rw [pow_inf', e, inf_left_idem]
  have p : (Y.space ⊓ X ⊓ E ⊔ Y.space ⊓ ξ).pow n = (Y.space ⊓ E).pow n ⊓ f.preimage Y.rel ⊔ (Y.space ⊓ ξ).pow n := by
    rw [pow_sup, pow_inf', x, inf_right_comm, ← pow_inf']
  have q : f.image ((Y.space ⊓ X ⊓ E ⊔ Y.space ⊓ ξ).pow n) = Y.ends E ξ := by
    rw [p, f.image_sup, f.image_inf_preimage, i (On.inl oe), i oξ, inf_right_comm, inf_eq_right.2 y.rel_le]; rfl
  have le : Y.space ⊓ X ⊓ E ⊔ Y.space ⊓ ξ ≤ Y.space ⊓ E := sup_le (inf_le_inf_right _ inf_le_left) (inf_le_inf_left _ l)
  have r₁ := f.rk_exact ((Y.space ⊓ E).pow n); have r₂ := f.rk_exact ((Y.space ⊓ X ⊓ E ⊔ Y.space ⊓ ξ).pow n)
  rw [le_antisymm (inf_le_inf_right f.ker (pow_mono' le)) (le_inf (p ▸ le_sup_of_le_left (inf_le_inf_left _ (f.preimage_mono bot_le))) inf_le_right)] at r₂
  rw [← q, ← i (On.inl oe), excess_of_ge₂ (f.image_mono (pow_mono' le)), ends, Sheaf.term_top, pow_unit, pow_unit]
  erw [excess_of_ge₂ le]; rw [rk_pow] at r₁ r₂; linarith

end Cycle.Term
end SteinbergForms
