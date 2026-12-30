import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.AlternatingSums
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.ApproximateDiagramChase
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryMapLaws

noncomputable section
namespace SteinbergForms.Cycle.Joint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {U V R : Set Site} {v η : ℝ}
  {Y Y' : Term Ω G P Unit Unit} {N : Tuple Ω G P Unit} {T T' : Stop Ω G P Unit} {l l' : List (Stop Ω G P Unit)} {f f' : Ω.Map Unit Unit}
  {s : List (Ω.Sub Unit)} {W X ρ : Ω.Sub Unit}
set_option linter.unusedSectionVars false

theorem links_cons {g} : links T (T' :: l) N g = T.edgeDiagonal T'.toTuple id 1 :: links T' l N g := by rw [links, List.getLastD_cons]; rfl

theorem on_links {g D} (m : D ∈ links T l N g) : On (T.sites ∪ sitesOf l ∪ N.sites) D := by
  induction l generalizing T with
  | nil => simpa [show D = _ from List.mem_singleton.1 m] using T.on_path_relations ..
  | cons A l i => rw [links_cons] at m; rw [sitesOf_cons]; obtain _ | ⟨_, m⟩ := m; exacts [by sites [T.on_path_relations A.toTuple id 1], by sites [i m]]

theorem distributes_links [IsRich Ω] [S.Smooth] {T : Bool → Stop Ω G P Unit} {l : Bool → List _} (p : ∀ b, IsPath F v N.sites (T b :: l b))
    (d : Disjoint (sitesOf (T true :: l true)) (sitesOf (T false :: l false))) (n : N.frame () ∈ S.frames) (w : ∀ a, 1 ≤ (N.frame ()).width a) (g : Bool → G) :
    Distributes ((spaces (T true :: l true) ⊓ N.space ⊓ spaces (T false :: l false) ⊓ ·) ''
      {D | D ∈ ⊥ :: (links (T true) (l true) N (g true) ++ links (T false) (l false) N (g false))}) := by
  classical
  let E := Σ b, Fin ((l b).length + 1)
  let X (e : E) := (T e.1 :: l e.1).get e.2
  have s (e : E) := (p e.1).pairwise.1 (X e) (List.get_mem ..)
  let A := Option.elim' (N.frame ()) (X · |>.frame ())
  let W : Forest G (Option E) E := ⟨fun e => if h : e.2 < (l e.1).length then some ⟨e.1, e.2 + 1, by omega⟩ else none, some,
    fun e => ((X e).cell ()).about (if e.2 < (l e.1).length then 1 else g e.1), Option.some_injective _,
    Option.elim' 0 fun e => (l e.1).length + 1 - e.2, fun e => by split <;> simp <;> omega⟩
  have wide : W.Wide S.toFrames A := by
    refine ⟨⟨Option.rec n fun e => F.subset ((s e).1.mem _), ?_⟩, fun e => ⟨1, (if e.2 < (l e.1).length then 1 else g e.1)⁻¹, .inl fun u m => (s e).1.small ()
      (by simpa [W, Cell.supp_about_eq] using m)⟩, fun x a => ?_⟩
    · rintro (_ | ⟨b, i⟩) (_ | ⟨c, j⟩) h <;> simp only [A, Option.elim'_some, Option.elim'_none, ← sites_eq]
      exact (h rfl).elim; exact (s _).2; exact (s _).2.symm
      obtain rfl | k := eq_or_ne b c
      · exact (show i ≠ j by grind).lt_or_gt.elim (List.pairwise_iff_get.1 (p b).pairwise.2 _ _) fun h => (List.pairwise_iff_get.1 (p b).pairwise.2 _ _ h).symm
      have sub {l : List (Stop Ω G P Unit)} : ∀ T ∈ l, T.sites ⊆ sitesOf l := by induction l <;> simp; grind
      exact Disjoint.mono (sub _ (List.get_mem ..)) (sub _ (List.get_mem ..)) (by cases b <;> cases c; exacts [(k rfl).elim, d.symm, d, (k rfl).elim])
    have c : Finset.card {e | W.src e = x ∨ W.tip e = x} ≤ 2 := Finset.card_le_card_of_injOn (t := (.univ : Finset Bool)) (fun e => x.elim e.1 fun y => decide (e = y)) (by simp [Set.MapsTo]) (by
      rintro ⟨b, i, _⟩ h ⟨c, j, _⟩ k
      have ext {b c i j h k} : (⟨b, i, h⟩ : E) = ⟨c, j, k⟩ ↔ b = c ∧ i = j := ⟨by rintro ⟨⟩; simp, by rintro ⟨rfl, rfl⟩; rfl⟩
      obtain _ | ⟨d, n, _⟩ := x <;> simp [W, ext] at h k ⊢ <;> grind)
    refine le_trans ?_ (show 1 ≤ (A x).width a from x.rec (w a) fun e => ((s e).1.width () a).1)
    simp only [Forest.load, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    exact (Finset.sum_le_card_nsmul _ _ (1 / 2) fun e _ => by simp only [W, Cell.peak_about]; linarith [(s e).1.peak () a]).trans
      ((nsmul_le_nsmul_left (by simp) (by convert c)).trans (by norm_num))
  have e : Frame.joint A = spaces (T true :: l true) ⊓ N.space ⊓ spaces (T false :: l false) := eq_of_forall_le_iff fun Z => by
    rw [le_inf_iff, le_inf_iff, le_spaces, le_spaces, List.forall_mem_iff_get, List.forall_mem_iff_get]
    simp only [Frame.joint, Finset.le_inf_iff, Finset.mem_univ, true_imp_iff, Option.forall, E, Sigma.forall, Bool.forall_bool, space_eq]
    exact ⟨fun h => ⟨⟨h.2.2, h.1⟩, h.2.1⟩, fun h => ⟨h.1.2, h.2, h.1.1⟩⟩
  have key {T : Stop Ω G P Unit} {l g D} (m : D ∈ links T l N g) : ∃ j : Fin (l.length + 1), (if h : j < l.length then l[j].frame () else N.frame ()).D
      (((T :: l).get j).frame ()) ((((T :: l).get j).cell ()).about (if j < l.length then 1 else g)) = D := by
    induction l generalizing T with
    | nil => exact ⟨0, by simp [show D = _ from List.mem_singleton.1 m, diagonalSum_eq_translate, Frame.D_translate_left]⟩
    | cons A l i => rw [links_cons] at m; obtain _ | ⟨_, m⟩ := m; exacts [⟨0, by simp [diagonalSum_eq_translate]⟩, have ⟨j, h⟩ := i m; ⟨j.succ, by simpa using h⟩]
  refine wide.distributes.mono ?_
  rw [← e]; rintro _ ⟨D, _ | ⟨_, m⟩, rfl⟩; simp
  obtain ⟨b, m⟩ : ∃ b, D ∈ links (T b) (l b) N (g b) := (List.mem_append.1 m).elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨j, rfl⟩ := key m
  exact .inr (.inr ⟨⟨b, j⟩, by simp only [Forest.diag, W]; split <;> rfl⟩)

theorem rk_image_eq (k : ρ ≤ f.ker) (h : ∀ x ∈ X, x - f x ∈ ρ) (l : W ≤ X) : rk (f.image W) = exc W ρ := by
  rw [f.rk_image, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2
  exact le_antisymm (fun x m => ⟨m.1, by simpa [show f x = 0 by simpa using m.2] using h x (l m.1)⟩) (inf_le_inf_left _ k)

theorem almost_of_modular {C E Z : Ω.Sub Unit} {ls : List _} (d : Distributes ((E ⊓ ·) '' {D | D ∈ ⊥ :: ls})) (e : On U E) (o : ∀ D ∈ ls, On U D) (c : On Uᶜ C)
    (k : ρ ≤ f.ker) (h : ∀ x ∈ C ⊓ E, x - f x ∈ ρ) (r : ∀ ξ, On U ξ → exc (C ⊓ E) (ρ ⊔ ξ ⊓ C) = exc (C ⊓ E) (ρ ⊔ ξ))
    (m : Modular E ls η fun ξ => exc (C ⊓ E) (ρ ⊔ ξ)) (i : ∀ x ∈ s, ∃ D ∈ ls, f.image (C ⊓ E ⊓ D) = Z ⊓ x) : Almost Z s η := by
  obtain ⟨L, l, d⟩ := d
  have sub := latticeClosure_min l L.isSublattice
  have p : latticeClosure ((E ⊓ ·) '' {D | D ∈ ⊥ :: ls}) ⊆ {ξ | On U ξ ∧ ξ ≤ E} := latticeClosure_min
    (Set.image_subset_iff.2 fun D m => ⟨Class.inf _ e (List.forall_mem_cons.2 ⟨Class.bot _, o⟩ D m), inf_le_left⟩)
    ⟨fun _ a _ b => ⟨Class.sup _ a.1 b.1, sup_le a.2 b.2⟩, fun _ a _ b => ⟨Class.inf _ a.1 b.1, inf_le_of_left_le a.2⟩⟩
  have sup {a b} (x : On U a) (y : On U b) : f.image (C ⊓ (a ⊔ b)) = f.image (C ⊓ a) ⊔ f.image (C ⊓ b) := by rw [Indep.inf_sup (by sites) (by sites), f.image_sup]
  have rank {a} (x : On U a ∧ a ≤ E) : rk (f.image (C ⊓ a)) = exc (C ⊓ E) ρ - exc (C ⊓ E) (ρ ⊔ a) := by
    have := Minors.Modules.excess_add_excess₂ (C ⊓ E) (C ⊓ a) ρ
    rw [sup_eq_left.2 (inf_le_inf_left C x.2), sup_comm] at this
    rw [rk_image_eq k h (inf_le_inf_left _ x.2), ← r a x.1, inf_comm a]; linarith
  refine almost_of_map (.ofIsSublattice _ isSublattice_latticeClosure) (fun a x b y c z => d a (sub x) b (sub y) c (sub z)) (subset_latticeClosure ⟨⊥, by simp⟩)
    (fun a => f.image (C ⊓ a)) (by simp) (fun a x b y => sup (p x).1 (p y).1) (fun a x b y => ?_)
    fun x m => have ⟨D, j, h⟩ := i x m; ⟨_, subset_latticeClosure ⟨D, .tail _ j, rfl⟩, by rw [← h, inf_assoc]⟩
  have u := rank (p (isSublattice_latticeClosure.1 x y)); rw [sup (p x).1 (p y).1] at u
  rw [excess_of_ge₂ (le_inf (by gcongr; exact inf_le_left) (by gcongr; exact inf_le_right))]
  linarith [m a x b y, rank (p x), rank (p y), rank (p (isSublattice_latticeClosure.2 x y)), rk_sup_add_inf (f.image (C ⊓ a)) (f.image (C ⊓ b))]

structure Squeezes (f : Ω.Map Unit Unit) (Y : Term Ω G P Unit Unit) (F : S.Ground) (U : Set Site) : Prop where
  valid : Y.Valid F U
  const : F.const f.graph
  on : On U f.graph
  mem (x) : f x ∈ Y.top
  ker : Y.rel ≤ f.ker
  sub : ∀ x ∈ Y.top, x - f x ∈ Y.rel

def squeeze (f : Ω.Map Unit Unit) (Y : Term Ω G P Unit Unit) (T : Stop Ω G P Unit) : Term Ω G P Unit Unit :=
  ⟨T, f.image Y.top, f.image (Y.top ⊓ Y.edgeDiagonal T.toTuple id 1)⟩

theorem exists_squeezes (y : Y.Valid F U) (n : ¬R.Countable) : ∃ f, ∃ A ⊆ R, A.Countable ∧ Squeezes f Y F (U ∪ A) := by
  obtain ⟨f, c, m, k, s⟩ := (Split.roomy_zone F.rich (U := U ∪ R) fun c => n (c.mono Set.subset_union_right)).exists_section (f := 1) .one
    (A := Y.top) (B := Y.rel) ⟨y.const_top, On.inl y.on_top⟩ ⟨y.const.2, On.inl y.on_rel⟩
  obtain ⟨A, l, a, o⟩ := On.exists_countable c.2
  exact ⟨f, A ∩ R, Set.inter_subset_right, a.mono Set.inter_subset_left, y.mono Set.subset_union_left, c.1, On.mono o (by grind), m, fun x m => by simp [k x m],
    fun x m => s x (le_sup_right (a := Y.rel) (by simpa))⟩

theorem squeeze_top : (squeeze f Y T).top = f.image Y.top ⊓ T.space := by simp [squeeze, Term.top]

namespace Squeezes
variable (h : Squeezes f Y F U)
include h

theorem rk_eq : rk (f.image Y.top) = exc Y.top Y.rel := rk_image_eq h.ker h.sub le_rfl
theorem image (o : On Uᶜ W) : f.image (Y.top ⊓ W) = f.image Y.top ⊓ W := image_inf (On.indep_compl h.on o) (On.indep_compl h.valid.on_top o)

theorem squeeze_valid (s : Y.IsSlim F v) (t : T.IsSlim F v) (d : Disjoint U T.sites) : (squeeze f Y T).Valid F (U ∪ T.sites) :=
  have y := h.valid
  ⟨t.mem, t.fits t, ⟨Class.HasMap.image h.const y.const_top, Class.HasMap.image h.const
    (F.const.inf y.const_top (Y.const_starRelations _ _ _ y.mem t.mem (d.mono_left y.sites) y.fits (s.fits t)))⟩, Set.subset_union_right,
    On.mono (Class.HasMap.image h.on y.on_top) (Set.subset_sdiff.2 ⟨Set.subset_union_left, d⟩),
    Class.HasMap.image (On.inl h.on) (by sites [y.on_top, y.sites, Y.on_path_relations T.toTuple id 1]), by
      rw [squeeze_top, ← h.image (by sites [T.on_space])]; exact f.image_mono (inf_le_inf_left _ ((Y.diagonalSum_le_inf ..).trans inf_le_right))⟩

theorem image_inf_relations_eq_squeeze_rel (d : Disjoint U T.sites) (o : On (U ∪ T.sites)ᶜ W) :
    f.image (Y.top ⊓ (T.space ⊓ W) ⊓ Y.edgeDiagonal T.toTuple id 1) = f.image Y.top ⊓ (T.space ⊓ W) ⊓ (squeeze f Y T).rel := by
  refine le_antisymm (le_inf ((f.image_mono inf_le_left).trans (h.image (by sites [T.on_space])).le) (f.image_mono (inf_le_inf_right _ inf_le_left))) ?_
  refine le_trans (b := (squeeze f Y T).rel ⊓ W) (fun x m => ⟨m.2, m.1.2.2⟩) ((image_inf (f := f) (A := Y.top ⊓ Y.edgeDiagonal T.toTuple id 1) (B := W)
    (by sites [h.on]) (by sites [h.valid.on_top, h.valid.sites, Y.on_path_relations T.toTuple id 1])).ge.trans
    (f.image_mono fun x m => ⟨⟨m.1.1, (Y.diagonalSum_le_inf _ _ _ m.1.2).2, m.2⟩, m.1.2⟩))

theorem dot_eq (t : Y.IsSlim F v) (p : IsPath F v U (T :: l)) (z : Y'.Valid F V) (d : Disjoint (U ∪ T.sites ∪ sitesOf l) V)
    (n : Disjoint (U ∪ T.sites ∪ sitesOf l ∪ V) N.sites) (g) : dot (Y.along (T :: l)) Y' N g = dot ((squeeze f Y T).along l) Y' N g := by
  have y := h.valid; have d₁ := p.2.1; have d₂ := p.2.2.disjoint
  have key {W s} (w : On (U ∪ T.sites)ᶜ W) (o : ∀ x ∈ s, On Uᶜ x) :
      co (Y.top ⊓ (T.space ⊓ W)) (Y.rel :: Y.edgeDiagonal T.toTuple id 1 :: s) = co (f.image Y.top ⊓ (T.space ⊓ W)) ((squeeze f Y T).rel :: s) := by
    have u : On Uᶜ (T.space ⊓ W) := by sites [T.on_space]
    have e : meets (f.image Y.top ⊓ (T.space ⊓ W)) ((squeeze f Y T).rel :: s) = f.image (meets (Y.top ⊓ (T.space ⊓ W)) (Y.edgeDiagonal T.toTuple id 1 :: s)) := by
      simp only [meets, pow_unit, f.image_sup, h.image_inf_relations_eq_squeeze_rel d₁ w]; congr 1
      induction s with
      | nil => simp
      | cons x s i => rw [List.forall_mem_cons] at o; simp only [meets, pow_unit, f.image_sup, i o.2]; rw [inf_assoc Y.top, h.image (Class.inf _ u o.1), inf_assoc]
    rw [co, co, e, ← h.image u, meets, pow_unit, excess_of_ge₂ (f.image_mono (meets_le _)), rk_image_eq h.ker h.sub inf_le_left,
      rk_image_eq h.ker h.sub ((meets_le _).trans inf_le_left), sup_comm, inf_comm _ Y.rel, excess_sup_inf le_rfl (meets_le _), eq_sub_iff_add_eq,
      Minors.Modules.excess_add_excess₂, sup_eq_left.2 (meets_le _)]
  rw [dot, dot, Term.along_cons, (((lists y).hang (y.hang t p.1 d₁) d₁).along p.1 p.2.2).pairing (lists z) d n,
    ((lists (h.squeeze_valid t p.1 d₁)).along p.1 p.2.2).pairing (lists z) d n]
  simp only [Term.along_top, Term.along_toStop, Term.hang_top, squeeze_top, pow_unit, inf_assoc]
  refine congrArg (· / _) (key (by sites [on_spaces l, N.on_space, z.on_top]) fun x m => ?_)
  obtain m | rfl | rfl : x ∈ links T l N g.1 ∨ x = Y'.rel ∨ x = Y'.edgeDiagonal N id fun _ => g.2 := by simp [links] at m ⊢; tauto
  exacts [by sites [on_links m], by sites [z.on_rel], by sites [Y'.on_path_relations N id fun _ => g.2, z.sites]]

theorem excess_sup_inf_source_eq {A B ξ : Ω.Sub Unit} (a : A ≤ Y.source) (o : On (Uᶜ ∪ Y.sites) ξ) (b : On Uᶜ B) : exc A (Y.rel ⊔ ξ ⊓ Y.source ⊔ B) = exc A (Y.rel ⊔ ξ ⊔ B) :=
  exc_sup_inf_sup_of_indep a (h.valid.rel_le.trans inf_le_left) (by sites [h.valid.on_source]) (by sites [h.valid.on_source])

theorem images (h' : Squeezes f' Y' F V) (p : IsPath F v U (T :: l)) (p' : IsPath F v V (T' :: l')) (d : Disjoint (U ∪ T.sites ∪ sitesOf l) (V ∪ T'.sites ∪ sitesOf l'))
    (n : Disjoint (U ∪ T.sites ∪ V) N.sites) (g) : ∀ x ∈ (squeeze f Y T).rel :: links T l N g, ∃ D ∈ links Y.toStop (T :: l) N g,
      (f * f').image (Y.source ⊓ Y'.source ⊓ (Y.space ⊓ (T.space ⊓ spaces l) ⊓ N.space ⊓ (Y'.space ⊓ (T'.space ⊓ spaces l'))) ⊓ D) =
        ((squeeze f Y T).along l).top ⊓ N.space ⊓ ((squeeze f' Y' T').along l').top ⊓ x := by
  have d₁ := p.2.1; have := p.2.2.disjoint; have := p'.2.1; have := p'.2.2.disjoint
  have := h.valid.sites; have := h.valid.on_top; have := T.on_space; have := T'.on_space; have := N.on_space; have := on_spaces l; have := on_spaces l'
  have := Class.HasMap.image h'.on h'.valid.on_top
  let W := spaces l ⊓ N.space ⊓ (f'.image Y'.top ⊓ T'.space ⊓ spaces l')
  have o : On (U ∪ T.sites)ᶜ W := by unfold W; sites
  have k (D) (m : D ∈ links Y.toStop (T :: l) N g) : f'.image (Y.source ⊓ Y'.source ⊓ (Y.space ⊓ (T.space ⊓ spaces l) ⊓ N.space ⊓ (Y'.space ⊓ (T'.space ⊓ spaces l'))) ⊓ D) =
      Y.top ⊓ (T.space ⊓ W) ⊓ D := by
    have := on_links m; rw [sitesOf_cons] at this
    convert h'.image (W := Y.top ⊓ T.space ⊓ spaces l ⊓ N.space ⊓ T'.space ⊓ spaces l' ⊓ D) (by sites) using 1
    exacts [congrArg _ (by simp only [Term.top, pow_unit]; ac_rfl), by unfold W; ac_rfl]
  rw [show ((squeeze f Y T).along l).top ⊓ N.space ⊓ ((squeeze f' Y' T').along l').top = f.image Y.top ⊓ (T.space ⊓ W) by simp [Term.along_top, squeeze_top, W, inf_assoc]]
  simp only [show f * f' = f.comp f' from rfl, Lin.Map.image_comp]; rw [links_cons] at k ⊢
  exact List.forall_mem_cons.2 ⟨⟨_, .head _, by rw [k _ (.head _), h.image_inf_relations_eq_squeeze_rel d₁ o]⟩,
    fun D m => ⟨D, .tail _ m, by rw [k D (.tail _ m), inf_assoc, h.image (by clear_value W; sites [on_links m]), ← inf_assoc]⟩⟩

variable [IsRich Ω] [S.Smooth] (t : Y.IsSlim F v) (p : IsPath F v U (T :: l))
include t p

theorem almost (m : Modular (spaces (Y.toStop :: T :: l)) (edges Y.toStop (T :: l)) η fun ξ => exc (Y.top ⊓ spaces (T :: l)) (Y.rel ⊔ ξ)) :
    Almost ((squeeze f Y T).along l).top ((squeeze f Y T).rel :: edges T l) η := by
  have y := h.valid; have d₁ := p.2.1; have d₂ := p.2.2.disjoint
  have e : Y.source ⊓ spaces (Y.toStop :: T :: l) = Y.top ⊓ (T.space ⊓ spaces l) := by simp [Term.top, inf_assoc]
  refine almost_of_modular (C := Y.source) (IsPath.distributes (U := ∅) ⟨t, by simp, p.anti (by simpa using y.sites)⟩) (on_spaces _) (fun _ => on_edges)
    (by simp only [sitesOf_cons]; sites [y.on_source]) h.ker (fun x m => h.sub x (e ▸ m).1)
    (fun ξ o => by simpa using h.excess_sup_inf_source_eq inf_le_left (by simp only [sitesOf_cons] at o; sites) (Class.bot _)) (e ▸ m) ?_
  rw [e, Term.along_top, squeeze_top, pow_unit, inf_assoc _ T.space]
  exact List.forall_mem_cons.2 ⟨⟨_, .head _, h.image_inf_relations_eq_squeeze_rel d₁ (by sites [on_spaces l])⟩,
    fun D m => ⟨D, .tail _ m, by rw [inf_assoc, h.image (by sites [on_spaces l, T.on_space, on_edges m]), ← inf_assoc]⟩⟩

theorem almost₂ (h' : Squeezes f' Y' F V) (t' : Y'.IsSlim F v) (p' : IsPath F v V (T' :: l')) (d : Disjoint (U ∪ sitesOf (T :: l)) (V ∪ sitesOf (T' :: l')))
    (n : Disjoint (U ∪ sitesOf (T :: l) ∪ (V ∪ sitesOf (T' :: l'))) N.sites) (mem : N.frame () ∈ S.frames) (w : ∀ a, 1 ≤ (N.frame ()).width a) {g}
    (m : letI E := spaces (Y.toStop :: T :: l) ⊓ N.space ⊓ spaces (Y'.toStop :: T' :: l')
      Modular E (links Y.toStop (T :: l) N 1 ++ links Y'.toStop (T' :: l') N g) η fun ξ => exc (Y.top ⊓ E ⊓ Y'.top) (Y.rel ⊔ ξ ⊔ Y'.rel)) :
    Almost (((squeeze f Y T).along l).top ⊓ N.space ⊓ ((squeeze f' Y' T').along l').top)
      ((squeeze f Y T).rel :: links T l N 1 ++ (squeeze f' Y' T').rel :: links T' l' N g) η := by
  have y := h.valid; have z := h'.valid; have d₁ := p.2.1; have d₂ := p.2.2.disjoint; have d₃ := p'.2.1; have d₄ := p'.2.2.disjoint
  have := y.sites; have := z.sites; have := T.on_space; have := T'.on_space; have := N.on_space; have := on_spaces l; have := on_spaces l'
  simp only [sitesOf_cons] at d n
  have comm : f * f' = f' * f := SteinbergRankThree.commute_of_indep (On.indep h.on h'.on (by sites))
  have dist := distributes_links (F := F) (v := v) (N := N) (T := (cond · Y.toStop Y'.toStop)) (l := (cond · (T :: l) (T' :: l')))
    (Bool.rec ⟨t', by simp only [cond]; sites, p'.off (by rw [sitesOf_cons]; sites)⟩ ⟨t, by simp only [cond]; sites, p.off (by rw [sitesOf_cons]; sites)⟩) (by simp only [cond, sitesOf_cons]; sites) mem w (cond · 1 g)
  simp only [cond, spaces_cons] at dist m
  refine almost_of_modular (f := f * f') (ρ := Y.rel ⊔ Y'.rel) (C := Y.source ⊓ Y'.source) (U := (U ∪ V)ᶜ ∪ (Y.sites ∪ Y'.sites)) dist (by sites [Y.on_space, Y'.on_space])
    (List.forall_mem_append.2 (by constructor <;> intro D m <;> have := on_links m <;> rw [sitesOf_cons] at this <;> sites)) (by sites [y.on_source, z.on_source])
    (sup_le (comm ▸ fun x m => by simp [show f x = 0 by simpa using h.ker m]) fun x m => by simp [show f' x = 0 by simpa using h'.ker m]) (fun x m => ?_) (fun ξ o => ?_)
    (by convert m using 3; simp only [Term.top, pow_unit]; ac_rfl; ac_rfl) (List.forall_mem_append.2 ⟨?_, ?_⟩)
  · have a : x ∈ Y.top.pow Unit := by rw [pow_unit, Term.top, pow_unit]; exact ⟨m.1.1, m.2.1.1.1⟩
    exact mem_sup.2 ⟨_, h.sub (f' x) (by simpa using apply_mem_pow (f := f') (by sites [h'.on, y.on_top]) a), _, h'.sub x (by rw [Term.top, pow_unit]; exact ⟨m.1.2, m.2.2.1⟩), by simp⟩
  · rw [← inf_assoc ξ, sup_assoc, sup_comm, h'.excess_sup_inf_source_eq (inf_le_left.trans inf_le_right) (by sites [y.on_source]) (by sites [y.on_rel]), sup_comm, sup_comm Y'.rel, ← sup_assoc,
      h.excess_sup_inf_source_eq (inf_le_left.trans inf_le_left) (by sites) (by sites [z.on_rel]), sup_right_comm]
  · have := h.images h' p p' (by sites) (by sites) (N := N) 1
    exact fun x k => (this x k).imp fun D => And.imp_left (List.mem_append_left _)
  · refine fun x k => (h'.images h p' p (by sites) (by sites) (N := N) g x k).imp fun D => And.imp (List.mem_append_right _) fun e => ?_
    rw [comm]; convert e using 2 <;> ac_rfl

end Squeezes

theorem gap_le (y : Y.Valid F U) (t : Y.IsSlim F v) (p : IsPath F v U l) (d : Disjoint (U ∪ sitesOf l) N.sites)
    (h : Almost ((Y.along l).top ⊓ N.space) (Y.rel :: edges Y.toStop l ++ [(Y.along l).edgeDiagonal N id 1]) η) {a} (k : a + 2 < l.length) :
    (Y.koszul l).gap N (a + 1) ≤ 2 ^ a * η / N.unit := by
  have len : (Y.rel :: edges Y.toStop l).length = l.length + 1 := by simp [length_edges]
  have q (b) (i : b < l.length) : ((Y.koszul l).hang ⟨N, 0⟩).top b = (Y.along l).top ⊓ N.space ⊓ all ((Y.rel :: edges Y.toStop l).take b) ∧
      ((Y.koszul l).hang ⟨N, 0⟩).rel b = meets (((Y.koszul l).hang ⟨N, 0⟩).top b) ((Y.rel :: edges Y.toStop l).drop (b + 1) ++ [(Y.along l).edgeDiagonal N id 1]) := by
    have h := (lists y).part t p i.le le_rfl
    rw [Term.part, ite_eq_left i, min_eq_left i, ← Term.koszul_term] at h
    rw [Complex.hang_top, pow_unit, inf_right_comm, ← h.1]; exact ⟨rfl, (h.2.null d id 1).1⟩
  generalize Y.rel :: edges Y.toStop l = xs at *; generalize (Y.along l).top ⊓ N.space = Z at *
  have e (b) (i : b < xs.length) : Z ⊓ all (xs.take (b + 1)) = Z ⊓ all (xs.take b) ⊓ xs[b] := by
    rw [List.take_succ_eq_append_getElem i, inf_assoc]; congr 1; induction xs.take b <;> simp [*, inf_assoc]
  rw [show (2 : ℝ) ^ a = 2 ^ (xs.take a).length by rw [List.length_take_of_le (by omega)]]
  refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) (h (xs.take a) (fun _ m => List.mem_append_left _ (List.mem_of_mem_take m)) xs[a] (by simp)
    (xs.drop (a + 1) ++ [(Y.along l).edgeDiagonal N id 1]) ((xs.drop_sublist _).append_right _).subset)) N.unit_pos.le
  simp only [Complex.homology, Complex.cycles, Complex.bounds, show ∀ a, ((Y.koszul l).hang ⟨N, 0⟩).d a = 1 from fun _ => rfl, Lin.Map.image_one, Lin.Map.preimage_one]
  rw [(q a (by omega)).2, (q (a + 1) (by omega)).2, (q a (by omega)).1, (q (a + 1) (by omega)).1, (q _ k).1, e (a + 1) (by omega), e a (by omega)]; congr 1
  rw [List.drop_eq_getElem_cons (i := a + 1) (by omega), List.cons_append, meets, pow_unit, sup_comm]

end SteinbergForms.Cycle.Joint
