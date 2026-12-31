import Gln.GaussianModel.SteinbergForms.Descent.Words.UniformConstants
import Gln.GaussianModel.SteinbergForms.Descent.Words.TreeLattice
import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.Compression

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Finset _root_.SteinbergForms.Cycle
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {k F : S.Ground} {U V Q : Set Site}
  {E Z co ξ a b : Ω.Sub Unit} {v κ : ℝ} {T : Stop Ω G P Unit} {Y Y' : Term Ω G P Unit Unit} {p p' : List (Stop Ω G P Unit)} {N : Tuple Ω G P Unit}
set_option linter.unusedSectionVars false

theorem inf_sup_three (l : List (Ω.Sub Unit)) (i : l.Pairwise Indep) (a b c : Ω.Sub Unit) (h : ∀ E ∈ l, ∀ Z ∈ [a, b, c], Z ≤ E ∨ Indep E Z) :
    letI T := l.foldr (· ⊓ ·) ⊤; T ⊓ (a ⊔ b ⊔ c) = T ⊓ a ⊔ T ⊓ b ⊔ T ⊓ c := by
  induction l generalizing a b c with
  | nil => simp
  | cons E l ih =>
    rw [List.forall_mem_cons] at h; rw [List.pairwise_cons] at i
    have n {Z Z'} (m : Z ∈ [a, b, c]) (k : RelationsCompatible E Z') : RelationsCompatible E (Z' ⊔ Z) ∧ E ⊓ (Z' ⊔ Z) = E ⊓ Z' ⊔ E ⊓ Z := (h.1 Z m).elim (fun l => ⟨fun Y j => by
      simp only [sup_right_comm _ Z, ← inf_sup_assoc_of_le _ l]; exact sup_le_sup_right (k j) _, by rw [← inf_sup_assoc_of_le _ l, inf_eq_right.2 l]⟩) fun j => ⟨k.sup j, k.eq j⟩
    have x := n (Z := b) (by simp) ((h.1 a (by simp)).elim .of_le .of_indep)
    simp only [List.foldr_cons, inf_comm E (List.foldr ..), inf_assoc]; rw [(n (by simp) x.1).2, x.2]
    exact ih i.2 _ _ _ fun D m => (List.forall_mem_map (f := (E ⊓ ·)) (l := [a, b, c])).2 fun Z z => (h.2 D m Z z).imp inf_le_right.trans (i.1 D m).symm.inf_right

def mid (E co ξ : Ω.Sub Unit) : Obj Ω := .of E (ξ ⊔ co)

theorem dim_mid {X : Obj Ω} (l : ξ ≤ E) (i : Indep E co) (j : Indep E X.rel) : (X * mid E co ξ).dim = exc (X.top ⊓ E) (X.rel ⊔ (ξ ⊔ co)) := by
  rw [mul_comm, mid, Obj.dim_of_mul (((RelationsCompatible.of_le l).sup i).eq j), inf_comm, sup_comm]

theorem dim_mid₂ {X Y : Obj Ω} (l : ξ ≤ E) (i : Indep E co) (j : Indep E X.rel) (k : Y.In (Apart E)) (a : Indep Y.top (ξ ⊔ co)) (b : Indep Y.top X.rel) :
    (X * (mid E co ξ * Y)).dim = exc (X.top ⊓ (Y.top ⊓ E)) (X.rel ⊔ (Y.rel ⊔ (ξ ⊔ co))) := by
  rw [mul_comm _ Y, Obj.dim_mul']
  refine (excess_mono₃ le_rfl (sup_le_sup_left (sup_le_sup inf_le_left (inf_le_right.trans inf_le_right)) _)).antisymm' (quotRank_le_of_inf_le
    ((inf_le_inf_right _ inf_le_right).trans ?_))
  change Y.top ⊓ E ⊓ _ ≤ _
  rw [inf_assoc, sup_comm X.rel, sup_comm Y.rel, (((RelationsCompatible.of_le l).sup i).sup k.rel.symm).eq j, ((RelationsCompatible.of_le l).sup i).eq k.rel.symm, sup_comm _ (E ⊓ Y.rel)]
  have n := RelationsCompatible.of_le ((inf_le_right (a := E)).trans Y.le)
  rw [(n.sup (Indep.inf_right k.top a)).eq (Indep.inf_right k.top b), n.eq (Indep.inf_right k.top a), sup_comm]
  exact sup_le_sup (inf_le_right.trans inf_le_right) (sup_le_sup_right (inf_le_right.trans (inf_comm ..).le) _)

structure Adds (M : Ω.Sub Unit → Obj Ω) (a b : Ω.Sub Unit) : Prop where
  top (x : Ω.Sub Unit) : (M x).top = (M ⊥).top
  mono : Monotone (M · |>.rel)
  le : (M (a ⊔ b)).rel ≤ (M a).rel ⊔ (M b).rel

theorem adds_mid (x : a ≤ E) : Adds (mid E co) a b := ⟨fun _ => rfl, fun _ _ l => inf_le_inf_left _ (sup_le_sup_right l _), by
  change E ⊓ _ ≤ E ⊓ _ ⊔ E ⊓ _; rw [sup_assoc, sup_comm a, ← inf_sup_assoc_of_le _ x, sup_comm]; exact sup_le_sup_right (le_inf x le_sup_left) _⟩

theorem Adds.mul {M} {X : Obj Ω} (h : Adds M a b) (i : Indep X.top (M a).rel) (j : Indep X.top (M b).rel) : Adds (X * M ·) a b :=
  ⟨fun x => congrArg (_ ⊓ ·) (h.top x), fun x y l => sup_le_sup (by rw [h.top x, h.top y]) (inf_le_inf_left _ (h.mono l)), by
    simp only [Obj.mul_rel]; grw [h.le, i.inf_sup j, h.top a, h.top b, h.top (a ⊔ b), sup_sup_distrib_left]⟩

theorem Adds.nonneg {M} (h : Adds M a b) : 0 ≤ square (M · |>.dim) a b := by
  simp only [square, Obj.dim, excess_of_ge₂ (Obj.le _)]; rw [h.top a, h.top b, h.top (a ⊔ b), h.top (a ⊓ b)]
  linarith [rk_mono h.le, rk_mono (h.mono.map_inf_le a b), rk_sup_add_inf (M a).rel (M b).rel]

theorem space_eq (N : Tuple Ω G P Unit) : N.space = (N.frame ()).space ∧ N.sites = (N.frame ()).sites ∧ N.unit = (N.frame ()).unit :=
  ⟨by simp [Tuple.space], Set.iUnion_const (N.frame ()).sites, by simp [Tuple.unit]⟩

theorem top_eq (Y : Term Ω G P Unit Unit) : Y.top = Y.source ⊓ Y.space := congrArg _ (pow_unit _)

variable (F) in
structure Represents (Y : Term Ω G P Unit Unit) (X : Obj Ω) (T : Stop Ω G P Unit) (co : Ω.Sub Unit) (κ : ℝ) (U : Set Site) : Prop where
  stop : Y.toStop = T
  valid : Y.Valid F U
  lies : On U co ∧ On (U \ T.sites) X.top ∧ On U X.rel ∧ Indep X.top co
  exc_eq {E Z ξ : Ω.Sub Unit} : On Uᶜ E → On Uᶜ Z → ξ ≤ T.space → On (U \ T.sites)ᶜ ξ → exc (Y.top ⊓ E) (Y.rel ⊔ (Z ⊔ ξ)) = exc (X.top ⊓ E) (X.rel ⊔ (Z ⊔ (ξ ⊔ co))) * κ

theorem exists_term {X : Obj Ω} {c : Ω.Sub Unit} (s : T.IsSlim F v) (i : IsCompl T.space co) (m : X.In F.const.toClass ∧ F.const co ∧ F.const c) (l : T.sites ⊆ V ∧ V ⊆ Q ∧ Q ⊆ U)
    (o : On V co ∧ On (Q \ V) X.top ∧ On Q X.rel ∧ On (U \ Q) c) : ∃ Y, Represents F Y X T co (rk c) U := by
  obtain ⟨l₁, l₂, l₃⟩ := l; obtain ⟨o₁, o₂, o₃, o₄⟩ := o; have oT := T.on_space
  refine ⟨⟨T, X.top ⊓ c, X.top ⊓ T.space ⊓ (X.rel ⊔ co) ⊓ c⟩, rfl, ⟨s.mem, s.fits s, ⟨Class.inf _ m.1.top m.2.2,
    Class.inf _ (Class.inf _ (Class.inf _ m.1.top (T.const_space s.mem)) (Class.sup _ m.1.rel m.2.1)) m.2.2⟩, l₁.trans (l₂.trans l₃), by dsimp only; sites,
    by dsimp only; sites, by rw [top_eq]; dsimp only; clear * -; order⟩, by and_intros <;> sites, fun {E Z ξ} e z le x => ?_⟩
  have split {A : Ω.Sub Unit} (o : On Vᶜ A) : A ≤ A ⊓ T.space ⊔ co := by
    have := Indep.inf_sup (show Indep A T.space by sites) (show Indep A co by sites)
    rw [i.sup_eq_top, inf_top_eq] at this; exact this.trans_le (sup_le_sup_left inf_le_right _)
  have r : X.top ⊓ T.space ⊓ (X.rel ⊔ co) ⊔ co = X.rel ⊔ co := by
    rw [inf_comm, inf_sup_assoc_of_le _ le_sup_right, inf_eq_left]; exact sup_le (X.le.trans (split (by sites))) le_sup_right
  have oR : On Q (X.top ⊓ T.space ⊓ (X.rel ⊔ co)) := by sites
  have lR : X.top ⊓ T.space ⊓ (X.rel ⊔ co) ≤ T.space := inf_le_left.trans inf_le_right
  rw [top_eq]; dsimp only; generalize X.top ⊓ T.space ⊓ (X.rel ⊔ co) = R at r oR lR
  calc _ = exc (X.top ⊓ E ⊓ T.space ⊓ c) (R ⊔ (Z ⊔ ξ)) := by
        rw [show X.top ⊓ c ⊓ T.space ⊓ E = X.top ⊓ E ⊓ T.space ⊓ c by ac_rfl]
        exact (excess_mono₃ le_rfl (sup_le_sup_right inf_le_left _)).antisymm' (quotRank_le_of_inf_le ((inf_le_inf_right _ inf_le_right).trans
          ((Indep.inf_sup (by sites) (by sites)).trans_le (sup_le_sup (inf_comm ..).le inf_le_right))))
    _ = _ := by
      rw [quotRank_inf_eq_mul_rk (by sites) (by sites), show X.rel ⊔ (Z ⊔ (ξ ⊔ co)) = R ⊔ (Z ⊔ ξ) ⊔ co by rw [sup_right_comm, r]; ac_rfl]
      refine congrArg (· * _) (le_antisymm (le_trans (quotRank_le_of_inf_le ((inf_le_inf_right _ inf_le_right).trans ?_)) (excess_mono₃ inf_le_left le_rfl))
        ((excess_mono₃ (split (by sites)) le_rfl).trans (excess_sup_right_le ..)))
      have b := inf_sup_pow (show Indep T.space Z by sites) (show Indep co Z by sites); rw [i.inf_eq_bot, bot_sup_eq, pow_unit] at b
      rw [sup_left_comm, sup_right_comm, ← inf_sup_assoc_of_le _ (sup_le lR le)]
      exact sup_le_sup_right ((inf_le_inf le_sup_left (sup_comm ..).le).trans b.ge) _

theorem meets_mem {l m : List (Ω.Sub Unit)} (h : m ⊆ l) : meets E m ∈ latticeClosure ((E ⊓ ·) '' {D | D ∈ ⊥ :: l}) := by
  induction m with
  | nil => exact subset_latticeClosure ⟨⊥, by simp⟩
  | cons D m i => rw [List.cons_subset] at h; exact isSublattice_latticeClosure.1 (subset_latticeClosure (by exact ⟨D, by simp [h.1]⟩)) (i h.2)

theorem on_meets {l : List (Ω.Sub Unit)} (e : On U E) (h : ∀ D ∈ l, On U D) : On U (meets E l) := by
  induction l with
  | nil => exact Class.bot _
  | cons D l i => rw [List.forall_mem_cons] at h; exact Class.sup _ (Class.inf _ e (Class.pow _ h.1)) (i h.2)

open Joint in
theorem pairing_along (y : Y.Valid F U) (y' : Y'.Valid F V) (s : Y.IsSlim F v) (s' : Y'.IsSlim F v) (a : IsPath F v U p) (b : IsPath F v V p')
    (d : Disjoint (U ∪ sitesOf p) (V ∪ sitesOf p')) (n : Disjoint (U ∪ sitesOf p ∪ (V ∪ sitesOf p')) N.sites) (g) :
    letI E := spaces (Y.toStop :: p) ⊓ N.space ⊓ spaces (Y'.toStop :: p'); (Y.along p).pairing (Y'.along p') N id 1 id (fun _ => g) =
      exc (Y.top ⊓ E ⊓ Y'.top) (Y.rel ⊔ meets E (links Y.toStop p N 1 ++ links Y'.toStop p' N g) ⊔ Y'.rel) / N.unit := by
  rw [((lists y).along s a).pairing ((lists y').along s' b) d n, Joint.co]; congr 1
  have := a.disjoint; have := b.disjoint; have o := on_spaces p; have o' := on_spaces p'; have oN := N.on_space; have oY := Y.on_space; have oY' := Y'.on_space
  have ⟨_, _, _, y₁, y₂, y₃, y₄⟩ := y; have ⟨_, _, _, z₁, z₂, z₃, z₄⟩ := y'
  set L := links Y.toStop p N 1 ++ links Y'.toStop p' N g; set E := spaces (Y.toStop :: p) ⊓ N.space ⊓ spaces (Y'.toStop :: p')
  have oL : ∀ D ∈ L, On (Y.sites ∪ sitesOf p ∪ N.sites ∪ (Y'.sites ∪ sitesOf p' ∪ N.sites)) D := List.forall_mem_append.2 ⟨fun _ m => On.inl (on_links m), fun _ m => On.inr (on_links m)⟩
  have oE : On (Y.sites ∪ sitesOf p ∪ N.sites ∪ (Y'.sites ∪ sitesOf p' ∪ N.sites)) E := by simp only [E, spaces_cons]; sites
  have oξ := on_meets oE oL; have le : meets E L ≤ Y.space ⊓ Y'.space ⊓ (spaces p ⊓ N.space ⊓ spaces p') := (meets_le E).trans_eq (by simp only [E, spaces_cons]; ac_rfl)
  have m := (meets_inf (Z := E) (xs := L) (E := Y.source ⊓ Y'.source) (by sites) fun D m => by sites [oL D m]).2
  rw [top_eq, le_inf_iff] at y₄ z₄; rw [le_inf_iff, le_inf_iff (b := Y'.space)] at le
  have k := inf_sup_three [Y.source, Y.space, spaces p ⊓ N.space ⊓ spaces p', Y'.space, Y'.source] (by simp; and_intros <;> sites) Y.rel (meets E L) Y'.rel
    (by simp only [List.forall_mem_cons, y₄, z₄, le, true_or, true_and]; simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true]; and_intros <;> right <;> sites)
  rw [show List.foldr _ _ _ = E ⊓ (Y.source ⊓ Y'.source) by simp only [E, spaces_cons, List.foldr, inf_top_eq]; ac_rfl] at k
  rw [show (Y.along p).top ⊓ N.space ⊓ (Y'.along p').top = E ⊓ (Y.source ⊓ Y'.source) by
      rw [Term.along_top, Term.along_top]; simp only [E, spaces_cons, top_eq, pow_unit]; ac_rfl,
    show Y.top ⊓ E ⊓ Y'.top = E ⊓ (Y.source ⊓ Y'.source) by simp only [E, spaces_cons, top_eq]; ac_rfl]
  refine excess_congr₃ ?_
  rw [k, inf_eq_right.2 (meets_le _), inf_right_comm E _ (meets E L), inf_eq_right.2 (meets_le E), m]
  simp only [L, links, meets_append, meets, pow_unit, sup_bot_eq, Term.along_toStop, Pi.one_def]; ac_rfl

open Joint in
theorem exists_root (y' : Y'.Valid F V) (a : IsPath F v V (T :: p)) (n : Disjoint (V ∪ sitesOf (T :: p)) N.sites) (g g') : ∃ (R : Obj Ω) (X : _), X ≤ R.rel ∧
    On (V ∪ sitesOf p ∪ N.sites) R.top ∧ On (V ∪ sitesOf p ∪ N.sites) X ∧ On (V ∪ sitesOf (T :: p) ∪ N.sites) R.rel ∧ exc R.top X ≤ exc Y'.top Y'.rel ∧
      ∀ {Y : Term Ω G P Unit Unit} {U}, Y.Valid F U → Y.IsSlim F v → Disjoint U (V ∪ sitesOf (T :: p) ∪ N.sites) →
        (Y.along (T :: p)).pairing Y' N id (fun _ => g) id g' = exc (Y.top ⊓ (T.space ⊓ R.top)) (Y.rel ⊔ (R.rel ⊔ Y.edgeDiagonal T.toTuple id 1)) / N.unit := by
  have st : sitesOf (T :: p) = T.sites ∪ sitesOf p := rfl
  have d := a.2.1; have d' := a.2.2.disjoint; have oT := T.on_space; have oY := ((lists y').null (M := N) (by sites) id g').2
  obtain ⟨E, e, oE⟩ : ∃ E, spaces p ⊓ N.space ⊓ Y'.top = E ∧ On (V ∪ sitesOf p ∪ N.sites) E :=
    ⟨_, rfl, by rw [top_eq]; sites [on_spaces p, N.on_space, y'.on_source, y'.sites, Y'.on_space]⟩
  let L := links T p N g ++ ([Y'.rel] ++ [Y'.edgeDiagonal N id g'])
  have oL : ∀ D ∈ L, On (V ∪ (T.sites ∪ sitesOf p) ∪ N.sites) D := List.forall_mem_append.2 ⟨fun _ m => by sites [on_links m], fun D m => by sites [oY D m]⟩
  have oζ := on_meets (E := T.space ⊓ E) (by sites) oL; have le := le_inf_iff.1 (meets_le (xs := L) (T.space ⊓ E))
  refine ⟨⟨E, meets (T.space ⊓ E) L ⊔ E ⊓ Y'.rel, sup_le le.2 inf_le_left⟩, _, le_sup_right, oE, by sites [y'.on_rel], by dsimp only; rw [st]; sites [y'.on_rel],
    (quotRank_le_of_inf_le le_rfl).trans (excess_mono₃ (e ▸ inf_le_right) le_rfl), fun {Y U} y s far => ?_⟩
  rw [((lists y).along s (a.off (by sites))).pairing (lists y') (by rw [st] at *; sites) (by sites), Joint.co]; congr 1
  rw [st] at far n
  have ⟨_, _, _, y₁, y₂, y₃, y₄⟩ := y; have oS := Y.on_space
  have oD : On (Y.sites ∪ T.sites) (Y.edgeDiagonal T.toTuple id 1) := Y.on_path_relations ..
  have lD : Y.edgeDiagonal T.toTuple id 1 ≤ Y.space ⊓ T.space := Finset.sup_le fun _ _ => inf_le_left
  have m := (meets_inf (Z := T.space ⊓ E) (xs := L) (E := Y.top) (by rw [top_eq]; sites) fun D m => by rw [top_eq]; sites [oL D m]).2
  rw [top_eq, le_inf_iff] at y₄; rw [le_inf_iff] at lD
  have k := inf_sup_three [Y.source, Y.space, T.space, E] (by simp; and_intros <;> sites) Y.rel (Y.edgeDiagonal T.toTuple id 1) (meets (T.space ⊓ E) L)
    (by simp only [List.forall_mem_cons, y₄, lD, le, true_or, true_and]; simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true]; and_intros <;> right <;> sites)
  rw [show List.foldr _ _ _ = Y.top ⊓ (T.space ⊓ E) by simp only [top_eq, List.foldr, inf_top_eq]; ac_rfl] at k
  rw [show (Y.along (T :: p)).top ⊓ N.space ⊓ Y'.top = Y.top ⊓ (T.space ⊓ E) by rw [Term.along_top, ← e, spaces_cons, pow_unit]; ac_rfl]
  have drop : T.space ⊓ (Y.rel ⊔ (meets (T.space ⊓ E) L ⊔ E ⊓ Y'.rel ⊔ Y.edgeDiagonal T.toTuple id 1)) = T.space ⊓ (Y.rel ⊔ Y.edgeDiagonal T.toTuple id 1 ⊔ meets (T.space ⊓ E) L) := by
    have := ((RelationsCompatible.of_le (sup_le le.1 lD.2)).sup (Z' := Y.rel) (by sites)).eq (Z' := E ⊓ Y'.rel) (by sites [y'.on_rel])
    rw [sup_eq_left.2 (le_inf inf_le_left (le_sup_of_le_left (le_sup_of_le_left ((inf_assoc ..).ge.trans (le_meets (xs := L) (by simp [L]))))))] at this
    convert this using 2 <;> ac_rfl
  refine excess_congr₃ ?_
  dsimp only; rw [inf_eq_right.2 (meets_le _), inf_assoc, inf_right_comm T.space, drop, inf_right_comm T.space, ← inf_assoc _ (_ ⊓ E), k, inf_assoc Y.top _ (meets ..),
    inf_eq_right.2 (meets_le (xs := L) (T.space ⊓ E)), inf_comm Y.top (meets ..), m, inf_comm _ Y.top]
  simp only [L, links, edges, meets_append, meets, pow_unit, sup_bot_eq, Term.along_toStop, List.getLastD_cons]; ac_rfl

end SteinbergForms.ModuleWords
