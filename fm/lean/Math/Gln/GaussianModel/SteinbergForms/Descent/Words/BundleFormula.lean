import Gln.GaussianModel.SteinbergForms.Descent.Words.StarCoranks
import Gln.GaussianModel.SteinbergForms.Descent.Words.RationalOperator
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.SplittingOnFrames

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open Minors.Modules (Plain excess_inf_sup_eq_mul₆ on_D)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P V W Λ ι : Type} [MulAction G P] {S : Variety Ω G P} {k F : S.Ground} {R U : Set Site}
  [Fintype Λ] [Fintype ι]
set_option linter.unusedSectionVars false

@[simps] def Family.sum (A : Family V k) (B : Family W k) (d : Disjoint A.sites B.sites) : Family (V ⊕ W) k :=
  ⟨Sum.elim A.frame B.frame, Sum.elim A.zone B.zone, Sum.elim A.co B.co, Sum.rec A.mem B.mem, Sum.rec A.countable B.countable, Sum.rec A.subset B.subset, by
    rintro (a | a) (b | b) n
    exacts [A.disjoint (by simpa using n), d.mono (A.zone_subset a) (B.zone_subset b), d.symm.mono (B.zone_subset a) (A.zone_subset b), B.disjoint (by simpa using n)],
    Sum.rec A.on_co B.on_co, Sum.rec A.const B.const, Sum.rec A.isCompl B.isCompl⟩

theorem Family.rel_le_iff {A : Star Λ k} {α s X} : A.rel α s ≤ X ↔ A.co none ≤ X ∧ ∀ j ∈ s, A.starRelation α j ≤ X ∧ A.co j ≤ X := by
  simp only [rel, _root_.sup_le_iff, Finset.sup_le_iff, forall_mem_insertNone, forall₂_and]; exact and_left_comm

variable (A : ι → Star Λ k) (α : Cell G) (s : ι → Finset Λ) (Y : Sheaf Ω G P ι)

def rels : Ω.Sub Unit := univ.sup fun i => (A i).rel α (s i)

def marks (v : Option Λ) : Ω.Sub Unit := Y.space ⊓ Y.rel ⊔ univ.sup fun i => ((A i).frame v).D (Y.frame i) (Y.cell i)

structure Lifts (j : Λ) (ε : ℝ) (q : Ω.Map Unit Unit) : Prop where
  space : q.image Y.space ≤ Y.space
  into (s : ι → Finset Λ) : (∀ i, j ∈ s i) → exc ((1 + q).image Y.space) (marks A Y none ⊔ rels A α s) ≤ ε * α.area ^ ∑ i, #(s i)
  fixes (s : ι → Finset Λ) : (∀ i, j ∈ s i) → exc (q.image (Y.space ⊓ marks A Y none)) (rels A α s) ≤ ε * α.area ^ ∑ i, #(s i)

variable {A Y}

theorem on_marks {v} (y : Y.LiesOn R) (l : ∀ i, (A i).zone v ⊆ R) : On R (marks A Y v) :=
  Class.sup _ (Class.inf _ y.space y.rel) (Class.finsetSup _ fun i _ => on_D (((A i).subset v).trans (l i)) (y.frame i))

variable (d : Pairwise fun i j => Disjoint (A i).sites (A j).sites)
include d

theorem off_rels {i} {u : Finset ι} (n : i ∉ u) : On (A i).sitesᶜ (u.sup fun i => (A i).rel α (s i)) :=
  Class.finsetSup _ fun j m => On.compl ((A j).on_rel' ..) (d (ne_of_mem_of_not_mem m n).symm)

theorem exists_rels_le (u : Finset ι) : ∃ C, ∀ᶠ α in G.thin, letI x := exc ⊤ (u.sup fun i => (A i).rel α (s i)); 0 ≤ x ∧ x ≤ C * α.area ^ ∑ i ∈ u, #(s i) := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert i u n h =>
    obtain ⟨C, h⟩ := h; obtain ⟨D, k⟩ := (A i).exists_corank_le (s i)
    refine ⟨D * C, (h.and k).mono fun α ⟨a, b⟩ => ⟨exc_nonneg .., ?_⟩⟩
    rw [sup_insert, sum_insert n, ← inf_idem ⊤, excess_inf_sup_eq_mul₆ (Class.top _) ((A i).on_rel' ..) (Class.top _) (off_rels α s d n) disjoint_compl_right, pow_add,
      mul_mul_mul_comm]
    exact mul_le_mul b.2 a.2 a.1 (b.1.trans b.2)

variable [IsRich Ω] [S.Smooth]

theorem tiny_marks (off : ∀ i j, Disjoint (Y.frame i).sites (A j).sites) {v w}
    (a : ∀ i, (A i).Bears (s i) v (Y.frame i) (Y.cell i)) (b : ∀ i, (A i).Bears (s i) w (Y.frame i) (Y.cell i)) :
    Tiny (∑ i, #(s i)) fun α => exc (marks A Y v) (marks A Y w ⊔ rels A α s) := by
  classical
  refine .mono (.sum (s := univ) (f := fun i α => exc (((A i).frame v).D (Y.frame i) (Y.cell i)) (marks A Y w ⊔ rels A α s)) fun i m => ?_) fun α => by
    nth_rw 1 [marks]; grw [excess_sup_le₂, excess_eq_zero₂.2 (show Y.space ⊓ Y.rel ≤ marks A Y w ⊔ rels A α s from le_sup_of_le_left le_sup_left),
      zero_add, Minors.Modules.excess_finsetSup_le₄]
  obtain ⟨C, h⟩ := exists_rels_le s d (univ.erase i)
  rw [← add_sum_erase _ _ m]; refine (((A i).slide (s i) (a i) (b i)).mul h).mono fun α => ?_
  have o (v) : On ((A i).sites ∪ (Y.frame i).sites) (((A i).frame v).D (Y.frame i) (Y.cell i)) :=
    on_D (((A i).frame_subset v).trans Set.subset_union_left) Set.subset_union_right
  rw [← excess_inf_sup_eq_mul₆ (o v) (Class.sup _ (o w) (On.inl ((A i).on_rel' ..))) (Class.top _) (Class.finsetSup _ fun j m => On.compl ((A j).on_rel' ..)
    ((d (ne_of_mem_erase m).symm).union_left (off i j))) disjoint_compl_right, inf_top_eq]
  exact excess_mono₃ le_rfl (sup_le (sup_le_sup (le_sup_of_le_right (le_sup_of_le m le_rfl)) (le_sup_of_le m le_rfl)) (le_sup_of_le_right (sup_mono (subset_univ _))))

variable (F Y) in
structure SplitsAt (w : ℝ) : Prop where
  pos : 0 < w
  fits (i : ι) : S.Fits (Y.frame i) (Y.cell i) ∧ S.bound • (Y.cell i).peak ≤ fun _ => w
  split : ∃ v, ∀ M N : Tuple Ω G P ι, Disjoint M.sites N.sites → Y.LiesOn (M.sites ∪ N.sites)ᶜ →
    (∀ i, M.frame i ∈ F.frames ∧ N.frame i ∈ F.frames ∧ (M.frame i).width = (fun _ => w) ∧ (N.frame i).width = fun _ => 2 * w) →
      ∀ ε > 0, ∀ cells, ∃ s : Y.Splitting F v ε cells, s.M = M ∧ s.M' = N

set_option maxHeartbeats 1000000 in
theorem SplitsAt.thin_lifts {w ε} (h : SplitsAt F Y w) (le : k.GroundFieldLe F) (y : Y.LiesOn U) (u : U.Countable) (off : ∀ i, Disjoint U (A i).sites) (j : Λ)
    (root : ∀ i a, w ≤ ((A i).frame none).width a) (leaf : ∀ i, ((A i).frame j).width = fun _ => 2 * w) (e : 0 < ε) :
    ∀ᶠ α in G.thin, ∀ R : Set Site, R.Countable → ∃ T, T.Countable ∧ Disjoint R T ∧
      ∃ q : Ω.Map Unit Unit, F.const q.graph ∧ On (U ∪ (⋃ i, (A i).zone j) ∪ T) q.graph ∧ Lifts A α Y j ε q := by
  classical
  set Q := ⋃ i, (A i).sites
  have cQ : Q.Countable := Set.countable_iUnion (A · |>.countable_sites)
  have sQ (i) : (A i).sites ⊆ Q := Set.subset_iUnion (A · |>.sites) i
  have dQ : Disjoint U Q := Set.disjoint_iUnion_right.2 off
  obtain ⟨M, dM, wM, -⟩ := Family.exists_fresh k (V := ι) (u.union cQ) (w := fun _ _ => w) fun _ _ => h.pos
  let B := (Family.join A d).comap (·, some j) (Prod.mk_left_injective _)
  have sB : B.sites ⊆ Q := Set.iUnion_mono fun i => (A i).zone_subset _
  have dM' : Disjoint (U ∪ Q) M.sites := Set.disjoint_iUnion_right.2 dM
  have tM : M.tuple.sites ⊆ M.sites := Set.iUnion_mono M.subset; have tB : B.tuple.sites ⊆ B.sites := Set.iUnion_mono B.subset
  have rest (i) {v} (n : v ≠ some j) : (A i).zone v ⊆ Q \ B.sites := Set.subset_sdiff.2 ⟨((A i).zone_subset v).trans (sQ i),
    Set.disjoint_iUnion_right.2 fun b => (Family.join A d).disjoint (i := (i, v)) (j := (b, j)) (by simp [n])⟩
  let A' (i) : Star (Option Λ) k := ((A i).sum M (dM'.mono_left (Set.subset_union_of_subset_right (sQ i) _))).comap
    (Option.elim' (.inl none) (Option.elim' (.inr i) fun j => .inl (some j))) (by rintro (_ | _ | _) (_ | _ | _) <;> simp)
  have sA (i) : (A' i).sites ⊆ (A i).sites ∪ M.zone i := Set.iUnion_subset (by
    rintro (_ | _ | _) x m; exacts [.inl ((A i).zone_subset _ m), .inr m, .inl ((A i).zone_subset _ m)])
  have d' : Pairwise fun i j => Disjoint (A' i).sites (A' j).sites := fun a b n => by
    have : Disjoint (A a).sites (A b).sites := d n
    have : Disjoint (M.zone a) (M.zone b) := M.disjoint n
    change Disjoint _ _; sites [sA a, sA b, dM a, dM b, sQ a, sQ b]
  have o (i b) := (off b).mono_left (y.frame i)
  have o' (i b) : Disjoint (Y.frame i).sites (A' b).sites := by sites [sA b, dM b, off b, y.frame i]
  obtain ⟨v, split⟩ := h.split
  replace split := split M.tuple B.tuple (by sites) (y.mono (by sites)) fun i => ⟨le.frames (M.mem i), le.frames (B.mem i), wM i, leaf i⟩
  let T := {s : ι → Finset Λ // ∀ i, j ∈ s i}
  have one (s : T) := tiny_marks s.1 d o (v := j) (w := none)
    (fun i => ⟨by simp [s.2 i], o i i, (h.fits i).1, (h.fits i).2.trans fun a => by rw [leaf]; linarith [h.pos]⟩)
    (fun i => ⟨by simp, o i i, (h.fits i).1, (h.fits i).2.trans (root i)⟩) ε e
  have two (s : T) := (tiny_marks (fun i => ((s.1 i).erase j).insertNone) d' o' (v := none) (w := some none)
    (fun i => ⟨by simp, o' i i, (h.fits i).1, (h.fits i).2.trans (root i)⟩)
    fun i => ⟨by simp, o' i i, (h.fits i).1, (h.fits i).2.trans (wM i).ge⟩).mul_const (abs_nonneg (v * B.tuple.unit / M.tuple.unit)) _ (half_pos e)
  filter_upwards [eventually_all.2 one, eventually_all.2 two, Cell.thin_ne_zero,
    eventually_all.2 fun i => (S.thin_fits (k.subset (M.mem i))).and (S.thin_fits (k.subset (B.mem i)))] with α one two ne fit R c
  obtain ⟨δ, δ0, small⟩ := (eventually_all.2 fun s : T => eventually_le_nhds (mul_pos (half_pos e) (pow_pos (Cell.area_pos.2 ne) (∑ i, #(s.1 i))))).exists_gt
  obtain ⟨q, kq, oq, into, kills⟩ := Minors.Modules.Rational.exists_lift' (R := Q \ B.sites) (T := (A · |>.frame none)) (α := fun _ => α) split y u
    (cQ.mono Set.sdiff_subset) (by sites) (by sites) (fun i => ((A i).subset _).trans (rest i nofun)) fit δ0
  have co : IsCompl B.tuple.space (univ.sup B.co) := ⟨disjoint_iff_inf_le.2 (by simpa only [bot_sup_eq] using! Family.inf_sup_co univ (B.plain_off (Class.bot _))),
    codisjoint_iff_le_sup.2 (by simpa only [inf_top_eq] using! Family.le_sup_co univ (B.plain_off (Class.top _)))⟩
  have oρ : On (Q \ B.sites ∪ U) (marks A Y none) := on_marks (y.mono Set.subset_union_right) fun i =>
    (rest i (v := none) nofun).trans Set.subset_union_left
  have oY := y.space
  have oe : On B.sites (projAlong co).graph := hasMap_projAlong co (On.mono B.tuple.on_space tB) (Class.finsetSup _ fun i _ => On.mono (B.on_co i) (B.zone_subset i))
  have proj {X x} (o : On (Q \ B.sites ∪ U) X) (m : x ∈ X) : projAlong co x ∈ B.tuple.space ⊓ X :=
    ⟨projAlong_mem .., Minors.Modules.image_le_of_off oe o (by sites) (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)⟩
  let p := (1 - q) * projAlong co
  have hp : p.image Y.space ≤ Y.null B.tuple id 1 := Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (into (Lin.Map.mem_image.2 ⟨_, proj (On.inr oY) m, rfl⟩))
  have main : Lifts A α Y j ε (p - 1) := by
    refine ⟨Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (sub_mem (H := Y.space) ((hp.trans (Y.null_le ..)) (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)).1 m),
      fun s m => ?_, fun s m => ?_⟩
    · rw [add_sub_cancel]; exact (excess_mono₃ (hp.trans Minors.Modules.null_le_rels) le_rfl).trans (one ⟨s, m⟩)
    have oX := Class.inf _ (On.inr oY) oρ
    have oZ : On (Q \ B.sites) (rels A α (s · |>.erase j)) :=
      Class.finsetSup _ fun i _ => (A i).on_rel α (rest i nofun) fun _ m => rest i (by simpa using ne_of_mem_erase m)
    have a := kills _ inf_le_left oX _ oZ; have b := two ⟨s, m⟩
    simp only [card_insertNone, card_erase_add_one (m _)] at b
    refine le_trans ?_ (a.trans (le_trans (add_le_add (le_trans ?_ b) (small ⟨s, m⟩)) (by linarith)))
    · refine le_trans (excess_mono₃ (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨_, neg_mem (proj oX m), rfl⟩,
        _, neg_mem (sub_projAlong_mem co x), by simp [p]; abel⟩)) ?_) (excess_sup_right_le _ _ (univ.sup B.co))
      have k (i) := ((A i).rel_le_iff (α := α)).1 le_rfl |>.2 j (m i)
      exact sup_le (sup_le (sup_mono_fun fun i _ => (A i).rel_mono α (erase_subset ..)) (sup_mono_fun fun i _ => (k i).1)) (sup_mono_fun fun i _ => (k i).2)
    rw [mul_comm]; refine (mul_le_mul_of_nonneg_left (le_abs_self _) (exc_nonneg ..)).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    refine (Family.quotRank_sup_complement_eq (A := M) univ (.sup (.sup (M.plain_off (by sites [y.rel])) (.finsetSup fun i _ => M.plain_D (.inl ⟨i, rfl⟩) (.inr (by sites [y.frame i])) _))
      (.sup (M.plain_off (by sites)) (.finsetSup fun i _ => M.plain_D (.inr (by sites [sQ i, (A i).frame_subset none])) (.inl ⟨i, rfl⟩) _)))
      (M.plain_off (by sites))).ge.trans (excess_mono₃ inf_le_right (sup_le (le_sup_of_le_left le_sup_left) (Finset.sup_le fun i z => ?_)))
    have k := ((A i).rel_le_iff (α := α)).1 (le_sup (f := fun i => (A i).rel α ((s i).erase j)) z)
    have up {X Z B C : Ω.Sub Unit} (l : X ≤ rels A α (s · |>.erase j)) : X ≤ Z ⊔ (rels A α (s · |>.erase j) ⊔ B) ⊔ C := by clear * - l; order
    exact (A' i).rel_le_iff.2 ⟨up k.1, forall_mem_insertNone.2 ⟨⟨le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le z le_rfl))),
      le_sup_of_le_right (le_sup z)⟩, fun b m => (k.2 b m).imp up up⟩⟩
  obtain ⟨g, T, fix, cT, -, dT, oT⟩ := exists_perm_fresh (u.union cQ) c (p - 1).graph
  have op : On (Q \ B.sites)ᶜ (p - 1).graph := Class.HasMap.sub (.comp (.sub .one oq) (On.mono oe (by sites))) .one
  replace op := On.image op g
  rw [Set.image_compl_eq g.bijective, Site.image_of_fix fun x m => fix x (.inr m.1)] at op
  have fY := On.fixed (On.inl oY) fix
  have fρ := On.fixed (On.mono oρ (by sites)) fix
  have fR (s) : perm g (rels A α s) = _ := On.fixed (On.inr (Class.finsetSup _ fun i _ => On.mono ((A i).on_rel' ..) (sQ i))) fix
  refine ⟨T, cT, dT, (perm g).onMap (p - 1), ?_, ?_, ?_⟩
  · rw [← Hom.map_graph]; exact F.const.perm_mem _ (Class.HasMap.sub (.comp (.sub .one kq) (le.const (hasMap_projAlong co
      (B.tuple.const_space B.mem) (Class.finsetSup _ fun i _ => B.const i)))) .one)
  · rw [← Hom.map_graph]; exact On.mono (On.inter oT op) (show _ ⊆ U ∪ B.sites ∪ T by clear * -; sites)
  generalize p - 1 = q at main
  refine ⟨by simpa [fY] using (perm g).mono main.space, fun s m => le_trans ?_ (main.into s m), fun s m => le_trans ?_ (main.fixes s m)⟩ <;>
    refine le_of_eq (.trans ?_ ((perm g).excess_hom_eq ..)) <;> simp only [Hom.map_image, Hom.map_sup, Hom.map_inf, Hom.onMap_add, Hom.onMap_one, fY, fρ, fR]

omit d

variable (G ι) in
theorem exists_splitsAt (v : ℝ) : ∀ᶠ w in atTop, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth]
    {F : S.Ground} {Y : Sheaf Ω G P ι}, Y.IsBundle F v → SplitsAt F Y w := by
  obtain ⟨u, h⟩ := Cycle.Split.exists_given G ι v
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop u, eventually_ge_atTop v] with w p a b Ω _ _ _ P _ S _ F Y y
  obtain ⟨t, h⟩ := h (2 * w)
  exact ⟨p, fun i => ⟨y.fits i, (y.fits i).wide.trans fun a => (y.within.width i a).2.trans b⟩, t, fun M N d o k ε e c =>
    (h ⟨le_rfl, .rfl⟩ y M N d o (fun i => ⟨(k i).1, (k i).2.1, fun _ => by simp [k i, two_mul, a]⟩) ε e c).imp fun _ h => ⟨h.1, h.2.1⟩⟩

end SteinbergForms.ModuleWords
