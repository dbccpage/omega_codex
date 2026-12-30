import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.Defs

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open SteinbergRankThree.Picard.Modules.Flat (Ops Pieces Deg)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι : Type} [MulAction G P] {S : Variety Ω G P} [Fintype ι] {h l J : ℕ}
  {R U Q : Set Site} {Y : Sheaf Ω G P ι} {T L : Tuple Ω G P ι} {β : ι → Cell G} {N : Ω.Sub Unit} {δ v : ℝ}

set_option linter.unusedSectionVars false

variable (S R Y T β) in
structure Sides : Prop where
  lies : Y.LiesOn R
  subset : T.sites ⊆ R
  fits (i) : S.Fits (T.frame i) (β i) ∧ S.Fits (Y.frame i) (Y.cell i)

variable (S Y β L) in
def Wide : Prop := ∀ i, S.Fits (L.frame i) (β i) ∧ S.Fits (L.frame i) (Y.cell i)

def Sides.probe (s : Sides S R Y T β) : Probe ι Bool R S :=
  ⟨(cond · T Y.toTuple), (cond · β Y.cell), fun e i => ⟨1, by cases e <;> simp [s.fits]⟩, Bool.rec s.lies.sites s.subset⟩

theorem Sides.rel_eq (s : Sides S R Y T β) (N V) : s.probe.rel (N ⊔ Y.space ⊓ Y.rel) V = rels Y (V false) ⊔ (N ⊔ hang (V true) T β) := by
  simp [Probe.rel, probe, rels]; ac_rfl

theorem Sides.on (s : Sides S R Y T β) (o : On R N) : On R (N ⊔ Y.space ⊓ Y.rel) := Class.sup _ o (Class.inf _ s.lies.space s.lies.rel)

theorem StarFamily.congr {I : Type} [Fintype I] {B B' : StarFamily ι I S} {s : Finset I} (r : B.T none = B'.T none) (e : ∀ j ∈ s, B.T j = B'.T j) (α) :
    B.top s = B'.top s ∧ B.starDiagonals s α = B'.starDiagonals s α ∧ B.unit s α = B'.unit s α := by
  simp only [top, starDiagonals, unit_eq, r]
  exact ⟨congrArg _ (inf_congr rfl (by simp +contextual [e])), sup_congr rfl (by simp +contextual [e]), congrArg _ (prod_congr rfl (by simp +contextual [e]))⟩

variable [IsRich Ω]

theorem StarFamily.thin_slide [S.Smooth] [Tight S] (B : StarFamily ι (Fin J) S) (c : Fin J) (r : R.Countable) (off : ∀ j, Disjoint R (B.T j).sites) (s : Sides S R Y T β) (o : On R N)
    (root : Wide S Y (B.T none) β) (leaf : Wide S Y L β) (far : Disjoint R L.sites) (d : ∀ j ≠ some c, Disjoint (B.T j).sites L.sites) (p : 0 < δ) :
    ∀ᶠ α : Cell G in G.thin, ∀ a b : Bool, letI z := N ⊔ hang (B.T none) T β ⊔ B.starDiagonals {c}ᶜ (fun _ _ => α) ⊔ hang (B.T none) L fun _ => α
      exc (L.space ⊓ B.top {c}ᶜ ⊓ (rels Y (cond a L (B.T none)) ⊔ z)) (rels Y (cond b L (B.T none)) ⊔ z) ≤
        δ * (L.unit * (∏ _ : ι, α.area) * B.unit {c}ᶜ fun _ _ => α) := by
  obtain ⟨B', e⟩ : ∃ B' : StarFamily ι (Fin J) S, B'.T = Function.update B.T c L := ⟨⟨Function.update B.T c L, fun j i => by
    obtain rfl | n := eq_or_ne j (some c) <;> simp [*, (leaf i).1.mem, B.mem], fun j k n => by
    have := B.disjoint n; simp only [Function.update_apply]; split_ifs <;> grind only [Disjoint.symm]⟩, rfl⟩
  have bears (a) : B'.Bears (insert c {c}ᶜ) (cond · none (cond a (some c) none)) s.probe := fun k => by
    cases a <;> cases k <;> simp [e, Sides.probe, (root _).1.wide, (root _).2.wide, (leaf _).2.wide]
  have thin (_ : Fin J) (_ : ι) : Tendsto (fun α => α) G.thin G.thin := tendsto_id
  refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
  filter_upwards [B'.thin_pos (insert c {c}ᶜ) thin, (B'.tendsto_slide _ thin r (fun j => by obtain rfl | n := eq_or_ne j (some c) <;> simp [*])
    (bears a) (bears b) (s.on o)).eventually_le_const p] with α u le
  obtain ⟨x, y, z⟩ := StarFamily.congr (B := B') (B' := B) (s := {c}ᶜ) (by simp [e]) (by simp +contextual [e]) fun _ _ => α
  rw [div_le_iff₀ u, s.rel_eq, s.rel_eq, top_insert, diagonalSum_insert, unit_insert _ _ (by simp), x, y, z, sup_comm (hang ..)] at le
  cases a <;> cases b <;> simpa only [e, cond, Function.update_self, Function.update_of_ne (Option.some_ne_none c).symm, sup_assoc] using le

namespace Tree
variable (X : Tree S ι l J) (t : Test S ι h) (Y β) (α : Cell G) (k : Fin J → ℕ) (c : Fin J)

def pieces : Pieces Ω J := ⟨fun e => t.top e.1 ⊓ X.top e.2 ⊓ Y.space, fun e => t.bot e.1 ⊔ hang X.M (t.T e.1) β ⊔ X.treeDiagonals e.2 α⟩

def size : ℝ := (X.toStarFamily 0).unit univ fun _ _ => α

theorem size_eq : X.size α = (X.toStarFamily k).unit univ fun _ _ => α := by simp [size, StarFamily.unit_eq, toStarFamily, StarFamily.of, X.unit]

theorem parts (d) : letI L := (X.twig c).T (k c + d); X.top (k + Pi.single c d) = L.space ⊓ (X.toStarFamily k).top {c}ᶜ ∧
    X.treeDiagonals (k + Pi.single c d) α = hang X.M L (fun _ => α) ⊔ (X.toStarFamily k).starDiagonals {c}ᶜ (fun _ _ => α) ∧
      X.size α = L.unit * (∏ _ : ι, α.area) * (X.toStarFamily k).unit {c}ᶜ fun _ _ => α := by
  obtain ⟨x, y, z⟩ := StarFamily.congr (B := X.toStarFamily (k + Pi.single c d)) (B' := X.toStarFamily k) (s := {c}ᶜ) rfl (by simp +contextual [toStarFamily, StarFamily.of]) fun _ _ => α
  rw [top, treeDiagonals, X.size_eq α (k + Pi.single c d), ← insert_compl_self c, StarFamily.top_insert, StarFamily.diagonalSum_insert, StarFamily.unit_insert _ _ (by simp), x, y, z]
  simp [toStarFamily, StarFamily.of]

def rest : Set Site := X.M.sites ∪ ⋃ b ≠ c, (X.twig b).sites

theorem subset_rest {b} (n : b ≠ c) : (X.twig b).sites ⊆ X.rest c := Set.subset_union_of_subset_right (Set.subset_iUnion₂ (s := fun b (_ : b ≠ c) => (X.twig b).sites) b n) _

theorem subtree_sites_subset_rest : ∀ j ≠ some c, ((X.toStarFamily k).T j).sites ⊆ X.rest c
  | none, _ => Set.subset_union_left
  | some _, n => (Net.subset ..).trans (X.subset_rest c (by simpa using n))

theorem on_rest : On (X.rest c) ((X.toStarFamily k).top {c}ᶜ) ∧ On (X.rest c) ((X.toStarFamily k).starDiagonals {c}ᶜ fun _ _ => α) :=
  StarFamily.on_top _ _ Set.subset_union_left (fun _ m => X.subtree_sites_subset_rest k c _ (by simpa using m)) _

theorem rest_off : Disjoint (X.rest c) (X.twig c).sites := (X.apart c).union_left (Set.disjoint_iUnion₂_left.2 fun _ n => X.disjoint n)
theorem countable : (X.rest c).Countable := X.M.countable.union (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Net.countable _)

variable {X t Y β} {w d : ι → Width} {ε : ℝ} {n : ℕ} (x : X.Shape (t.sites ∪ U) w ε d n)

theorem Shape.off_rest (x : X.Shape R w ε d n) : Disjoint R (X.rest c) := x.root.off.union_right (Set.disjoint_iUnion₂_right.2 fun b _ => x.off b)
theorem Shape.disjoint_sites_toStarFamily (x : X.Shape R w ε d n) : ∀ j, Disjoint R ((X.toStarFamily k).T j).sites := Option.rec x.root.off fun c => (x.off c).mono_right (Net.subset ..)

def Shape.ops : Ops Ω h l J := ⟨t.op, (X.twig · |>.op),
  fun _ _ c _ _ y => congr($(SteinbergRankThree.commute_of_indep (On.indep (t.on_op ..) (Net.on_op ..) ((x.off c).mono_left Set.subset_union_left)) |>.eq) y),
  fun _ _ _ _ y n => congr($(SteinbergRankThree.commute_of_indep (On.indep (Net.on_op ..) (Net.on_op ..) (X.disjoint n)) |>.eq) y)⟩

variable [S.Smooth] [Tight S] (sides : ∀ a, Sides S (t.sites ∪ U) Y (t.T a) β) (y : Y.LiesOn U) (u : U.Countable) (apart : Disjoint t.sites U) (root : Wide S Y X.M β)
include x sides y u apart root

theorem thin_lift {M : Tuple Ω G P ι} (off : Disjoint (t.sites ∪ U ∪ X.rest c) M.sites) (wide : Wide S Y M β) (leaf : Wide S Y ((X.twig c).T 1) β)
    (split : ∀ ε > 0, ∀ cells, ∃ s : Y.Splitting S.ground v ε cells, s.M = M ∧ s.M' = (X.twig c).T 1) (v0 : 0 < v) (p : 0 < δ) :
    ∀ᶠ α in G.thin, ∃ q : Ω.Map Unit Unit, On (t.sites ∪ X.rest c)ᶜ q.graph ∧ ∀ a ≤ h, ∀ k ≤ 1, k c = 0 →
      letI A := X.pieces Y β t α; letI e := Deg.up c (a, k)
      exc (q.image (((X.twig c).T 1).space ⊓ (Y.space ⊓ (X.toStarFamily k).top {c}ᶜ ⊓
        (rels Y X.M ⊔ (t.bot a ⊔ hang X.M (t.T a) β) ⊔ (X.toStarFamily k).starDiagonals {c}ᶜ fun _ _ => α)))) (A.bot e) ≤ 2 * (δ * X.size α) ∧
      q.image (A.top e) ≤ A.top e ∧ exc ((1 - q).image (A.top e)) (rels Y X.M ⊔ A.bot e) ≤ δ * X.size α := by
  have sub := (X.twig c).subset 1; have d₁ := x.off c; have d₂ := x.off_rest c; have d₃ := X.rest_off c
  have slide {L} (l : Wide S Y L β) (d : Disjoint (t.sites ∪ U ∪ X.rest c) L.sites) {δ} (p : 0 < δ) := (Set.finite_Iic h).eventually_all.2 fun a _ =>
    (Set.finite_Iic 1).eventually_all.2 fun k _ => (X.toStarFamily k).thin_slide c (t.countable.union u) (x.disjoint_sites_toStarFamily k) (sides a) (On.inl (t.on_bot a)) root l
      (d.mono_left Set.subset_union_left) (fun j n => d.mono_left ((X.subtree_sites_subset_rest k c j n).trans Set.subset_union_right)) p
  filter_upwards [slide wide off (div_pos p v0), slide leaf (by sites) p, (X.toStarFamily 0).thin_pos univ (α := fun α _ _ => α) fun _ _ => tendsto_id,
    eventually_all.2 fun i => (S.thin_fits (wide i).1.mem).and (S.thin_fits (leaf i).1.mem)] with α down up pos fit
  have m : X.M.sites ⊆ X.rest c := Set.subset_union_left
  obtain ⟨q, oq, fix, kill⟩ := exists_lift (T := X.M) (α := fun _ => α) split y u (t.countable.union (X.countable c)) (by sites) (by sites) (by sites)
    fit (mul_pos p pos)
  refine ⟨q, oq, fun a le k hi zero => ?_⟩
  obtain ⟨top, ties, size⟩ := X.parts α k c 1
  obtain ⟨ot, oz⟩ := X.on_rest α k c
  have oz : On (t.sites ∪ X.rest c) (t.bot a ⊔ hang X.M (t.T a) β ⊔ (X.toStarFamily k).starDiagonals {c}ᶜ fun _ _ => α) :=
    Class.sup _ (Class.sup _ (On.inl (t.on_bot a)) (on_hang (by sites) (by sites [t.subset a]))) (On.inr oz)
  simp only [pieces, top, ties, zero, zero_add] at size ⊢
  have into : (1 - q).image (t.top a ⊓ (((X.twig c).T 1).space ⊓ (X.toStarFamily k).top {c}ᶜ) ⊓ Y.space) ≤ _ := (Lin.Map.image_mono _ (by order only [])).trans <|
    image_inf_le fix (image_le_of_off (Class.HasMap.sub .one oq) (Class.inf _ (On.inl (t.on_top a)) (On.inr ot)) disjoint_compl_left)
  refine ⟨?_, Lin.Map.image_le_iff.2 fun z m => Lin.Map.mem_preimage.2 ?_, ?_⟩
  · have o := Class.inf _ (On.inr y.space) (Class.inf _ (On.inl (On.inr ot)) (Class.sup _ (on_rels (M := X.M) (y.mono Set.subset_union_right)
      ((m.trans Set.subset_union_right).trans Set.subset_union_left)) (On.inl oz)))
    replace kill := kill _ inf_le_left o _ oz
    rw [← sup_assoc (rels Y X.M), ← inf_assoc Y.space] at kill
    rw [← sup_assoc _ (hang X.M ((X.twig c).T 1) _), sup_right_comm _ (hang X.M ((X.twig c).T 1) _)]
    have := M.unit_pos; have := ((X.twig c).T 1).unit_pos
    refine kill.trans <| (add_le_add (mul_le_mul_of_nonneg_left (le_trans (excess_mono₃ ?_ le_rfl) (down a le k hi false true)) (by positivity)) le_rfl).trans_eq ?_
    · rw [Bool.cond_false, show (X.toStarFamily k).T none = X.M from rfl]; order only []
    rw [← Tree.size, size]; field_simp; ring
  · rw [← sub_sub_cancel z (q z)]
    exact sub_mem m (into.trans (by order only [Y.null_le ((X.twig c).T 1) id 1]) (Lin.Map.mem_image.2 ⟨z, m, rfl⟩))
  rw [size]
  refine (excess_mono₃ (into.trans ?_) ?_).trans (up a le k hi true false) <;> simp only [cond, show (X.toStarFamily k).T none = X.M from rfl] <;>
    order only [null_le_rels (Y := Y) (M := (X.twig c).T 1), Y.null_le ((X.twig c).T 1) id 1]

theorem thin_splits {M : Tuple Ω G P ι} (off : Disjoint (t.sites ∪ U ∪ X.rest c) M.sites) (wide : Wide S Y M β) (leaf : Wide S Y ((X.twig c).T 1) β)
    (split : ∀ ε > 0, ∀ cells, ∃ s : Y.Splitting S.ground v ε cells, s.M = M ∧ s.M' = (X.twig c).T 1) (v0 : 0 < v) (p : 0 < δ)
    (narrow : ∀ k ≤ 1, k c = 0 → (X.toStarFamily k).vol univ - (X.toStarFamily k).vol {c}ᶜ < δ) :
    ∀ᶠ α in G.thin, letI A := X.pieces Y β t α; ∃ C q, Flat.Splits x.ops A (rels Y X.M ⊔ A.bot ·) c (11 * (δ * X.size α)) C q := by
  have d₁ := x.off c; have d₂ := x.off_rest c; have d₃ := X.rest_off c; have m : X.M.sites ⊆ X.rest c := Set.subset_union_left
  filter_upwards [thin_lift c x sides y u apart root off wide leaf split v0 p, (X.toStarFamily 0).thin_pos univ (α := fun α _ _ => α) fun _ _ => tendsto_id,
    eventually_all.2 fun i => S.thin_fits ((X.twig c).mem 0 i), (Set.finite_Iic h).eventually_all.2 fun a _ =>
      ((Set.finite_Iic 1).sep fun k : Fin J → ℕ => k c = 0).eventually_all.2 fun k m => (X.toStarFamily k).thin_narrow (Q := t.sites ∪ U ∪ X.rest c) (j := c) {c}ᶜ
        (α := fun α _ _ => α) (fun _ _ => tendsto_id) (x.disjoint_sites_toStarFamily k) (by simp) Set.subset_union_left (Set.subset_union_left.trans Set.subset_union_right)
        (fun _ m => (X.subtree_sites_subset_rest k c _ (by simpa using m)).trans Set.subset_union_right) (insert_compl_self c ▸ narrow k m.1 m.2) (p := (sides a).probe)
        (Bool.rec (fun i => ⟨((sides a).fits i).2, (root i).2⟩) fun i => ⟨((sides a).fits i).1, (root i).1⟩)
        ((sides a).on (On.inl (t.on_bot a)))] with α ⟨q, oq, lift⟩ pos fit near
  obtain ⟨s, near⟩ := ((Set.finite_Iic h).eventually_all.2 fun a l => ((Set.finite_Iic 1).sep fun k : Fin J → ℕ => k c = 0).eventually_all.2 (near a l)).exists
  obtain ⟨C, g⟩ := exists_general fit ((t.countable.union u).union (X.countable c)) ((d₁.union_left d₃).mono_right (Net.subset ..)) s
  obtain ⟨oC, -⟩ := g.spec
  replace near {e : Deg J} (i : e.IsNarrowCorner h c) := near e.1 i.auxiliary_le e.2 ⟨i.leaf_le, i.idle⟩ C (by simpa [toStarFamily, StarFamily.of, i.idle] using g)
  simp only [insert_compl_self, Sides.rel_eq, ← size_eq] at near
  replace pos : 0 < δ * X.size α := mul_pos p pos
  have other {f : Ω.Map Unit Unit} (o : On (t.sites ∪ X.rest c) f.graph) : Commute q f ∧ f.image C ≤ C :=
    ⟨SteinbergRankThree.commute_of_indep (On.indep_compl o oq).symm, image_le_of_off o oC (by sites)⟩
  refine ⟨C, q, fun a i => other (On.inl (t.on_op a i)), fun j n => other (On.inr (On.mono (Net.on_op ..) (X.subset_rest c n))), fun {e} i => ?_,
    fun {e} j i => ?_, fun i => (lift _ i.auxiliary_le _ i.leaf_le i.idle).2.imp_right (le_trans · (by linarith))⟩
  · have far (s) := (X.toStarFamily e.2).on_top s (x.disjoint_sites_toStarFamily _ _).subset_compl_left (fun _ _ => (x.disjoint_sites_toStarFamily _ _).subset_compl_left) fun _ _ => α
    have o := Class.inf _ (On.inl (t.on_top e.1)) (On.inr y.space)
    refine le_trans (excess_mono₃ ?_ ?_) (((excess_inf_right_le _ _ (t.top e.1 ⊓ Y.space)).trans (near i).1).trans (by linarith))
    · dsimp only [pieces, top]; order only []
    rw [(On.indep_compl o (Class.inf _ (On.mono oC (by sites)) (far _).1)).symm.sup_inf (On.indep_compl o (far _).2).symm]
    have k := (X.parts α e.2 c 0).1; have := g.spec.2.1
    simp only [Pi.single_zero, add_zero, i.idle] at k
    dsimp only [pieces, treeDiagonals]; rw [k]; order only [this]
  have lo := (near i).2; have hi := (lift _ i.auxiliary_le _ i.leaf_le i.idle).1
  obtain ⟨ot, oz⟩ := X.on_rest α e.2 c
  rw [show (X.toStarFamily e.2).T none = X.M from rfl] at lo
  have o : On (t.sites ∪ U ∪ X.rest c) (rels Y X.M ⊔ (t.bot e.1 ⊔ hang X.M (t.T e.1) β) ⊔ (X.toStarFamily e.2).starDiagonals {c}ᶜ fun _ _ => α) :=
    Class.sup _ (Class.sup _ (on_rels (y.mono (by sites)) (by sites))
      (Class.sup _ (On.inl (On.inl (t.on_bot _))) (on_hang (by sites) (by sites [t.subset e.1])))) (On.inr oz)
  have le : X.top e.2 ≤ (X.toStarFamily e.2).top {c}ᶜ := inf_le_inf_left _ (inf_mono (subset_univ _))
  rw [Lin.Map.mul_eq_comp, Lin.Map.image_comp]
  refine (excess_triangle₄ ..).trans ((add_le_add ((q.excess_image_le₄ ..).trans <| (excess_mono₃ le_rfl (le_inf (X.space c 0 j _)
    (image_le_of_off (Net.on_op ..) (Class.inf _ (Class.inf _ (On.inl (On.inr y.space)) (On.inr ot)) o) (d₁.union_left d₃).symm))).trans <|
      (Lin.Map.excess_image_le₄ ..).trans <| (excess_inf_le₂ ..).trans <| add_le_add (excess_eq_zero₂.2 ?_).le ((excess_mono₃ ?_ le_rfl).trans lo)) hi).trans_eq
        (by simp; ring))
  all_goals dsimp only [pieces, treeDiagonals]; order only [le]

end Tree
end SteinbergForms.Minors.Modules
