import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.RankOneLattices

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Maass Finset
open GaussianFoundations.Laurent (Op)
open scoped Pointwise

variable {K : Lin} [Tensor K] {G : DimGroup} {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [DecidableEq β] {B : Base K G ι}
  {t : α → Stem K ι} {e u : Finset α} {a : α}

set_option linter.unusedSectionVars false

theorem Length.size_smul {k : SubField K} (ℓ : Length k) {x : Op K} (h : IsUnit x) {S} (b : ℓ.Bdd (ones S)) : ℓ.size (ones (x • S)) = ℓ.size (ones S) := by
  obtain ⟨y, e⟩ := h.exists_left_inv
  have k := b.image (row fun _ : Unit => x)
  have j := k.1.image (row fun _ : Unit => y)
  simp only [← ones_smul, smul_smul, e, one_smul] at k j; exact k.2.antisymm j.2

theorem diff_congr {W : Type} [AddCommGroup W] (f : W → ℝ) {v v' : β → W} {s} (h : ∀ i ∈ s, v i = v' i) : diff f v s = diff f v' s :=
  funext fun _ => sum_congr rfl fun _ m => by rw [sum_congr rfl fun i n => h i (mem_powerset.1 m n)]

theorem diff_image {W : Type} [AddCommGroup W] (f : W → ℝ) (v : α → W) {b : β → α} {s : Finset β} (i : Set.InjOn b s) (w) :
    diff f v (s.image b) w = diff f (v ∘ b) s w := by
  induction s using Finset.induction generalizing w with
  | empty => simp
  | insert j s n h => rw [image_insert, diff_insert _ _ n, diff_insert _ _ (by grind [Set.InjOn])]; simp [h (i.mono (by simp))]

namespace Family
variable (h : Family B.twigs t)

@[simps] def point (a : α) : Gen K := ⟨_, {(t a).unit}, (t a).gen.countable, fun m => m ▸ (t a).gen.on (B.twig (h.mem a)).2.1⟩

def mono (e u : Finset α) : Gen K := ∏ a ∈ u, if a ∈ e then h.point a else (t a).gen

theorem sites_mono : (h.mono e u).sites = ⋃ a ∈ u, (t a).gen.sites := by simp [mono, Gen.sites_prod, apply_ite Gen.sites]

theorem mono_anti {e'} (l : e' ⊆ e) : (h.mono e u).ops ⊆ (h.mono e' u).ops := by
  induction u using Finset.induction with
  | empty => rfl
  | insert a u n i =>
    simp only [mono, prod_insert n]
    refine fun _ m => ⟨by simpa [Gen.sites_prod, apply_ite Gen.sites] using m.1, Set.mul_subset_mul ?_ i m.2⟩
    have := (B.twig (h.mem a)).2.1; split_ifs <;> simp [*]; grind

theorem mono_insert (m : a ∈ u) : (h.mono (insert a e) u).ops = (t a).unit • (h.mono e (u.erase a)).ops := by
  rw [show h.mono (insert a e) u = h.point a * h.mono e (u.erase a) from (mul_prod_erase _ _ m).symm.trans
    congr($(by simp) * $(prod_congr rfl (by simp +contextual))), Gen.ops_mul (by simpa [sites_mono] using fun b n _ => h.disjoint (Ne.symm n))]
  exact Set.singleton_mul

include h

theorem isStar (u : Finset α) : IsStar B.twigs (∏ a ∈ u, (t a).gen) (∑ a ∈ u, (t a).wide) :=
  ⟨u, inferInstance, (t ·), ⟨fun _ => h.mem _, h.disjoint.comp_of_injective Subtype.val_injective⟩, prod_coe_sort u (t · |>.gen), sum_coe_sort u (t · |>.wide)⟩

theorem size_ideal (n) (s : Finset β) (e : β → Finset α) (u) (l : ∀ i ∈ s, e i ⊆ u) (d : ∀ i ∈ s, ∀ j ∈ s, ∀ a ∈ e i, a ∈ e j → i = j) :
    (B.len n).size (ones (⋃ i ∈ s, (h.mono (e i) u).ops)) =
      widthVolume G (root n + ∑ a ∈ u, (t a).wide) - diff (widthVolume G) (fun i => ∑ a ∈ e i, (t a).wide) s (root n + ∑ a ∈ u, (t a).wide) := by
  induction k : ∑ i ∈ s, (#(e i) + 1) using Nat.strong_induction_on generalizing s e u with | _ _ ih
  subst k
  obtain rfl | ne := s.eq_empty_or_nonempty
  · simpa using Length.size_zero (S := ones ∅) fun _ => False.elim
  obtain ⟨i, s, no, rfl, worst⟩ : ∃ i r, i ∉ r ∧ insert i r = s ∧ ((∃ a, e i = {a}) → ∀ j ∈ s, ∃ a, e j = {a}) :=
    have ⟨i, m, k⟩ : ∃ i ∈ s, (∃ a, e i = {a}) → ∀ j ∈ s, ∃ a, e j = {a} := by obtain ⟨i, m⟩ := ne; clear ih; grind
    ⟨i, _, notMem_erase i s, insert_erase m, k⟩
  let I (u) := ⋃ j ∈ s, (h.mono (e j) u).ops
  let D := diff (widthVolume G) (fun j => ∑ a ∈ e j, (t a).wide) s
  let W (u : Finset α) := root n + ∑ a ∈ u, (t a).wide
  have star (u) : IsStar B.twigs (h.mono ∅ u) _ := h.isStar u
  have sub (u) : I u ⊆ (h.mono ∅ u).ops := Set.iUnion₂_subset fun _ _ => h.mono_anti (empty_subset _)
  have bdd {S} (l : S ⊆ (h.mono ∅ u).ops) : (B.len n).Bdd (ones S) := (((star u).bdd n).subset fun _ m => l m).1
  have top {e} := h.mono_anti (u := u) (empty_subset e)
  have old (u) (l : ∀ j ∈ s, e j ⊆ u) : (B.len n).size (ones (I u)) = widthVolume G (W u) - D (W u) := ih _ (by simp [no]) s e u l (by grind) rfl
  have new (f u) (lt : f ⊂ e i) (k : f ⊆ u) (l : ∀ j ∈ s, e j ⊆ u) :
      (B.len n).size (ones ((h.mono f u).ops ∪ I u)) = widthVolume G (W u) - (D (W u) - D (W u - ∑ a ∈ f, (t a).wide)) := by
    have same (j) (m : j ∈ s) := Function.update_of_ne (ne_of_mem_of_not_mem m no) f e
    have := ih _ (by simpa +contextual [no, same] using card_lt_card lt) (insert i s) (Function.update e i f) u (by grind) (by have := lt.1; grind) rfl
    rwa [set_biUnion_insert, diff_insert _ _ no, Function.update_self, diff_congr _ (v' := fun j => ∑ a ∈ e j, (t a).wide) fun j m => by rw [same j m],
      Set.iUnion₂_congr (t := fun j _ => (h.mono (e j) u).ops) fun j m => by rw [same j m]] at this
  clear ih
  rw [set_biUnion_insert, diff_insert _ _ no]
  change (B.len n).size (ones (_ ∪ I u)) = widthVolume G (W u) - (D (W u) - D (W u - _))
  obtain z | ⟨a, m⟩ := (e i).eq_empty_or_nonempty
  · simpa [z, Set.union_eq_left.2 (sub u)] using (star u).size n
  have au := l i (by simp) m
  have l' : ∀ j ∈ s, e j ⊆ u.erase a := by grind
  have unit {S} (l : S ⊆ (h.mono ∅ (u.erase a)).ops) := (B.len n).size_smul (S := S) (isUnit_of_norm (B.twig (h.mem a)).2.2.ge) (((star _).bdd n).subset fun _ m => l m).1
  have wa : W (u.erase a) = W u - (t a).wide := by simp [W, au, add_sub_assoc]
  have low : (t a).unit • I (u.erase a) ⊆ I u := (Set.smul_set_iUnion₂ ..).trans_subset (Set.iUnion₂_mono fun _ _ => h.mono_insert au ▸ h.mono_anti (subset_insert ..))
  have one := (unit le_rfl).trans ((star _).size n)
  have zero := old u (by grind)
  have two := (unit (sub _)).trans (old _ l')
  have le {S} (l : S ⊆ (h.mono ∅ (u.erase a)).ops) : (t a).unit • S ⊆ (h.mono {a} u).ops := (Set.smul_set_mono l).trans (h.mono_insert au).ge
  rw [← h.mono_insert au, insert_empty] at one
  change _ = widthVolume G (W _) at one
  have union {S T C} (p : S ⊆ (h.mono ∅ u).ops) (q : T ⊆ (h.mono ∅ u).ops) (l : C ⊆ S) (k : C ⊆ T) :
      (B.len n).size (ones (S ∪ T)) + (B.len n).size (ones C) ≤ (B.len n).size (ones S) + (B.len n).size (ones T) :=
    (bdd p).union_le (bdd q) (fun _ m => l m) fun _ m => k m
  by_cases all : e i = {a}
  · have : Nonempty α := ⟨a⟩
    choose! b eb using worst ⟨a, all⟩
    obtain ⟨κ, _, y, mem, k⟩ := B.regular (s := (insert i s).image b) (u := u) n h (image_subset_iff.2 fun j m => l j m (by simp [eb j m]))
    have := union top (sub u) (le (sub _)) low
    grw [(bdd (S := ⋃ j ∈ insert i s, (h.mono (e j) u).ops) (Set.iUnion₂_subset fun _ _ => top)).le (Set.range_subset_iff.2 fun q => ?_),
      diff_image _ _ fun p m q n k => d p m q n (b p) (by simp [eb p m]) (by simp [eb q n, k]), set_biUnion_insert,
      diff_congr _ (v' := fun j => ∑ a ∈ e j, (t a).wide) fun j m => by simp [eb j m], diff_insert _ _ no] at k
    · rw [all, sum_singleton, ← wa] at k ⊢; linarith!
    obtain ⟨_, r, z, k, eq⟩ := mem q
    obtain ⟨j, m, rfl⟩ := mem_image.1 r
    exact Set.mem_biUnion m (eb j m ▸ (h.mono_insert (e := ∅) (l j m (by simp [eb j m]))).ge ⟨z, k, eq⟩)
  have s' := Set.union_subset (h.mono_anti (empty_subset ((e i).erase a))) (sub (u.erase a))
  have x := new {a} u (ssubset_of_subset_of_ne (by simpa) (Ne.symm all)) (by simpa) (by grind)
  have y := (unit s').trans (new _ _ (erase_ssubset m) (erase_subset_erase _ (l i (by simp))) l')
  replace le := le s'
  rw [Set.smul_set_union, ← h.mono_insert au, insert_erase m] at y le
  have p := union (le.trans top) (sub u) Set.subset_union_right low
  have q := union top (Set.union_subset top (sub u)) le (Set.union_subset_union_right _ low)
  rw [Set.union_assoc, Set.union_eq_right.2 low] at p
  rw [← Set.union_assoc, Set.union_eq_left.2 (Set.subset_union_left.trans le)] at q
  rw [sum_singleton, ← wa] at x
  rw [← add_sum_erase _ _ m, ← _root_.sub_sub (W u), ← wa]; linarith

end Family
end SteinbergForms.Twigs
