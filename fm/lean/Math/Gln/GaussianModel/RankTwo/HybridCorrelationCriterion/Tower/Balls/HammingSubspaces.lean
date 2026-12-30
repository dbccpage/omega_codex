import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.Hamming

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset SubsystemClass
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k F : SubField Ω} {α β : Type} {X : α → SubsystemClass Ω} {m m' : Multiset (SubsystemClass Ω)} {s t : Finset α}

structure Layout (X : α → SubsystemClass Ω) where
  T : α → Set Site
  (C N A : α → Ω.Sub Unit)
  disjoint : Pairwise fun a b => Disjoint (T a) (T b)
  «on» (a) : On (T a) (C a) ∧ On (T a) (N a) ∧ On (T a) (A a)
  eq (a) : subsystemClassMk (C a) (N a) (A a) = X a

instance [Countable α] : Nonempty (Layout X) := by
  choose S c o using fun a => SubsystemClass.exists_sites (X a).part (X a).source (X a).kernel
  obtain ⟨g, p, -⟩ := exists_copies α Set.countable_empty (Set.countable_iUnion c) Set.countable_empty (Set.empty_disjoint _)
  have h (a) {Z : Ω.Sub Unit} (z : On (S a) Z) := On.image (On.mono z (Set.subset_iUnion S a)) (g a)
  exact ⟨_, _, _, _, p.pairwise, fun a => ⟨h a (o a).1, h a (o a).2.1, h a (o a).2.2⟩, by simp⟩

namespace Layout
variable (L : Layout X)

def words (s : Finset α) (r : ℕ) : Ω.Sub Unit := s.inf L.N ⊓ atLeast s L.C r

abbrev among (s : Finset α) (r : ℕ) : SubsystemClass Ω := subsystemClassMk (L.words s r) (s.inf L.N) (s.sup L.A)

@[simps] def comp (e : β ↪ α) : Layout (X ∘ e) := ⟨L.T ∘ e, L.C ∘ e, L.N ∘ e, L.A ∘ e, L.disjoint.comp_of_injective e.injective, fun _ => L.on _, fun _ => L.eq _⟩

theorem among_map (e : β ↪ α) (s r) : L.among (s.map e) r = (L.comp e).among s r := by
  simp only [among, words, inf_map, sup_map, atLeast_map]; rfl

theorem among_eq_of_eq [Finite α] {Y} (L' : Layout Y) (e : X = Y) (s r) : L.among s r = L'.among s r := by
  subst e
  choose g h using fun a => subsystem_eq_iff.1 ((L.eq a).trans (L'.eq a).symm)
  choose S c o using fun a => SubsystemClass.exists_sites (L.C a) (L.N a) (L.A a)
  obtain ⟨f, p⟩ := Site.exists_glue (T := fun a => S a ∩ (L.T a ∩ g a ⁻¹' L'.T a)) (fun a => (c a).mono Set.inter_subset_left) g
    (fun a b n => (L.disjoint n).mono (by grind) (by grind)) fun a b n => (L'.disjoint n).mono (by grind) (by grind)
  have key (a) {Z Z' : Ω.Sub Unit} (x : On (S a) Z) (y : On (L.T a) Z) (z : On (L'.T a) Z') (e : perm (g a) Z = Z') : perm f Z = Z' := by
    subst e; exact On.congr (On.inter x (On.inter y (by rwa [on_perm] at z))) (p a)
  have x (a) := key a (o a).1 (L.on a).1 (L'.on a).1 (h a).1
  have y (a) := key a (o a).2.1 (L.on a).2.1 (L'.on a).2.1 (h a).2.1
  have z (a) := key a (o a).2.2 (L.on a).2.2 (L'.on a).2.2 (h a).2.2
  exact subsystem_eq_iff.2 ⟨f, by simp [words, x, y, z]⟩

theorem _root_.RankTwoForms.Hybrid.exists_listing {γ : Type*} (X : α → γ) (s : Finset α) (l : List γ) (h : s.val.map X = l) :
    ∃ e : Fin l.length ↪ α, univ.map e = s ∧ X ∘ e = l.get := by
  classical
  have : ∃ t : List α, s.val = t ∧ t.map X = l := by
    generalize s.val = s at h
    induction l generalizing s with
    | nil => exact ⟨[], by simpa using h, rfl⟩
    | cons x l ih =>
      obtain ⟨a, m, rfl, e⟩ := (Multiset.map_eq_cons X s l x).2 h
      obtain ⟨t, f, rfl⟩ := ih _ e
      exact ⟨a :: t, by rw [← Multiset.cons_coe, ← f, Multiset.cons_erase m], rfl⟩
  obtain ⟨t, e, rfl⟩ := this
  have n : t.Nodup := by simpa [e] using s.nodup
  refine ⟨⟨fun i => t.get (i.cast (by simp)), n.injective_get.comp (Fin.cast_injective (by simp))⟩, ?_, by ext; simp⟩
  ext a
  rw [← mem_val (s := s), e, Multiset.mem_coe, List.mem_iff_getElem]
  simp [Fin.exists_iff]

theorem on_all {S : Set Site} (h : ∀ a ∈ s, L.T a ⊆ S) : (∀ r, On S (atLeast s L.C r)) ∧ On S (s.inf L.N) ∧ On S (s.sup L.A) :=
  ⟨fun _ => Class.atLeast _ fun a m => On.mono (L.on a).1 (h a m), Class.finsetInf _ fun a m => On.mono (L.on a).2.1 (h a m),
    Class.finsetSup _ fun a m => On.mono (L.on a).2.2 (h a m)⟩

theorem words_anti (s) : Antitone (L.words s) := fun _ _ l => inf_le_inf_left _ (atLeast_antitone _ _ l)

theorem exists_sites (d : Disjoint s t) : ∃ S : Set Site, (∀ a ∈ s, L.T a ⊆ S) ∧ ∀ a ∈ t, L.T a ⊆ Sᶜ :=
  ⟨{x | ∃ a ∈ s, x ∈ L.T a}, fun a m _ h => ⟨a, m, h⟩, fun _ h _ x ⟨_, m, y⟩ => Set.disjoint_left.1 (L.disjoint (d.forall_ne_finset m h)) y x⟩

theorem on_off {i} (h : i ∉ s) : (∀ r, On (L.T i)ᶜ (atLeast s L.C r)) ∧ On (L.T i)ᶜ (s.inf L.N) ∧ On (L.T i)ᶜ (s.sup L.A) :=
  L.on_all fun _ m => (L.disjoint (ne_of_mem_of_not_mem m h)).subset_compl_right

variable [DecidableEq α]

theorem atLeast_union (d : Disjoint s t) (r) : atLeast (s ∪ t) L.C r = (antidiagonal r).sup fun p => atLeast s L.C p.1 ⊓ atLeast t L.C p.2 := by
  obtain ⟨S, x, y⟩ := L.exists_sites d
  refine le_antisymm (atLeast_le_iff.2 fun w l e => le_sup_of_le (b := (#(w ∩ s), #(w ∩ t))) ?_ (le_inf ?_ ?_)) (Finset.sup_le fun p m => ?_)
  · rwa [HasAntidiagonal.mem_antidiagonal, ← card_union_of_disjoint (d.mono inter_subset_right inter_subset_right), ← inter_union_distrib_left, inter_eq_left.2 l]
  iterate 2 exact (inf_mono inter_subset_left).trans (inf_le_atLeast inter_subset_right le_rfl)
  refine Blocks.atLeast_inf_le (fun a h => On.indep_compl (On.mono (L.on a).1 (x a h)) ((L.on_all y).1 _)) fun w l e =>
    Blocks.atLeast_inf_le (fun a h => (On.indep_compl (Class.finsetInf _ fun b h => On.mono (L.on b).1 (x b (l h))) (On.mono (L.on a).1 (y a h))).symm) fun w' l' e' => ?_
  rw [← inf_union]
  exact inf_le_atLeast (union_subset_union l l') (by rw [card_union_of_disjoint (d.mono l l'), e, e', HasAntidiagonal.mem_antidiagonal.1 m])

theorem among_mul (d : Disjoint s t) (a b) : L.among s a * L.among t b = subsystemClassMk (L.words s a ⊓ L.words t b) ((s ∪ t).inf L.N) ((s ∪ t).sup L.A) := by
  obtain ⟨S, x, y⟩ := L.exists_sites d
  obtain ⟨⟨c, n, k⟩, c', n', k'⟩ := And.intro (L.on_all x) (L.on_all y)
  rw [inf_union, sup_union]
  exact subsystemClassMk_mul (Class.inf _ n (c a)) n k (Class.inf _ n' (c' b)) n' k'

theorem words_inf_le (d : Disjoint s t) (a b) : L.words s a ⊓ L.words t b ≤ L.words (s ∪ t) (a + b) := by
  rw [words, words, words, inf_inf_inf_comm, inf_union, L.atLeast_union d]
  exact inf_le_inf_left _ (le_sup_of_le (b := (a, b)) (by simp) le_rfl)

theorem words_insert {i} (h : i ∉ s) (l : L.C i ≤ L.N i) (r) : L.words (insert i s) (r + 1) = L.C i ⊓ L.words s r ⊔ L.N i ⊓ L.words s (r + 1) := by
  have m := atLeast_antitone s L.C r.le_succ
  obtain ⟨c, n, -⟩ := L.on_off h
  have := kernel_inf_sup (L.on i).2.1 (L.on i).1 (Class.inf _ n (c r)) (c (r + 1))
  rw [inf_of_le_right l, inf_assoc (s.inf _), inf_of_le_right m] at this
  rw [words, atLeast_insert_indep h fun j m => On.indep_compl (L.on j).1 (On.compl (L.on i).1 (L.disjoint (ne_of_mem_of_not_mem m h))),
    inf_insert, inf_comm (atLeast ..), ← sup_inf_assoc_of_le _ m]
  exact .trans (by ac_rfl) this

theorem inf_words_le (l : ∀ a, L.C a ≤ L.N a) {P Z : Ω.Sub Unit} {r} (o : ∀ a ∈ s, On (L.T a)ᶜ P) (h : ∀ w ⊆ s, #w = r → P ⊓ (s.inf L.N ⊓ w.inf L.C) ≤ Z) :
    P ⊓ L.words s r ≤ Z := by
  induction s using Finset.induction generalizing P r with (obtain _ | r := r; · simpa [words] using h ∅)
  | empty => simp [words]
  | insert i s n ih =>
    have off {Y : Ω.Sub Unit} (y : On (L.T i) Y) (a) (m : a ∈ s) : On (L.T a)ᶜ (P ⊓ Y) :=
      Class.inf _ (o a (mem_insert_of_mem m)) (On.compl y (L.disjoint (ne_of_mem_of_not_mem m n)))
    have p {Y : Ω.Sub Unit} {a} (m : a ∈ insert i s) (y : On (L.T a) Y) := On.indep_compl y (o a m)
    have inf {Y Y' : Ω.Sub Unit} (y : Indep Y P) (y' : Indep Y' P) : Indep (Y ⊓ Y') P := by
      simpa using Indep.finsetInf (s := univ) (X := fun b => cond b Y Y') fun | true, _ => y | false, _ => y'
    have w (r) : Indep (L.words s r) P :=
      inf (.finsetInf fun a m => p (mem_insert_of_mem m) (L.on a).2.1) (.atLeast fun a m => p (mem_insert_of_mem m) (L.on a).1)
    have e := finsetSup_inf_pow (s := univ) (X := fun b => cond b (L.C i ⊓ L.words s r) (L.N i ⊓ L.words s (r + 1)))
      fun | true, _ => inf (p (mem_insert_self ..) (L.on i).1) (w _) | false, _ => inf (p (mem_insert_self ..) (L.on i).2.1) (w _)
    rw [show P.pow Unit = P by ext; simp] at e
    simp only [Fintype.univ_bool, sup_insert, sup_singleton, cond, inf_comm _ P] at e
    rw [L.words_insert n (l i), e, ← inf_assoc, ← inf_assoc]
    refine sup_le (ih (off (L.on i).1) fun w m e => le_trans ?_ (h (insert i w) (insert_subset_insert _ m) (by rw [card_insert_of_notMem (n <| m ·), e])))
      (ih (off (L.on i).2.1) fun w m e => by simpa [inf_assoc] using h w (m.trans (subset_insert ..)) e)
    have := l i
    simp only [inf_insert]; order

theorem words_union (l : ∀ a, L.C a ≤ L.N a) (d : Disjoint s t) (r) : L.words (s ∪ t) r = (antidiagonal r).sup fun p => L.words s p.1 ⊓ L.words t p.2 := by
  refine le_antisymm ((top_inf_eq _).ge.trans (L.inf_words_le l (fun _ _ => Class.top _) fun w m e => le_sup_of_le (b := (#(w ∩ s), #(w ∩ t))) ?_ ?_))
    (Finset.sup_le fun p m => HasAntidiagonal.mem_antidiagonal.1 m ▸ L.words_inf_le d _ _)
  · rwa [HasAntidiagonal.mem_antidiagonal, ← card_union_of_disjoint (d.mono inter_subset_right inter_subset_right), ← inter_union_distrib_left, inter_eq_left.2 m]
  rw [top_inf_eq, words, words, inf_inf_inf_comm, inf_union]
  refine inf_le_inf_left _ (le_inf ?_ ?_) <;> exact (inf_mono inter_subset_left).trans (inf_le_atLeast inter_subset_right le_rfl)

end Layout

@[irreducible] def among (m : Multiset (SubsystemClass Ω)) (r : ℕ) : SubsystemClass Ω := (Classical.arbitrary (Layout m.toList.get)).among univ r

theorem Layout.among_eq (L : Layout X) (s : Finset α) (r) : Hybrid.among (s.val.map X) r = L.among s r := by
  obtain ⟨e, h, x⟩ := exists_listing X s _ (Multiset.coe_toList _).symm
  rw [Hybrid.among, ← (L.comp e).among_eq_of_eq _ x, ← among_map, h]

theorem exists_layout (m m' : Multiset (SubsystemClass Ω)) : ∃ (α : Type) (_ : DecidableEq α) (X : α → _) (_ : Layout X) (s t : Finset α),
    Disjoint s t ∧ s.val.map X = m ∧ t.val.map X = m' ∧ m + m' = (s ∪ t).val.map X ∧ ∀ a, X a ∈ m + m' := by
  have d : Disjoint ((univ : Finset (Fin m.toList.length)).map .inl) ((univ : Finset (Fin m'.toList.length)).map .inr) := by simp [disjoint_left]
  refine ⟨_, inferInstance, Sum.elim m.toList.get m'.toList.get, Classical.arbitrary _, _, _, d, ?_⟩
  rw [← disjUnion_eq_union _ _ d, disjUnion_val, Multiset.map_add]
  have (m : Multiset (SubsystemClass Ω)) : univ.val.map m.toList.get = m := by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  simp only [map_val, Multiset.map_map]
  refine ⟨this m, this m', congrArg₂ _ (this m).symm (this m').symm, ?_⟩
  rintro (a | a)
  exacts [Multiset.mem_add.2 (.inl (Multiset.mem_toList.1 (List.get_mem _ a))), Multiset.mem_add.2 (.inr (Multiset.mem_toList.1 (List.get_mem _ a)))]

theorem among_anti (m : Multiset (SubsystemClass Ω)) : Antitone (among m) := fun a b l => by
  obtain ⟨α, _, X, L, s, -, -, rfl, -⟩ := exists_layout m 0
  simpa only [L.among_eq] using subsystemClassMk_le (L.words_anti s l)

theorem among_mul_le (m m' : Multiset (SubsystemClass Ω)) (a b) : among m a * among m' b ≤ among (m + m') (a + b) := by
  obtain ⟨α, _, X, L, s, t, d, rfl, rfl, e, -⟩ := exists_layout m m'
  simpa only [e, L.among_eq, L.among_mul d] using subsystemClassMk_le (L.words_inf_le d a b)

theorem among_replicate (X : SubsystemClass Ω) (n r) : among (.replicate n X) r = X.hamming n r := by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨g, T, p, -, c, o, a⟩ := exists_copies_three C N A
  rw [SubsystemClass.hamming_eq p c o a]
  simpa using! Layout.among_eq (X := fun _ => subsystemClassMk C N A) ⟨_, _, _, _, p.pairwise, fun i => ⟨On.image c (g i), On.image o _, On.image a _⟩, by simp⟩ (range n) r

@[simp] theorem among_zero_zero : among (0 : Multiset (SubsystemClass Ω)) 0 = 1 := by
  simpa [Layout.among, Layout.words, SubsystemClass.one_def] using (Classical.arbitrary (Layout fun _ : Unit => (1 : SubsystemClass Ω))).among_eq ∅ 0

@[simp] theorem whole_among (m : Multiset (SubsystemClass Ω)) (r) : (among m r).whole = (m.map whole).prod := by
  rw [whole_eq_of_le (among_anti m r.zero_le)]
  induction m using Multiset.induction with
  | empty => simp
  | cons X m ih =>
    rw [← Multiset.singleton_add, ← whole_eq_of_le (among_mul_le {X} m 0 0), ← Multiset.replicate_one, among_replicate]
    simp [ih]

theorem over_among (h : ∀ X ∈ m, X.Over k F) (r) : (among m r).Over k F := by
  have w : (among m r).whole.Over k F := by
    rw [whole_among]; exact Multiset.prod_induction (Sys.Over · k F) _ (fun _ _ => .mul) .one (by simpa using fun X x => (h X x).whole)
  obtain ⟨α, _, X, L, s, -, -, rfl, -⟩ := exists_layout m 0
  simp only [L.among_eq, over_subsystemClassMk, whole_subsystemClassMk, Sys.over_sys] at w ⊢
  exact ⟨k.inf w.1 (Class.atLeast _ fun a m => (over_subsystemClassMk.1 (L.eq a ▸ h _ (Multiset.mem_map_of_mem X m))).1), inf_le_left, w⟩

theorem map_among (σ : SitedFieldEmbedding Ω Ω') (m r) : σ.subsystemMap (among m r) = among (m.map σ.subsystemMap) r := by
  obtain ⟨α, _, X, L, s, -, -, rfl, -⟩ := exists_layout m 0
  rw [Multiset.map_map, L.among_eq, Layout.among_eq (X := σ.subsystemMap ∘ X) ⟨L.T, fun a => σ (L.C a), fun a => σ (L.N a), fun a => σ (L.A a), L.disjoint,
    fun a => by simpa using L.on a, fun a => by simp [← L.eq a]⟩]
  simp [Layout.among, Layout.words]

theorem hamming_among_le (m : Multiset (SubsystemClass Ω)) (r q s) : (among m r).hamming q s ≤ among (q • m) (s * r) := by
  obtain ⟨n, X, rfl⟩ : ∃ (n : ℕ) (X : Fin n → _), univ.val.map X = m := ⟨_, m.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  have L : Layout fun p : ℕ × _ => X p.2 := Classical.arbitrary _
  have e (v : Finset ℕ) : (v ×ˢ univ).val.map (fun p => X p.2) = #v • univ.val.map X := by
    have {α : Type} (v : Finset α) (X : α → SubsystemClass Ω) : v.val.map X = ∑ a ∈ v, {X a} := by
      rw [← Multiset.sum_map_singleton (v.val.map X), Multiset.map_map]; rfl
    simp only [this, sum_product, sum_const]
  have o (i : ℕ) := L.on_all (s := {i} ×ˢ univ) (S := ⋃ a, L.T (i, a)) fun ⟨j, a⟩ m => by
    obtain rfl := mem_singleton.1 (mem_product.1 m).1; exact Set.subset_iUnion (fun a => L.T (j, a)) a
  have := Layout.among_eq (X := fun _ => among (univ.val.map X) r) ⟨fun i => ⋃ a, L.T (i, a), fun i => L.words ({i} ×ˢ univ) r, _, _,
    fun i j n => by simpa using fun a b => L.disjoint (by simp [n]), fun i => ⟨Class.inf _ (o i).2.1 ((o i).1 r), (o i).2⟩,
    fun i => (L.among_eq ..).symm.trans (by rw [e, card_singleton, one_smul])⟩ (range q) s
  rw [Multiset.map_const', card_val, card_range, among_replicate] at this
  rw [this, show q • univ.val.map X = _ from card_range q ▸ (e (range q)).symm, L.among_eq]
  have n (v : Finset ℕ) : (v.inf fun i => ({i} ×ˢ univ).inf L.N) = (v ×ˢ univ).inf L.N := by simp only [inf_product_left, inf_singleton]
  have a (v : Finset ℕ) : (v.sup fun i => ({i} ×ˢ univ).sup L.A) = (v ×ˢ univ).sup L.A := by simp only [sup_product_left, sup_singleton]
  rw [Layout.among, Layout.words, n, a]
  refine subsystemClassMk_le (inf_le_inf_left _ (atLeast_le_iff.2 fun v l c => ?_))
  refine le_trans (b := L.words (v ×ˢ univ) (#v * r)) ?_ (c ▸ inf_le_right.trans (atLeast_mono (product_subset_product_left l) (fun _ _ => le_rfl) _))
  clear l c
  induction v using Finset.induction with
  | empty => simp [Layout.words]
  | insert i v h ih =>
    rw [inf_insert, card_insert_of_notMem h, insert_eq, union_product, add_one_mul, add_comm]
    exact (inf_le_inf_left _ ih).trans (L.words_inf_le (disjoint_product.2 (by simp [h])) ..)

end RankTwoForms.Hybrid
