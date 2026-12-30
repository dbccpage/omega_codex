import Gln.GaussianModel.SteinbergForms.Descent.Words.WordGap

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations Lin.Sub Finset
open Lin.Map (image_le_iff)
variable {Ω : Lin} [Tensor Ω] {I β : Type} [Fintype I] [DecidableEq I] {s t c T S J : Finset I} {d : ℕ} {j k : I} {ι κ : Type*}
set_option linter.unusedSectionVars false

namespace Mod
variable (U : Mod Ω I) (ρ : Ω.Sub Unit)

def mod : Mod Ω I :=
  ⟨fun t => ⟨(U t).top, (U t).rel ⊔ (U t).top ⊓ ρ, sup_le (U t).le inf_le_left⟩, U.top_anti, U.rel_anti.sup (U.top_anti.inf antitone_const)⟩

def part : Mod Ω I := ⟨fun t => ⟨(U.mod ρ t).rel, (U t).rel, le_sup_left⟩, (U.mod ρ).rel_anti, U.rel_anti⟩

@[simp] theorem mod_top : (U.mod ρ t).top = (U t).top := rfl
theorem mod_rel : (U.mod ρ t).rel = (U t).rel ⊔ (U t).top ⊓ ρ := rfl
theorem mod_cut : ((U.mod ρ).cut c t).rel = (U.cut c t).rel ⊔ (U t).top ⊓ ρ := sup_right_comm ..

theorem le_mod_cut : (U.cut c t).rel ≤ ((U.mod ρ).cut c t).rel := le_sup_left.trans (U.mod_cut ρ).ge

theorem dim_mod_cut : (U.cut c t).dim = ((U.mod ρ).cut c t).dim + exc (U.mod ρ t).rel (U.cut c t).rel := by
  refine (exc_eq_exc_sup_add (U.mod ρ t).le _).trans (congrArg (exc _ · + _) ?_)
  rw [mod_cut, mod_rel, ← sup_assoc, sup_eq_left.2 (show (U t).rel ≤ (U.cut c t).rel from le_sup_left)]

end Mod

theorem Acts.cut {U : Mod Ω I} {q} (h : Acts q U) (a : k ∉ t) (b : k ∉ c) : (q k).image (U.cut c (insert k t)).rel ≤ (U.cut c t).rel :=
  (Lin.Map.image_sup ..).trans_le (sup_le_sup (h.rel.image a) (image_le_iff.2 (Finset.sup_le fun j m => image_le_iff.1 (le_sup_of_le m (by
    rw [insert_comm]; exact h.top.image (by grind))))))

theorem le_image_sup (f : Ω.Map Unit Unit) (X) : X ≤ (1 + f).image X ⊔ f.image X := fun x m =>
  Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨x, m, rfl⟩, _, Lin.Map.mem_image.2 ⟨-x, neg_mem m, rfl⟩, by simp⟩

variable {u v η : ι → ℝ} {U V : ι → Mod Ω I} {q : ι → I → Ω.Map Unit Unit} {ρ X : ι → Ω.Sub Unit}

variable (S u U q ρ) in
structure Splits : Prop where
  acts (i) : Acts (q i) (U i)
  into {k : I} {t : Finset I} : k ∈ S → k ∉ t → Under u (fun i => (1 + q i k).image (U i (insert k t)).top) fun i => ((U i).mod (ρ i) t).rel
  fixes {k : I} {t : Finset I} : k ∈ S → k ∉ t → Under u (fun i => (q i k).image ((U i (insert k t)).top ⊓ ρ i)) fun i => (U i t).rel

namespace Splits
variable (h : Splits S u U q ρ)
include h

theorem cut (m : k ∈ S) (a : k ∉ t) (b : k ∉ c) :
    Under u (fun i => (q i k).image (((U i).mod (ρ i)).cut c (insert k t)).rel) fun i => ((U i).cut c t).rel := by
  simp only [Mod.mod_cut, Lin.Map.image_sup]; exact .sup_le (.of_le fun i => (h.acts i).cut a b) ((h.fixes m a).right fun _ => le_sup_left)

theorem obeys (a : j ∈ S) (b : k ∈ S) (n : j ≠ k) (x : j ∉ t) (y : k ∉ t) : Obeys u (U ·) q j k t := by
  simp only [Obeys, Lin.Map.mul_eq_comp, Lin.Map.image_comp]
  exact ((h.into (t := insert k t) a (by simp [*])).image _).trans (by simpa using h.cut (c := ∅) b y)

variable (r : Regular u U s T d) (m : j ∈ S ∩ T) (spare : J ⊆ S ∩ T) (many : d < #J)
include r m spare many

set_option maxHeartbeats 600000 in
theorem kernel (a : s ⊆ t) (b : t ∪ c ⊆ T) (n : Disjoint t c) (x : j ∉ t) (y : j ∉ c) (o : Disjoint (insert j t) J) (l : ∀ i, X i ≤ (U i (insert j t)).top)
    (z : Under u (fun i => (q i j).image (X i)) fun i => ((U i).cut c t).rel) : Under u X fun i => (((U i).mod (ρ i)).cut c (insert j t)).rel := by
  induction e : #(J \ c) generalizing c X with
  | zero =>
    have k := r.vanish (t := insert j t) (c := c) (a.trans (subset_insert ..)) (by rw [insert_union]; exact insert_subset (Finset.mem_inter.1 m).2 b)
      (disjoint_insert_left.2 ⟨y, n⟩) (many.trans_le (card_le_card (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 e))))
    exact k.mono fun i => excess_mono₃ (l i) ((U i).le_mod_cut _)
  | succ _ ih =>
    obtain ⟨k, p⟩ := card_pos.1 ((Nat.succ_pos _).trans_eq e.symm)
    have ⟨kJ, kc⟩ := mem_sdiff.1 p
    have kt := disjoint_right.1 o kJ
    have ⟨kS, kT⟩ := Finset.mem_inter.1 (spare kJ)
    have ⟨jS, jT⟩ := Finset.mem_inter.1 m
    have kt' := mt mem_insert_of_mem kt
    let A (i) := (((U i).mod (ρ i)).cut c (insert j t)).rel
    let Y (i) := (U i (insert k (insert j t))).top ⊓ (A i ⊔ X i)
    have one := ih (c := insert k c) (by rw [union_insert]; exact insert_subset kT b) (disjoint_insert_right.2 ⟨kt', n⟩) (by clear * - y kt; grind) l
      (z.right fun i => le_sup_left.trans (U i).cut_insert.ge) (by rw [sdiff_insert, card_erase_of_mem p, e]; rfl)
    have jk : j ∉ insert k t := by clear * - x kt; grind
    have yl (i) : Y i ≤ (U i (insert j (insert k t))).top := insert_comm k j t ▸ inf_le_left
    have two := (Under.le_inf (.of_le fun i => (Lin.Map.image_mono _ (yl i)).trans ((h.acts i).top.image jk)) (((h.cut jS x y).sup_le z).left fun i =>
      (Lin.Map.image_mono _ inf_le_right).trans_eq (Lin.Map.image_sup ..))).trans (r.kernel a (insert_subset kT b) n kt' kc)
    have three : Under u Y fun i => (((U i).mod (ρ i)).cut c (insert k t)).rel := .left (.sup_le (((h.into jS jk).left fun i =>
      Lin.Map.image_mono _ (yl i)).right fun _ => le_sup_left) (two.right fun i => (U i).le_mod_cut _)) fun _ => le_image_sup ..
    have four := (Under.le_inf (.of_le fun i => (Lin.Map.image_mono _ inf_le_left).trans ((h.acts i).top.image kt)) ((three.image _).trans (h.cut kS kt' kc))).trans
      (r.kernel a (insert_subset jT b) n x y)
    have five : Under u Y A := .left (.sup_le (((h.into kS kt).left fun i => Lin.Map.image_mono _ (show Y i ≤ _ from inf_le_left)).right fun _ => le_sup_left)
      (four.right fun i => le_sup_left.trans ((U i).mod_cut _).ge)) fun _ => le_image_sup ..
    refine ((one.le_inf (.of_le fun i => le_sup_right (a := A i))).right fun i => ?_).trans ((Under.refl A).sup_le five)
    rw [Mod.cut_insert]; exact (sup_inf_assoc_of_le _ le_sup_left).le

theorem flat {c'} (h' : Splits S u V q ρ) (a : s ⊆ t) (b : t ∪ c ⊆ T) (n : Disjoint t c) (x : j ∉ t) (y : j ∉ c) (o : Disjoint (insert j t) J) {t'}
    (x' : j ∉ t') (y' : j ∉ c') (z : Under u (fun i => (U i t).top ⊓ ((V i).cut c' t').rel) fun i => ((U i).cut c t).rel) :
    Under u (fun i => (U i (insert j t)).top ⊓ (((V i).mod (ρ i)).cut c' (insert j t')).rel) fun i => (((U i).mod (ρ i)).cut c (insert j t)).rel :=
  h.kernel r m spare many a b n x y o (fun _ => inf_le_left) (.trans (.le_inf (.of_le fun i => (Lin.Map.image_mono _ inf_le_left).trans ((h.acts i).top.image x))
    ((h'.cut (Finset.mem_inter.1 m).1 x' y').left fun _ => Lin.Map.image_mono _ inf_le_right)) z)

theorem regular (x : j ∉ s) (y : j ∉ J) : Regular u (fun i => (U i).mod (ρ i)) (insert j s) (T \ J) d where
  vanish a b n l := (r.vanish ((subset_insert ..).trans a) (b.trans sdiff_subset) n l).mono fun i => excess_mono₃ le_rfl ((U i).le_mod_cut _)
  step {t c k} a b n p z := by
    obtain ⟨t, e, rfl⟩ : ∃ t', j ∉ t' ∧ insert j t' = t := ⟨_, notMem_erase j t, insert_erase (a (mem_insert_self ..))⟩
    simp only [← Mod.excess_kernel]
    have ⟨jc, n⟩ := disjoint_insert_left.1 n
    have st : s ⊆ t := by
          clear * - a x; simp only [Finset.subset_iff, Finset.disjoint_left, Finset.ext_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_inter, Finset.mem_compl, List.mem_toFinset, List.mem_cons] at *; grind only
    have tT : insert k (t ∪ c) ⊆ T := by
          clear * - b; simp only [Finset.subset_iff, Finset.disjoint_left, Finset.ext_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_inter, Finset.mem_compl, List.mem_toFinset, List.mem_cons] at *; grind only
    have := h.flat r m spare many h (t := insert k t) (c := c) (c' := c) (t' := t) (st.trans (subset_insert ..)) (by rwa [insert_union])
      (disjoint_insert_left.2 ⟨z, n⟩) (by clear * - p e; grind) jc (by
          clear * - b; simp only [Finset.subset_iff, Finset.disjoint_left, Finset.ext_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_inter, Finset.mem_compl, List.mem_toFinset, List.mem_cons] at *; grind only) e jc
      (r.kernel st tT n (mt mem_insert_of_mem p) z)
    rwa [insert_comm] at this

end Splits

theorem Regular.part (r : Regular u U s T d) (e : Regular u (fun i => (U i).mod (ρ i)) s T d) : Regular u (fun i => (U i).part (ρ i)) s T d := by
  have key {t c} (a : s ⊆ t) (b : t ∪ c ⊆ T) (n : Disjoint t c) :
      Under u (fun i => ((U i).mod (ρ i) t).rel ⊓ ((U i).cut c t).rel) fun i => (((U i).part (ρ i)).cut c t).rel := by
    induction c using Finset.induction_on with
    | empty => exact .of_le (by simp [Mod.part])
    | insert k c z ih =>
      have ⟨x, n⟩ := disjoint_insert_right.1 n
      have p := (Under.refl fun i => ((U i).mod (ρ i) t).rel).inf ((Under.refl fun i => ((U i).cut c t).rel).sup (e.kernel a (by simpa using b) n x z))
      simp only [Mod.cut_insert]
      refine ((p.left fun i => le_inf inf_le_left ?_).right fun i => ?_).trans ((ih (by grind) n).sup (.refl _))
      · rw [← sup_inf_assoc_of_le _ (le_sup_left.trans ((U i).mod_cut _).ge), inf_comm]; exact inf_le_inf_left _ le_sup_left
      rw [inf_sup_assoc_of_le _ (show _ ≤ ((U i).mod (ρ i) t).rel from ((U i).part (ρ i)).top_le), Mod.mod_cut, ← sup_assoc]
      exact inf_le_inf_left _ (sup_le_sup (sup_le le_rfl (((U i).cut c).rel_anti (subset_insert ..))) le_sup_right)
  have le (i t c) : (((U i).part (ρ i)).cut c t).dim ≤ ((U i).cut c t).dim - (((U i).mod (ρ i)).cut c t).dim +
      exc (((U i).mod (ρ i) t).rel ⊓ ((U i).cut c t).rel) (((U i).part (ρ i)).cut c t).rel := by
    rw [(U i).dim_mod_cut (ρ i), add_sub_cancel_left, ← Obj.dim_of]; exact excess_triangle₄ ..
  refine .of_alt (fun {t c} a b n => (((r.alt a b n).sub (e.alt a b n)).le.add (key a b n)).mono fun i => ?_) fun {t c} a b n l =>
    ((r.vanish a b n l).add (key a b n)).mono fun i => (le i t c).trans (by simp)
  have : (U i).alt t c = ((U i).mod (ρ i)).alt t c + ((U i).part (ρ i)).alt t c := by
    simp only [Mod.alt, ← sum_add_distrib, ← mul_add]
    exact sum_congr rfl fun r _ => congrArg _ (by have := (U i).dim_mod_cut (ρ i) (c := ∅) (t := t ∪ r); rwa [Mod.cut_empty, Mod.cut_empty] at this)
  linarith [le i t c]

variable {F G : Set (List I)} {q' : ι → I → Ω.Map Unit Unit}

theorem small_rank_sub {U : ι → Finset I → Obj Ω} (h : ∀ a w, a ∉ w → a :: w ∈ F → w ∈ G →
    Under u (fun i => (q i a - q' i a).image (U i (insert a w.toFinset)).top) fun i => (U i w.toFinset).rel) :
    Near u (fun i => rank (q i) (U i) F G) fun i => rank (q' i) (U i) F G := by
  classical
  have k : Under u (fun i => (diff (q i) - diff (q' i)).image (src (U i) F)) fun i => nullSubspace (U i) G := by
    refine .left (.total (A := fun i w => ({a | a ∉ w ∧ a :: w ∈ F} : Finset I).sup fun a => (q i a - q' i a).image (U i (insert a w.toFinset)).top) fun w _ => ?_)
      fun i => image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_total.2 fun w => ?_)
    · by_cases f : w ∈ G
      · simp only [f, ite_true]; exact .finsetSup fun p m => h _ _ (mem_filter.1 m).2.1 (mem_filter.1 m).2.2 f
      · exact .of_le (by simp [f])
    simp only [Lin.Map.sub_apply, map_sub, Pi.sub_apply, fill_diff, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    refine sum_mem fun a _ => ?_
    by_cases k : a ∉ w ∧ a :: w ∈ F
    · exact le_sup (α := Ω.Sub Unit) (b := a) (by simpa using k) (ap_mem (f := q i a - q' i a) (by simpa using (mem_src.1 m).1 (a :: w)))
    obtain k | k := not_and_or.1 k
    exacts [by simp [fill_eq_zero, not_not.1 k], by simp [(mem_src.1 m).2 _ k]]
  have l {f g : Ω.Map (Word I) (Word I)} (X Y) : exc (f.image X) Y - exc (g.image X) Y ≤ exc ((f - g).image X) Y :=
    sub_le_iff_le_add.2 ((excess_mono₃ (by simpa using Lin.Map.image_add_le (f - g) g X) le_rfl).trans (excess_sup_le₂ ..))
  exact ⟨Small.mono k fun _ => l .., Small.mono k fun _ => (l ..).trans (excess_mono₃ (image_le_iff.2 fun x m =>
    Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨-x, neg_mem m, by simp [neg_add_eq_sub]⟩)) le_rfl)⟩

theorem rank_neg_one {U : Finset I → Obj Ω} (a : ∀ w, k :: w ∉ F) (b : ∀ w ∈ G, ∃ v, w = k :: v) : rank (-1) U F G = 0 :=
  excess_eq_zero₂.2 <| image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 <| mem_nullSubspace.2 fun w p => by
    obtain ⟨v, rfl⟩ := b w p
    have e (m : Ω.M) : ap (-1) m = -m := rfl
    simp [fill_diff, del, e, fun w => (mem_src.1 m).2 _ (a w), del_zero]

theorem mem_words_cons {A : Set I} {l w : List I} (o : ∀ k ∈ l, k ∉ A) (a : k ∈ A) :
    (w ∈ words A l [] ∧ ∃ v, w = k :: v) ↔ w ∈ after [k] (tails A l) ∩ {w | l ⊆ w} := by
  simp only [words, List.append_nil]; constructor
  · rintro ⟨⟨⟨n, r, ⟨m, p, s⟩, e⟩, c⟩, v, rfl⟩; exact ⟨⟨n, v, ⟨m, p, .trans (by grind) s⟩, rfl⟩, c⟩
  · rintro ⟨⟨n, r, ⟨m, p, s⟩, rfl⟩, c⟩; exact ⟨⟨⟨n, k :: r, ⟨k :: m, by grind, s.cons_cons _⟩, rfl⟩, c⟩, r, rfl⟩

theorem words_head {A : Set I} {l w : List I} (n : l.Nodup) (m : w ∈ words A l []) : w = l ∨ ∃ k ∈ A, ∃ v, w = k :: v := by
  obtain ⟨⟨-, r, ⟨m, p, s⟩, rfl⟩, c⟩ := m
  rw [List.append_nil] at s
  obtain ⟨_ | ⟨k, x⟩, y, rfl, a, b⟩ := List.sublist_append_iff.1 s
  exacts [.inl (b.eq_of_length_le (n.subperm c).length_le), .inr ⟨k, p k (a.subset List.mem_cons_self), _, rfl⟩]

variable (β S d) in
structure Blocks where
  list : β → List I
  index : I → β
  nodup (x) : (list x).Nodup
  mem (x) : ∀ k ∈ list x, index k = x ∧ k ∈ S
  long (x) : d < (list x).length

variable [Fintype β] {l : List I} {a : ℕ} {A : Finset I} (R : Blocks β A d) (n : l.Nodup) (o : ∀ k ∈ l, k ∉ A) (many : a < Fintype.card β)
  (b : ∀ t, Small u fun i => (U i t).dim)
include R n o many b

set_option maxHeartbeats 600000 in
theorem Regular.small_after (r : Regular (fun i => η i * u i) U l.toFinset (l.toFinset ∪ A) d) {w : List I} (m : w.length ≤ 1) (p : ∀ k ∈ w, k ∈ A) :
    Small (fun i => η i * u i) fun i => homol 0 (U i) (after w (tails A l) ∩ {w | l ⊆ w}) a := by
  classical
  have g := (glues (U := (U ·)) (u := fun i => η i * u i) (G := {w | ∀ k ∈ w, k ∈ l.toFinset ∪ A}) (q := fun _ => 0) (fun i => (U i).acts_zero)
    (fun _ _ _ _ _ _ => obeys_zero fun _ => rfl) a).over l
  have z := R.mem
  suffices cube : ∀ x (w : List I), w.Disjoint (R.list x ++ l) → after w {t | t.Sublist (R.list x ++ l)} ∩ {w | l ⊆ w} ⊆ {w | ∀ k ∈ w, k ∈ l.toFinset ∪ A} →
      Small (fun i => η i * u i) fun i => homol 0 (U i) (after w {t | t.Sublist (R.list x ++ l)} ∩ {w | l ⊆ w}) a by
    have c : a < #(w.map R.index).toFinsetᶜ + w.length := by have := (w.map R.index).toFinset_card_le; rw [card_compl]; rw [List.length_map] at this; omega
    have k := g.words (R := R.list) (b := R.index) (a := a) (u := w) (l := l) (S := A) (fun x k m => ⟨(z x k m).1, (o k · (z x k m).2)⟩) cube
      (fun w T c _ => small_homol (by rintro _ ⟨⟨-, r, -, rfl⟩, -⟩; rw [List.length_append]; omega)) c
      (fun x a k b => ⟨(z x k b).2, fun c => mem_compl.1 a (List.mem_toFinset.2 (List.mem_map.2 ⟨k, c, (z x k b).1⟩))⟩) fun k a => ⟨o k a, mt (p k) (o k a)⟩
    refine k ?_
    rintro _ ⟨⟨-, r, ⟨m, a, s⟩, rfl⟩, -⟩ k x
    obtain x | x := List.mem_append.1 x
    exacts [mem_union_right _ (p k x), (List.mem_append.1 (s.subset x)).elim (mem_union_right _ <| a k ·) (mem_union_left _ <| List.mem_toFinset.2 ·)]
  clear g; intro x w d s
  by_cases p : w.Nodup; swap
  · exact small_homol (by rintro _ ⟨⟨n, r, -, rfl⟩, -⟩; exact (p n.of_append_left).elim)
  have nd := p.append ((R.nodup x).append n fun k a b => o k b (z x k a).2) d
  have e := after_eq_pattern (w := w) (f := R.list x) (t := l) (l := []) (by simpa only [List.append_nil])
  simp only [List.append_nil] at e; rw [e] at s ⊢
  refine r.small (f := R.list x) b nd ((List.sublist_append_left ..).trans (List.sublist_append_right ..)) (@s (w ++ (R.list x ++ l)) ⟨.refl _, fun _ h _ => h⟩)
    (fun k m => ?_) (R.long x) a
  rw [List.mem_toFinset] at m; exact ⟨by simp [m], fun h => o k m (z x k h).2⟩

theorem Splits.homol_le (h : Splits S (fun i => η i * u i) U q ρ) (sub : A ⊆ S) (r : Regular (fun i => η i * u i) U l.toFinset (l.toFinset ∪ A) d)
    (e : Regular (fun i => η i * u i) (fun i => (U i).mod (ρ i)) l.toFinset (l.toFinset ∪ A) d) (ne : l ≠ []) :
    Near (fun i => η i * u i) (fun i => homol (q i) (U i) (words A l []) a) fun i => if a = l.length then ((U i).mod (ρ i) l.toFinset).dim else 0 := by
  classical
  set W := words A l []; set E := fun i => (U i).mod (ρ i); set v := fun i => η i * u i
  have lW : l ∈ W := ⟨⟨n, l, ⟨[], nofun, by simp⟩, rfl⟩, fun _ => id⟩
  have first {k w} (x : k ∉ w) (y : k :: w ∈ W) (z : w ∈ W) : k ∈ S := sub ((mem_of_words y List.mem_cons_self).resolve_right fun h => x (z.2 (by simpa using h)))
  have single (U : Mod Ω I) : size U {l} = (U l.toFinset).dim := by
    rw [size_eq, sum_eq_single_of_mem ⟨l, n⟩ (by simp)]; exact fun w m e => (e (Subtype.ext (by simpa using m))).elim
  have quot {F G} (f : F ⊆ W) (g : G ⊆ W) : Near v (fun i => rank (q i) (E i) F G) fun i => rank (-1) (E i) F G :=
    small_rank_sub (q' := fun _ => -1) fun k w x y z => by simpa [add_comm] using! h.into (t := w.toFinset) (first x (f y) (g z)) (by simpa)
  have fix {k w} (x : k ∉ w) (y) (z) := h.cut (t := w.toFinset) (c := ∅) (first x y z) (by simpa) (by simp)
  simp only [Mod.cut_empty] at fix
  have ranks (a) : Small v fun i => rank 0 ((U i).part (ρ i)) (deg W a) W + rank (-1) (E i) (deg W a) W - rank (q i) (U i) (deg W a) W := by
    let Z (i) : Mod Ω I := ⟨fun t => ⟨(E i t).rel, (E i t).rel, le_rfl⟩, (E i).rel_anti, (E i).rel_anti⟩
    have x := small_rank_sub (u := v) (q := q) (q' := fun _ => 0) (F := deg W a) (G := W) (U := fun i => (U i).part (ρ i)) fun k w x y z => by
      simpa using! fix x y.1 z
    have y := small_rank_sub (u := v) (q := q) (q' := fun _ => 0) (F := deg W a) (G := W) (U := (Z ·)) fun k w x y z => by
      simpa using! (fix x y.1 z).right (Z := fun i => (E i w.toFinset).rel) fun _ => le_sup_left
    refine ((x.ge.add y.le).add (quot (F := deg W a) (fun _ => And.left) .rfl).ge).mono fun i => ?_
    have z : rank 0 (Z i) (deg W a) W = 0 := excess_eq_zero₂.2 (((Z i).acts_zero.src (G := .univ) (by simp)).trans (total_mono fun w => by by_cases w ∈ W <;> simp [*, Z]))
    have f : rank (q i) ((U i).part (ρ i)) (deg W a) W + rank (q i) (E i) (deg W a) W ≤ rank (q i) (U i) (deg W a) W + rank (q i) (Z i) (deg W a) W :=
      frobenius (Lin.Map.image_mono _ (total_mono fun w => by split; exacts [(E i _).le, le_rfl])) (total_mono fun w => by split; exacts [le_sup_left, le_rfl])
    linarith
  have heads (s : Finset I) (p : s ⊆ A) : Small v fun i => homol (-1) (E i) {w ∈ W | w = l ∨ ∃ k ∈ s, ∃ v, w = k :: v} a - size (E i) (deg {l} a) := by
    induction s using Finset.induction_on with
    | empty => exact .of_nonpos fun i => by convert sub_nonpos.2 (homol_le_size (F := {l}) (-1) (E i) a); ext; simp +contextual [lW]
    | insert k s z ih =>
      have ⟨x, p⟩ := insert_subset_iff.1 p
      have no (w) : k :: w ∉ {w ∈ W | w = l ∨ ∃ k ∈ s, ∃ v, w = k :: v} := by rintro ⟨-, rfl | ⟨j, m, v, ⟨⟩⟩⟩; exacts [o k List.mem_cons_self x, z m]
      set B := {w ∈ W | w = l ∨ ∃ k ∈ s, ∃ v, w = k :: v}; set D := after [k] (tails A l) ∩ {w | l ⊆ w}
      have md {w} : (w ∈ W ∧ ∃ v, w = k :: v) ↔ w ∈ D := mem_words_cons o x
      refine ((ih p).add (Regular.small_after (U := E) (r := e) R n o many (fun t => (b t).mono fun _ => excess_mono₃ le_rfl le_sup_left) (w := [k]) le_rfl (by simpa))).mono fun i => ?_
      have j := homol_union (q := -1) (U := E i) (B := B) (D := D) (fun _ => (rank_neg_one (fun w m => no w m.1) fun _ m => (md.2 m).2).trans_le (exc_nonneg ..)) a
      rw [show B ∪ D = {w ∈ W | w = l ∨ ∃ j ∈ insert k s, ∃ v, w = j :: v} by
        ext; simp only [Set.mem_union, ← md, B, Set.mem_ofPred, exists_mem_insert, ← and_or_left, or_assoc]; rw [or_comm (a := ∃ v, _ = k :: v)],
        show B ∩ D = ∅ from Set.eq_empty_of_forall_notMem fun w m => by obtain ⟨v, rfl⟩ := (md.2 m.2).2; exact no v m.1] at j
      have y (a) : rank (-1) (E i) (deg ∅ a) ∅ = 0 := rank_neg_one (k := k) (fun _ => And.left) nofun
      have t (a) : rank 0 (E i) (deg D a) D ≤ rank (-1) (E i) (deg D a) D := rank_le_of_head (by
        rintro c w ⟨⟨⟨n, _, -, ⟨⟩⟩, -⟩, -⟩ ⟨⟨-, _, -, rfl⟩, -⟩; simp at n)
      have : 0 ≤ size (E i) (deg ∅ a) := exc_nonneg ..
      change _ ≤ _ + homol 0 (E i) D a; simp only [homol, y] at j ⊢; linarith [t a, t (a + 1)]
  have sz (i) : size (U i) (deg W a) = size (E i) (deg W a) + size ((U i).part (ρ i)) (deg W a) := by
    simp only [size_eq, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by have := (U i).dim_mod_cut (ρ i) (c := ∅) (t := w.1.toFinset); rwa [Mod.cut_empty, Mod.cut_empty] at this
  constructor
  · have x := Regular.small_after (U := fun i => (U i).part (ρ i)) (r := r.part e) R n o many (fun t => (b t).mono fun i => excess_mono₃ (E i t).le le_rfl) (w := []) (by simp) nofun
    have y := heads A le_rfl
    rw [show {w ∈ W | w = l ∨ ∃ k ∈ A, ∃ v, w = k :: v} = W from Set.sep_eq_self_iff_mem_true.2 fun _ => words_head n] at y
    rw [show after [] (tails A l) ∩ {w | l ⊆ w} = W by simp [W, words]] at x
    refine ((x.add y).add ((ranks a).add (ranks (a + 1)))).mono fun i => ?_
    have : size (E i) (deg {l} a) = if a = l.length then (E i l.toFinset).dim else 0 := by
      split
      · rw [← single]; congr 1; ext; simp +contextual [deg, *]
      · exact (size_eq _).trans (sum_eq_zero fun w m => by simp [deg] at m; grind)
    unfold homol; linarith [sz i]
  split_ifs with c; swap
  · simpa using convex_words.small h.acts (obeys_words (l := []) (t := l) (S := A) (by simpa using o) (by simp) fun a x b y t => h.obeys (sub x) (sub y)) a
  have len {w} (m : w ∈ W) := (n.subperm m.2).length_le
  have long {k w} (x : k ∈ A) (m : k :: w ∈ W) := (List.Nodup.subperm (List.nodup_cons.2 ⟨(o k · x), n⟩) (List.cons_subset.2 ⟨List.mem_cons_self, m.2⟩)).length_le
  have dl : deg W a = {l} := Set.eq_singleton_iff_unique_mem.2 ⟨⟨lW, c.symm⟩, fun w m => (words_head n m.1).resolve_right (by
    rintro ⟨k, x, v, rfl⟩; have := long x m.1; have := m.2; simp at *; omega)⟩
  refine (quot (F := deg W (a + 1)) (G := {l}) (fun _ => And.left) (by simpa)).le.mono fun i => ?_
  obtain ⟨j, t, e⟩ := List.exists_cons_of_ne_nil ne
  rw [rank_neg_one (k := j) (fun w m => by
    obtain p | ⟨k, x, v, ⟨⟩⟩ := words_head n m.1; exacts [by have := m.2; rw [p] at this; omega, o j (by simp [e]) x]) (by simp [e])]
  have x : rank (q i) (U i) (deg W a) W ≤ rank (q i) (U i) (deg W a) ∅ := rank_le (fun _ m _ _ _ => m) fun u p w m _ e => by have := len m; have := p.2; omega
  rw [show rank (q i) (U i) (deg W a) ∅ = 0 from excess_eq_zero₂.2 (image_src_le (by simp))] at x
  have y : rank (q i) (U i) (deg W (a + 1)) W ≤ rank (q i) (U i) (deg W (a + 1)) {l} :=
    rank_le (fun _ m _ _ _ => m) fun u p w m _ e => dl ▸ ⟨m, by have := p.2; omega⟩
  have z : rank (q i) (U i) (deg W (a + 1)) {l} ≤ rank (q i) (E i) (deg W (a + 1)) {l} + size ((U i).part (ρ i)) {l} := by
    refine (excess_triangle₄ _ (nullSubspace (E i) {l}) _).trans_eq (congrArg _ ?_)
    simp only [size, src, nullSubspace, excess_total]; exact sum_congr rfl fun w _ => by split; exacts [rfl, by simp [exc]]
  have := sz i; rw [dl, single (E i)] at this
  rw [homol]; nth_rw 1 [dl]; linarith

end SteinbergForms.ModuleWords
