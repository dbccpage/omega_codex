import Gln.GaussianModel.SteinbergForms.Descent.Words.KoszulCube

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations Lin.Sub List
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {Ω : Lin} [Tensor Ω] {I β : Type} [Fintype I] [DecidableEq I] {F G : Set (List I)} {w l f : List I} {A : Set Site} {s t c T : Finset I} {a d : ℕ}
set_option linter.unusedSectionVars false

theorem Mod.acts_zero (U : Mod Ω I) : Acts 0 U := ⟨⟨U.top_anti, by simp⟩, U.rel_anti, by simp⟩
theorem src_mem {C : Class Ω} {U : Finset I → Obj Ω} (h : ∀ t, C (U t).top) : C (src U F) := total_mem C fun _ => by split; exacts [h _, C.bot]
theorem nullSubspace_mem_class {C : Class Ω} {U : Finset I → Obj Ω} (h : ∀ t, C (U t).rel) : C (nullSubspace U F) := total_mem C fun _ => by split; exacts [h _, C.top]

theorem rank_le_of_head {q} {U : Finset I → Obj Ω} (h : ∀ a w, a :: w ∈ F → w ∉ G) : rank 0 U F G ≤ rank q U F G :=
  sub_le_sub_right (rk_mono (sup_le (image_le_iff.2 fun x m => mem_preimage.2 (mem_sup.2 ⟨_, mem_image.2 ⟨x, m, rfl⟩, diff 0 x - diff q x,
    mem_nullSubspace.2 fun w k => by simp [fill_diff, fill_bdry, fun a => (mem_src.1 m).2 (a :: w) (h a w · k)], add_sub_cancel ..⟩)) le_sup_right)) _

theorem rank_mul {V N : Mod Ω I} (v : ∀ t, (V t).In (On A)) (n : ∀ t, (N t).In (On Aᶜ)) (e : ∀ w ∈ F, N w.toFinset = N (t ∪ w.toFinset ∩ c)) (g : G ⊆ F) :
    ∑ r ∈ c.powerset, rank 0 V {w ∈ G | w.toFinset ∩ c ⊆ r} F * (N.cut (c \ r) (t ∪ r)).dim ≤
      rank 0 (V * N : Mod Ω I) G F + size V F * (∑ r ∈ c.powerset, (N.cut (c \ r) (t ∪ r)).dim - (N t).dim) := by
  classical
  let X := total fun w => if w ∈ F then (V w.toFinset).top else ⊤
  let Y := (diff 0).image (src (V * N : Mod Ω I) G)
  let Z (r : Finset I) := (diff 0).image (src V {w ∈ G | w.toFinset ∩ c ⊆ r})
  let K := nullSubspace V F ⊓ (N t).top.pow _ ⊔ X ⊓ (N t).rel.pow _
  have x : On A X := total_mem _ fun _ => by split; exacts [(v _).top, Class.top _]
  have b : On A (nullSubspace V F) := nullSubspace_mem_class (v · |>.rel)
  have z (r) : On A (Z r) := (hasMap_diff fun _ => .zero).image (src_mem (v · |>.top))
  have l : nullSubspace V F ≤ X := total_mono fun w => by split; exacts [Obj.le _, le_rfl]
  have le {U : Mod Ω I} (h : ∀ t, (U t).top ≤ (V t).top) (G) : (diff 0).image (src U G) ≤ X :=
    (U.acts_zero.src (G := .univ) (by simp)).trans (total_mono fun w => by by_cases w ∈ F <;> simp [*])
  have y : Y ≤ X ⊓ (N t).top.pow _ := le_inf (le (fun _ => inf_le_left) _) <| image_le_iff.2 fun x m => mem_preimage.2 <| by
    rw [diff_zero]; refine Descent.app_mem_pow _ (total_const (I := I) (N t).top ▸ total_mono (fun w => ?_) m)
    split; exacts [inf_le_right.trans (e w (g ‹_›) ▸ N.top_anti Finset.subset_union_left), bot_le]
  have k : exc Y K ≤ rank 0 (V * N : Mod Ω I) G F := quotRank_le_of_inf_le <| (inf_le_inf_right _ y).trans <| by
    simp only [K, X, nullSubspace, ← total_const, total_inf, total_sup]
    refine total_mono fun w => ?_
    by_cases m : w ∈ F <;> simp only [m, ite_true, if_false]
    · rw [Mod.mul_apply, e w m]
      exact inf_le_right.trans (sup_le_sup (inf_le_inf_left _ (N.top_anti Finset.subset_union_left)) (inf_le_inf_left _ (N.rel_anti Finset.subset_union_left)))
    · simp
  have h := N.excess_le_sum_powerset (t := t) (c := c) (K := K ⊔ Y) (B := fun r => nullSubspace V F ⊔ Z r) x (fun r => ⟨Class.sup _ b (z r), sup_le l (le (fun _ => le_rfl) _)⟩) n
    (le_sup_of_le_left le_sup_right) fun r _ => by
      rw [sup_inf_pow (On.indep_compl b (n _).top) (On.indep_compl (z r) (n _).top)]
      refine sup_le_sup (le_sup_of_le_left (inf_le_inf_left _ (pow_mono (N.top_anti Finset.subset_union_left)))) ?_
      simp only [Z, Y, diff_zero, Lin.Map.image_ofMat]
      rw [← map_inf_pow (On.indep_compl (src_mem (v · |>.top)) (n _).top), src, ← total_const, total_inf]
      refine Lin.Sub.map_mono _ (total_mono fun w => ?_)
      split
      · next m => rw [if_pos m.1, Mod.mul_apply, e w (g m.1)]; exact inf_le_inf_left _ (N.top_anti (Finset.union_subset_union_right m.2))
      · simp
  have s : exc X (nullSubspace V F) = size V F := by simp only [X, size, src, nullSubspace, excess_total]; exact Finset.sum_congr rfl fun w _ => by split <;> simp [exc]
  have r (r) : exc X (nullSubspace V F ⊔ Z r) = size V F - rank 0 V {w ∈ G | w.toFinset ∩ c ⊆ r} F := eq_sub_of_add_eq (s ▸ (exc_eq_exc_sup_add (le (fun _ => le_rfl) _) _).symm)
  have q := (exc_inf_pow_eq_mul_dim x b l (n t)).symm.trans (exc_eq_exc_sup_add y K)
  simp only [r, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, s] at h q; linarith

theorem homol_mul_const {V : Mod Ω I} {X : Obj Ω} (v : ∀ t, (V t).In (On A)) (x : X.In (On Aᶜ)) :
    homol 0 (V * .const X : Mod Ω I) F a ≤ homol 0 V F a * X.dim := by
  have h (a) := rank_mul (N := .const X) (t := ∅) (c := ∅) (F := F) (G := deg F a) v (fun _ => x) (by simp) fun _ => And.left
  have s : size (V * .const X : Mod Ω I) (deg F a) = size V (deg F a) * X.dim := by simp [size_eq, Obj.dim_mul (v _) x, Finset.sum_mul]
  simp at h; unfold homol; linarith [h a, h (a + 1)]

theorem Glues.patterns {Z} (h : Glues Z) (n : l.Nodup) (r : f <+ l) (s : ∀ w ∈ F, w <+ l) (c : ∀ u ∈ F, ∀ w, w <+ l → (∀ k ∉ f, k ∈ w ↔ k ∈ u) → w ∈ F)
    (z : ∀ l, f <+ l → l.Nodup → Z (pattern l f)) : Z F := by
  have e {w} (s : w <+ l) : l.filter (· ∈ w) = w := ((show w.filter (· ∈ w) = w by simp) ▸ s.filter (· ∈ w)).eq_of_length_le
    ((n.filter _).subperm fun _ => by simp).length_le |>.symm
  have sub {w} {p : I → Bool} (s : w <+ l) (h : ∀ k ∈ w, p k) : w <+ l.filter p := filter_eq_self.2 h ▸ s.filter p
  refine h.fibres (filter (· ∉ f)) (fun w m => n.sublist (s w m)) (fun _ _ _ _ r => r.filter _) fun u m => ?_
  convert z (l.filter fun k => k ∈ u ∨ k ∈ f) (sub r (by simp +contextual)) (n.filter _)
  refine Set.ext fun w => ⟨fun ⟨p, q⟩ => ?_, fun ⟨p, q⟩ => ?_⟩
  · have k (k) := congrArg (k ∈ ·) q
    exact ⟨sub (s w p) fun j => by have := k j; grind, fun j => by have := k j; grind⟩
  have t := p.trans filter_sublist
  have k (k) (n : k ∉ f) : k ∈ w ↔ k ∈ u := ⟨fun x => by have := p.subset x; grind, fun x => q k (by simp [x, (s u m).subset x]) n⟩
  refine ⟨c u m w t k, ?_⟩
  rw [← e t, ← e (s u m), filter_filter, filter_filter]; exact filter_congr (by grind)

variable {ι κ : Type*} {u v η : ι → ℝ} {U V N : ι → Mod Ω I} {q : ι → I → Ω.Map Unit Unit} {A : ι → Set Site}

theorem obeys_zero {a b : I} {U : ι → Finset I → Obj Ω} (h : ∀ i, q i b = 0) : Obeys u U q a b t := Under.of_le (by simp [h])

theorem glues_zero : Glues fun F => Small u fun i => homol 0 (U i) F a := by
  simpa using glues (u := u) (G := .univ) (q := fun _ => 0) (fun i => (U i).acts_zero) (fun _ _ _ _ _ _ => obeys_zero fun _ => rfl) a

variable (u V) in
def Defect (f : List I) : Prop := ∀ l a, f <+ l → l.Nodup → Small u fun i => homol 0 (V i) (pattern l f) a

theorem small_size {U : ι → Finset I → Obj Ω} (b : ∀ t, Small u fun i => (U i t).dim) (F) : Small u fun i => size (U i) F := by
  simp only [size_eq]; exact .sum fun _ _ => b _

set_option maxHeartbeats 600000 in
theorem Regular.small_mul (h : Regular (fun i => η i * v i) N s T d) (o : ∀ i t, (V i t).In (On (A i))) (o' : ∀ i t, (N i t).In (On (A i)ᶜ))
    (bu : ∀ t, Small u fun i => (V i t).dim) (bv : ∀ t, Small v fun i => (N i t).dim) (n : l.Nodup) (r : f <+ l)
    (e : ∀ i w, w <+ l → N i w.toFinset = N i (w.toFinset ∩ T)) (m : ∀ k ∈ s, k ∈ l ∧ k ∉ f ∧ k ∈ T)
    (z : ∀ c : Finset I, c ⊆ T → c.card ≤ d → ∃ f', f' <+ f ∧ (∀ k ∈ f', k ∉ c) ∧ Defect (fun i => η i * u i) V f') (a) :
    Small (fun i => η i * (u i * v i)) fun i => homol 0 (V i * N i : Mod Ω I) (pattern l f) a := by
  classical
  let c := f.toFinset ∩ T; let t := (l.toFinset \ f.toFinset) ∩ T; set F := pattern l f
  have st : s ⊆ t := fun k x => by simp [t, m k x]
  have tc : t ∪ c ⊆ T := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have dis : Disjoint t c := by simp +contextual [Finset.disjoint_left, t, c]
  let ν (i r) := ((N i).cut (c \ r) (t ∪ r)).dim
  have x : Small (fun i => η i * (u i * v i)) fun i => ∑ r ∈ c.powerset, homol 0 (V i) {w ∈ F | w.toFinset ∩ c ⊆ r} a * ν i r := .sum fun p k => by
    rw [Finset.mem_powerset] at k
    obtain x | x := lt_or_ge d (c \ p).card
    · have y := (small_size (U := (V ·)) bu (deg {w ∈ F | w.toFinset ∩ c ⊆ p} a)).mono fun i => homol_le_size 0 (V i) a
      exact (y.mul (h.vanish (t := t ∪ p) (c := c \ p) (st.trans Finset.subset_union_left)
        (by rwa [Finset.union_assoc, Finset.union_sdiff_of_subset k])
        (Finset.disjoint_union_left.2 ⟨dis.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩) x) (by simp)).cast
    obtain ⟨f', y, k, z⟩ := z (c \ p) (Finset.sdiff_subset.trans Finset.inter_subset_right) x
    refine ((glues_zero.patterns (F := {w ∈ F | w.toFinset ∩ c ⊆ p}) n (y.trans r) (fun _ m => m.1.1) (fun u m w s e => ?_) (z · a)).mul
      ((bv _).mono fun _ => Mod.dim_cut_le _) (by simp)).cast
    refine ⟨⟨s, fun j a b => (e j (mt (y.subset ·) b)).2 (m.1.2 j a b)⟩, fun j a => ?_⟩
    have x := @m.2 j; have y := k j; have z := e j; clear * - a x y z
    clear_value c; simp only [Finset.mem_inter, mem_toFinset, Finset.mem_sdiff] at *; tauto
  have y := Near.sum (s := {w : Word I | w.1 ∈ deg F a}) fun w _ => ((h.pieces st tc dis w.1.toFinset).mul' (bu w.1.toFinset) (by simp)).cast
    (v := fun i => η i * (u i * v i))
  refine ((x.add y.ge).add (((h.pieces st tc dis ∅).mul' (small_size bu F) fun _ => exc_nonneg ..).le.const_mul zero_le_two).cast).mono fun i => ?_
  have e (w) (p : w ∈ F) : N i w.toFinset = N i (t ∪ w.toFinset ∩ c) :=
    (e i w p.1).trans (congrArg _ (by ext k; have x := p.2 k; have y := p.1.subset (a := k); simp [t, c]; clear * - x y; tauto))
  have k (a) := le_trans (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (rank_mono (F := deg {w ∈ F | w.toFinset ∩ c ⊆ r} a)
    (G := {w ∈ F | w.toFinset ∩ c ⊆ r}) (fun w m => by exact ⟨⟨m.1.1, m.2⟩, m.1.2⟩) fun _ => And.left) Obj.dim_nonneg)
      (rank_mul (G := deg F a) (o i) (o' i) e fun _ => And.left)
  have s : size (V i * N i : Mod Ω I) (deg F a) = ∑ w : Word I with w.1 ∈ deg F a, (V i w.1.toFinset).dim * (N i (t ∪ w.1.toFinset ∩ c)).dim :=
    (size_eq _).trans (Finset.sum_congr rfl fun w m => by rw [← e w (Finset.mem_filter.1 m).2.1]; exact Obj.dim_mul (o i _) (o' i _))
  have s' : ∑ r ∈ c.powerset, size (V i) (deg {w ∈ F | w.toFinset ∩ c ⊆ r} a) * ν i r =
      ∑ w : Word I with w.1 ∈ deg F a, (V i w.1.toFinset).dim * ∑ r ∈ c.powerset, if w.1.toFinset ∩ c ⊆ r then ν i r else 0 := by
    simp only [size_eq, ← Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm' fun _ _ => by simp only [Finset.mem_filter]; simp only [deg, Set.mem_ofPred]; clear * -; tauto
  simp only [homol, sub_mul, Finset.sum_sub_distrib, s, s', Finset.empty_inter, Finset.empty_subset, ite_true]
  simp only [ν, Finset.union_empty]; linarith [k a, k (a + 1)]

theorem Regular.small (h : Regular (fun i => η i * u i) U s T d) (b : ∀ t, Small u fun i => (U i t).dim) (n : l.Nodup) (r : f <+ l) (e : ∀ k ∈ l, k ∈ T)
    (m : ∀ k ∈ s, k ∈ l ∧ k ∉ f) (z : d < f.length) (a) : Small (fun i => η i * u i) fun i => homol 0 (U i) (pattern l f) a := by
  have o (i) : Mod.const ⟨⊤, ⊥, le_top⟩ * U i = U i := by ext : 3 <;> simp [Obj.mul_rel]
  have := h.small_mul (u := fun _ => 1) (V := fun _ => .const ⟨⊤, ⊥, le_top⟩) (A := fun _ => ∅) (fun _ _ => ⟨Class.top _, Class.bot _⟩)
    (fun _ _ => by constructor <;> simp) (fun _ => .of_le (by simp [Obj.dim])) b n r
    (fun i w s => by rw [Finset.inter_eq_left.2 fun k m => e k (s.subset (mem_toFinset.1 m))]) (by grind) (fun c _ x => ?_) a
  · simpa only [o, one_mul] using this
  obtain ⟨k, p, q⟩ := Finset.exists_mem_notMem_of_card_lt_card (x.trans_lt (toFinset_card_of_nodup (n.sublist r) ▸ z))
  exact ⟨[k], by simpa using p, by simpa, fun l a r n => .of_nonpos fun _ => homol_const (singleton_sublist.1 r) n a⟩

def words (S : Set I) (t l : List I) : Set (List I) := after [] (tails S (t ++ l)) ∩ {w | t ⊆ w}

theorem mem_of_words {S t} (m : w ∈ words S t l) {k} (x : k ∈ w) : k ∈ S ∨ k ∈ t ++ l := by
  obtain ⟨-, r, ⟨v, a, b⟩, rfl⟩ := m.1; exact (mem_append.1 (b.subset x)).imp_left (a k)

theorem convex_words {S t} : Convex (words S t l) := fun _ _ _ a b r s => ⟨after_sublist a.1 s (by simp), fun _ m => r.subset (b.2 m)⟩

theorem obeys_words {S : Set I} {t} {U : ι → Finset I → Obj Ω} (o : ∀ k ∈ t ++ l, k ∉ S) (z : ∀ i, ∀ k ∈ l, q i k = 0)
    (e : ∀ a ∈ S, ∀ b ∈ S, ∀ t, a ≠ b → a ∉ t → b ∉ t → Obeys u U q a b t) (a b w) (n : (a :: b :: w).Nodup) (x : a :: b :: w ∈ words S t l)
    (y : w ∈ words S t l) : Obeys u U q a b w.toFinset := by
  obtain k | k := mem_of_words x (k := b) (by simp)
  · refine e a ?_ b k _ (by grind) (by simp_all) (by simp_all)
    obtain ⟨-, r, ⟨v, p, s⟩, rfl⟩ := x.1
    obtain ⟨_ | ⟨c, m⟩, m', e, r, s⟩ := sublist_append_iff.1 s
    exacts [(o b (s.subset (by grind)) k).elim, p a (r.subset (by grind))]
  exact obeys_zero (z · b ((mem_append.1 k).resolve_left fun h => by have := y.2 h; grind))

theorem after_eq_pattern {t} (n : (w ++ (f ++ (t ++ l))).Nodup) :
    after w {r | r <+ f ++ (t ++ l)} ∩ {w | t ⊆ w} = pattern (w ++ (f ++ (t ++ l))) (f ++ l) := by
  refine subset_antisymm (by rintro _ ⟨⟨-, r, s, rfl⟩, c⟩; exact ⟨Sublist.append_left s _, fun k => by have := @c k; clear * - this; grind⟩) fun v ⟨h, c⟩ =>
    ⟨?_, fun k m => c k (by simp [m]) (by clear * - n m; simp only [nodup_append] at n; grind)⟩
  obtain ⟨n', r, ⟨y, e, s⟩, rfl⟩ := after_sublist (S := ∅) ⟨n, _, ⟨[], nofun, .refl _⟩, rfl⟩ h fun k m => c k (by simp [m])
    (by have := n.disjoint m; clear * - this; grind)
  obtain rfl := eq_nil_iff_forall_not_mem.2 e
  exact ⟨n', r, s, rfl⟩

theorem small_words [Fintype β] {S : Set I} {t} {R : β → List I} {b : I → β} (h : ∀ i, Acts (q i) (U i)) (n : ∀ x, (R x ++ (t ++ l)).Nodup)
    (m : ∀ x, ∀ k ∈ R x, b k = x ∧ k ∈ S) (o : ∀ k ∈ t ++ l, k ∉ S) (z : ∀ i, ∀ k ∈ l, q i k = 0)
    (e : ∀ a ∈ S, ∀ b ∈ S, ∀ t, a ≠ b → a ∉ t → b ∉ t → Obeys u (U ·) q a b t) (many : a < Fintype.card β)
    (high : q = 0 ∨ ∀ x, (R x ++ (t ++ l)).length < a) (cube : ∀ x (w : List I), (∀ k ∈ w, k ∈ S) → (w ++ (R x ++ (t ++ l))).Nodup →
      Small u fun i => homol 0 (U i) (pattern (w ++ (R x ++ (t ++ l))) (R x ++ l)) a) : Small u fun i => homol (q i) (U i) (words S t l) a := by
  classical
  have g := (glues h (obeys_words o z e) a).over t
  refine g.words (R := R) (b := b) (a := a) (s := .univ) (u := []) (l := t ++ l) (S := S) (by grind) (fun x w d s => ?_)
    (fun w T c _ => small_homol (by rintro _ ⟨⟨-, r, -, rfl⟩, -⟩; simp; omega)) many (by grind) (by grind) .rfl
  by_cases p : w.Nodup; swap
  · exact small_homol (by rintro _ ⟨⟨n, r, -, rfl⟩, -⟩; exact (p n.of_append_left).elim)
  have nd := p.append (n x) d
  have k (k) (c : k ∈ w) : k ∈ S := (mem_of_words (s ⟨⟨nd, _, Sublist.refl _, rfl⟩, fun _ => by simp +contextual⟩) (by simp [c])).resolve_right
    fun h => d c (mem_append_right _ h)
  rw [after_eq_pattern nd]
  obtain rfl | high := high
  · exact cube x w k nd
  obtain _ | ⟨j, w⟩ := w
  · exact small_homol fun v m => (m.1.length_le.trans_lt (high x)).ne
  have head {v} (m : v ∈ pattern (j :: w ++ (R x ++ (t ++ l))) (R x ++ l)) :=
    (pattern_fixed (nodup_cons.1 nd).1 (by have := d mem_cons_self; grind)).1 m
  refine (cube x _ k nd).mono fun i => ?_
  unfold homol; gcongr _ - ?_ - ?_ <;> refine rank_le_of_head fun c v y z => ?_ <;>
  · obtain ⟨_, r, ⟨⟩⟩ := head y.1
    obtain ⟨_, -, rfl⟩ := head z
    exact (nodup_cons.1 nd).1 (r.1.subset mem_cons_self)

end SteinbergForms.ModuleWords
