import Mathlib.Data.Fintype.List
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range

namespace SteinbergForms.ModuleWords
open List
variable {I β : Type} {F B D T : Set (List I)} {Z : Set (List I) → Prop} {S : Set I} {u v w l R : List I} {j : I}

def Convex (F : Set (List I)) : Prop := ∀ ⦃u v w⦄, u ∈ F → w ∈ F → w <+ v → v <+ u → v ∈ F

def Meets (B D : Set (List I)) : Prop := ∀ ⦃u w⦄, u ∈ B → w ∈ D → w <+ u → u ∈ D ∧ w ∈ B

structure Glues (Z : Set (List I) → Prop) : Prop where
  empty : Z ∅
  union {B D : Set (List I)} : Z B → Z D → Meets B D → Convex (B ∩ D) → Z (B ∪ D)

def after (u : List I) (T : Set (List I)) : Set (List I) := {w | w.Nodup ∧ ∃ r ∈ T, w = u ++ r}

def tails (S : Set I) (l : List I) : Set (List I) := {r | ∃ m : List I, (∀ k ∈ m, k ∈ S) ∧ r <+ m ++ l}

theorem after_sublist (m : w ∈ after u (tails S l)) (h : v <+ w) (s : u ⊆ v) : v ∈ after u (tails S l) := by
  obtain ⟨n, r, ⟨m, a, b⟩, rfl⟩ := m
  obtain ⟨x, y, rfl, p, q⟩ := sublist_append_iff.1 h
  obtain rfl : x = u := p.eq_of_length_le (n.of_append_left.subperm fun k m =>
    (mem_append.1 (s m)).resolve_right fun h => n.disjoint m (q.subset h)).length_le
  exact ⟨n.sublist h, y, ⟨m, a, q.trans b⟩, rfl⟩

theorem subset_of_after (m : w ∈ after u T) : u ⊆ w := by obtain ⟨-, r, -, rfl⟩ := m; simp

theorem tails_diff {r : List I} {A : Set I} (d : ∀ k ∈ l, k ∉ A) : r ∈ tails (S \ A) l ↔ r ∈ tails S l ∧ ∀ k ∈ r, k ∉ A := by
  refine ⟨fun ⟨m, a, b⟩ => ⟨⟨m, (a · · |>.1), b⟩, fun k h => (mem_append.1 (b.subset h)).elim (a k · |>.2) (d k)⟩, fun ⟨⟨m, a, b⟩, c⟩ => ?_⟩
  obtain ⟨x, y, rfl, p, q⟩ := sublist_append_iff.1 b
  exact ⟨x, fun k h => ⟨a k (p.subset h), c k (by simp [h])⟩, q.append_left x⟩

theorem after_diff {A : Set I} (d : ∀ k ∈ l, k ∉ A) (e : ∀ k ∈ u, k ∉ A) :
    w ∈ after u (tails (S \ A) l) ↔ w ∈ after u (tails S l) ∧ ∀ k ∈ w, k ∉ A := by
  simp only [after, Set.mem_ofPred, tails_diff d]; grind

namespace Glues
variable (h : Glues Z)
include h

theorem over (t : List I) : Glues fun F => Z (F ∩ {w | t ⊆ w}) where
  empty := by simpa using h.empty
  union b d m c := by
    rw [Set.union_inter_distrib_right]
    exact h.union b d (fun u w x y s => ⟨⟨(m x.1 y.1 s).1, x.2⟩, (m x.1 y.1 s).2, y.2⟩) fun u v w x y s r =>
      have k := c ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩ s r; have t : t ⊆ v := fun _ m => s.subset (y.1.2 m); ⟨⟨k.1, t⟩, k.2, t⟩

theorem disjoint (b : Z B) (d : Z D) (m : ∀ u ∈ B, ∀ w ∈ D, ¬w <+ u) : Z (B ∪ D) :=
  h.union b d (fun u w x y s => (m u x w y s).elim) fun u _ _ x => (m u x.1 u x.2 (.refl _)).elim

variable [Fintype I] [DecidableEq I]

theorem fibres (f : List I → List I) (n : ∀ w ∈ F, w.Nodup) (m : ∀ u ∈ F, ∀ w ∈ F, w <+ u → f w <+ f u) (z : ∀ u ∈ F, Z {w ∈ F | f w = f u}) : Z F := by
  have fin : F.Finite := (Set.toFinite (Set.range fun w : {w : List I // w.Nodup} => w.1)).subset fun w m => ⟨⟨w, n w m⟩, rfl⟩
  induction e : F.ncard using Nat.strong_induction_on generalizing F with | _ c ih =>
  obtain rfl | ne := F.eq_empty_or_nonempty
  · exact h.empty
  obtain ⟨u, x, max⟩ := Set.exists_max_image F (fun w => (f w).length) fin ne
  have s : {w ∈ F | f w ≠ f u} ⊂ F := ⟨fun _ => And.left, fun k => (k x).2 rfl⟩
  convert h.disjoint (ih _ (e ▸ Set.ncard_lt_ncard s fin) (n · ·.1) (fun a p b q => m a p.1 b q.1)
    (fun a p => by convert z a p.1 using 1; ext w; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ p.2⟩, h.2⟩⟩) (fin.subset s.1) rfl) (z u x) fun a p b q r =>
      p.2 ((q.2 ▸ m a p.1 b q.1 r).eq_of_length_le (max a p.1)).symm
  ext; simp only [Set.mem_union, Set.mem_ofPred]; tauto

theorem letter (s : j ∈ S) (a : j ∉ u) (b : j ∉ l) (z : ∀ v : List I, (∀ k ∈ v, k ∈ S) → Z (after (u ++ v ++ [j]) (tails S l))) : Z {w ∈ after u (tails S l) | j ∈ w} := by
  have e {x y : List I} (n : (x ++ j :: y).Nodup) : (x ++ j :: y).take ((x ++ j :: y).idxOf j) = x := by
    simp [idxOf_append, show j ∉ x from fun m => n.disjoint m (by simp)]
  refine h.fibres (fun w => w.take (w.idxOf j)) (fun _ m => m.1.1) (fun v p w q r => ?_) ?_
  · obtain ⟨x, y, rfl⟩ := append_of_mem q.2
    obtain ⟨x', y', rfl, c, d⟩ := append_sublist_iff.1 r
    obtain ⟨t, t', rfl⟩ := append_of_mem (d.subset mem_cons_self)
    rw [← append_assoc] at p ⊢; rw [e q.1.1, e p.1.1]; exact c.trans (by simp)
  rintro _ ⟨⟨n, r, ⟨m, c, d⟩, rfl⟩, k⟩
  obtain ⟨v, y, rfl⟩ := append_of_mem ((mem_append.1 k).resolve_left a)
  have t : ∀ k ∈ v, k ∈ S := by
    obtain ⟨x, x', e, p, q⟩ := sublist_append_iff.1 d
    obtain ⟨t, rfl, -⟩ | ⟨t, -, rfl⟩ := append_eq_append_iff.1 e
    exacts [fun k m => c k (p.subset (by simp [m])), (b (q.subset (by simp))).elim]
  rw [← append_assoc] at n ⊢
  convert z v t using 1; ext w; rw [e n]
  constructor
  · rintro ⟨⟨⟨n', r, ⟨m, c, d⟩, f⟩, k⟩, g⟩
    obtain ⟨x, y, rfl⟩ := append_of_mem k
    obtain rfl := (e n').symm.trans g
    obtain rfl : v ++ j :: y = r := by simpa using f
    exact ⟨n', y, ⟨m, c, .trans (by simp) d⟩, by simp⟩
  · rintro ⟨n, r, ⟨m, c, d⟩, rfl⟩
    exact ⟨⟨⟨n, v ++ j :: r, ⟨v ++ j :: m, by grind, by simpa⟩, by simp⟩, by simp⟩, by rw [append_assoc] at n ⊢; exact e n⟩

theorem letters (a : ∀ j ∈ R, j ∉ u ∧ j ∉ l) 
    (z : ∀ j ∈ R, ∀ S' ⊆ S, S \ {k | k ∈ R} ⊆ S' → ∀ v : List I, (∀ k ∈ v, k ∈ S') → Z (after (u ++ v ++ [j]) (tails S' l))) :
    Z {w ∈ after u (tails S l) | ∃ j ∈ R, j ∈ w} := by
  induction R generalizing S with
  | nil => simpa using h.empty
  | cons j R ih =>
    have ⟨x, y⟩ := a j mem_cons_self
    have e {w} := after_diff (w := w) (S := S) (A := {j}) (l := l) (u := u) (by grind) (by grind)
    have d : Z {w ∈ after u (tails S l) | j ∈ w} := by
      by_cases s : j ∈ S
      · exact h.letter s x y (z j mem_cons_self S .rfl Set.sdiff_subset)
      rw [Set.sdiff_singleton_eq_self s] at e
      convert h.empty; exact Set.eq_empty_of_forall_notMem fun w m => (e.1 m.1).2 j m.2 rfl
    convert h.disjoint (ih (S := S \ {j}) (fun k m => a k (.tail _ m)) fun k m S' r s => z k (.tail _ m) S' (r.trans Set.sdiff_subset) (.trans (by grind) s)) d
      fun v p w q r => (e.1 p.1).2 j (r.subset q.2) rfl
    ext w; simp only [Set.mem_union, Set.mem_ofPred, e]; grind

theorem words [DecidableEq β] {R : β → List I} {b : I → β} {a : ℕ} (e : ∀ i, ∀ k ∈ R i, b k = i ∧ k ∉ l)
    (cube : ∀ i u, u.Disjoint (R i ++ l) → Z (after u {t | t <+ R i ++ l})) (long : ∀ u T, a < u.length → Z (after u T))
    {s : Finset β} (c : a < s.card + u.length) (m : ∀ i ∈ s, ∀ k ∈ R i, k ∈ S ∧ k ∉ u) (o : ∀ k ∈ l, k ∉ S ∧ k ∉ u) : Z (after u (tails S l)) := by
  induction f : a + 1 - u.length using Nat.strong_induction_on generalizing u S s with | _ n ih =>
  obtain k | k := lt_or_ge a u.length
  · exact long _ _ k
  obtain ⟨i, x⟩ := Finset.card_pos.1 (show 0 < s.card by omega)
  have d := h.letters (R := R i) (u := u) (l := l) (S := S) (fun j p => ⟨(m i x j p).2, (e i j p).2⟩) fun j p S' r t v y =>
    ih _ (by simp; omega) (s := s \ insert i (v.map b).toFinset) (by
      have := Finset.le_card_sdiff (insert i (v.map b).toFinset) s
      have := Finset.card_insert_le i (v.map b).toFinset
      have := (v.map b).toFinset_card_le
      simp only [length_append, length_map, length_singleton] at *; omega)
      (fun i' z k q => by simp at z; exact ⟨t (by grind), by grind⟩) (by grind) rfl
  have key {w} := after_diff (w := w) (S := S) (A := {k | k ∈ R i}) (l := l) (u := u) (fun k p q => (e i k q).2 p) fun k p q => (m i x k q).2 p
  have sub : after u (tails (S \ {k | k ∈ R i}) (R i ++ l)) ⊆ after u (tails S l) := fun w ⟨n, r, ⟨t, p, q⟩, e⟩ =>
    ⟨n, r, ⟨t ++ R i, fun k h => (mem_append.1 h).elim (p k · |>.1) (m i x k · |>.1), by simpa⟩, e⟩
  convert h.union (B := after u (tails (S \ {k | k ∈ R i}) (R i ++ l))) ?_ d
    (fun v w p q r => ⟨⟨sub p, q.2.imp fun _ => And.imp_right (r.subset ·)⟩, after_sublist p r (subset_of_after q.1)⟩) fun t v w p q r z => ?_
  · refine subset_antisymm (fun w p => or_iff_not_imp_right.2 fun n => ?_) (Set.union_subset sub fun _ => And.left)
    obtain ⟨n, r, ⟨t, p, q⟩, e⟩ := key.2 ⟨p, fun k a b => n ⟨p, k, b, a⟩⟩
    exact ⟨n, r, ⟨t, p, q.trans (by simp)⟩, e⟩
  · have g {t y : List I} (p : ∀ k ∈ t, k ∈ S \ {k | k ∈ R i}) (q : y <+ R i ++ l) : (u ++ (t ++ y)).filter (· ∉ R i ++ l) = u ++ t := by
      rw [← append_assoc, filter_append, filter_eq_self.2 (by grind), filter_eq_nil_iff.2 fun k m => by have := q.subset m; grind, append_nil]
    refine h.fibres (filter (· ∉ R i ++ l)) (fun _ => And.left) (fun _ _ _ _ r => r.filter _) ?_
    rintro _ ⟨-, r, ⟨t, p, q⟩, rfl⟩
    obtain ⟨t', y, rfl, r, q⟩ := sublist_append_iff.1 q
    have p (k m) := p k (r.subset m)
    convert cube i (u ++ t') fun k => by grind
    ext w; rw [g p q]; constructor
    · rintro ⟨⟨n, r, ⟨t, p, q⟩, rfl⟩, e⟩
      obtain ⟨t', y, rfl, r, q⟩ := sublist_append_iff.1 q
      exact ⟨n, y, q, by rw [← e, g (fun k m => p k (r.subset m)) q, append_assoc]⟩
    · rintro ⟨n, y, q, rfl⟩
      exact ⟨⟨n, t' ++ y, ⟨t', p, q.append_left _⟩, by simp⟩, by rw [append_assoc, g p q]⟩
  have := after_sublist p.1 z fun _ m => r.subset (subset_of_after q.1 m)
  exact ⟨this, sub this, q.2.2.imp fun _ => And.imp_right (r.subset ·)⟩

end Glues
end SteinbergForms.ModuleWords
