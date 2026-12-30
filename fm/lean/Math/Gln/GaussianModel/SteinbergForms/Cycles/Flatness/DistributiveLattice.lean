import Gln.GaussianModel.SteinbergForms.Cycles.SheafComplexes
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.ThinLeaves

namespace SteinbergForms.Cycle.Flat
open Finset SteinbergForms.Cycle.Split
variable {α E I V : Type} [DecidableEq E] [DecidableEq I] {𝒢 A : Finset E} {n : E} {s s₀ s₁ t K : Finset I} {c i : I}

section
variable [Lattice α] [OrderTop α] {σ : Finset E → α}

def Dist (σ : Finset E → α) (𝒢 : Finset E) : Prop := ∀ A ⊆ 𝒢, ∀ t : Finset (Finset E), (∀ X ∈ t, X ⊆ 𝒢) → t.inf σ ⊔ σ A = t.inf fun X => σ (X ∪ A)

variable [IsModularLattice α] (hom : ∀ A B, σ (A ∪ B) = σ A ⊔ σ B)

omit [OrderTop α] in
theorem triple {a b c : α} (h : a ⊓ b ⊔ c = (a ⊔ c) ⊓ (b ⊔ c)) : c ⊓ b ⊔ a = (c ⊔ a) ⊓ (b ⊔ a) := by
  refine le_antisymm (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)) ?_
  have k : b ⊓ (c ⊔ a) ≤ (a ⊓ b ⊔ c) ⊓ b := by rw [h, sup_comm c]; exact le_inf (le_inf inf_le_right (inf_le_of_left_le le_sup_left)) inf_le_left
  rw [sup_inf_assoc_of_le _ inf_le_right] at k
  rw [inf_comm (c ⊔ a), sup_comm b, sup_inf_assoc_of_le _ le_sup_right]
  exact sup_le le_sup_right (k.trans (sup_le (le_sup_of_le_right inf_le_left) le_sup_left))

include hom

theorem Dist.inf_sup (h : Dist σ 𝒢) {t u : Finset (Finset E)} (a : ∀ X ∈ t, X ⊆ 𝒢) (b : ∀ X ∈ u, X ⊆ 𝒢) : u.inf σ ⊔ t.inf σ = u.inf fun A => t.inf fun X => σ (X ∪ A) := by
  induction u using Finset.induction with
  | empty => simp
  | insert A u _ i =>
    rw [forall_mem_insert] at b
    rw [inf_insert, inf_insert, triple, i b.2, sup_comm, h A b.1 t a]
    rw [← inf_union, h A b.1 _ (forall_mem_union.2 ⟨a, b.2⟩), h A b.1 t a, h A b.1 u b.2, inf_union]

theorem Dist.distributes [Fintype E] (h : Dist σ univ) : Distributes (Set.range σ) := by
  have k (t u : Finset (Finset E)) := h.inf_sup hom (t := t) (u := u) (by simp) (by simp)
  refine ⟨⟨Set.range fun t : Finset _ => t.inf σ, ?_, ?_⟩, Set.range_subset_iff.2 fun A => ⟨{A}, by simp⟩, ?_⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨t, rfl⟩; exact ⟨u.biUnion fun A => t.image (· ∪ A), by simp [k, inf_biUnion, Function.comp_def]⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨t, rfl⟩; exact ⟨_, inf_union⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
  have e : a.inf σ ⊓ b.inf σ ⊔ c.inf σ = (a.inf σ ⊔ c.inf σ) ⊓ (b.inf σ ⊔ c.inf σ) := by rw [← inf_union, k, k, k, inf_union]
  dsimp only
  rw [inf_comm _ (c.inf σ), ← sup_inf_assoc_of_le _ inf_le_left, e, inf_right_comm, inf_eq_right.2 (le_sup_left (a := a.inf σ))]

omit [IsModularLattice α] in
theorem dist_of_distributes (h : Distributes (σ '' {A | A ⊆ 𝒢})) : Dist σ 𝒢 := fun A a t b => by
  obtain ⟨L, m, d⟩ := h
  obtain rfl | n := t.eq_empty_or_nonempty; simp
  suffices t.inf σ ∈ L ∧ _ from this.2
  induction n using Nonempty.cons_induction with
  | singleton X => simpa [hom] using m ⟨X, by simpa using b, rfl⟩
  | cons X t _ _ i =>
    rw [forall_mem_cons] at b
    obtain ⟨p, e⟩ := i b.2; have x : σ X ∈ L := m ⟨X, b.1, rfl⟩; have y : σ A ∈ L := m ⟨A, a, rfl⟩
    rw [inf_cons, inf_cons, ← e, hom, d _ (L.sup_mem x y) _ p _ y, inf_comm (_ ⊔ _), d _ p _ x _ y]
    exact ⟨L.inf_mem x p, by simp [sup_assoc, inf_comm]⟩

theorem Dist.insert (h : Dist σ 𝒢) (k : ∀ t : Finset (Finset E), (∀ X ∈ t, X ⊆ 𝒢) → t.inf σ ⊔ σ {n} = t.inf fun X => σ X ⊔ σ {n}) : Dist σ (insert n 𝒢) := by
  let L (a : α) := ∃ t : Finset (Finset E), (∀ X ∈ t, X ⊆ 𝒢) ∧ t.inf σ = a
  have inf {a b} : L a → L b → L (a ⊓ b) ∧ a ⊓ b ⊔ σ {n} = (a ⊔ σ {n}) ⊓ (b ⊔ σ {n}) := by
    rintro ⟨t, a, rfl⟩ ⟨u, b, rfl⟩; have c := forall_mem_union.2 ⟨a, b⟩
    exact ⟨⟨_, c, inf_union⟩, by rw [← inf_union, k _ c, k t a, k u b, inf_union]⟩
  have sup {a b} : L a → L b → L (a ⊔ b) := by
    rintro ⟨u, b, rfl⟩ ⟨t, a, rfl⟩
    exact ⟨u.biUnion fun A => t.image (· ∪ A), by simp only [mem_biUnion, mem_image]; rintro _ ⟨_, x, _, y, rfl⟩; exact union_subset (a _ y) (b _ x),
      by simp [h.inf_sup hom a b, inf_biUnion, Function.comp_def]⟩
  have d {a b c} : L a → L b → L c → a ⊓ b ⊔ c = (a ⊔ c) ⊓ (b ⊔ c) := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ ⟨_, c, rfl⟩; rw [← inf_union, h.inf_sup hom c (forall_mem_union.2 ⟨a, b⟩), h.inf_sup hom c a, h.inf_sup hom c b, inf_union]
  have one {A} (a : A ⊆ 𝒢) : L (σ A) := ⟨{A}, by simpa⟩
  have top : L ⊤ := ⟨∅, by simp⟩
  generalize e : σ {n} = N at inf
  let M (a : α) := ∃ p q, L p ∧ L q ∧ (p ⊔ N) ⊓ q = a
  have meet {p p' q q'} (a : L p) (b : L p') : (p ⊔ N) ⊓ q ⊓ ((p' ⊔ N) ⊓ q') = (p ⊓ p' ⊔ N) ⊓ (q ⊓ q') := by rw [(inf a b).2, inf_inf_inf_comm]
  have old {p q x} (a : L p) (b : L q) (c : L x) : (p ⊔ N) ⊓ q ⊔ x = (p ⊔ x ⊔ N) ⊓ (q ⊔ x) := by
    rw [triple, sup_right_comm]; simp only [← sup_assoc]; rw [d c b a, (inf (sup c a) (sup b a)).2]
  have new {p q} (a : L p) (b : L q) : (p ⊔ N) ⊓ q ⊔ N = p ⊓ q ⊔ N := by rw [inf_sup_assoc_of_le _ le_sup_right, (inf a b).2]
  have split {A} (a : A ⊆ Insert.insert n 𝒢) : ∃ x, L x ∧ (σ A = x ∨ σ A = N ⊔ x) := ⟨_, one (subset_insert_iff.1 a), by
    by_cases m : n ∈ A; exacts [.inr (by rw [← e, ← hom, ← insert_eq, insert_erase m]), .inl (by rw [erase_eq_of_notMem m])]⟩
  intro A a t b
  suffices M (t.inf σ) ∧ _ from this.2
  induction t using Finset.induction with
  | empty => exact ⟨⟨_, _, top, top, by simp⟩, by simp⟩
  | insert X t _ i =>
    rw [forall_mem_insert] at b
    obtain ⟨⟨p', q', a', b', f'⟩, j⟩ := i b.2
    obtain ⟨p, q, u, v, f⟩ : M (σ X) := by obtain ⟨x, m, f | f⟩ := split b.1; exacts [⟨_, _, top, m, by simp [f]⟩, ⟨_, _, m, top, by simp [f, sup_comm]⟩]
    rw [inf_insert, inf_insert, ← j, hom, ← f, ← f', meet u a']
    have r := (inf u a').1; have s := (inf v b').1
    refine ⟨⟨_, _, r, s, rfl⟩, ?_⟩
    obtain ⟨x, m, f | f⟩ := split a <;> rw [f]
    · rw [old r s m, old u v m, old a' b' m, meet (sup u m) (sup a' m), d u a' m, d v b' m]
    · simp only [← sup_assoc, new r s, new u v, new a' b']; simp only [sup_right_comm _ N]
      rw [inf_inf_inf_comm p, d (inf u v).1 (inf a' b').1 m, (inf (sup (inf u v).1 m) (sup (inf a' b').1 m)).2]

end

variable [AddCommGroup V] {T B B' N : Finset I → AddSubgroup V} {q : I → V →+ V} {w : V}

def Reg (T B : Finset I → AddSubgroup V) (s₀ s₁ : Finset I) : Prop :=
  ∀ ⦃s t c⦄, s₀ ⊆ s → insert c s ⊆ s₁ → t ⊆ s \ s₀ → c ∉ s → ∀ w ∈ T s, w ∈ cut T B (insert c s) t → w ∈ cut T B s t

theorem cut_insert : cut T B s (insert i t) = cut T B s t ⊔ T (s.erase i) := by simp only [cut, sup_insert]; ac_rfl
theorem cut_mono {s'} (a : Monotone T) (b : B s ≤ B' s') (l : s ⊆ s') : cut T B s t ≤ cut T B' s' t := sup_le_sup b (sup_mono_fun fun i _ => a (erase_subset_erase i l))
theorem sup_erase_le (a : Monotone T) : (t.sup fun i => T (s.erase i)) ≤ T s := Finset.sup_le fun _ _ => a (erase_subset ..)

theorem Reg.congr (h : Reg T B s₀ s₁) (e : ∀ s, s₀ ⊆ s → s ⊆ s₁ → B s = B' s) : Reg T B' s₀ s₁ := fun s t c a b => by
  simpa only [cut, e s a ((subset_insert ..).trans b), e _ (a.trans (subset_insert ..)) b] using h (t := t) a b

theorem Reg.mono {u₀ u₁} (h : Reg T B s₀ s₁) (a : s₀ ⊆ u₀) (b : u₁ ⊆ s₁) : Reg T B u₀ u₁ := fun _ _ _ x y z => h (a.trans x) (y.trans b) (by grind)

theorem Reg.inf (h : Reg T B s₀ s₁) (h' : Reg T B' s₀ s₁) (k : Reg T (B ⊔ B') s₀ s₁) (m : Monotone T) (b : Monotone B) (b' : Monotone B') (l : B ≤ T) :
    Reg T (B ⊓ B') s₀ s₁ := fun s t c x y z n w a e => by
  replace h := h x y z n w a (cut_mono (B := B ⊓ B') m inf_le_left le_rfl e)
  replace h' := h' x y z n w a (cut_mono (B := B ⊓ B') m inf_le_right le_rfl e); clear e a
  induction t using Finset.induction generalizing w with
  | empty => simp_all [cut]
  | insert i t o j =>
    rw [cut_insert, AddSubgroup.mem_sup] at h h' ⊢
    obtain ⟨u, p, v, q, rfl⟩ := h; obtain ⟨u', p', v', q', e⟩ := h'
    have sum (s) : cut T (B ⊔ B') s t = cut T B s t ⊔ cut T B' s t := sup_sup_distrib_right ..
    have is : insert i (s.erase i) = s := by grind
    have := k (s := s.erase i) (t := t) (c := i) (by grind) (by grind) (by grind) (by simp) _ (sub_mem q q')
      (by rw [is, sum, AddSubgroup.mem_sup]; exact ⟨_, neg_mem p, _, p', by rw [eq_sub_iff_add_eq, add_assoc, e]; abel⟩)
    obtain ⟨r, f, r', f', g⟩ := AddSubgroup.mem_sup.1 (sum _ ▸ this)
    refine ⟨u + r, j (by grind) _ (add_mem p (cut_mono m (b (erase_subset ..)) (erase_subset ..) f)) ?_, v - r, sub_mem q (sup_le (l _) (sup_erase_le m) f), by abel⟩
    convert sub_mem p' (cut_mono m (b' (erase_subset ..)) (erase_subset ..) f') using 1
    rw [eq_sub_of_add_eq e, eq_sub_of_add_eq g]; abel

variable (T B N q K) in
structure Lifts : Prop where
  mono : Monotone T
  le : B ≤ N
  maps : ∀ c ∈ K, ∀ {s}, c ∈ s → ∀ w ∈ T s, q c w ∈ T s ∧ w - q c w ∈ N s
  kills : ∀ c ∈ K, ∀ {s}, c ∉ s → ∀ w ∈ T s, w ∈ N s → q c w ∈ B (insert c s)

namespace Lifts
variable (h : Lifts K T B N q)
include h

theorem top (k : c ∈ K) (m : w ∈ T s) : q c w ∈ T (insert c s) := (h.maps c k (mem_insert_self ..) w (h.mono (subset_insert ..) m)).1

theorem up (k : c ∈ K) (n : c ∉ s) (l : t ⊆ s) (m : w ∈ T s) (a : w ∈ cut T N s t) : q c w ∈ cut T B (insert c s) t := by
  obtain ⟨x, a', y, b, rfl⟩ := AddSubgroup.mem_sup.1 a
  refine map_add (q c) .. ▸ AddSubgroup.add_mem_sup (h.kills c k n x (by simpa using sub_mem m (sup_erase_le h.mono b)) a') ?_
  exact Finset.sup_le (f := fun i => T (s.erase i)) (a := (t.sup fun i => T ((insert c s).erase i)).comap (q c))
    (fun i j z m => le_sup (f := fun i => T ((insert c s).erase i)) j (h.mono (by grind) (h.top k m))) b

theorem down (k : c ∈ K) (n : c ∈ s) (m : w ∈ T s) (a : q c w ∈ cut T B s t) : w ∈ cut T N s t := by
  simpa using add_mem (show _ ∈ cut T N s t from AddSubgroup.mem_sup_left (h.maps c k n w m).2) (cut_mono h.mono (h.le s) le_rfl a)

variable (r : Reg T B s₀ s₁) (k : c ∈ K) (sub : K ⊆ s₁ \ s₀) (onto : ∀ s ⊇ K.erase c, T s ≤ cut T N s (K.erase c))
include r k sub onto

theorem mem (a : s₀ ∪ K.erase c ⊆ s) (b : s ⊆ s₁.erase c) (l : t ⊆ s \ s₀) (m : w ∈ T s) (z : q c w ∈ cut T B (insert c s) t) : w ∈ cut T N s t := by
  induction e : K.erase c \ t using Finset.strongInduction generalizing t w with | H _ j =>
  by_cases x : K.erase c ⊆ t
  · exact (show T s ≤ cut T N s t from (onto s (subset_union_right.trans a)).trans (sup_le_sup_left (sup_mono x) _)) m
  obtain ⟨i, x, y⟩ := not_subset.1 x
  have is : i ∈ s := a (mem_union_right _ x)
  have cs : c ∉ s := by grind
  have ts : t ⊆ s := by grind
  have eq : insert i (insert c (s.erase i)) = insert c s := by grind
  have hc := mem_sdiff.1 (sub k); have hi := mem_sdiff.1 (sub (mem_of_mem_erase x))
  have := j (K.erase c \ insert i t) (by rw [← e, sdiff_insert]; exact erase_ssubset (mem_sdiff.2 ⟨x, y⟩)) (insert_subset (mem_sdiff.2 ⟨is, hi.2⟩) l) m
    (by rw [cut_insert]; exact AddSubgroup.mem_sup_left z) rfl
  rw [cut_insert, AddSubgroup.mem_sup] at this; obtain ⟨u, p, v, o, rfl⟩ := this
  clear j e onto sub
  have v₁ := h.mono (erase_subset ..) o; have v₂ := h.mono (subset_insert c _) o
  have z₁ : q c v ∈ cut T B (insert c s) t := by simpa using sub_mem z (h.up k cs ts (by simpa using sub_mem m v₁) p)
  have z₂ := r (s := insert c (s.erase i)) (t := t) (c := i) (by grind) (by grind) (by grind) (by grind) _ (h.top k o) (eq.symm ▸ z₁)
  have z₃ := h.up (mem_of_mem_erase x) (by grind) (by grind) v₂ (h.down k (mem_insert_self ..) v₂ z₂)
  exact add_mem p (h.down (mem_of_mem_erase x) is v₁ (r (by grind) (by grind) l cs _ (h.maps i (mem_of_mem_erase x) is v v₁).1 (eq ▸ z₃)))

theorem reg : Reg T N (s₀ ∪ K.erase c) (s₁.erase c) := fun s t e a b l n w m z => h.mem r k sub onto a (by grind) (by grind) m <|
  r (c := e) (by grind) (insert_comm c e s ▸ insert_subset (mem_sdiff.1 (sub k)).1 (b.trans (erase_subset ..))) (by grind) (by grind) _ (h.top k m) (insert_comm c e s ▸ h.up k (by grind) (by grind) (h.mono (subset_insert ..) m) z)

end Lifts

variable {σ : Finset E → Finset I → AddSubgroup V}

variable (T σ 𝒢 s₀ s₁) in
structure Good : Prop where
  dist : ∀ s, s₀ ⊆ s → s ⊆ s₁ → Dist (σ · s) 𝒢
  reg : ∀ A ⊆ 𝒢, Reg T (σ A) s₀ s₁

variable (hom : ∀ s A B, σ (A ∪ B) s = σ A s ⊔ σ B s) (mono : ∀ A, Monotone (σ A)) (le : ∀ A, σ A ≤ T)
include hom mono le

theorem Good.reg_inf (h : Good 𝒢 s₀ s₁ T σ) (m : Monotone T) {t : Finset (Finset E)} (n : t.Nonempty) (b : ∀ X ∈ t, X ⊆ 𝒢) (a : A ⊆ 𝒢) :
    Reg T (fun s => t.inf fun X => σ (X ∪ A) s) s₀ s₁ := by
  induction n using Nonempty.cons_induction generalizing A with
  | singleton X => simpa using h.reg _ (union_subset (b X (by simp)) a)
  | cons X t _ _ i =>
    rw [forall_mem_cons] at b; have c := union_subset b.1 a
    simp only [inf_cons]
    refine (h.reg _ c).inf (i b.2 a) ((i b.2 c).congr fun s x y => ?_) m (mono _) (fun _ _ l => inf_mono_fun fun _ _ => mono _ l) (le _)
    have := h.dist s x y _ c (t.image (· ∪ A)) (forall_mem_image.2 fun _ m => union_subset (b.2 _ m) a)
    simp only [inf_image, Function.comp_def] at this
    rw [Pi.sup_apply, sup_comm, this]; congr! 2; grind

theorem Good.insert (h : Good 𝒢 s₀ s₁ T σ) (l : Lifts K T (σ ∅) (σ {n}) q) (keep : ∀ A ⊆ 𝒢, ∀ c ∈ K, ∀ s, c ∉ s → ∀ w ∈ σ A s, q c w ∈ σ A (insert c s))
    (k : c ∈ K) (sub : K ⊆ s₁ \ s₀) (onto : ∀ s ⊇ K.erase c, T s ≤ cut T (σ {n}) s (K.erase c)) : Good (insert n 𝒢) (s₀ ∪ K.erase c) (s₁.erase c) T σ := by
  have lifts {t : Finset (Finset E)} (e : t.Nonempty) (b : ∀ X ∈ t, X ⊆ 𝒢) : Lifts K T (fun s => t.inf (σ · s)) (fun s => t.inf (σ · s) ⊔ σ {n} s) q :=
    ⟨l.mono, fun _ => le_sup_left, fun c k s m w a => (l.maps c k m w a).imp_right AddSubgroup.mem_sup_right, fun c k s m w _ a => by
      obtain ⟨x, u, y, v, rfl⟩ := AddSubgroup.mem_sup.1 a
      simp only [Finset.inf_eq_iInf, AddSubgroup.mem_iInf, map_add] at u ⊢
      exact fun X i => add_mem (keep X (b X i) c k s m x (u X i)) (by rw [← union_empty X, hom]; exact AddSubgroup.mem_sup_right (l.kills c k m y (le _ _ v) v))⟩
  have o (B : Finset I → AddSubgroup V) (s) (a : s ⊇ K.erase c) := (onto s a).trans (cut_mono (B' := fun s => B s ⊔ σ {n} s) l.mono le_sup_right le_rfl)
  have r {t : Finset (Finset E)} (e : t.Nonempty) (b : ∀ X ∈ t, X ⊆ 𝒢) : Reg T (fun s => t.inf (σ · s)) s₀ s₁ := by simpa using h.reg_inf hom mono le l.mono (t := t) e b (empty_subset _)
  refine ⟨fun s x y => (h.dist s (by grind) (by grind)).insert (hom s) fun t b => ?_, fun A a => ?_⟩
  · obtain rfl | e := t.eq_empty_or_nonempty; simp
    refine le_antisymm (Finset.le_inf fun X m => sup_le_sup_right (inf_le m) _) fun w m => ?_
    simp only [Finset.inf_eq_iInf, AddSubgroup.mem_iInf] at m
    have z : w ∈ T s := sup_le (le _ s) (le _ s) (m _ e.choose_spec)
    suffices w ∈ cut T (fun s => t.inf (σ · s) ⊔ σ {n} s) s ∅ by simpa [cut]
    refine (lifts e b).mem (r e b) k sub (o _) x y (empty_subset _) z (AddSubgroup.mem_sup_left ?_)
    simp only [Finset.inf_eq_iInf, AddSubgroup.mem_iInf]
    exact fun X i => by simpa using (lifts (singleton_nonempty X) (by simpa using b X i)).kills c k (by grind) w z (by simpa using m X i)
  rw [subset_insert_iff] at a
  by_cases m : n ∈ A
  · have b : ∀ X ∈ ({A.erase n} : Finset _), X ⊆ 𝒢 := by simpa
    simpa [← hom, m] using (lifts (by simp) b).reg (r (by simp) b) k sub (o _)
  · exact (h.reg A (by simpa [m] using a)).mono subset_union_left (erase_subset ..)

end SteinbergForms.Cycle.Flat
