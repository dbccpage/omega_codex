import Mathlib.Tactic.Abel
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Koszul

namespace SteinbergForms.Factor

open SteinbergRankThree.Lam Finset

variable {R V ι κ : Type*} [Ring R] [AddCommGroup V] [Module R V] [LinearOrder ι] {q : ι → Module.End R V} {c d : ι} {A S T U : Finset ι}
  {x y w : Finset ι → V} {G : AddSubgroup V}

def sgn (c : ι) (S : Finset ι) : ℤ := (-1) ^ #(S.filter (· < c))

@[simp] theorem sgn_sgn (v : V) : sgn c S • sgn c S • v = v := by simp [sgn, smul_smul, ← mul_pow]

@[simp] theorem sgn_mem {v : V} : sgn c S • v ∈ G ↔ v ∈ G := ⟨fun h => by simpa using G.zsmul_mem h (sgn c S), (G.zsmul_mem · _)⟩

theorem sgn_insert (h : d ∉ S) : sgn c (insert d S) = if d < c then -sgn c S else sgn c S := by
  unfold sgn; split_ifs with l <;> simp [filter_insert, l, h, pow_succ]

theorem kos_eq : kos q x S = ∑ c ∈ S, sgn c S • q c (x (S.erase c)) := rfl

theorem kos_congr (h : ∀ T ⊆ S, x T = y T) : kos q x S = kos q y S := sum_congr rfl fun _ _ => by rw [h _ (erase_subset ..)]

def contr (c : ι) (x : Finset ι → V) (S : Finset ι) : V := sgn c S • x (insert c S)

@[simp] theorem contr_mem : contr c x S ∈ G ↔ x (insert c S) ∈ G := sgn_mem

theorem contr_sub_mem : contr c x S - contr c y S ∈ G ↔ x (insert c S) - y (insert c S) ∈ G := by rw [contr, contr, ← smul_sub, sgn_mem]

theorem contr_kos (h : c ∉ S) : contr c (kos q x) S = q c (x S) - kos q (contr c x) S := by
  rw [contr, kos_eq, sum_insert h, smul_add, sgn_insert h, ite_eq_right (lt_irrefl c), sgn_sgn, erase_insert h, kos_eq, sub_eq_add_neg, smul_sum,
    ← sum_neg_distrib]
  congr 1; refine sum_congr rfl fun d m => ?_
  have n : c ≠ d := by grind
  have e := sgn_insert (c := c) (notMem_erase d S)
  rw [insert_erase m] at e
  rw [erase_insert_of_ne n, contr, map_zsmul, e, sgn_insert h, smul_comm]
  rcases n.lt_or_gt with l | l <;> simp [l, l.not_gt]

def glue (c : ι) (x w : Finset ι → V) (S : Finset ι) : V := if c ∈ S then sgn c (S.erase c) • w (S.erase c) else x S

theorem glue_eq (h : c ∉ S) : glue c x w S = x S := ite_eq_right h

theorem contr_glue (h : c ∉ S) : contr c (glue c x w) S = w S := by simp [contr, glue, h]

theorem kos_glue (h : c ∉ S) : kos q (glue c x w) S = kos q x S := kos_congr fun _ l => glue_eq (notMem_mono l h)

theorem contr_kos_glue (h : c ∉ S) : contr c (kos q (glue c x w)) S = q c (x S) - kos q w S := by
  rw [contr_kos h, glue_eq h, kos_congr fun _ l => contr_glue (notMem_mono l h)]

theorem forall_insert {p : Finset ι → Prop} (h : ∀ S ⊆ U, c ∉ S → p S ∧ p (insert c S)) : ∀ S ⊆ insert c U, p S := fun S l => by
  have := h _ (subset_insert_iff.1 l) (by simp)
  by_cases m : c ∈ S
  exacts [insert_erase m ▸ this.2, erase_eq_of_notMem m ▸ this.1]

theorem commute_kos {φ : Module.End R V} (h : ∀ c ∈ S, Commute φ (q c)) : kos q (fun S => φ (x S)) S = φ (kos q x S) :=
  (map_kos φ fun c m => LinearMap.congr_fun (h c m) _).symm

variable (q) in
structure Norms where
  M : Finset ι → ℤ → AddSubgroup V
  mono {S : Finset ι} {u v : ℤ} {x : V} : x ∈ M S u → u ≤ v → x ∈ M S v
  commute (c d : ι) : Commute (q c) (q d)
  map_mem {c : ι} {S : Finset ι} {u : ℤ} {x : V} : c ∉ S → x ∈ M S u → q c x ∈ M (insert c S) u

namespace Norms

variable (N : Norms q) {n : ℕ} {t u : ℤ}

theorem kos_mem (h : ∀ S ⊆ U, x S ∈ N.M S u) (l : S ⊆ U) : kos q x S ∈ N.M S u :=
  SteinbergRankThree.Lam.kos_mem fun c m => by simpa [m] using N.map_mem (notMem_erase c S) (h _ ((erase_subset ..).trans l))

def Exact (A U : Finset ι) (n : ℕ) : Prop := ∃ E : ℕ, ∀ t u (x : Finset ι → V), (∀ S ⊆ U, x S ∈ N.M (A ∪ S) t) →
  (∀ S ⊆ U, n < #S → kos q x S ∈ N.M (A ∪ S) u) →
    ∃ t', ∃ y : Finset ι → V, ∀ S ⊆ U, y S ∈ N.M (A ∪ S) t' ∧ (n ≤ #S → x S - kos q y S ∈ N.M (A ∪ S) (u + E))

variable {N}

theorem Exact.cone (h : N.Exact A U 0) (k : N.Exact (insert c A) U 0) (a : c ∉ A) (b : c ∉ U) : N.Exact A (insert c U) 0 := by
  obtain ⟨⟨E, h⟩, E', k⟩ := h, k
  refine ⟨E + E', fun t u x m d => ?_⟩
  replace d (S) (l : S ⊆ insert c U) : kos q x S ∈ N.M (A ∪ S) u := by
    rcases S.eq_empty_or_nonempty with rfl | n
    exacts [by simp, d S l n.card_pos]
  have s {S} (l : S ⊆ U) : S ⊆ insert c U := l.trans (subset_insert ..)
  have r {S u v} (l : S ⊆ U) (m : v ∈ N.M (A ∪ S) u) : q c v ∈ N.M (A ∪ insert c S) u := by simpa using N.map_mem (by grind) m
  obtain ⟨t₀, y, h⟩ := h t u x (fun S l => m S (s l)) fun S l _ => d S (s l)
  simp only [insert_union, ← union_insert] at k
  obtain ⟨t₁, z, k⟩ := k (t ⊔ t₀) (u + E) (contr c x - fun S => q c (y S))
    (fun S l => sub_mem (contr_mem.2 (N.mono (m _ (by gcongr)) le_sup_left)) (N.mono (r l (h S l).1) le_sup_right)) fun S l _ => by
      convert sub_mem (r l ((h S l).2 (by simp))) (contr_mem.2 (N.mono (d (insert c S) (by gcongr)) (by omega))) using 1
      rw [kos_sub, Pi.sub_apply, commute_kos fun _ _ => N.commute .., contr_kos (notMem_mono l b), map_sub]; abel
  refine ⟨t₀ ⊔ t₁, glue c y (-z), forall_insert fun S l n => ⟨?_, ?_⟩⟩
  · rw [glue_eq n, kos_glue n]; exact ⟨N.mono (h S l).1 le_sup_left, fun p => N.mono ((h S l).2 p) (by omega)⟩
  · rw [← contr_mem, ← contr_sub_mem, contr_glue n, contr_kos_glue n]
    exact ⟨neg_mem (N.mono (k S l).1 le_sup_right), fun _ => by simpa [kos_neg, sub_sub, add_assoc] using (k S l).2⟩

theorem exact_union (d : Disjoint T U) (h : ∀ A ⊆ T, N.Exact A U 0) : N.Exact ∅ (T ∪ U) 0 := by
  suffices ∀ S ⊆ T, ∀ A ⊆ T \ S, N.Exact A (S ∪ U) 0 from this T subset_rfl ∅ (by simp)
  intro S
  induction S using Finset.induction with
  | empty => simpa
  | insert c S n k =>
    intro l A a; rw [insert_union]
    exact (k (by grind) A (by grind)).cone (k (by grind) _ (by grind)) (by grind) (by simpa [n] using disjoint_left.1 d (l (by simp)))

theorem Exact.degree (h : N.Exact A U 0) (n) : N.Exact A U n := h.imp fun E h t u x m d => by
  refine (h t u (fun S => if n ≤ #S then x S else 0) (fun S l => by split_ifs <;> simp [m S l]) fun S l p => ?_).imp
    fun _ ⟨y, k⟩ => ⟨y, fun S l => ⟨(k S l).1, fun p => by simpa [p] using (k S l).2⟩⟩
  by_cases e : n < #S
  · convert d S l e using 1; exact sum_congr rfl fun c m => by dsimp only; rw [ite_eq_left (by rw [card_erase_of_mem m]; omega)]
  · exact SteinbergRankThree.Lam.kos_mem fun c m => by rw [ite_eq_right (by rw [card_erase_of_mem m]; omega)]; simp

theorem Exact.drop (h : N.Exact ∅ (insert c U) n) (k : ∃ E : ℕ, ∀ t u (x : Finset ι → V), (∀ S ⊆ U, x S ∈ N.M S t) →
    (∀ S ⊆ U, n < #S → kos q x S ∈ N.M S u) → ∃ t', ∃ w : Finset ι → V, ∀ S ⊆ U,
      w S ∈ N.M (insert c S) t' ∧ (n ≤ #S → q c (x S) - kos q w S ∈ N.M (insert c S) (u + E))) : N.Exact ∅ U n := by
  obtain ⟨⟨E, h⟩, E', k⟩ := h, k
  refine ⟨E' + E, fun t u x m d => ?_⟩
  simp only [empty_union] at *
  obtain ⟨t₀, w, k⟩ := k t u x m d
  obtain ⟨t₁, y, h⟩ := h (t ⊔ t₀) (u + E') (if c ∈ U then x else glue c x w)
    (forall_insert fun S l n => by
      split_ifs with e; · exact ⟨N.mono (m S l) le_sup_left, N.mono (m _ (insert_subset e l)) le_sup_left⟩
      rw [← contr_mem, contr_glue n, glue_eq n]; exact ⟨N.mono (m S l) le_sup_left, N.mono (k S l).1 le_sup_right⟩)
    (forall_insert fun S l n => by
      split_ifs with e; · exact ⟨fun p => N.mono (d S l p) (by omega), fun p => N.mono (d _ (insert_subset e l) p) (by omega)⟩
      rw [← contr_mem, contr_kos_glue n, kos_glue n]; exact ⟨fun p => N.mono (d S l p) (by omega), fun p => (k S l).2 (by grind)⟩)
  refine ⟨t₁, y, fun S l => ?_⟩
  have := h S (l.trans (subset_insert ..))
  split_ifs at this with e
  · simpa [add_assoc]
  · simpa [add_assoc, glue_eq (notMem_mono l e)] using this

variable (N) in
def Onto (c : ι) : Prop := ∃ E : ℕ, ∀ r : ℕ, ∃ C : Module.End R V, (∀ d ≠ c, Commute C (q d)) ∧
  ∀ S u, c ∉ S → ∀ v ∈ N.M (insert c S) u, C v ∈ N.M S (u + E) ∧ v - q c (C v) ∈ N.M (insert c S) (u - r)

theorem onto_of_one (E : ℕ) (C : Module.End R V) (k : ∀ d ≠ c, Commute C (q d))
    (h : ∀ S u, c ∉ S → ∀ v ∈ N.M (insert c S) u, C v ∈ N.M S (u + E) ∧ v - q c (C v) ∈ N.M (insert c S) (u - 1)) : N.Onto c := by
  refine ⟨E, fun r => ?_⟩
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r i =>
    obtain ⟨B, a, b⟩ := i
    refine ⟨B + C * (1 - q c * B), fun d n => (a d n).add_left ((k d n).mul_left ((Commute.one_left _).sub_left
      ((N.commute ..).mul_left (a d n)))), fun S u n v m => ?_⟩
    have b := b S u n v m
    have h := h S _ n _ b.2
    exact ⟨add_mem b.1 (N.mono h.1 (by omega)), by simpa [sub_sub, - map_sub] using h.2⟩

theorem exact_of_onto (h : ∀ c ∈ T, N.Onto c) (l : T ⊆ U) (meet : ∀ S ⊆ U, n ≤ #S → ∃ c ∈ T, c ∈ S) : N.Exact ∅ U n := by
  suffices ∃ E : ℕ, ∀ t u (x : Finset ι → V), (∀ S ⊆ U, x S ∈ N.M S t) → (∀ S ⊆ U, n < #S → kos q x S ∈ N.M S u) → ∃ t', ∃ y : Finset ι → V,
      ∀ S ⊆ U, y S ∈ N.M S t' ∧ (n ≤ #S → (∃ c ∈ T, c ∈ S) → x S - kos q y S ∈ N.M S (u + E)) by
    simp only [Exact, empty_union]
    exact this.imp fun E k t u x a b => (k t u x a b).imp fun _ ⟨y, k⟩ => ⟨y, fun S l => ⟨(k S l).1, fun p => (k S l).2 p (meet S l p)⟩⟩
  clear meet
  induction T using Finset.induction with
  | empty => exact ⟨0, fun _ _ _ _ _ => ⟨0, 0, by simp⟩⟩
  | insert c T _ i =>
    obtain ⟨E, i⟩ := i (by grind) (by grind)
    obtain ⟨E', h⟩ := h c (by simp)
    refine ⟨E + E', fun t u x m d => ?_⟩
    obtain ⟨t₀, y, i⟩ := i t u x m d
    obtain ⟨C, k, h⟩ := h (t ⊔ t₀ - u).toNat
    have b (S) (l : S ⊆ U) : (x - kos q y) S ∈ N.M S (t ⊔ t₀) :=
      sub_mem (N.mono (m S l) le_sup_left) (N.mono (N.kos_mem (fun S l => (i S l).1) l) le_sup_right)
    have e : kos q (x - kos q y) = kos q x := by rw [kos_sub, kos_kos N.commute, sub_zero]
    have f (z S) : x S - kos q (y + z) S = (x - kos q y) S - kos q z S := by simp [kos_add, sub_sub]
    change ∀ S ⊆ U, _ ∧ (_ → _ → (x - kos q y) S ∈ _) at i
    generalize x - kos q y = z at *
    refine ⟨t ⊔ t₀ + E', y + glue c (fun S => C (contr c z S)) 0, ?_⟩
    have o := l (mem_insert_self ..)
    rw [← insert_eq_of_mem o]; simp only [f]
    refine forall_insert fun S l n => ?_
    have l' := insert_subset o l
    have r := h S _ n _ (contr_mem.2 (b _ l'))
    refine ⟨⟨add_mem (N.mono (i S l).1 (by omega)) (by rw [glue_eq n]; exact r.1), fun p s => ?_⟩,
      add_mem (N.mono (i _ l').1 (by omega)) (by simp [glue]), fun _ _ => ?_⟩
    · have s := (i S l).2 p (by grind)
      rw [kos_glue n, commute_kos fun d m => k d (by grind), ← sub_sub_cancel (q c (z S)) (kos ..), ← contr_kos n, e]
      exact sub_mem (N.mono s (by omega)) (N.mono (h S _ n _ (sub_mem (N.map_mem n s)
        (contr_mem.2 (N.mono (d _ l' (by grind)) (by omega))))).1 (by omega))
    · rw [← contr_sub_mem, contr_kos_glue n]; simpa using N.mono r.2 (by omega)

theorem exact_of_embedding [LinearOrder κ] [Fintype κ] (f : κ ↪o ι) (h : ∀ t u (x : Finset κ → V), (∀ S, x S ∈ N.M (A ∪ S.image f) t) →
    (∀ S, kos (fun c => q (f c)) x S ∈ N.M (A ∪ S.image f) u) → ∃ t', ∃ y : Finset κ → V, ∀ S,
      y S ∈ N.M (A ∪ S.image f) t' ∧ x S - kos (fun c => q (f c)) y S ∈ N.M (A ∪ S.image f) u) : N.Exact A (univ.image f) 0 := by
  have e (x : Finset ι → V) (S : Finset κ) : kos q x (S.image f) = kos (fun c => q (f c)) (fun S => x (S.image f)) S := by
    simp [kos, sum_image f.injective.injOn, filter_image, card_image_of_injective _ f.injective, image_erase f.injective]
  refine ⟨0, fun t u x m d => ?_⟩
  obtain ⟨t', y, h⟩ := h t u (fun S => x (S.image f)) (fun S => m _ (by gcongr; simp)) fun S => by
    rcases S.eq_empty_or_nonempty with rfl | n
    exacts [by simp, e x S ▸ d _ (by gcongr; simp) (by simpa)]
  refine ⟨t', fun S => y {c | f c ∈ S}, fun S l => ?_⟩
  obtain ⟨S, -, rfl⟩ := subset_image_iff.1 l
  simpa [e] using h S

end Norms

def cochain (T : Finset ι) : (ι → V) →+ Finset ι → V :=
  .mk' (fun s S => ∑ c ∈ S, if S.erase c = T then sgn c S • s c else 0) fun _ _ => funext fun _ => by simp [← sum_add_distrib, ite_add_zero]

variable {s : ι → V}

theorem cochain_apply : cochain T s S = ∑ c ∈ S, if S.erase c = T then sgn c S • s c else 0 := rfl

theorem cochain_mem (h : ∀ c ∉ T, S = insert c T → s c ∈ G) : cochain T s S ∈ G := sum_mem fun c m => by
  split_ifs with e
  exacts [sgn_mem.2 (h c (by simp [← e]) (by simp [← e, m])), zero_mem _]

theorem cochain_insert (n : c ∉ T) : cochain T s (insert c T) = sgn c T • s c := by
  rw [cochain_apply, sum_insert n, sum_eq_zero fun d m => ite_eq_right (by grind)]; simp [n, sgn_insert]

theorem kos_cochain (h : ∀ c ∉ T, ∀ d ∉ T, c ≠ d → S = insert c (insert d T) → q c (s d) - q d (s c) ∈ G) : kos q (cochain T s) S ∈ G := by
  by_cases e : ∃ c ∉ T, ∃ d ∉ T, c ≠ d ∧ S = insert c (insert d T)
  · obtain ⟨c, a, d, b, n, rfl⟩ := e
    have k : c ∉ insert d T := by grind
    convert (sgn_mem (c := c) (S := insert d T)).2 ((sgn_mem (c := d) (S := T)).2 (h c a d b n rfl)) using 1
    rw [kos_eq, sum_insert k, sum_insert b, sum_eq_zero fun e m => by
      rw [AddSubgroup.mem_bot.1 (cochain_mem fun f _ r => absurd (r ▸ mem_insert_of_mem m : e ∈ erase _ e) (by simp))]; simp]
    rw [erase_insert k, erase_insert_of_ne n, erase_insert b, cochain_insert a, cochain_insert b]
    rcases n.lt_or_gt with l | l <;> simp [sgn_insert k, sgn_insert b, l, l.not_gt, smul_comm (sgn d T), sub_eq_add_neg, add_comm]
  · exact kos_mem fun c m => cochain_mem (G := G.comap (q c).toAddMonoidHom) fun d n r =>
      have k : c ∉ insert d T := by simp [← r]
      (e ⟨c, by grind, d, n, by grind, by simp [← r, m]⟩).elim

namespace Norms

variable (N : Norms q) {N' : Norms q} {u v : ℤ} {F : V}

def reps (T U : Finset ι) (u : ℤ) : AddSubgroup (V × (ι → V)) where
  carrier := {p | ∃ t, ∃ y : Finset ι → V, y T = p.1 ∧ ∀ S ⊆ U, y S ∈ N.M S t ∧ (#T < #S → cochain T p.2 S - kos q y S ∈ N.M S u)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun ⟨t, y, a, b⟩ ⟨t', z, c, d⟩ => ⟨t ⊔ t', y + z, by simp [a, c], fun S l =>
    ⟨add_mem (N.mono (b S l).1 le_sup_left) (N.mono (d S l).1 le_sup_right), fun p => by
      simpa [kos_add, add_sub_add_comm] using add_mem ((b S l).2 p) ((d S l).2 p)⟩⟩
  neg_mem' := fun ⟨t, y, a, b⟩ => ⟨t, -y, by simpa, fun S l => ⟨neg_mem (b S l).1, fun p => by
    simpa [kos_neg, neg_add_eq_sub] using neg_mem ((b S l).2 p)⟩⟩

variable {N}

theorem self_mem_reps {t} (h : F ∈ N.M T t) : (F, (q · F)) ∈ N.reps T U u := by
  refine ⟨t, fun S => if S = T then F else 0, by simp, fun S _ => ⟨by dsimp only; split_ifs with e <;> simp [e, h], fun _ => ?_⟩⟩
  simp [cochain_apply, kos_eq, apply_ite (q _)]

theorem map_mem_reps (m : (F, s) ∈ N.reps T U u) (φ : Module.End R V) (k : ∀ c, Commute φ (q c)) (l : u ≤ v)
    (h : ∀ S u, ∀ x ∈ N.M S u, φ x ∈ N'.M S u) : (φ F, fun c => φ (s c)) ∈ N'.reps T U v := by
  obtain ⟨t, y, a, b⟩ := m
  refine ⟨t, fun S => φ (y S), congrArg φ a, fun S r => ⟨h _ _ _ (b S r).1, fun p => ?_⟩⟩
  rw [commute_kos fun c _ => k c]
  simpa [cochain_apply, apply_ite φ] using N'.mono (h _ _ _ ((b S r).2 p)) l

theorem Exact.exists_rep (h : N.Exact ∅ U (#T + 1)) (l : T ⊆ U) : ∃ E : ℕ, ∀ t u (s : ι → V), (∀ c ∈ U \ T, s c ∈ N.M (insert c T) t) →
    (∀ c ∈ U \ T, ∀ d ∈ U \ T, c ≠ d → q c (s d) - q d (s c) ∈ N.M (insert c (insert d T)) u) →
      ∃ t F, F ∈ N.M T t ∧ (F, s) ∈ N.reps T U (u + E) := h.imp fun E h t u s a b => by
  simp only [empty_union] at h
  obtain ⟨t, y, h⟩ := h t u (cochain T s) (fun S l => cochain_mem fun c n e => e ▸ a c (by grind))
    fun S l _ => kos_cochain fun c m d n r e => e ▸ b c (by grind) d (by grind) r
  exact ⟨t, _, (h T l).1, t, y, rfl, h⟩

theorem Exact.rep_zero (h : N.Exact ∅ U #T) (l : T ⊆ U) : ∃ E : ℕ, ∀ u, ∀ p ∈ N.reps T U u, (∀ c ∈ U \ T, p.2 c ∈ N.M (insert c T) u) →
    ∃ t, ∃ z : Finset ι → V, (∀ S ⊆ T, z S ∈ N.M S t) ∧ p.1 - kos q z T ∈ N.M T (u + E) := h.imp fun E h u p ⟨t, y, e, b⟩ a => by
  simp only [empty_union] at h
  obtain ⟨t, z, h⟩ := h t u y (fun S l => (b S l).1) fun S l r => by
    simpa using sub_mem (cochain_mem (s := p.2) (T := T) (S := S) (G := N.M S u) fun c n e => e ▸ a c (by grind)) ((b S l).2 r)
  exact ⟨t, z, fun S r => (h S (r.trans l)).1, e ▸ (h T l).2 le_rfl⟩

end Norms

end SteinbergForms.Factor
