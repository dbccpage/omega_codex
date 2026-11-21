/-! A labelled irreflexive Boolean relation is a free choice on the ordered unequal pairs. -/
namespace Reasoning.RelationCensus
abbrev Edge (n : Nat) := {p : Fin n × Fin n // p.1 ≠ p.2}

def extend (f : Edge n → Bool) (x y : Fin n) : Bool :=
  if h : x = y then false else f ⟨(x,y),h⟩

theorem off_diagonal_bijection :
    (∀ f : Edge n → Bool, (∀ x, extend f x x = false) ∧
      ∀ e : Edge n, extend f e.val.1 e.val.2 = f e) ∧
    (∀ r : Fin n → Fin n → Bool, (∀ x, r x x = false) →
      ∀ x y, extend (fun e => r e.val.1 e.val.2) x y = r x y) := by
  constructor
  · intro f
    exact ⟨fun x => by simp [extend],fun ⟨⟨x,y⟩,h⟩ => by simp [extend,h]⟩
  · intro r diag x y
    by_cases h : x = y
    · subst y; simp [extend,diag]
    · simp [extend,h]

/-- Remove the first occurrence of a value in an explicitly enumerated row. -/
def without [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if a = x then xs else x :: without a xs

private theorem other_survives [DecidableEq α] {a b : α} (ne : a ≠ b) :
    ∀ xs : List α, b ∈ xs → b ∈ without a xs := by
  intro xs
  induction xs with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro mem
    by_cases eq : a = x
    · subst x
      rw [without,if_pos rfl]
      exact (List.mem_cons.mp mem).resolve_left ne.symm
    · rw [without,if_neg eq]
      rcases List.mem_cons.mp mem with h | h
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons_of_mem _ (ih h)

private theorem without_length [DecidableEq α] (a : α) :
    ∀ xs : List α, a ∈ xs → (without a xs).length + 1 = xs.length := by
  intro xs
  induction xs with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro mem
    by_cases eq : a = x
    · rw [without, if_pos eq]; rfl
    · rw [without, if_neg eq, List.length_cons, List.length_cons]
      exact congrArg Nat.succ (ih ((List.mem_cons.mp mem).resolve_left eq))

def sites (n : Nat) := (List.finRange n).flatMap fun x =>
  (without x (List.finRange n)).map fun y => (x,y)

theorem off_diagonal_sites (x y : Fin n) (distinct : x ≠ y) : (x,y) ∈ sites n := by
  apply List.mem_flatMap.mpr
  refine ⟨x,List.mem_finRange x,List.mem_map.mpr ⟨y,?_,rfl⟩⟩
  exact other_survives distinct _ (List.mem_finRange y)

theorem site_count (n : Nat) : (sites n).length = n*(n-1) := by
  let rows := fun (x : Fin n) => (without x (List.finRange n)).map fun y => (x,y)
  have len (x : Fin n) : (rows x).length = n-1 := by
    simp only [rows,List.length_map]
    apply Nat.eq_sub_of_add_eq
    simpa only [List.length_finRange] using without_length x _ (List.mem_finRange x)
  have total (xs : List (Fin n)) : (xs.flatMap rows).length = xs.length*(n-1) := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,len,ih,List.length_cons,Nat.succ_mul]; omega
  simpa [sites,rows] using total (List.finRange n)

/-- Enumerate every assignment and the assignments with at least one occupied edge. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
def inhabited : Nat → List (List Bool)
  | 0 => []
  | n+1 => (inhabited n).map (false :: ·) ++ (words n).map (true :: ·)

theorem word_membership (w : List Bool) :
    w ∈ words w.length ∧ (w ∈ inhabited w.length ↔ true ∈ w) := by
  induction w with
  | nil => simp [words,inhabited]
  | cons b w ih => cases b <;> simp [words,inhabited,List.mem_map,ih.1,ih.2]

theorem word_counts (k : Nat) :
    (words k).length = 2^k ∧ (inhabited k).length+1 = 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [words,inhabited,List.length_append,List.length_map,Nat.pow_succ,Nat.mul_two]
    exact ⟨by rw [ih.1], by rw [Nat.add_right_comm,ih.2,ih.1]⟩

theorem labelled_relation_counts :
    (inhabited (sites 1).length).length = 0 ∧ (inhabited (sites 2).length).length = 3 ∧
    (inhabited (sites 3).length).length = 63 ∧ (inhabited (sites 4).length).length = 4095 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rw [site_count]
  have h := (word_counts (4*(4-1))).2
  change (inhabited (4*(4-1))).length + 1 = 4096 at h
  omega

private theorem prefixed_words_distinct (a b : List (List Bool)) (ha : a.Nodup) (hb : b.Nodup) :
    (a.map (false :: ·) ++ b.map (true :: ·)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨ha.map _ (fun _ _ h e => h (List.cons.inj e).2),
    hb.map _ (fun _ _ h e => h (List.cons.inj e).2), ?_⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  simp

theorem assignments_without_duplicates (k : Nat) :
    (words k).Nodup ∧ (inhabited k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih => exact ⟨prefixed_words_distinct _ _ ih.1 ih.1, prefixed_words_distinct _ _ ih.2 ih.1⟩

theorem listed_sites_distinct :
    (sites 1).Nodup ∧ (sites 2).Nodup ∧ (sites 3).Nodup ∧ (sites 4).Nodup := by decide +kernel
end Reasoning.RelationCensus
