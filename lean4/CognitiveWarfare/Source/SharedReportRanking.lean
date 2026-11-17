import Init.Data.List.Perm

namespace SharedReportRanking

def Ranked {R : Type} (edge : R → R → Prop) (rank : R → Nat) : Prop :=
  ∀ a b, edge a b → rank a < rank b

def Chain {R : Type} (edge : R → R → Prop) (start : R) : List R → Prop
  | [] => True
  | v :: rest => edge start v ∧ Chain edge v rest

inductive Reaches {R : Type} (edge : R → R → Prop) : R → R → Prop where
  | single : edge a b → Reaches edge a b
  | cons : edge a b → Reaches edge b c → Reaches edge a c

def Acyclic {R : Type} (edge : R → R → Prop) : Prop :=
  ∀ a, ¬ Reaches edge a a

theorem ranking_excludes_cycles {R : Type} (edge : R → R → Prop) (rank : R → Nat)
    (ranked : Ranked edge rank) : Acyclic edge := by
  have increases {a b} (path : Reaches edge a b) : rank a < rank b := by
    induction path with
    | single e => exact ranked _ _ e
    | cons e _ ih => exact Nat.lt_trans (ranked _ _ e) ih
  exact fun a path => Nat.lt_irrefl (rank a) (increases path)

private theorem reaches_member {R : Type} (edge : R → R → Prop)
    (start v : R) (tail : List R) (chain : Chain edge start tail)
    (member : v ∈ tail) : Reaches edge start v := by
  induction tail generalizing start with
  | nil => simp at member
  | cons b rest ih =>
    rcases List.mem_cons.mp member with rfl | next
    · exact .single chain.1
    · exact .cons chain.1 (ih b chain.2 next)

theorem acyclic_chain_distinct {R : Type} (edge : R → R → Prop)
    (acyclic : Acyclic edge) (start : R) (tail : List R)
    (chain : Chain edge start tail) : (start :: tail).Nodup := by
  induction tail generalizing start with
  | nil => simp
  | cons b rest ih =>
    exact List.nodup_cons.mpr ⟨fun h => acyclic start (reaches_member edge start start _ chain h),
      ih b chain.2⟩

private theorem tail_covered {R : Type} (edge : R → R → Prop) (carrier : List R)
    (covered : ∀ a b, edge a b → b ∈ carrier) (start : R) (tail : List R)
    (chain : Chain edge start tail) : tail ⊆ carrier := by
  induction tail generalizing start with
  | nil => exact List.nil_subset _
  | cons b rest ih =>
    intro v member
    rcases List.mem_cons.mp member with rfl | next
    · exact covered _ _ chain.1
    · exact ih b chain.2 next

private theorem chain_snoc {R : Type} (edge : R → R → Prop) (start next : R)
    (tail : List R) (chain : Chain edge start tail)
    (step : edge (tail.getLastD start) next) : Chain edge start (tail ++ [next]) := by
  induction tail generalizing start with
  | nil => exact ⟨step, trivial⟩
  | cons b rest ih => exact ⟨chain.1, ih b chain.2 (by simpa only [List.getLastD_cons] using step)⟩

def WalkLengthTo {R : Type} (edge : R → R → Prop) (v : R) (n : Nat) : Prop :=
  ∃ start tail, Chain edge start tail ∧ tail.getLastD start = v ∧ tail.length = n

/-- Drop the first copy of `x`, with a decidable equality test. -/
private def dropFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: dropFirst x ys

private theorem dropFirst_length {α : Type} [DecidableEq α] (x : α) :
    ∀ {m : List α}, x ∈ m → (dropFirst x m).length + 1 = m.length
  | [], member => absurd member List.not_mem_nil
  | y :: ys, member => by
    unfold dropFirst
    by_cases same : y = x
    · rw [if_pos same]; rfl
    · rw [if_neg same]
      have later : x ∈ ys := by
        rcases List.mem_cons.mp member with eq | later
        · exact absurd eq.symm same
        · exact later
      have := dropFirst_length x later
      simp only [List.length_cons]
      omega

private theorem dropFirst_keeps {α : Type} [DecidableEq α] (x y : α) (ne : y ≠ x) :
    ∀ {m : List α}, y ∈ m → y ∈ dropFirst x m
  | [], member => absurd member List.not_mem_nil
  | z :: zs, member => by
    unfold dropFirst
    by_cases same : z = x
    · rw [if_pos same]
      rcases List.mem_cons.mp member with eq | later
      · exact absurd (eq.trans same) ne
      · exact later
    · rw [if_neg same]
      rcases List.mem_cons.mp member with eq | later
      · exact eq ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (dropFirst_keeps x y ne later)

/-- A duplicate-free list inside another list is no longer than it. -/
private theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ {l m : List α}, l.Nodup → l ⊆ m → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, m, nodup, sub => by
    have xm : x ∈ m := sub (List.mem_cons_self ..)
    have parts := List.nodup_cons.mp nodup
    have rest : xs ⊆ dropFirst x m := by
      intro y hy
      have ne : y ≠ x := fun eq => parts.1 (eq ▸ hy)
      exact dropFirst_keeps x y ne (sub (List.mem_cons_of_mem _ hy))
    have step := nodup_length_le parts.2 rest
    have len := dropFirst_length x xm
    simp only [List.length_cons]
    omega

private theorem chain_split {R : Type} (edge : R → R → Prop) (start next : R)
    (tail : List R) (chain : Chain edge start (tail ++ [next])) :
    Chain edge start tail ∧ edge (tail.getLastD start) next := by
  induction tail generalizing start with
  | nil => exact ⟨trivial, chain.1⟩
  | cons b rest ih =>
    have later := ih b chain.2
    exact ⟨⟨chain.1, later.1⟩, by simpa only [List.getLastD_cons] using later.2⟩

/-- The largest value `r a + 1` over listed predecessors `a` of `v`, or zero. -/
private def bestBelow {R : Type} (edge : R → R → Prop) [DecidableRel edge]
    (r : R → Nat) (v : R) : List R → Nat
  | [] => 0
  | a :: rest => if edge a v then max (r a + 1) (bestBelow edge r v rest)
      else bestBelow edge r v rest

private theorem bestBelow_ge {R : Type} (edge : R → R → Prop) [DecidableRel edge]
    (r : R → Nat) (v a : R) :
    ∀ {l : List R}, a ∈ l → edge a v → r a + 1 ≤ bestBelow edge r v l
  | [], member, _ => absurd member (List.not_mem_nil)
  | b :: rest, member, e => by
    unfold bestBelow
    rcases List.mem_cons.mp member with rfl | later
    · rw [if_pos e]; exact Nat.le_max_left _ _
    · have ih := bestBelow_ge edge r v a later e
      split
      · exact Nat.le_trans ih (Nat.le_max_right _ _)
      · exact ih

private theorem bestBelow_cases {R : Type} (edge : R → R → Prop) [DecidableRel edge]
    (r : R → Nat) (v : R) :
    ∀ l : List R, bestBelow edge r v l = 0 ∨
      ∃ a ∈ l, edge a v ∧ bestBelow edge r v l = r a + 1
  | [] => Or.inl rfl
  | b :: rest => by
    unfold bestBelow
    have ih := bestBelow_cases edge r v rest
    split
    · rename_i e
      by_cases big : bestBelow edge r v rest ≤ r b + 1
      · exact Or.inr ⟨b, List.mem_cons_self .., e, Nat.max_eq_left big⟩
      · rw [Nat.max_eq_right (by omega)]
        rcases ih with zero | ⟨a, mem, ea, val⟩
        · omega
        · exact Or.inr ⟨a, List.mem_cons_of_mem _ mem, ea, val⟩
    · rcases ih with zero | ⟨a, mem, ea, val⟩
      · exact Or.inl zero
      · exact Or.inr ⟨a, List.mem_cons_of_mem _ mem, ea, val⟩

/-- Longest-chain heights after `k` relaxation rounds over the carrier. -/
private def height {R : Type} [DecidableEq R] (edge : R → R → Prop) [DecidableRel edge]
    (carrier : List R) : Nat → R → Nat
  | 0, v => if v ∈ carrier then 1 else 0
  | k + 1, v => if v ∈ carrier then max 1 (bestBelow edge (height edge carrier k) v carrier)
      else 0

private theorem height_outside {R : Type} [DecidableEq R] (edge : R → R → Prop)
    [DecidableRel edge] (carrier : List R) (k : Nat) (v : R) (out : v ∉ carrier) :
    height edge carrier k v = 0 := by
  cases k <;> simp only [height, if_neg out]

private theorem height_pos {R : Type} [DecidableEq R] (edge : R → R → Prop)
    [DecidableRel edge] (carrier : List R) (k : Nat) (v : R) (mem : v ∈ carrier) :
    1 ≤ height edge carrier k v := by
  cases k with
  | zero => simp only [height]; rw [if_pos mem]; exact Nat.le_refl _
  | succ k => simp only [height]; rw [if_pos mem]; exact Nat.le_max_left _ _

/-- Each height is the node count of some chain that starts in the carrier. -/
private theorem height_witness {R : Type} [DecidableEq R] (edge : R → R → Prop)
    [DecidableRel edge] (carrier : List R) (covered : ∀ a b, edge a b → b ∈ carrier) :
    ∀ k v, v ∈ carrier → ∃ start tail, start ∈ carrier ∧ Chain edge start tail ∧
      tail.getLastD start = v ∧ height edge carrier k v = tail.length + 1
  | 0, v, mem => ⟨v, [], mem, trivial, rfl, by simp only [height, if_pos mem]; rfl⟩
  | k + 1, v, mem => by
    simp only [height, if_pos mem]
    rcases bestBelow_cases edge (height edge carrier k) v carrier with zero | ⟨a, am, e, val⟩
    · exact ⟨v, [], mem, trivial, rfl, by rw [zero]; rfl⟩
    · obtain ⟨start, tail, sm, chain, last, len⟩ := height_witness edge carrier covered k a am
      refine ⟨start, tail ++ [v], sm, chain_snoc edge start v tail chain (last.symm ▸ e), ?_, ?_⟩
      · simp
      · rw [val, len, Nat.max_eq_right (by omega)]
        simp

/-- Every short enough chain from the carrier is counted by the height. -/
private theorem height_dominates {R : Type} [DecidableEq R] (edge : R → R → Prop)
    [DecidableRel edge] (carrier : List R) (covered : ∀ a b, edge a b → b ∈ carrier) :
    ∀ k start tail, start ∈ carrier → Chain edge start tail → tail.length ≤ k →
      tail.length + 1 ≤ height edge carrier k (tail.getLastD start)
  | 0, start, tail, sm, _, short => by
    match tail, short with
    | [], _ => exact height_pos edge carrier 0 start sm
  | k + 1, start, tail, sm, chain, short => by
    rcases List.eq_nil_or_concat tail with rfl | ⟨init, v, rfl⟩
    · exact height_pos edge carrier (k + 1) start sm
    · simp only [List.concat_eq_append] at chain short ⊢
      obtain ⟨front, e⟩ := chain_split edge start v init chain
      have vm := covered _ _ e
      have am : init.getLastD start ∈ carrier := by
        cases init with
        | nil => exact sm
        | cons b rest =>
          rw [List.getLastD_cons]
          exact tail_covered edge carrier covered start _ front List.getLastD_mem_cons
      have ih := height_dominates edge carrier covered k start init sm front
        (by simp only [List.length_append, List.length_cons, List.length_nil] at short; omega)
      have b := bestBelow_ge edge (height edge carrier k) v _ am e
      simp only [List.getLastD_concat, height, List.length_append,
        List.length_cons, List.length_nil]
      rw [if_pos vm]
      exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

theorem acyclic_has_bounded_rank {R : Type} [DecidableEq R] (edge : R → R → Prop)
    [DecidableRel edge] (carrier : List R)
    (covered : ∀ a b, edge a b → b ∈ carrier) (acyclic : Acyclic edge) :
    ∃ rank : R → Nat, Ranked edge rank ∧ ∀ v, rank v ≤ carrier.length := by
  let rank := height edge carrier carrier.length
  have bound (v : R) : rank v ≤ carrier.length := by
    by_cases mem : v ∈ carrier
    · obtain ⟨start, tail, sm, chain, _, len⟩ :=
        height_witness edge carrier covered carrier.length v mem
      have unique := acyclic_chain_distinct edge acyclic start tail chain
      have sub : start :: tail ⊆ carrier := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | later
        · exact sm
        · exact tail_covered edge carrier covered start tail chain later
      have := nodup_length_le unique sub
      simp only [List.length_cons] at this
      show height edge carrier carrier.length v ≤ _
      omega
    · show height edge carrier carrier.length v ≤ _
      rw [height_outside edge carrier _ v mem]; exact Nat.zero_le _
  refine ⟨rank, ?_, bound⟩
  intro a b step
  have bm := covered _ _ step
  obtain ⟨sb, tb, _, _, _, lenb⟩ := height_witness edge carrier covered carrier.length b bm
  by_cases am : a ∈ carrier
  · obtain ⟨start, tail, sm, chain, last, len⟩ :=
      height_witness edge carrier covered carrier.length a am
    have longer := chain_snoc edge start b tail chain (last.symm ▸ step)
    have short : (tail ++ [b]).length ≤ carrier.length := by
      have := bound a
      simp only [List.length_append, List.length_cons, List.length_nil]
      show _ ≤ _
      simp only [rank] at this
      omega
    have dom := height_dominates edge carrier covered carrier.length start _ sm longer short
    simp only [List.getLastD_concat, List.length_append, List.length_cons,
      List.length_nil] at dom
    show height edge carrier carrier.length a < height edge carrier carrier.length b
    omega
  · show height edge carrier carrier.length a < height edge carrier carrier.length b
    rw [height_outside edge carrier _ a am]
    omega

theorem shared_rank_iff_acyclic {R : Type} [DecidableEq R] (edge : R → R → Prop)
    [DecidableRel edge] (carrier : List R)
    (covered : ∀ a b, edge a b → b ∈ carrier) :
    (∃ rank, Ranked edge rank) ↔ Acyclic edge :=
  ⟨fun ⟨rank, h⟩ => ranking_excludes_cycles edge rank h,
    fun h => let ⟨rank, valid, _⟩ := acyclic_has_bounded_rank edge carrier covered h
             ⟨rank, valid⟩⟩

def TraceEdge {R : Type} (traces : List (List R)) (a b : R) : Prop :=
  ∃ tr ∈ traces, ∃ i : Nat, ∃ within : i + 1 < tr.length,
    tr[i]'(by omega) = a ∧ tr[i + 1] = b

/-- Whether `a` is immediately followed by `b` somewhere in a list. -/
private def adjacentB {R : Type} [DecidableEq R] (a b : R) : List R → Bool
  | x :: y :: rest => (decide (x = a) && decide (y = b)) || adjacentB a b (y :: rest)
  | _ => false

private theorem adjacentB_iff {R : Type} [DecidableEq R] (a b : R) :
    ∀ l : List R, adjacentB a b l = true ↔
      ∃ i : Nat, ∃ within : i + 1 < l.length, l[i]'(by omega) = a ∧ l[i + 1] = b
  | [] => by simp [adjacentB]
  | [x] => by simp [adjacentB]
  | x :: y :: rest => by
    have ih := adjacentB_iff a b (y :: rest)
    simp only [adjacentB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨i, within, ha, hb⟩)
      · exact ⟨0, by simp, rfl, rfl⟩
      · exact ⟨i + 1, by simp only [List.length_cons] at within ⊢; omega, ha, hb⟩
    · rintro ⟨i, within, ha, hb⟩
      cases i with
      | zero => exact Or.inl ⟨ha, hb⟩
      | succ j =>
        exact Or.inr ⟨j, by simp only [List.length_cons] at within ⊢; omega, ha, hb⟩

instance traceEdgeDecidable {R : Type} [DecidableEq R] (traces : List (List R)) :
    DecidableRel (TraceEdge traces) := fun a b =>
  decidable_of_iff (traces.any fun tr => adjacentB a b tr) (by
    rw [List.any_eq_true]
    exact ⟨fun ⟨tr, mem, h⟩ => ⟨tr, mem, (adjacentB_iff a b tr).mp h⟩,
      fun ⟨tr, mem, h⟩ => ⟨tr, mem, (adjacentB_iff a b tr).mpr h⟩⟩)

theorem trace_family_rank_iff_acyclic {R : Type} [DecidableEq R] (traces : List (List R)) :
    (∃ rank : R → Nat, ∀ tr ∈ traces, ∀ i : Nat, ∀ within : i + 1 < tr.length,
      rank (tr[i]'(by omega)) < rank tr[i + 1]) ↔
      Acyclic (TraceEdge traces) := by
  rw [← shared_rank_iff_acyclic (TraceEdge traces) traces.flatten]
  · constructor
    · rintro ⟨rank, increases⟩
      refine ⟨rank, ?_⟩
      rintro a b ⟨tr, mem, i, within, rfl, rfl⟩
      exact increases tr mem i within
    · rintro ⟨rank, increases⟩
      exact ⟨rank, fun tr mem i within =>
        increases _ _ ⟨tr, mem, i, within, rfl, rfl⟩⟩
  · rintro a b ⟨tr, mem, i, within, _, rfl⟩
    exact List.mem_flatten.mpr ⟨tr, mem, List.getElem_mem within⟩

theorem pairwise_rankings_can_fail_jointly :
    let x := fun a b : Fin 3 => a = 0 ∧ b = 1
    let y := fun a b : Fin 3 => a = 1 ∧ b = 2
    let z := fun a b : Fin 3 => a = 2 ∧ b = 0
    (∃ rank, Ranked (fun a b => x a b ∨ y a b) rank) ∧
    (∃ rank, Ranked (fun a b => y a b ∨ z a b) rank) ∧
    (∃ rank, Ranked (fun a b => z a b ∨ x a b) rank) ∧
    ¬ (∃ rank, Ranked (fun a b => x a b ∨ y a b ∨ z a b) rank) := by
  dsimp
  refine ⟨⟨fun a => a.val, ?_⟩, ⟨fun a => (a.val + 2) % 3, ?_⟩,
    ⟨fun a => (a.val + 1) % 3, ?_⟩, ?_⟩
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · rintro ⟨rank, ranked⟩
    have ab := ranked 0 1 (Or.inl ⟨rfl, rfl⟩)
    have bc := ranked 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have ca := ranked 2 0 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    omega

#print axioms ranking_excludes_cycles
#print axioms acyclic_chain_distinct
#print axioms acyclic_has_bounded_rank
#print axioms shared_rank_iff_acyclic
#print axioms trace_family_rank_iff_acyclic
#print axioms pairwise_rankings_can_fail_jointly

end SharedReportRanking
