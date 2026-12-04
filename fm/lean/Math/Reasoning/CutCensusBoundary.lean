import Lean

/-!
# Boundary cases for the finite cut census (OWE-3658)

The census counts subsets of the labels `0, …, n - 1` that contain `a` and
exclude `b`. Equal labels or an absent required label allow no cuts. If only
the excluded label is absent, removing the required label gives a bijection
with the subsets of the other `n - 1` labels. At `n = 0`, natural subtraction
makes `2 ^ (n - 2)` equal to one while the census is zero.

The two definitions match Omega's imported HigherStructure definitions. The
four statements use the constructive proofs from the source's final recovery under the local namespace.
[Definitions](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/history_recovery/g02/attempts/definitions_v1/CutDefinitions.lean) ·
[Proofs](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/history_recovery/g02/attempts/constructive_targets_v3/CutTheorems.lean) ·
[Source axiom reports](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/history_recovery/g02/final_v3/actual_axiom_reports.json)
-/

namespace Reasoning.CutCensusBoundary

def subsetsOf : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => subsetsOf xs ++ (subsetsOf xs).map (fun s => x :: s)

def cutCensus (n a b : Nat) : Nat :=
  ((subsetsOf (List.range n)).filter
    (fun A => (decide (a ∈ A)) && !(decide (b ∈ A)))).length

def includeCount (xs : List Nat) (a : Nat) : Nat :=
  ((subsetsOf xs).filter (fun s => decide (a ∈ s))).length

def pairCount (xs : List Nat) (a b : Nat) : Nat :=
  ((subsetsOf xs).filter (fun s => (decide (a ∈ s)) && !(decide (b ∈ s)))).length

theorem filter_false_all {α : Type} {xs : List α} {p : α → Bool}
    (h : ∀ x, x ∈ xs → p x = false) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := h x (by simp)
    have tail : ∀ y, y ∈ xs → p y = false := fun y hy => h y (List.mem_cons_of_mem x hy)
    simp [head, ih tail]

theorem positive_length {xs : List Nat} {a : Nat} (h : a ∈ xs) : 0 < xs.length := by
  cases xs with
  | nil => cases h
  | cons x xs => exact Nat.succ_pos _

theorem nodup_succ_map {xs : List Nat} (h : xs.Nodup) : (xs.map Nat.succ).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp hm
      have eq' : y = x := Nat.succ.inj eq
      exact hx (eq' ▸ hy)
    · exact ih ht

theorem range_nodup (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp hm
      omega
    · exact nodup_succ_map ih

theorem subsets_length (xs : List Nat) : (subsetsOf xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => simp [subsetsOf]
  | cons x xs ih => simp [subsetsOf, ih, Nat.pow_succ, Nat.mul_two]

theorem subset_member {x : Nat} {xs s : List Nat}
    (hs : s ∈ subsetsOf xs) (hx : x ∈ s) : x ∈ xs := by
  induction xs generalizing s with
  | nil => simp [subsetsOf] at hs; subst s; simp at hx
  | cons y ys ih =>
    simp only [subsetsOf, List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨t, ht, rfl⟩
    · exact List.mem_cons_of_mem y (ih hs hx)
    · rcases List.mem_cons.mp hx with hx | hx
      · subst x; simp
      · exact List.mem_cons_of_mem y (ih ht hx)

theorem include_absent {xs : List Nat} {a : Nat} (ha : a ∉ xs) :
    includeCount xs a = 0 := by
  unfold includeCount
  have empty : (subsetsOf xs).filter (fun s => decide (a ∈ s)) = [] := by
    apply filter_false_all
    intro s hs
    have absent : a ∉ s := fun h => ha (subset_member hs h)
    simp [absent]
  rw [empty]
  rfl

theorem include_cons_head (x : Nat) (xs : List Nat) :
    includeCount (x :: xs) x = includeCount xs x + (subsetsOf xs).length := by
  simp [includeCount, subsetsOf, List.filter_map, Function.comp_def]

theorem include_cons_other {a x : Nat} (xs : List Nat) (ha : a ≠ x) :
    includeCount (x :: xs) a = includeCount xs a + includeCount xs a := by
  simp [includeCount, subsetsOf, List.filter_map, Function.comp_def, ha]

theorem include_present {xs : List Nat} {a : Nat} (hn : xs.Nodup) (ha : a ∈ xs) :
    includeCount xs a = 2 ^ (xs.length - 1) := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx, htail⟩ := List.nodup_cons.mp hn
    by_cases hax : a = x
    · subst a
      rw [include_cons_head, include_absent hx, subsets_length]
      simp
    · have hat : a ∈ xs := by simpa [hax] using ha
      rw [include_cons_other xs hax, ih htail hat, ← Nat.mul_two, ← Nat.pow_succ]
      congr 1
      have positive := positive_length hat
      simp only [List.length_cons]
      omega

theorem pair_absent {xs : List Nat} {a b : Nat} (ha : a ∉ xs) :
    pairCount xs a b = 0 := by
  unfold pairCount
  have empty : (subsetsOf xs).filter
      (fun s => (decide (a ∈ s)) && !(decide (b ∈ s))) = [] := by
    apply filter_false_all
    intro s hs
    have absent : a ∉ s := fun h => ha (subset_member hs h)
    simp [absent]
  rw [empty]
  rfl

theorem pair_excluded_absent {xs : List Nat} {a b : Nat} (hb : b ∉ xs) :
    pairCount xs a b = includeCount xs a := by
  unfold pairCount includeCount
  congr 1
  apply List.filter_congr
  intro s hs
  have absent : b ∉ s := fun h => hb (subset_member hs h)
  simp [absent]

theorem equal_pair (n a : Nat) : cutCensus n a a = 0 := by
  unfold cutCensus
  have empty : (subsetsOf (List.range n)).filter
      (fun s => (decide (a ∈ s)) && !(decide (a ∈ s))) = [] := by
    apply filter_false_all
    intro s hs
    cases decide (a ∈ s) <;> rfl
  rw [empty]
  rfl

theorem first_outside (n a b : Nat) (ha : n ≤ a) : cutCensus n a b = 0 := by
  apply pair_absent
  simp only [List.mem_range]
  omega

theorem second_outside (n a b : Nat) (ha : a < n) (hb : n ≤ b) :
    cutCensus n a b = 2 ^ (n - 1) := by
  change pairCount (List.range n) a b = _
  rw [pair_excluded_absent (by simp only [List.mem_range]; omega)]
  simpa using include_present (range_nodup n) (List.mem_range.mpr ha)

theorem poison_no_lower_bound : cutCensus 0 0 1 ≠ 2 ^ (0 - 2) := by decide

#print axioms equal_pair
#print axioms first_outside
#print axioms second_outside
#print axioms poison_no_lower_bound

end Reasoning.CutCensusBoundary
