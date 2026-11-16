/-!
# Third discharge: containment, unique length, no return

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `lean4/Third/Answers.lean`, `lean4/Third/Contain.lean`, `lean4/Third/Step.lean`,
`paper/third/claim_ledger.md` rows D3, D5, D8, D12, D13.

Task: tell whether a later list of marks is a left-append reach of an earlier list.
Comparison class: pairs of `List Nat`. A step conses one mark on the left.
Cost measure: the number of cons steps. That number is the length gap.
One consed mark has length one more than the writing.
Core Lean only. No Mathlib.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeThird

def Sub (s t : List Nat) : Prop := ∀ a, a ∈ s → a ∈ t

/-- Earlier marks sit inside a left extension of the writing. -/
theorem up_to_writing (w extra : List Nat) : Sub w (extra ++ w) := by
  intro a ha
  exact List.mem_append_right extra ha

theorem missing_mark_blocks (w : List Nat) (a : Nat) (ha : a ∉ w) : ¬ Sub (a :: w) w := by
  intro h
  have hm : a ∈ a :: w := by simp
  exact ha (h a hm)

inductive Step : List Nat → List Nat → Prop
  | cons (w : List Nat) (a : Nat) : Step w (a :: w)

inductive Reach : List Nat → List Nat → Nat → Prop
  | refl (w : List Nat) : Reach w w 0
  | step {s t u : List Nat} {n : Nat} : Reach s t n → Step t u → Reach s u (n + 1)

theorem step_length (w : List Nat) (a : Nat) : (a :: w).length = w.length + 1 := rfl

theorem reach_length {s t : List Nat} {n : Nat} (h : Reach s t n) : t.length = s.length + n := by
  induction h with
  | refl => omega
  | step _ st ih =>
    cases st with
    | cons a =>
      rw [step_length, ih]
      omega

theorem reach_eq_of_zero {s t : List Nat} (h : Reach s t 0) : s = t := by
  cases h with
  | refl => rfl

/-- Task: compare two left-append reaches between the same lists.
Comparison class: reaches `Reach s t n` and `Reach s t m`.
Cost measure: the step count, equal to the length gap. -/
theorem length_unique {s t : List Nat} {n m : Nat}
    (h1 : Reach s t n) (h2 : Reach s t m) : n = m := by
  have e1 := reach_length h1
  have e2 := reach_length h2
  omega

theorem contain_of_reach {s t : List Nat} {n : Nat} (h : Reach s t n) : Sub s t := by
  induction h with
  | refl =>
    intro a ha
    exact ha
  | step _ st ih =>
    cases st with
    | cons a =>
      intro b hb
      exact List.mem_cons_of_mem a (ih b hb)

theorem reach_append (w extra : List Nat) : Reach w (extra ++ w) extra.length := by
  induction extra with
  | nil => exact Reach.refl w
  | cons a extra ih => exact Reach.step ih (Step.cons (extra ++ w) a)

/-- Up-to-writing: a left extension is a reach, and the earlier marks sit inside it. -/
theorem up_to_writing_reach (w extra : List Nat) :
    Reach w (extra ++ w) extra.length ∧ Sub w (extra ++ w) :=
  ⟨reach_append w extra, up_to_writing w extra⟩

theorem later_only_when_inside {s t : List Nat} {n : Nat} (h : Reach s t n) : Sub s t :=
  contain_of_reach h

theorem reach_antisymm {s t : List Nat} {n m : Nat}
    (h1 : Reach s t n) (h2 : Reach t s m) : n = 0 ∧ m = 0 ∧ s = t := by
  have hn : n = 0 := by
    have e1 := reach_length h1
    have e2 := reach_length h2
    omega
  have hm : m = 0 := by
    have e1 := reach_length h1
    have e2 := reach_length h2
    omega
  subst hn
  exact ⟨rfl, hm, reach_eq_of_zero h1⟩

/-- A list once left by a positive number of cons steps is not a later reach of its extension. -/
theorem no_return {s t : List Nat} {n m : Nat}
    (h1 : Reach s t n) (hn : 0 < n) (h2 : Reach t s m) : False := by
  have hn0 : n = 0 := (reach_antisymm h1 h2).1
  rw [hn0] at hn
  exact False.elim (Nat.not_lt_zero 0 hn)

def Suffix (s t : List Nat) : Prop := ∃ extra : List Nat, extra ++ s = t

theorem append_length_zero_left {extra s : List Nat} (h : extra ++ s = s) : extra = [] := by
  have hl : (extra ++ s).length = s.length := congrArg List.length h
  rw [List.length_append] at hl
  have hz : extra.length = 0 := by omega
  exact List.eq_nil_of_length_eq_zero hz

/-- Containment of left extensions is one-way: mutual suffixes are the same list. -/
theorem suffix_antisymm {s t : List Nat} (h : Suffix s t) (h' : Suffix t s) : s = t := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  have hfe : (f ++ e) ++ s = s := by
    rw [List.append_assoc, he, hf]
  have hz : f ++ e = [] := append_length_zero_left hfe
  have he0 : e = [] := by
    have hlen : (f ++ e).length = 0 := by
      rw [hz]
      rfl
    rw [List.length_append] at hlen
    have : e.length = 0 := by omega
    exact List.eq_nil_of_length_eq_zero this
  rw [he0] at he
  exact he

def listSub (s t : List Nat) : Bool :=
  s.all fun a => List.elem a t

theorem contain_marks :
    listSub [0, 1] [2, 0, 1] = true ∧ listSub [2, 0, 1] [0, 1] = false := by
  decide

/-! Answers headline, one mask. Bits on `{0, 1}`: `(0,0)` is 1, `(0,1)` is 2, `(1,0)` is 4, `(1,1)` is 8. -/

def xrxMask : Nat := 9

def maskObstructed (before after : Nat) : Bool :=
  before &&& xrxMask == 0 && after &&& xrxMask != 0

/-- D3 on one legal mask: a new diagonal bit is the obstructed attempt; `(1,0)` is not. -/
theorem answers_obstructed_mask :
    maskObstructed 2 (2 ||| 1) = true ∧
    maskObstructed 2 (2 ||| 8) = true ∧
    maskObstructed 2 (2 ||| 4) = false := by
  decide

/-! Step headline, one writing. Two kinds, and neither outcome is a drop or a merge of the names. -/

structure Rec where
  terms : List Nat
  asserts : List (Nat × Nat)
deriving DecidableEq

def addTerm (s : Rec) (t : Nat) : Rec :=
  { terms := t :: s.terms, asserts := s.asserts }

def addAssert (s : Rec) (x y : Nat) : Rec :=
  { terms := s.terms, asserts := (x, y) :: s.asserts }

inductive KindStep : Rec → Rec → Prop
  | addTerm (s : Rec) (t : Nat) : KindStep s (addTerm s t)
  | addAssert (s : Rec) (x y : Nat) : KindStep s (addAssert s x y)

def g0 : Rec := { terms := [0, 1], asserts := [(0, 1)] }

def gDrop : Rec := { terms := [0], asserts := [(0, 1)] }

def gIdent : Rec := { terms := [0], asserts := [(0, 0)] }

theorem step_two_kinds :
    KindStep g0 (addTerm g0 2) ∧
    KindStep g0 (addAssert g0 1 0) ∧
    (addTerm g0 2).terms.length = g0.terms.length + 1 ∧
    addTerm g0 2 ≠ gDrop ∧
    addAssert g0 1 0 ≠ gDrop ∧
    addTerm g0 2 ≠ gIdent ∧
    addAssert g0 1 0 ≠ gIdent := by
  refine ⟨KindStep.addTerm g0 2, KindStep.addAssert g0 1 0, rfl, ?_, ?_, ?_, ?_⟩
  all_goals decide

/-! Swap of marks 0 and 1, the anchor count on `g0`, and the term count after one added mark. -/

def swap01 (n : Nat) : Nat :=
  if n = 0 then 1 else if n = 1 then 0 else n

def permMarks (xs : List Nat) : List Nat :=
  xs.map swap01

theorem permMarks_length (xs : List Nat) : (permMarks xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hmap : permMarks (a :: xs) = swap01 a :: permMarks xs := rfl
    have hlen := congrArg List.length hmap
    rw [hlen]
    exact congrArg Nat.succ ih

def permPair (p : Nat × Nat) : Nat × Nat := (swap01 p.1, swap01 p.2)

def permRec (s : Rec) : Rec :=
  { terms := permMarks s.terms, asserts := s.asserts.map permPair }

theorem perm_g0 :
    (permRec g0).terms = [1, 0] ∧
      (permRec g0).asserts = [(1, 0)] ∧
        (permRec g0).terms.length + (permRec g0).asserts.length =
          g0.terms.length + g0.asserts.length :=
  ⟨rfl, rfl, rfl⟩

/-- Two terms and one assert. -/
def anchorSize : Nat := 3

/-- Anchor marks missing from a record: term `0`, term `1`, and assert `(0, 1)`. -/
def destroyed (s : Rec) : Nat :=
  (if List.elem 0 s.terms then 0 else 1) +
    (if List.elem 1 s.terms then 0 else 1) +
      (if s.asserts.any (fun p => decide (p.1 = 0 ∧ p.2 = 1)) then 0 else 1)

/-- Task: reach `addTerm g0 2` from `g0`.
Comparison class: that one `KindStep`.
Cost measure: the change count, equal to the term count plus the assert count,
minus the same sum on `g0`. -/
theorem fewest_changes_add_term :
    g0.terms.length + g0.asserts.length = anchorSize ∧
      (addTerm g0 2).terms.length + (addTerm g0 2).asserts.length -
          (g0.terms.length + g0.asserts.length) = 1 :=
  ⟨rfl, rfl⟩

theorem destroyed_zero_on_result :
    destroyed g0 = 0 ∧ destroyed (addTerm g0 2) = 0 :=
  ⟨rfl, rfl⟩

/-- Term count of a record. -/
def classes (s : Rec) : Nat := s.terms.length

theorem split_mono_add_term : g0.terms.length ≤ (addTerm g0 2).terms.length :=
  Nat.le_succ (classes g0)

end WitnessedDifference.H3DischargeThird
