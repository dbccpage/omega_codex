/-!
# Third seed: up to the writing

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/third/paper.md`, `lean4/Third/Step.lean`, `lean4/Third/Contain.lean`,
`lean4/Third/Answers.lean`.

Task: a later writing reaches an earlier one only when the earlier marks sit inside it.
Comparison class: lists of marks. A step appends on the left.
Cost measure: the number of appended marks. One appended mark has length one more than the writing.
Core Lean only. Mathlib stays out. Each proof is closed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountThird

def Sub (s t : List Nat) : Prop := ∀ a, a ∈ s → a ∈ t

theorem up_to_writing (w extra : List Nat) : Sub w (extra ++ w) := by
  intro a ha
  exact List.mem_append_right extra ha

theorem missing_mark_blocks (w : List Nat) (a : Nat) (ha : a ∉ w) : ¬ Sub (a :: w) w := by
  intro h
  have hm : a ∈ a :: w := by simp
  exact ha (h a hm)

theorem one_addition (w : List Nat) (a : Nat) : (a :: w).length = w.length + 1 := rfl

/-- Containment is the reach condition, and one added mark is the length gap. -/
theorem up_to_writing_cost (w : List Nat) (a : Nat) (ha : a ∉ w) :
    Sub w (a :: w) ∧ ¬ Sub (a :: w) w ∧ (a :: w).length = w.length + 1 := by
  refine ⟨?_, missing_mark_blocks w a ha, rfl⟩
  intro b hb
  exact List.mem_cons_of_mem a hb

end WitnessedDifference.H3AccountThird
