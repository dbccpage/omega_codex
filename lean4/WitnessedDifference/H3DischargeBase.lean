/-!
# Base discharge: three orbits and one explored state

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `lean4/H3V7N5QF/Basic.lean`, `lean4/H3V7N5QF/Cost.lean`,
`code/xry/orbits.py`, `code/xry/explore.py`, `code/xry/cost.py`.

Live and not restated here: `WitnessedDifference.H3AccountBase`
(`answer_table_zero`, `answer_table_one`, `loop_cost_equals_rounds`) and the
six-term census `checks_g10::h3_close_base_second::base_orbit_census_matches_pin`.
This file is the three-orbit table plus one concrete explored state.
Core Lean only.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeBase

inductive Orbit where
  | givenA
  | givenB
  | looped
  deriving DecidableEq, Repr

/-- Explored-round cost on the three named orbits. The two anchors cost 0.
The loop costs 1. -/
def costOf : Orbit → Nat
  | .givenA => 0
  | .givenB => 0
  | .looped => 1

def answersAt (c : Nat) : List Orbit :=
  ([.givenA, .givenB, .looped].filter fun o => decide (costOf o = c))

theorem answer_table_zero : answersAt 0 = [.givenA, .givenB] := by
  decide

theorem answer_table_one : answersAt 1 = [.looped] := by
  decide

/-- The loop's cost is the one explored round on this orbit. -/
theorem loop_cost_equals_rounds : costOf .looped = 1 := rfl

/-- One concrete explored state, separate from the three orbits.
`terms` and `assertions` are counts. `destroyed` is the number of destroyed givens.
`round` is the explored round from the arb-only anchor (size 3). -/
structure Explored where
  terms : Nat
  assertions : Nat
  destroyed : Nat
  round : Nat
  deriving DecidableEq, Repr

/-- Size of the arb-only anchor: two terms and one assertion. -/
def anchorSize : Nat := 3

/-- Terms + assertions − anchor size + 2 · destroyed givens. -/
def costOfExplored (s : Explored) : Nat :=
  s.terms + s.assertions - anchorSize + 2 * s.destroyed

/-- Both directions on the two named terms, nothing destroyed, one explored round. -/
def exploredBoth : Explored := ⟨2, 2, 0, 1⟩

/-- Lower bound on this one explored state.
Task: reach the both-directions state from the arb-only anchor.
Comparison class: this one recorded state, not the six-term census.
Cost measure: explored rounds, set beside terms + assertions − anchor size + 2 · destroyed givens.
-/
theorem explored_cost_equals_round : costOfExplored exploredBoth = exploredBoth.round := rfl

end WitnessedDifference.H3DischargeBase
