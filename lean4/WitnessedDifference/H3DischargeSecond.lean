/-!
# Second discharge: one carrying edge and one swap

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `lean4/Second/Cost.lean`, `lean4/Second/Rename.lean`,
`code/second/reach.py`, `code/second/cost.py`.

Live and not restated here: `WitnessedDifference.H3AccountSecond`
(`carrying_converse`, `two_renames_return`) and the bound-3 pair search
`checks_g10::h3_close_base_second::second_carrying_pair_search_matches_pin`.
The carrying edge is the same arb edge `(0, 1)`. The swap is the function on
`Nat` that exchanges `0` and `1` and fixes every other numeral.
Core Lean only.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeSecond

structure Edge where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

/-- Exchange 0 and 1. Every other numeral stays. -/
def swap01 (x : Nat) : Nat :=
  if x = 0 then 1 else if x = 1 then 0 else x

def image (f : Nat → Nat) (e : Edge) : Edge := ⟨f e.x, f e.y⟩

/-- The arb edge already used by `H3AccountSecond`. -/
def arb : Edge := ⟨0, 1⟩

theorem one_rename_does_not_return : image swap01 arb ≠ arb := by
  decide

theorem two_renames_return : image swap01 (image swap01 arb) = arb := rfl

/-- Converse on this edge: one swap is not a return, and the same swap again is. -/
theorem carrying_converse :
    image swap01 arb ≠ arb ∧ image swap01 (image swap01 arb) = arb :=
  ⟨one_rename_does_not_return, two_renames_return⟩

structure Mini where
  terms : List Nat
  asserts : List (Nat × Nat)
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def size (s : Mini) : Nat := s.terms.length + s.asserts.length

def rename01 (s : Mini) : Mini where
  terms := s.terms.map swap01
  asserts := s.asserts.map fun p => (swap01 p.1, swap01 p.2)
  a := swap01 s.a
  b := swap01 s.b

/-- Names 0 and 1, terms 0 and 1, the arb assertion. Size 3. -/
def concrete : Mini where
  terms := [0, 1]
  asserts := [(0, 1)]
  a := 0
  b := 1

/-- One step: assert the reverse pair of the two names. -/
def step (s : Mini) : Mini :=
  { s with asserts := (s.b, s.a) :: s.asserts }

/-- The swap leaves the size of this state unchanged. -/
theorem size_unchanged_under_swap : size (rename01 concrete) = size concrete := rfl

/-- The image of this step under the swap is the step of the swapped state. -/
theorem step_image_is_swapped_step :
    rename01 (step concrete) = step (rename01 concrete) := rfl

/-- Lower bound on this one state.
Task: add the reverse assertion on the concrete state with names 0 and 1.
Comparison class: that one step, not every second-seed sequence.
Cost measure: the change count, here 1, beside the size difference.
-/
theorem concrete_size_gap : size (step concrete) = 1 + size concrete := rfl

end WitnessedDifference.H3DischargeSecond
