/-!
# Slice 3 index arithmetic

The 2,775-row seed index has no geometry. ε* is undefined. This development
does not claim that a quartet set is empty.

Checked here: `2373 + 402 = 2775`, and the four minimum-transition ids sit in
`0..2774`. Not checked here, and not claimed: centers, radii, boundary-cap
handoffs, a 6-edge route list, or a `+240 ε*` tube. Emptiness of a quartet set
on `U(6)^4` stays a hypothesis.

This file does not mint MUB(6)=3.
This file does not certify a +240ε* almost-unitarity tube.
This file does not contain a 6-edge cover of U(6)^4.
A nonempty ResidualBound summary is not a proof.
-/

namespace MUB.QuartetCover

/-- 2373 whole-ball rows plus 402 tree rows are 2775 index rows.
This is arithmetic on the ledger split. It is not a cover. -/
theorem whole_ball_plus_tree_rows :
    (2373 : Nat) + 402 = 2775 := by
  decide

/-- The four minimum-transition ids are strictly increasing and the largest is at most 2774. -/
theorem minimum_transition_ids_in_range :
    (1035 : Nat) < 1217 ∧ 1217 < 1622 ∧ 1622 < 2705 ∧ 2705 ≤ 2774 := by
  decide

#print axioms whole_ball_plus_tree_rows
#print axioms minimum_transition_ids_in_range

end MUB.QuartetCover
