import WitnessedDifference.EditableChordSquare

open WitnessedDifference.EditableChordSquare

private def edgeBits (n : Nat) : EdgeBits :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4⟩

def main : IO Unit := do
  for assignment in [0:32] do
    for mask in [0:32] do
      let cost := match minimumCost (edgeBits mask) (edgeBits assignment) with
        | none => "infeasible"
        | some n => toString n
      IO.println s!"{assignment} {mask} {cost}"
