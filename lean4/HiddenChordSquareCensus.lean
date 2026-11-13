import WitnessedDifference.HiddenChordSquare

open WitnessedDifference.EditableChordSquare WitnessedDifference.HiddenChordSquare

private def edgeBits (n : Nat) : EdgeBits :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4⟩

private def outerBits (n : Nat) : OuterBits :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3⟩

def main : IO Unit := do
  for visible in [0:16] do
    for mask in [0:32] do
      for chord in [0:2] do
        let w := complete (outerBits visible) (chord == 1)
        let mut edits := 0
        for edit in [0:32] do
          if isMinimumEdit (edgeBits mask) w (edgeBits edit) then
            edits := edits + 2 ^ edit
        IO.println s!"{visible} {mask} {chord} {edits}"
