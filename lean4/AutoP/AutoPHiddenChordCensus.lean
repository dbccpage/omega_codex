import WitnessedDifference.PricedHiddenChordSquare

/- S1 finite executable adapter. No new theorem or compiler-correctness claim.
   Edge order: 01, 13, 32, 20, 03. Lowest bit is edge 01. -/
open WitnessedDifference.EditableChordSquare WitnessedDifference.HiddenChordSquare
open WitnessedDifference.PricedHiddenChordSquare OmegaCodex.PricedObservation

private def edgeBits (n : Nat) : EdgeBits :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4⟩

private def outerBits (n : Nat) : OuterBits :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3⟩

def main : IO Unit := do
  for word in [0:32] do
    for mask in [0:32] do
      let mut edits := 0
      for edit in [0:32] do
        if isMinimumEdit (edgeBits mask) (edgeBits word) (edgeBits edit) then
          edits := edits + 2 ^ edit
      IO.println s!"C {word} {mask} {edits}"
  for outer in [0:16] do
    for instrument in [0:3] do
      for chord in [0:2] do
        let value := read (outerBits outer) ⟨instrument % 3, Nat.mod_lt _ (by decide)⟩
          ⟨chord % 2, Nat.mod_lt _ (by decide)⟩
        IO.println s!"R {outer} {instrument} {chord} {if value then 1 else 0}"
  let outer : OuterBits := ⟨true, false, false, false⟩
  for chord in [0:4] do
    for left in [0:4] do
      for right in [0:4] do
        let price (i : Fin 3) := if i = 0 then chord else if i = 1 then left else right
        match adaptiveOpt (instanceFor outer price) with
        | .fin cost => IO.println s!"P {chord} {left} {right} {cost}"
        | .inf => throw (IO.userError "unexpected infinite observation optimum")
