import WitnessedDifference.PricedHiddenChordSquare

open WitnessedDifference.HiddenChordSquare WitnessedDifference.PricedHiddenChordSquare
open OmegaCodex.PricedObservation

def main : IO Unit := do
  let outer : OuterBits := ⟨true, false, false, false⟩
  for chord in [1:4] do
    for face₁ in [1:4] do
      for face₂ in [1:4] do
        let price (i : Fin 3) := if i = 0 then chord else if i = 1 then face₁ else face₂
        match adaptiveOpt (instanceFor outer price) with
        | .fin cost => IO.println s!"{chord} {face₁} {face₂} {cost}"
        | .inf => throw (IO.userError "the three-read instance has no finite optimum")
