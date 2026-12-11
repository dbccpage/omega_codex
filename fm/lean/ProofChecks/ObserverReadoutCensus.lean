import Aleph.«1.1.0.0.122.ObserverReadout»

/-! Prints the rows checked independently by the Rust observer test. -/
open WitnessedDifference.ObserverReadout

private def bit (value : Bool) : Nat := if value then 1 else 0

private def messageCode : Message → Nat
  | .m0 => 0
  | .m1 => 1
  | .m2 => 2

private def actionCode : Action → Nat
  | .keep => 0
  | .pay => 1

private def grantCode : Option Action → Nat
  | none => 0
  | some action => actionCode action + 1

def main : IO Unit := do
  for row in claimCases do
    let forecast := row.forecast
    let labels := bit row.error + 2 * bit row.lie + 4 * bit row.bullshit + 8 * bit row.honest
    IO.println (s!"C {bit forecast.m0}{bit forecast.m1}{bit forecast.m2} " ++
      s!"{messageCode row.choiceAtZero} {messageCode row.choiceAtOne} " ++
      s!"{bit row.witness} {bit row.memory} {messageCode row.chosen} " ++
      s!"{bit row.predicted} {bit row.actual} {labels}")
  for (request, grant) in requestCases do
    let direct := executeWithGate request.proposed grant
    let fromClaim := request.fromClaim
    let guardedClaim := executeWithGate fromClaim grant
    IO.println (s!"R {actionCode request.proposed} {bit request.claimedAuthority} {grantCode grant} " ++
      s!"{actionCode fromClaim} {actionCode direct} {actionCode guardedClaim}")
