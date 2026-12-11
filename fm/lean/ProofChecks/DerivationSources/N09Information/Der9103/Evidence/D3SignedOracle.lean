import Init.Data.Rat
import Aleph.«1.1.0.0.102.LggrIFullResidual»
-- Independent exact rational pointwise expansion over every verdict and weight triple.
def values : List Rat := [-3/2,-1,0,1,3/2]
def active (mask i : Nat) : Bool := (mask / 2^i) % 2 == 1
def main : IO Unit := do
  for g in List.range 5 do
    for r in List.range 5 do
      for l in List.range 5 do
        for mask in List.range 8 do
          let eg := active mask 0
          let ep := active mask 1 && active mask 2
          let wg := values[g]!
          let wp := values[r]! * values[l]!
          let de : Rat := (if eg then 1 else 0) - (if ep then 1 else 0)
          let dw := wg - wp
          let global := if eg then wg else 0
          let localTotal := if ep then wp else 0
          let re := de*wp
          let rw := if ep then dw else 0
          let rc := de*dw
          let ng := if ep && !eg then 1 else 0
          let pg := if !ep && eg then 1 else 0
          let nw := if dw < 0 then 1 else 0
          let pw := if dw > 0 then 1 else 0
          IO.println s!"S {g} {r} {l} {mask} {global.num}/{global.den} {localTotal.num}/{localTotal.den} {re.num}/{re.den} {rw.num}/{rw.den} {rc.num}/{rc.den} {ng} {pg} {nw} {pw}"
