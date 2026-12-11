import Init.Data.Rat
import Aleph.«1.1.0.0.102.LggrIFullResidual»

open WitnessedDifference.PathSum WitnessedDifference.LggrIEvaluatorResidual
-- Independent explicit rows, in a different order from the Rust records.
def globalRows : List (Nat × Nat × Nat) :=
  [(0,0,0),(1,0,0),(0,1,1),(0,0,1),(1,1,0),(0,1,0)]
def li (b l : Nat) : Nat := if b == 0 then l else 4
def ri (b r : Nat) : Nat := if b == 0 then r+2 else r+5
def gi (b r l : Nat) : Nat := if b == 0 then 2*r+l else r+4
def active (mask i : Nat) : Bool := (mask / 2^i) % 2 == 1
def wsZ : List Int := [2,3,5,7,1,3,0]
def wsQ : List Rat := [(2:Rat)/3,3/2,5/2,7/3,1/5,3/4,0]
def gpass (mask : Nat) (p : Nat × Nat × Nat) := active mask (gi p.1 p.2.1 p.2.2)
def rpass (mask : Nat) (p : Nat × Nat × Nat) := active mask (ri p.1 p.2.1)
def lpass (mask : Nat) (p : Nat × Nat × Nat) := active mask (li p.1 p.2.2)
def wz (p : Nat × Nat × Nat) : Int := wsZ[ri p.1 p.2.1]! * wsZ[li p.1 p.2.2]!
def wq (p : Nat × Nat × Nat) : Rat := wsQ[ri p.1 p.2.1]! * wsQ[li p.1 p.2.2]!
def localZ (mask : Nat) (indices : List Nat) : Int :=
  sum intAmps indices fun i => if active mask i then wsZ[i]! else 0
def localQ (mask : Nat) (indices : List Nat) : Rat :=
  (indices.map fun i => if active mask i then wsQ[i]! else 0).foldr (· + ·) 0
def factoredZ (mask : Nat) : Int := localZ mask [2,3] * localZ mask [0,1] + localZ mask [5,6] * localZ mask [4]
def factoredQ (mask : Nat) : Rat := localQ mask [2,3] * localQ mask [0,1] + localQ mask [5,6] * localQ mask [4]

-- The fixture changes global weights independently of localPass weights.
def actualWeight (mode : Nat) (p : Nat × Nat × Nat) (w : Rat) : Rat :=
  match mode with
  | 0 => w
  | 1 => w + 2
  | 2 => 0
  | _ => if gi p.1 p.2.1 p.2.2 % 2 == 0 then 2*w+1 else 0
structure Totals where
  global : Rat := 0
  evaluator : Rat := 0
  weight : Rat := 0
  cross : Rat := 0
  ng : Nat := 0
  pg : Nat := 0
  nw : Nat := 0
  pw : Nat := 0

def tally (rational : Bool) (mode lm gm : Nat) : Totals :=
  globalRows.foldl (fun acc p =>
    let localPass := rpass lm p && lpass lm p
    let global := gpass gm p
    let w : Rat := if rational then wq p else (wz p : Rat)
    let actual := actualWeight mode p w
    let dw := actual - w
    let de : Rat := (if global then 1 else 0) - (if localPass then 1 else 0)
    { global := acc.global + if global then actual else 0
      evaluator := acc.evaluator + de*w
      weight := acc.weight + if localPass then dw else 0
      cross := acc.cross + de*dw
      ng := acc.ng + if localPass && !global then 1 else 0
      pg := acc.pg + if !localPass && global then 1 else 0
      nw := acc.nw + if dw < 0 then 1 else 0
      pw := acc.pw + if dw > 0 then 1 else 0 }) {}

def main : IO Unit := do
  for rational in [false,true] do
    for mode in List.range 4 do
      for lm in List.range 128 do
        for gm in List.range 64 do
          let a := tally rational mode lm gm
          let l : Rat := if rational then factoredQ lm else (factoredZ lm : Rat)
          let kind := if rational then "Q" else "Z"
          IO.println s!"{kind} {mode} {lm} {gm} {globalRows.length} {a.global.num}/{a.global.den} {l.num}/{l.den} {a.evaluator.num}/{a.evaluator.den} {a.weight.num}/{a.weight.den} {a.cross.num}/{a.cross.den} {a.ng} {a.pg} {a.nw} {a.pw}"
