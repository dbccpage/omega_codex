import Init.Data.Rat
import WitnessedDifference.LggrIEvaluatorResidual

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
def counts (lm gm : Nat) : Nat × Nat × Nat :=
  globalRows.foldl (fun (n,p,z) row =>
    let l := rpass lm row && lpass lm row
    let g := gpass gm row
    (n + if l && !g then 1 else 0,
     p + if !l && g then 1 else 0,
     z + if l != g && wz row == 0 then 1 else 0)) (0,0,0)

def main : IO Unit := do
  for lm in List.range 128 do
    for gm in List.range 64 do
      let g := sum intAmps globalRows (fun p => if gpass gm p then wz p else 0)
      let l := factoredZ lm
      let r := sum intAmps globalRows (fun p => defect (gpass gm p) (rpass lm p) (lpass lm p) * wz p)
      let (ng,pg,z) := counts lm gm
      IO.println s!"Z {lm} {gm} {globalRows.length} {g}/1 {l}/1 {r}/1 {ng} {pg} {z}"
  for lm in List.range 128 do
    for gm in List.range 64 do
      let g := (globalRows.map fun p => if gpass gm p then wq p else 0).foldr (· + ·) 0
      let l := factoredQ lm
      let r := (globalRows.map fun p =>
        (((if gpass gm p then 1 else 0 : Rat) - (if rpass lm p && lpass lm p then 1 else 0 : Rat))) * wq p).foldr (· + ·) 0
      let (ng,pg,z) := counts lm gm
      IO.println s!"Q {lm} {gm} {globalRows.length} {g.num}/{g.den} {l.num}/{l.den} {r.num}/{r.den} {ng} {pg} {z}"
