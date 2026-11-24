import Init.Data.Rat
import WitnessedDifference.LggrIKernelComposition

open WitnessedDifference.PathSum WitnessedDifference.LggrIKernelComposition
-- Independent explicit global records: boundary, right-index, left-index.
-- Their order is different from the Rust records and the generated product.
def globalRows : List (Nat × Nat × Nat) :=
  [(0,0,0),(1,0,0),(0,1,1),(0,0,1),(1,1,0),(0,1,0)]
def leftIndex (b l : Nat) : Nat := if b == 0 then l else 4
def rightIndex (b r : Nat) : Nat := if b == 0 then r+2 else r+5
def active (mask i : Nat) : Bool := (mask / 2^i) % 2 == 1
def wsZ : List Int := [2,3,5,7,1,3,0]
def wsQ : List Rat := [(2:Rat)/3,3/2,5/2,7/3,1/5,3/4,0]
def contributionZ (mask : Nat) (p : Nat × Nat × Nat) : Int :=
  let (b,r,l) := p
  if active mask (rightIndex b r) && active mask (leftIndex b l)
    then wsZ[rightIndex b r]! * wsZ[leftIndex b l]! else 0

def localZ (mask : Nat) (indices : List Nat) : Int :=
  sum intAmps indices fun i => if active mask i then wsZ[i]! else 0

def factoredZ (mask : Nat) : Int :=
  localZ mask [2,3] * localZ mask [0,1] + localZ mask [5,6] * localZ mask [4]
def contributionQ (mask : Nat) (p : Nat × Nat × Nat) : Rat :=
  let (b,r,l) := p
  if active mask (rightIndex b r) && active mask (leftIndex b l)
    then wsQ[rightIndex b r]! * wsQ[leftIndex b l]! else 0

def localQ (mask : Nat) (indices : List Nat) : Rat :=
  (indices.map fun i => if active mask i then wsQ[i]! else 0).foldr (· + ·) 0

def factoredQ (mask : Nat) : Rat :=
  localQ mask [2,3] * localQ mask [0,1] + localQ mask [5,6] * localQ mask [4]

def main : IO Unit := do
  for mask in List.range 128 do
    let g := sum intAmps globalRows (contributionZ mask)
    let f := factoredZ mask
    IO.println s!"Z {mask} {globalRows.length} {g}/1 {f}/1"
  for mask in List.range 128 do
    let g := (globalRows.map (contributionQ mask)).foldr (· + ·) 0
    let f := factoredQ mask
    IO.println s!"Q {mask} {globalRows.length} {g.num}/{g.den} {f.num}/{f.den}"
