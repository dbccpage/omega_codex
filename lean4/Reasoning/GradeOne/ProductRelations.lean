import Std

namespace Reasoning.GradeOne.ProductRelations

def rows (m : Nat) := (List.range 4).filter m.testBit
def xy (i : Nat) := (i/2,i%2)
def join (a b : List Nat) :=
  a.flatMap fun l => b.filterMap fun r =>
    if l/2=r/2 then some (l/2,l%2,r%2) else none

def least (xs : List Nat) := xs.foldl (fun best i =>
  match best with
  | none => some i
  | some j => if 2*(i%2)+i/2 < 2*(j%2)+j/2 then some i else best) none

def single (a : Nat) : Bool :=
  let xs := rows a
  let byCoordinates := ([0,1] : List Nat).flatMap fun x => [0,1].filterMap fun y =>
    if a.testBit (2*x+y) then some (x,y) else none
  let direct := xs.map xy
  (direct.filter (·.1 == 1)) == (byCoordinates.filter (·.1 == 1)) &&
  (direct.map Prod.fst).eraseDups == ([0,1].filter fun x =>
    a.testBit (2*x) || a.testBit (2*x+1)) &&
  xs.length == byCoordinates.length && (xs.map fun i => i%2).sum ==
    (byCoordinates.map Prod.snd).sum &&
  ((least xs).map xy) == ([0,2,1,3].find? a.testBit).map xy

def pairs (a b : Nat) : Bool :=
  let xs := rows a
  let ys := rows b
  let triples := (List.range 8).map fun i => (i/4,(i/2)%2,i%2)
  let got := join xs ys
  (List.range 4).all (fun i => (xs.contains i || ys.contains i) == (rows (a ||| b)).contains i) &&
    triples.all (fun (x,l,r) => got.contains (x,l,r) ==
      (a.testBit (2*x+l) && b.testBit (2*x+r))) &&
    got.all fun t => triples.contains t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
-- OWE-4246
theorem relation_oracle :
    (List.range 16).all single = true ∧
    (List.range 16).all (fun a => (List.range 16).all (pairs a)) = true := by decide

/-- Attempt counts start at one. Every pair of distinct input indices is a distinct output. -/
def joinAttempt (width left right : Nat) := left*width+right+1

-- OWE-4247
theorem resource_cutoffs :
    (∀ i : Fin (65*65), joinAttempt 65 (i.val/65) (i.val%65) = i.val+1) ∧
    joinAttempt 65 63 0 = 4096 ∧ joinAttempt 65 63 1 = 4097 ∧
    4097 ≤ 65*65 ∧ 4*4096=16384 ∧ 16384<5*4096 := by
  constructor
  · intro i
    simp [joinAttempt, Nat.div_add_mod, Nat.mul_comm]
  · decide

end Reasoning.GradeOne.ProductRelations
