namespace Reasoning.GradeOne.Remaining.LabelledGraphs

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

-- Triangular packing of labelled, loop-free edges.
def edgeBit (i j : Nat) := max i j * (max i j - 1) / 2 + min i j
def adjacent (mask i j : Nat) := i != j && mask.testBit (edgeBit i j)
def pairMask (n : Nat) (p : Nat → Nat → Bool) : Nat :=
  (List.range n).foldl (fun bits j =>
    (List.range j).foldl (fun r i => if p i j then r ||| (1 <<< edgeBit i j) else r) bits) 0

-- OWE-4848
def bipartiteCount (n : Nat) :=
  let cuts := (List.range (2^n)).map fun side => pairMask n fun i j => side.testBit i != side.testBit j
  (List.range (2^(n*(n-1)/2))).countP fun g => cuts.any fun cut => g &&& cut == g

theorem labelled_counts : ([1,2,3,4,5].map bipartiteCount) = [1,2,7,41,376] := by decide

def toggle (n g v : Nat) := g ^^^ pairMask n (fun i j => adjacent g i v && adjacent g j v)

-- OWE-6346: functional form on arbitrary labelled loop-free simple graphs.
def complementAt {V : Type} [DecidableEq V] (g : V → V → Bool) (v i j : V) : Bool :=
  g i j ^^ (i != j && i != v && j != v && g i v && g j v)

theorem local_twice {V : Type} [DecidableEq V] (g : V → V → Bool) (v : V) :
    complementAt (complementAt g v) v = g := by
  funext i j
  simp [complementAt]

-- A spanning discovery list proves reachability. Closure under every generator proves exhaustiveness.
def checkOrbit (n start : Nat) (steps : List (Nat × Nat)) : Option (List Nat) := Id.run do
  let mut seen := [start]
  for (parent,v) in steps do
    if !seen.contains parent || v ≥ n then return none
    let next := toggle n parent v
    if seen.contains next then return none
    seen := next::seen
  if seen.all (fun g => (List.range n).all fun v => seen.contains (toggle n g v)) then return some seen
  return none

-- OWE-6344
private def cycleTree : List (Nat × Nat) := [
  (613,0), (613,1), (613,2), (613,3), (613,4), (741,1), (741,2), (741,3),
  (741,4), (615,0), (615,2), (615,3), (615,4), (629,1), (629,3), (629,4),
  (869,2), (869,4), (621,0), (621,3), (935,0), (935,2), (935,3), (935,4),
  (757,1), (757,3), (757,4), (997,2), (997,4), (764,0), (764,1), (764,3),
  (995,2), (995,3), (995,4), (638,0), (638,1), (638,3), (638,4), (871,2),
  (871,4), (623,0), (623,3), (607,0), (607,3), (607,4), (1009,1), (1009,2),
  (1009,4), (637,0), (637,3), (501,1), (501,4), (847,0), (847,2), (847,3),
  (253,1), (253,3), (815,0), (815,2), (931,3), (382,3), (382,4), (679,2),
  (679,4), (915,2), (915,3), (415,3), (415,4), (881,1), (881,2), (881,4),
  (748,0), (748,1), (748,3), (373,1), (373,4), (986,1), (986,2), (476,2),
  (476,3), (827,1), (827,2), (427,3), (427,4), (739,2), (739,4), (988,2),
  (988,3), (606,4), (953,0), (953,4), (630,0), (630,3), (446,4), (845,2),
  (845,3), (813,0), (813,2), (491,3), (491,4), (670,4), (599,3), (974,0),
  (974,1), (237,3), (671,0), (671,4), (498,0), (251,1), (251,2), (919,2),
  (919,3), (502,0), (502,1), (377,0), (377,4), (380,0), (702,4), (979,3),
  (414,4), (351,4), (819,0), (371,0), (425,4), (747,4), (860,3), (909,1),
  (489,4), (683,4), (854,3)]

theorem cycle_orbit : ((checkOrbit 5 613 cycleTree).map fun xs => (xs.length,xs.contains 410)) = some (132,true) := by decide

theorem cycle_replay : ([2,4,3,1,0].foldl (toggle 5) 613) = 410 := by decide

-- OWE-6345
private def pathTree : List (Nat × Nat) := [
  (37,1), (37,2), (39,0), (39,2), (53,1), (53,3), (35,2), (62,0),
  (62,3), (43,3)]

theorem path_orbit : ((checkOrbit 4 37 pathTree).map fun xs => (xs.length,xs.contains 22)) = some (11,false) := by decide

private def cut (g : Nat) := [adjacent g 0 2, adjacent g 0 3, adjacent g 1 2, adjacent g 1 3]

theorem path_cut : cut 37 = [false,false,true,false] ∧ cut 22 = [true,false,true,true] := by decide

end Reasoning.GradeOne.Remaining.LabelledGraphs
