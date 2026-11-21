import Std

namespace Reasoning.GradeOne.FiniteGraphs

abbrev Edge := Nat × Nat

def chosen (edges : List Edge) (mask : Nat) : List Edge :=
  edges.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none

def step (edges : List Edge) (seen : List Nat) :=
  edges.foldl (fun acc (u,v) =>
    if seen.contains u then acc.insert v else if seen.contains v then acc.insert u else acc) seen

def walk (edges : List Edge) (n start : Nat) :=
  Nat.repeat (step edges) n [start]

def spanningTrees (vertices : Nat) (es : List Edge) : Nat :=
  ((List.range (2^es.length)).filter fun mask =>
    let e := chosen es mask
    e.length+1 == vertices && (walk e vertices 0).length == vertices).length

def diamond : List Edge := [(0,1),(0,2),(1,3),(2,3),(1,2)]
def prism : List Edge := [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]

-- OWE-4769
theorem diamond_trees : spanningTrees 4 diamond = 8 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
-- OWE-4796
theorem two_tree_counts : spanningTrees 4 diamond = 8 ∧ spanningTrees 6 prism = 75 := by decide

def parityScore (a b c : Bool) :=
  (a ^^ b).toNat + (b ^^ c).toNat + (c ^^ a).toNat

-- OWE-4828
theorem odd_cycle (a b c : Bool) : parityScore a b c ≤ 2 ∧ parityScore false false true = 2 := by
  cases a <;> cases b <;> cases c <;> decide

def allDistinctPairs (a b c : Bool) := [a ^^ b,b ^^ c,c ^^ a]

-- OWE-4843
theorem odd_exact_one :
    (∀ a b c : Bool, allDistinctPairs a b c ≠ [true,true,true]) ∧
    allDistinctPairs false false true = [false,true,true] ∧
    allDistinctPairs true false false = [true,false,true] ∧
    allDistinctPairs false true false = [true,true,false] := by decide

def fiveIndependent (m : Nat) : Bool :=
  (List.range 5).all fun i => !(m.testBit i && m.testBit ((i+1)%5))

-- OWE-4839
theorem fractional_five_cycle (a b c d e den : Nat)
    (h₁ : a+b≤den) (h₂ : b+c≤den) (h₃ : c+d≤den) (h₄ : d+e≤den) (h₅ : e+a≤den) :
    2*(a+b+c+d+e) ≤ 5*den ∧ (1+1:Nat)=2 ∧ 2*(1+1+1+1+1)=5*2 := by
  refine ⟨?_, rfl, rfl⟩
  omega

-- OWE-4839
theorem five_cycle :
    (((List.range 32).filter fiveIndependent).map (fun m => ((List.range 5).filter m.testBit).length)).max? = some 2 ∧
    ((List.range 32).filter fiveIndependent).contains 5 = true := by decide

def k4 : List Edge := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def boundary (es : List Edge) : Nat :=
  es.foldl (fun mask (a,b) => mask ^^^ (2^a) ^^^ (2^b)) 0

def bettiCheck (mask : Nat) : Bool :=
  let es := chosen k4 mask
  let cycles := ((List.range (2^es.length)).filter fun f => boundary (chosen es f) == 0).length
  let components := ((List.range 4).filter fun v => (walk es 4 v).all (fun u => v ≤ u)).length
  cycles == 2^(es.length+components-4) && 4 ≤ es.length+components

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- OWE-4837
theorem graph_cohomology_census : (List.range 64).all bettiCheck = true := by decide

-- The spanning tree edges are 01, 02 and 13. Fix root potential zero.
def edge3 (w n : Nat) := w / (3^n) % 3
def gaugeKey (w : Nat) :=
  let p1 := edge3 w 0
  let p2 := edge3 w 1
  let p3 := (p1+edge3 w 2)%3
  ((p2+edge3 w 3+3-p3)%3, (p1+edge3 w 4+3-p2)%3)

def gaugeWord (a b c d e : Nat) := a+3*b+9*c+27*d+81*e
def orbitKey (u v tag : Nat) :=
  let x := edge3 tag 0
  let y := edge3 tag 1
  let z := edge3 tag 2
  gaugeWord ((3-x)%3) ((3-y)%3) ((x+3-z)%3) ((u+y+3-z)%3) ((v+x+3-y)%3)

def orbitCheck (u v : Nat) :=
  let representatives := (List.range 27).map (orbitKey u v)
  representatives.Nodup ∧ (List.range 243).all (fun w =>
    representatives.contains w == (gaugeKey w == (u,v))) = true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
-- OWE-4700
theorem diamond_gauge_classes : ∀ u v : Fin 3, orbitCheck u.val v.val := by
  unfold orbitCheck
  decide

structure Measurement where
  src : Nat
  dst : Nat
  value : Int
  weight : Nat

def propagate (tree : List Measurement) (known : List (Nat × Int)) :=
  tree.foldl (fun k e =>
    match k.lookup e.src, k.lookup e.dst with
    | some u, none => (e.dst, u+e.value)::k
    | none, some v => (e.src, v-e.value)::k
    | _, _ => k) known

def forestCosts (n : Nat) (es : List Measurement) := (List.range (2^es.length)).filterMap fun m =>
  let tree := es.zipIdx.filterMap fun (e,i) => if m.testBit i then some e else none
  if tree.length+1 ≠ n then none else
    let pot := Nat.repeat (propagate tree) n [(0,0)]
    if pot.length ≠ n then none else some ((es.map fun e =>
      e.weight * (e.value - ((pot.lookup e.dst).getD 0-(pot.lookup e.src).getD 0)).natAbs).sum)

def unitEdges (es : List Edge) := es.map fun (u,v) => Measurement.mk u v 1 1
def measureScore (n : Nat) (es : List Measurement) :=
  let costs := forestCosts n es
  (costs.min?, costs.length)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
-- OWE-4842
theorem forest_repair :
    measureScore 4 (unitEdges [(0,1),(1,2),(2,0),(1,3),(3,2)]) = (some 4,8) ∧
    measureScore 6 (unitEdges [(0,1),(1,2),(2,0),(2,3),(3,4),(4,2),(4,5),(5,0),(0,4)]) = (some 9,54) ∧
    measureScore 3 [⟨0,1,1,1⟩,⟨1,2,1,1⟩,⟨0,2,3,2⟩] = (some 1,3) := by decide

end Reasoning.GradeOne.FiniteGraphs
