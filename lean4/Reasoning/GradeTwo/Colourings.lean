import Std

namespace Reasoning.GradeTwo.Colourings

def bit (word i : Nat) : Nat := (word / 2^i) % 2

def avoids (n word : Nat) : Bool :=
  (List.range n).all fun i => (List.range n).all fun d =>
    d == 0 || i+2*d >= n || bit word i != bit word (i+d) || bit word i != bit word (i+2*d)

-- OWE-6365
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem threshold :
    avoids 8 204 = true ∧ ((List.range 256).filter (avoids 8)).length = 6 ∧
    ∀ w : Fin 512, avoids 9 w.val = false := by decide +kernel

-- OWE-4691
def cabello : List (List Int) := [
  [1, 1, 1, 1], [1, 1, 1, -1], [1, 1, 0, 0],
  [1, 1, -1, -1], [1, 0, 1, 0], [1, 0, 0, 1],
  [1, 0, 0, -1], [1, 0, -1, 0], [1, -1, 1, 1],
  [1, -1, 0, 0], [1, -1, -1, 1], [1, -1, -1, -1],
  [0, 1, 0, 1], [0, 1, 0, 0], [0, 1, -1, 0],
  [0, 0, 1, 0], [0, 0, 1, -1], [0, 0, 0, 1]]

def dot (a b : List Int) : Int := (a.zipWith (· * ·) b).sum
def frameLists {α : Type} (orth : α → α → Bool) : Nat → Nat → List α → List (List α)
  | _, 0, _ => [[]]
  | 0, _+1, _ => []
  | _+1, _+1, [] => []
  | fuel+1, k+1, x :: xs =>
    (frameLists orth fuel k (xs.filter (orth x))).map (x :: ·) ++ frameLists orth fuel (k+1) xs

def frames {α : Type} (orth : α → α → Bool) (k : Nat) (xs : List α) :=
  frameLists orth xs.length k xs

def zOrth (a b : List Int) := dot a b == 0

theorem cabello_census :
    cabello.length = 18 ∧ (frames zOrth 2 cabello).length = 63 ∧
    (frames zOrth 4 cabello).length = 9 ∧
    cabello.all (fun r => ((frames zOrth 4 cabello).filter (fun f => f.contains r)).length == 2) = true := by decide +kernel

-- Encode 1, -1, √2, -√2 by 1, -1, 2, -2. Products lie in Z[√2].
def peres : List (List Int) :=
  [[1,0,0],[0,1,0],[0,0,1]] ++
  [1,-1].flatMap (fun a => [[a,1,0],[a,0,1],[0,a,1]]) ++
  [2,-2].flatMap (fun a => [[0,1,a],[0,a,1],[1,0,a],[a,0,1],[1,a,0],[a,1,0]]) ++
  [1,-1].flatMap (fun a => [1,-1].flatMap (fun b => [[a,b,2],[a,2,b],[2,a,b]]))

def peresOrth (a b : List Int) : Bool :=
  let pairs := a.zip b
  let rational := (pairs.map (fun (x,y) => if x.natAbs == 2 && y.natAbs == 2 then (x*y)/2
    else if x.natAbs == 2 || y.natAbs == 2 then 0 else x*y)).sum
  let radical := (pairs.map (fun (x,y) => if (x.natAbs == 2) != (y.natAbs == 2) then (x*y)/2 else 0)).sum
  rational == 0 && radical == 0

theorem peres_census :
    peres.length = 33 ∧ (frames peresOrth 2 peres).length = 72 ∧
    (frames peresOrth 3 peres).length = 16 := by decide +kernel

-- Enumerate the canonical E8 half-rays (first sign positive, even number of minus signs).
def halfRays : List (List Int) := ((List.range 128).map fun w =>
  (1 : Int) :: ((List.range 7).map fun i => if bit w i == 0 then (1 : Int) else -1)).filter
  (fun v => v.prod == 1)
def firstHalf : List Int := [1,1,1,1,1,1,1,1]
def secondHalf : List Int := [1,1,1,1,-1,-1,-1,-1]
def halfPairNeighbours := (halfRays.filter (zOrth firstHalf)).filter (zOrth secondHalf)
def pairedRoots : List (List Int) := [[1,1,0,0,0,0,0,0],[0,0,1,1,0,0,0,0],
  [0,0,0,0,1,1,0,0],[0,0,0,0,0,0,1,1]]
def oppositeParityRoots := [1,-1,0,0,0,0,0,0] :: pairedRoots.tail
def commonHalf (roots : List (List Int)) := halfRays.filter fun v => roots.all (zOrth v)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem e8_completions :
    halfRays.length = 64 ∧ (halfRays.filter (zOrth firstHalf)).length = 35 ∧
    halfPairNeighbours.length = 18 ∧ (frames zOrth 6 halfPairNeighbours).length = 6 ∧
    (commonHalf pairedRoots).length = 8 ∧ (frames zOrth 4 (commonHalf pairedRoots)).length = 2 ∧
    commonHalf oppositeParityRoots = [] := by decide +kernel

theorem e8_incidence_totals :
    let matchings := 7*5*3
    let mixed := matchings*(2^3)*2
    let uniform := 64*35*6/(8*7)
    2*28+64 = 120 ∧ matchings+mixed+uniform = 2025 ∧
    8*matchings+4*mixed = 56*135 ∧ 4*mixed+8*uniform = 64*135 := by decide

end Reasoning.GradeTwo.Colourings
