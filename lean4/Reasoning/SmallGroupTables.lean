/-! Exact group and surface fixtures. -/
namespace Reasoning.SmallGroupTables

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def word (a b : Nat) := 6*(a%6) + b%6
def subgroup (v : Nat) := (List.range 6).foldl (fun mask k =>
  mask ||| (1 <<< word (k*(v/6)) (k*(v%6)))) 0
def primitive (v : Nat) := (List.range 5).all fun n =>
  word ((n+1)*(v/6)) ((n+1)*(v%6)) != 0
def generators := (List.range 36).filter fun v => primitive v && v < word (5*(v/6)) (5*(v%6))
def candidates := generators.map subgroup
def disjointFamilies : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs =>
    let rest := disjointFamilies xs
    rest ++ (rest.filter (fun ys => ys.all fun y => x &&& y == 1)).map (x::·)

def families (k : Nat) (xs : List Nat) :=
  (disjointFamilies xs).filter fun ys => ys.length == k

def isotropic (v : Nat) := (List.range 6).all fun i => (List.range 6).all fun j =>
  let a := v/6
  let b := v%6
  (i*a*(j*b))%6 == (j*a*(i*b))%6

theorem six_classes :
    generators.length = 12 ∧ generators.all isotropic = true ∧
    (families 3 candidates).length = 24 ∧ (families 4 candidates).length = 0 := by decide +kernel

/-- The sign bit is 4. Basis indices 1,2,3 denote i,j,k. -/
def qm (a b : Nat) :=
  let x := a%4
  let y := b%4
  let neg := x != 0 && y != 0 && (x == y || (x,y) == (2,1) || (x,y) == (3,2) || (x,y) == (1,3))
  ((a/4 ^^^ b/4 ^^^ (if neg then 1 else 0))*4) + (x ^^^ y)
def inv (x : Nat) := if x%4 == 0 then x else x ^^^ 4
def comm (x y : Nat) := qm (qm (qm x y) (inv x)) (inv y)
def histogram := (List.range 8).map fun k =>
  ((List.range 8).flatMap fun x => (List.range 8).map fun y => comm x y).count k

theorem quaternion_counts :
    histogram = [40,0,0,0,24,0,0,0] ∧ 40 = 8*5 ∧
    ((List.range 8).map (fun k => histogram.getD k 0 * histogram.getD (inv k) 0)).sum = 2176 ∧
    4*2176 = 8^3*(4*4+1) := by decide

/-- Repeat a quarter rotation on its two-dimensional normal block. -/
def quarter (p : Int × Int) := (-p.2,p.1)
def turn (p : Int × Int) : Nat → Int × Int
  | 0 => p
  | k+1 => quarter (turn p k)

theorem eight_sectors (x y : Int) : turn (x,y) 8 = (x,y) := by simp [turn,quarter]

/-- Positive rational lower bound 3 for π is sufficient for the strict
upper bound on the unwrapped deficit. Units here are two sector angles. -/
theorem deficit_bound (num den : Int) (hpi : 3*den < num) :
    4*num-8*num = (-4)*num ∧ -(4*num) < -(4*(3*den)) := by
  constructor
  · rw [← Int.sub_mul]
    rfl
  · exact Int.neg_lt_neg (Int.mul_lt_mul_of_pos_left hpi (by decide : (0:Int) < 4))

/-- Use both 3×3 tori and both neck strips from the original constructor.
Take unordered edges after construction, including repeated edges. -/
def vertex (sheet r c : Nat) := 9*sheet + 3*(r%3) + c%3
def faces := ((List.range 18).flatMap fun k =>
  let v := vertex (k/9)
  let r := (k%9)/3
  let c := k%3
  [(v r c,v r (c+1),v (r+1) (c+1)),(v r c,v (r+1) (c+1),v (r+1) c)]) ++
  ((List.range 2).flatMap fun c =>
    [(vertex 0 0 c,vertex 0 0 (c+1),vertex 1 0 (c+1)),
     (vertex 0 0 c,vertex 1 0 (c+1),vertex 1 0 c)])
def edge (a b : Nat) := 18*(min a b)+max a b
def edges := faces.flatMap fun (a,b,c) => [edge a b,edge b c,edge c a]
def edgeCount := (List.range (18*18)).countP fun i => edges.contains i

theorem genus_label : edgeCount = 59 ∧ faces.length = 40 ∧
    (18:Int) - edgeCount + faces.length = -1 ∧ (2:Int)-2*2 ≠ -1 := by decide +kernel

end Reasoning.SmallGroupTables
