import Std

namespace Reasoning.GradeOne.SmallMatrixFixtures

abbrev M := Int × Int × Int × Int

def mul (a b : M) : M :=
  (a.1*b.1+a.2.1*b.2.2.1, a.1*b.2.1+a.2.1*b.2.2.2,
   a.2.2.1*b.1+a.2.2.2*b.2.2.1, a.2.2.1*b.2.1+a.2.2.2*b.2.2.2)

def massOne (a : M) : Prop := a.1+a.2.2.1 = 1 ∧ a.2.1+a.2.2.2 = 1

-- OWE-4685
theorem signed_inverse :
    let a : M := (2,1,-1,0)
    let b : M := (0,-1,1,2)
    mul a b = (1,0,0,1) ∧ mul b a = (1,0,0,1) ∧ massOne a ∧ massOne b ∧ a.2.2.1 < 0 := by
  exact ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide⟩

def ternary : List Int := [-1,0,1]
def matrices : List M :=
  ternary.flatMap fun a => ternary.flatMap fun b => ternary.flatMap fun c =>
    ternary.map fun d => (a,b,c,d)

def sameSum (m : M) : Bool := m.1 + m.2.1 == m.2.2.1 + m.2.2.2

-- OWE-4686
theorem two_partitions :
    matrices.length = 81 ∧ matrices.Nodup ∧
    matrices.length + (matrices.filter sameSum).length = 100 ∧
    (matrices.filter fun m => !sameSum m).length = 62 ∧
    sameSum (-1,1,0,0) = true ∧ ((-1,1) : Int × Int) ≠ (0,0) := by decide

def freeCells (spectrum : List (List Int)) : Nat :=
  ((List.range 3).flatMap fun i => (List.range 3).filter fun j =>
    spectrum.all fun g => g[i]? == g[j]?).length

-- OWE-4746
theorem diagonal_constraints (a b x : Int) :
    (a*x = x*b ↔ a=b ∨ x=0) ∧
    freeCells [[0,1,2]] = 3 ∧ freeCells [[0,0,1]] = 5 ∧ freeCells [] = 9 := by
  refine ⟨?_,by decide⟩
  rw [Int.mul_comm x b, ← Int.sub_eq_zero, ← Int.sub_mul, Int.mul_eq_zero, Int.sub_eq_zero]

-- OWE-4756
theorem diagonal_blocks : freeCells [[0,1,2]] = 3 ∧ freeCells [[0,0,1]] = 5 := by decide

def boolMul (a b c d : Bool) :=
  ((a && a) || (b && c), (a && b) || (b && d),
   (c && a) || (d && c), (c && b) || (d && d))

-- OWE-4754
theorem swap_has_no_root (a b c d : Bool) :
    boolMul a b c d ≠ (false,true,true,false) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- OWE-4759
theorem inconsistent_left_witness {X Y R : Type} (A : X → Y) (b : Y)
    (y : Y → R) (zero : R) (hy : ∀ x, y (A x) = zero) (hb : y b ≠ zero) :
    ¬ ∃ x, A x = b := by
  rintro ⟨x,rfl⟩
  exact hb (hy x)

-- OWE-4804
theorem transpose_choi_negative :
    let swap : Int → Int → Int → Int → Int × Int × Int × Int := fun a b c d => (a,c,b,d)
    let v : M := (0,1,-1,0)
    let w := swap v.1 v.2.1 v.2.2.1 v.2.2.2
    v.1*w.1+v.2.1*w.2.1+v.2.2.1*w.2.2.1+v.2.2.2*w.2.2.2 < 0 := by decide

-- OWE-4836
theorem rank_without_complex :
    let a : M := (1,0,0,0)
    let b : M := (1,0,0,0)
    a.1 ≠ 0 ∧ a.1*a.2.2.2-a.2.1*a.2.2.1=0 ∧
    b.1 ≠ 0 ∧ b.1*b.2.2.2-b.2.1*b.2.2.1=0 ∧
    (1:Nat)+1=2 ∧ mul b a ≠ (0,0,0,0) := by decide

abbrev Vec3 := Int × Int × Int
def neg3 (v : Vec3) : Vec3 := (-v.1,-v.2.1,-v.2.2)
def add3 (u v : Vec3) : Vec3 := (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
def cross3 (u v : Vec3) : Vec3 :=
  (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def badBracket (u v : Vec3) : Vec3 := (u.1*v.2.1-u.2.1*v.1,u.1*v.2.2-u.2.2*v.1,0)
def jacobi (op : Vec3 → Vec3 → Vec3) (u v w : Vec3) :=
  add3 (op u (op v w)) (add3 (op v (op w u)) (op w (op u v)))
def basis3 : List Vec3 := [(1,0,0),(0,1,0),(0,0,1)]
def validTable (op : Vec3 → Vec3 → Vec3) :=
  basis3.all fun u => basis3.all fun v =>
    op u v == neg3 (op v u) && basis3.all fun w => jacobi op u v w == (0,0,0)

-- OWE-4742
theorem structure_constants : validTable cross3 = true ∧ validTable badBracket = false ∧
    jacobi badBracket (1,0,0) (0,1,0) (0,0,1) ≠ (0,0,0) := by decide

/-- Columns of the right transform and rows of the left transform. The first
pivot is a unit on this grid. The remaining two entries have magnitude ≤ 2,
so the smaller nonzero magnitude divides the larger. -/
abbrev V3 := Int × Int × Int
abbrev V2 := Int × Int
def scale3 (n : Int) (v : V3) : V3 := (n*v.1,n*v.2.1,n*v.2.2)
def minus3 (v w : V3) : V3 := (v.1-w.1,v.2.1-w.2.1,v.2.2-w.2.2)
def dot3 (v w : V3) := v.1*w.1+v.2.1*w.2.1+v.2.2*w.2.2
def unit0 : V3 := (1,0,0)
def unit1 : V3 := (0,1,0)
def unit2 : V3 := (0,0,1)
def permCols (r : V3) : V3 × V3 × V3 :=
  if r.1 ≠ 0 then (unit0,unit1,unit2) else if r.2.1 ≠ 0 then (unit1,unit0,unit2)
  else (unit2,unit1,unit0)

def multCell (r s : V3) (u : V2) (v : V3) := u.1*dot3 r v + u.2*dot3 s v

structure SmithWitness where
  u₀ : V2
  u₁ : V2
  v₀ : V3
  v₁ : V3
  v₂ : V3

def smithWitness (r s : V3) : SmithWitness := Id.run do
  if r=(0,0,0) ∧ s=(0,0,0) then return ⟨(1,0),(0,1),unit0,unit1,unit2⟩
  let swap := r == (0,0,0)
  let a := if swap then s else r
  let (v,p,q) := permCols a
  let t := dot3 a v
  let c := dot3 (if swap then r else s) v
  let u₀ := if swap then (0,t) else (t,0)
  let u₁ := if swap then (1,-c*t) else (-c*t,1)
  let left := minus3 p (scale3 (multCell r s u₀ p) v)
  let right := minus3 q (scale3 (multCell r s u₀ q) v)
  let x := multCell r s u₁ left
  let y := multCell r s u₁ right
  let exchange := x == 0 || (y != 0 && y.natAbs < x.natAbs)
  let (p',q',z,w) := if exchange then (right,left,y,x) else (left,right,x,y)
  if z=0 then return ⟨u₀,u₁,v,p',q'⟩
  let normalized := scale3 (if z<0 then -1 else 1) p'
  return ⟨u₀,u₁,v,normalized,minus3 q' (scale3 (w/(z.natAbs:Int)) normalized)⟩

def detCols (v w z : V3) :=
  v.1*(w.2.1*z.2.2-w.2.2*z.2.1)-w.1*(v.2.1*z.2.2-v.2.2*z.2.1)+z.1*(v.2.1*w.2.2-v.2.2*w.2.1)
def ternaryEntry (n i : Nat) : Int := ((n/3^i%3 : Nat) : Int)-1
def smithOK (code : Nat) :=
  let r : V3 := (ternaryEntry code 0,ternaryEntry code 1,ternaryEntry code 2)
  let s : V3 := (ternaryEntry code 3,ternaryEntry code 4,ternaryEntry code 5)
  let h := smithWitness r s
  let c := multCell r s
  let d₁ := c h.u₀ h.v₀
  let d₂ := c h.u₁ h.v₁
  (h.u₀.1*h.u₁.2-h.u₀.2*h.u₁.1).natAbs == 1 && (detCols h.v₀ h.v₁ h.v₂).natAbs == 1 &&
    c h.u₀ h.v₁ == 0 && c h.u₀ h.v₂ == 0 && c h.u₁ h.v₀ == 0 && c h.u₁ h.v₂ == 0 &&
    (0 ≤ d₁) && (0 ≤ d₂) && (if d₁=0 then d₂==0 else d₂%d₁ == 0)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
-- OWE-4765
theorem smith_grid : ∀ a b c : Fin 9, smithOK (a.val+9*b.val+81*c.val) = true := by decide

end Reasoning.GradeOne.SmallMatrixFixtures
