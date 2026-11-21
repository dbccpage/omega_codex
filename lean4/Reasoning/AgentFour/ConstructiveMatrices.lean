import Reasoning.AgentFour.Order

namespace Reasoning.AgentFour.ConstructiveMatrices
open WitnessedDifference.FiniteHermitianization WitnessedDifference.ConstructiveRationalHost
open Lean.Grind

abbrev Gauss := Q × Q
def add (a b : Gauss) : Gauss := (a.1+b.1,a.2+b.2)
def neg (a : Gauss) : Gauss := (-a.1,-a.2)
def mul (a b : Gauss) : Gauss := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def conj (a : Gauss) : Gauss := (a.1,-a.2)
def size (a : Gauss) := (mul (conj a) a).1
abbrev Matrix := (Gauss × Gauss) × (Gauss × Gauss)
def dot (row col : Gauss × Gauss) := add (mul row.1 col.1) (mul row.2 col.2)
def mm (a b : Matrix) : Matrix :=
  ((dot a.1 (b.1.1,b.2.1), dot a.1 (b.1.2,b.2.2)),
   (dot a.2 (b.1.1,b.2.1), dot a.2 (b.1.2,b.2.2)))
def adj (a : Matrix) : Matrix := ((conj a.1.1,conj a.2.1),(conj a.1.2,conj a.2.2))
def scale (s : Gauss) (a : Matrix) : Matrix :=
  ((mul s a.1.1,mul s a.1.2),(mul s a.2.1,mul s a.2.2))
def plus (a b : Matrix) : Matrix :=
  ((add a.1.1 b.1.1,add a.1.2 b.1.2),(add a.2.1 b.2.1,add a.2.2 b.2.2))
def det (a : Matrix) := add (mul a.1.1 a.2.2) (neg (mul a.1.2 a.2.1))
def z0 : Gauss := (0,0)
def z1 : Gauss := (1,0)
def zi : Gauss := (0,1)
def ident : Matrix := ((z1,z0),(z0,z1))
def proj : Matrix := ((z1,z0),(z0,z0))
def sigmaX : Matrix := ((z0,z1),(z1,z0))
def sigmaZ : Matrix := ((z1,z0),(z0,neg z1))
def euler (h : Q) :=
  plus proj (scale (0,-h) (plus (mm sigmaX proj) (scale (-1,0) (mm proj sigmaX))))

-- OWE-6085
theorem euler_determinant (h : Q) (hn : h ≠ 0) :
    euler h = ((z1,(0,h)),((0,-h),z0)) ∧ det (euler h) = (-(h*h),0) ∧ -(h*h) < 0 := by
  have mat : euler h = ((z1,(0,h)),((0,-h),z0)) := by
    simp only [euler,plus,scale,mm,dot,mul,add,sigmaX,proj,z0,z1,Prod.mk.injEq]
    repeat constructor <;> rat_ring <;> decide
  refine ⟨mat,?_,?_⟩
  · rw [mat]; simp only [det,add,mul,neg,z1,z0,Prod.mk.injEq]
    constructor <;> rat_ring
  · have pos : 0 < h*h := by
      by_cases hp : 0<h
      · exact Q.mul_pos hp hp
      · have hnz : 0 < -h := by
          have hh := Order.notLt.mp hp
          have hlt := Order.strict hh hn
          have e : 0-h = -h := by rat_ring
          exact e ▸ (lt_iff_sub_pos h 0).mp hlt
        have same : -h * -h = h*h := by rat_ring
        exact same ▸ Q.mul_pos hnz hnz
    apply (lt_iff_sub_pos _ _).mpr
    have e : 0 - -(h*h) = h*h := by rat_ring
    exact e.symm ▸ pos

def beam := scale (1/2,1/2) ((z1,z1),(z1,neg z1))
def mix := scale (1/2,0) ident

-- OWE-6086
theorem interferometer :
    mm (adj beam) beam = ident ∧
    (((mm (mm beam sigmaZ) beam).1.1,(mm (mm beam sigmaZ) beam).2.1) = (z0,zi)) ∧
    size zi = 1 ∧ mm (mm beam mix) (adj beam) = mix := by decide +kernel

def diagonalProbe := scale (1/2,0) ((z1,z1),(z1,z1))
def measure (p rho : Matrix) := mm (mm p rho) (adj p)
def traceR (a : Matrix) := a.1.1.1+a.2.2.1

-- OWE-6088
theorem sequential_measurements :
    traceR (measure diagonalProbe (measure proj proj)) = 1/2 ∧
    traceR (measure proj (measure diagonalProbe proj)) = 1/4 := by decide +kernel

def rowOK (row : List Q) : Bool := row.all (fun x => decide (0 ≤ x)) && decide (row.sum = 1)

-- OWE-6129
theorem markov_rows (rows : List (List Q)) :
    (rows.all rowOK = true ↔ ∀ r ∈ rows, (∀ x ∈ r, (0:Q) ≤ x) ∧ r.sum = 1) ∧
    [[1/2,1/2],[1/3,2/3]].all rowOK = true ∧ rowOK [1/2,1] = false ∧
    ([1/2,1] : List Q).sum = 3/2 := by
  refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  simp [rowOK]

-- OWE-6132
theorem conjugate_norm (row : List Gauss) :
    ((row.map size).sum = 1 ↔ (row.map fun z => z.1*z.1+z.2*z.2).sum = 1) ∧
    size z1 + size zi = 2 ∧ add (mul z1 z1) (mul zi zi) = z0 := by
  have point (z : Gauss) : size z = z.1*z.1+z.2*z.2 := by dsimp [size,mul,conj]; rat_ring
  exact ⟨by simp only [List.map_congr_left (fun z _ => point z)],by decide +kernel,by decide +kernel⟩

def d0 (t : Q) := (t,(0:Q))
def d1 (v : Q × Q) := v.2
def h1 (v : Q × Q) := v.1
def h2 (t : Q) := ((0:Q),t)
def pairSum (v w : Q × Q) := (v.1+w.1,v.2+w.2)

-- OWE-6339
theorem homotopy_quotient :
    (∀ t, h1 (d0 t) = t ∧ d1 (h2 t) = t) ∧
    (∀ v, pairSum (d0 (h1 v)) (h2 (d1 v)) = v) ∧
    ¬ ∃ t : Q, d0 t = ((0:Q),1) := by
  refine ⟨fun _ => ⟨rfl,rfl⟩,?_,?_⟩
  · rintro ⟨a,b⟩; dsimp [d0,d1,h1,h2,pairSum]; exact Prod.ext (by rat_ring) (by rat_ring)
  · rintro ⟨_,h⟩; have eq := congrArg Prod.snd h; change (0:Q) = 1 at eq; exact (by decide +kernel : (0:Q) ≠ 1) eq

-- OWE-6389
theorem determinant_scaling (d : Q) (hd : d ≠ 0) :
    mm ident (scale (d,0) ident) = scale (d,0) ident ∧
    scale (1/d,0) (scale (d,0) ident) = ident ∧
    det ident ≠ (5,0) := by
  have cancel : 1/d*d = 1 := Q.div_mul_cancel hd
  refine ⟨?_,?_,by decide +kernel⟩
  · simp only [scale,ident,mm,dot,mul,add,z1,z0,Prod.mk.injEq]
    repeat constructor <;> rat_ring <;> decide
  · simp only [scale,ident,mul,z1,z0,Prod.mk.injEq,Q.mul_one,Q.mul_zero,Q.zero_mul,Q.sub_eq_add_neg,Q.neg_zero,Q.add_zero]
    simp only [cancel]
    decide

end Reasoning.AgentFour.ConstructiveMatrices
