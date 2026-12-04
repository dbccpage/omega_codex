/-! Exact matrices in rational units. Scaling by 2 or 4 removes all denominators. -/
namespace Reasoning.ExactMatrixControls

set_option maxRecDepth 12000

abbrev Matrix := Nat → Nat → Int
def mult (n : Nat) (A B : Matrix) : Matrix :=
  fun i j => ((List.range n).map fun k => A i k * B k j).sum
def same (n : Nat) (A B : Matrix) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => A i j == B i j
def table (rows : List (List Int)) : Matrix := fun i j => ((rows[i]?).getD [])[j]?.getD 0
def ident (scale : Int) : Matrix := fun i j => if i == j then scale else 0
def times (k : Int) (A : Matrix) : Matrix := fun i j => k * A i j
def kron (A B : Matrix) : Matrix := fun i j => A (i/4) (j/4) * B (i%4) (j%4)

def z := table [[1,0],[0,-1]]
def x := table [[0,1],[1,0]]
def parity := mult 2 z x
def braid : Matrix := fun i j => ident 1 i j + parity i j
def adjointBraid : Matrix := fun i j => ident 1 i j - parity i j

/-- The actual braid has the factor 1/√2. Both quadratic identities
are checked after multiplying by two. -/
theorem majorana :
    same 2 (mult 2 z z) (ident 1) ∧ same 2 (mult 2 x x) (ident 1) ∧
    same 2 parity (times (-1) (mult 2 x z)) ∧ same 2 (mult 2 parity parity) (ident (-1)) ∧
    same 2 (mult 2 braid adjointBraid) (ident 2) ∧ same 2 (mult 2 braid braid) (times 2 parity) ∧
    same 2 (mult 2 (mult 2 braid z) adjointBraid) (times (-2) x) ∧
    same 2 (mult 2 (mult 2 braid x) adjointBraid) (times 2 z) := by decide

/-- Twice the four local projector readings on (ρ00,ρ11,Re ρ01,Im ρ01).
The tensor product of the displayed inverse maps recovers all 16 coordinates. -/
def probes := table [[2,0,0,0],[0,2,0,0],[1,1,2,0],[1,1,0,-2]]
def dual := table [[2,0,0,0],[0,2,0,0],[-1,-1,2,0],[1,1,0,-2]]

theorem product_tomography :
    same 4 (mult 4 dual probes) (ident 4) ∧
    same 16 (mult 16 (kron dual dual) (kron probes probes)) (ident 16) := by decide

/-- The two channels have identical populations on both computational basis
states. Acting on |+><+| gives |0><0| or I/2, even after dephasing. -/
def hadamard := table [[1,1],[1,-1]]
def outputDiag2 (rho : Matrix) (i : Nat) := mult 2 (mult 2 hadamard rho) hadamard i i
def depolDiag2 (rho : Matrix) := rho 0 0 + rho 1 1
def pureBasis (a : Nat) : Matrix := fun i j => if i == a && j == a then 1 else 0

theorem population_shadow :
    ([0,1].all fun a => [0,1].all fun i => outputDiag2 (pureBasis a) i == depolDiag2 (pureBasis a)) ∧
    let twicePlus := table [[1,1],[1,1]]
    (outputDiag2 twicePlus 0,outputDiag2 twicePlus 1) = (4,0) ∧ depolDiag2 twicePlus = 2 := by decide

/-- The signed Laplacian is vvᵀ/2 with v=(1,-2,1).
All quadratic forms are nonnegative and (3,2,1) is a nonconstant kernel vector. -/
def normal (i : Nat) : Int := [1,-2,1].getD i 0
def lap2 := table [[1,-2,1],[-2,4,-2],[1,-2,1]]
theorem signed_laplacian :
    same 3 lap2 (fun i j => normal i * normal j) ∧
    (∀ t : Int, 0 ≤ t*t) ∧
    same 3 (mult 3 lap2 (table [[3],[2],[1]])) (ident 0) := by
  exact ⟨by decide,fun t => by simpa [Int.pow_succ] using Int.sq_nonneg t,by decide⟩

/-- Field elements appearing in this Fibonacci matrix have integral
coefficients in the basis 1,φ. Multiplication uses φ²=φ+1. -/
abbrev Phi := Int × Int
def plus (a b : Phi) : Phi := (a.1+b.1,a.2+b.2)
def neg (a : Phi) : Phi := (-a.1,-a.2)
def mul (a b : Phi) : Phi := (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1+a.2*b.2)
def gram (w v a b c d : Phi) := plus (mul w (mul a b)) (mul v (mul c d))

theorem fibonacci_metric :
    let a : Phi := (-1,1)
    let b : Phi := (-1,0)
    let c : Phi := (1,-1)
    let d := c
    let w : Phi := (0,1)
    let v : Phi := (1,1)
    let one : Phi := (1,0)
    mul w a = one ∧ gram one one a a c c ≠ one ∧ gram one one a b c d ≠ (0,0) ∧ b ≠ c ∧
    gram w v a a c c = w ∧ gram w v a b c d = (0,0) ∧ gram w v b b d d = v ∧
    plus (mul a d) (neg (mul b c)) = (-1,0) := by decide

end Reasoning.ExactMatrixControls
