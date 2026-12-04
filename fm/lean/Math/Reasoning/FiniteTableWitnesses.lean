/-! Finite tables for the Bell, Gaussian, packet and incidence examples. -/
namespace Reasoning.FiniteTableWitnesses

set_option maxRecDepth 12000

def bits := [false,true]

/-- The shared two arc coordinates are zero. The free endpoint bits determine
each matching family, and membership in the global support decides extension. -/
def support := [(false,false,false,false), (true,false,false,true)]
def leftArc (g : Bool × Bool × Bool × Bool) := (g.1,g.2.1,g.2.2.1)
def rightArc (g : Bool × Bool × Bool × Bool) := g.2
def families := (support.map leftArc).flatMap fun l =>
  ((support.map rightArc).filter fun r => l.2 == (r.1,r.2.1)).map fun r => (l,r)
def lifts (p : (Bool × Bool × Bool) × (Bool × Bool × Bool)) :=
  support.countP fun g => (leftArc g,rightArc g) == p

theorem arc_cover : families.length = 4 ∧ (families.map lifts) = [1,0,0,1] := by decide

def pr (x y a b : Bool) := (a ^^ b) == (x && y)

/-- Each fixed output on either side has one partner (mass one half).
The four positive-support equations have no simultaneous assignment. -/
theorem pr_obstruction :
    (∀ x y a : Bool, bits.countP (fun b => pr x y a b) = 1) ∧
    (∀ x y b : Bool, bits.countP (fun a => pr x y a b) = 1) ∧
    (∀ a₀ a₁ b₀ b₁ : Bool, ¬ (pr false false a₀ b₀ = true ∧ pr false true a₀ b₁ = true ∧
      pr true false a₁ b₀ = true ∧ pr true true a₁ b₁ = true)) := by decide

def coords : List Int := [-2,-1,0,1,2]
def vectors := coords.flatMap fun a => coords.map fun b => (a,b)
def weights (v : Int × Int) := (v.1*v.1,v.2*v.2)
def mixed (v : Int × Int) := weights (v.1+v.2,v.1-v.2)

theorem mixed_weights : vectors.length = 25 ∧
    (vectors.flatMap fun a => vectors.filter fun b => weights a == weights b && mixed a != mixed b).length = 32 ∧
    mixed (1,1) = (4,0) ∧ mixed (1,-1) = (0,4) ∧ mixed (1,-(-1)) = mixed (1,1) := by decide

/-- Multiplication of the Gaussian unit by (a,b) gives (a,b). A common
scalar on both coordinates would send that same unit to two different values. -/
theorem no_common_scalar (a b : Int) :
    ¬ ((a*1-b*0, a*0+b*1) = ((1:Int),0) ∧
       (a*1-b*0, a*0+b*1) = ((-1:Int),0)) := by
  intro ⟨h,k⟩
  exact (by decide : ((1:Int),(0:Int)) ≠ (-1,0)) (h.symm.trans k)

def triples := bits.flatMap fun l => bits.flatMap fun r => bits.map fun g => (l,r,g)
def defect (v : Bool × Bool × Bool) : Int :=
  (if v.2.2 then 1 else 0) - (if v.1 && v.2.1 then 1 else 0)
def zeros := triples.filter fun t => defect t == 0
def zeroWords : Nat → Nat
  | 0 => 1
  | n+1 => zeros.length * zeroWords n

theorem fibres_and_words :
    ([-1,1,0] : List Int).map (fun k => triples.countP fun v => defect v == k) = [1,3,4] ∧
    (List.range 6).map zeroWords = [1,4,16,64,256,1024] ∧ ∀ n, zeroWords n = 4^n := by
  refine ⟨by decide,by decide,?_⟩
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [zeroWords,show zeros.length = 4 by decide,ih,Nat.pow_succ,Nat.mul_comm]

def packet (delta : Int) (n p z e : Bool) :=
  (delta == -1 && n && !p && !z && e) || (delta == 0 && !n && !p && z && !e) ||
  (delta == 1 && !n && p && !z && e)
def accepted (d : Int) :=
  (bits.flatMap fun n => bits.flatMap fun p => bits.flatMap fun z => bits.map fun e => packet d n p z e).count true

theorem signed_packets :
    ((List.range 256).map (fun (i : Nat) => accepted ((i:Int)-128))).sum = 3 ∧
    accepted (-1) = 1 ∧ accepted 0 = 1 ∧ accepted 1 = 1 := by decide

/-- Restricted growth strings give each set partition once. A new last symbol
either names an existing block or opens the unique next block. -/
def partitions : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (partitions n).flatMap fun p =>
      (List.range (p.foldl (fun m x => max m (x+1)) 0 + 1)).map fun x => p ++ [x]

def pairedApart : List Nat → Bool
  | a::b::xs => a != b && pairedApart xs
  | [] => true
  | [_] => false

theorem local_exclusions :
    (partitions 4).length = 15 ∧ (partitions 4).countP pairedApart = 7 ∧
    (partitions 6).length = 203 ∧ (partitions 6).countP pairedApart = 87 := by decide

/-- A homomorphism into the one-element group loses the two distinct C2 elements. -/
theorem trivial_hom :
    let f := fun (_ : Bool) => ()
    f false = () ∧ (∀ a b, f (a ^^ b) = f a) ∧ false ≠ true ∧ f false = f true := by decide

theorem failed_comparison :
    let cmp := fun (_ _ : Bool) => false
    false ≠ true ∧ (∀ i, cmp false i = cmp true i) ∧ cmp false false = false ∧
      cmp true true = false := by decide

end Reasoning.FiniteTableWitnesses
